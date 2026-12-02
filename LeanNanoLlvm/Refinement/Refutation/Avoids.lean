import LeanNanoLlvm.Refinement.Refutation.Lemmas

/-! # Sources that avoid a target behaviour (`Config.Avoids`)

A refutation exhibits a behaviour of the target that the source does not have. When the source
takes value choices (`freeze` of poison, ...), its runs are not one interpreter run, and the
certificates of `DetRun`/`OracleRun` (which evaluate the source) do not apply when a decision
depends on a choice. `Config.Avoids c trY vY memY` says that no run of `c` is related by a
refinement to the target's termination `(trY, vY, memY)`: `c` cannot abort before `trY`, and no
termination of `c` matches. It is shown backwards over the source's steps: every successor of a
step avoids (`of_step_forall`), a value choice is a universally quantified variable
(`of_freeze_poison`), and at a halted configuration the value does not match (`of_halted`). The
steps are the relational semantics' own (the `Step.*_iff` characterisations the symbolic executor
uses on the target side of refinements), so what remains is a statement about bit vectors in the
choice variables, for `bv_decide` or another decision procedure.
-/

namespace LeanNanoLlvm.Refinement

open LeanNanoLlvm AST Semantics

/-- A behaviour of the target that a refutation exhibits. -/
inductive TargetBehaviour where
  /-- terminates emitting `trY`, returning `vY`, in memory `memY` -/
  | terminates (trY : List TraceEvent) (vY : RegisterValue) (memY : MemoryState)
  /-- aborts (Immediate UB or a resource error) after emitting `trY` -/
  | aborts (trY : List TraceEvent)

/-- The events of a target behaviour. -/
def TargetBehaviour.trace : TargetBehaviour → List TraceEvent
  | .terminates trY .. => trY
  | .aborts trY => trY

/-- No run of `c` is related by a refinement to the target behaviour `b`: `c` cannot abort before
`b`'s events, and, for a termination, none of `c`'s terminations matches it. -/
def Config.Avoids (callerIds : List AllocId) (c : Config) : TargetBehaviour → Prop
  | .terminates trY vY memY =>
    ¬ Config.AbortsBefore callerIds c trY ∧
    ∀ trX retX memX inj, inj.IdOn callerIds → Terminates c trX retX memX →
      Trace.IsRefinedBy inj trX trY → RegisterValue.IsRefinedBy inj retX vY →
      MemoryState.IsRefinedBy inj callerIds memX memY → False
  | .aborts trY => ¬ Config.AbortsBefore callerIds c trY

/-- **The refutation by a termination**: the target terminates, the source avoids it. -/
theorem Config.IsRefinedBy.not_of_avoids {callerIds : List AllocId} {cX cY : Config}
    {trY : List TraceEvent} {vY : RegisterValue} {memY : MemoryState}
    (hY : Terminates cY trY vY memY) (h : Config.Avoids callerIds cX (.terminates trY vY memY)) :
    ¬ Config.IsRefinedBy callerIds cX cY := by
  intro href
  rcases href.2.1 trY vY memY hY with ⟨trX, retX, memX, inj, hinj, hT, htr, hv, hm⟩ | hab
  · exact h.2 trX retX memX inj hinj hT htr hv hm
  · exact h.1 hab

/-- **The refutation by an abort**: the target aborts, the source cannot abort before. -/
theorem Config.IsRefinedBy.not_of_avoids_abort {callerIds : List AllocId} {cX cY : Config}
    {trY : List TraceEvent} (hY : AbortsAfter cY trY) (h : Config.Avoids callerIds cX (.aborts trY)) :
    ¬ Config.IsRefinedBy callerIds cX cY :=
  fun href => h (href.1 trY hY)

/-- A running configuration whose every step is silent and leads to a configuration that avoids
`b` avoids it (a configuration with no step neither aborts nor terminates). -/
theorem Config.Avoids.of_step_forall {callerIds : List AllocId} {st : MachineState}
    {b : TargetBehaviour}
    (hinv : ∀ ev c', Step (.running st) ev c' → ev = none ∧ Config.Avoids callerIds c' b) :
    Config.Avoids callerIds (.running st) b := by
  have hab : ∀ t, (∀ ev c', Step (.running st) ev c' → ev = none ∧ ¬ Config.AbortsBefore callerIds c' t) →
      ¬ Config.AbortsBefore callerIds (.running st) t := by
    rintro t hinv' ⟨trX, p, q, inj, hsplit, hinj, hab, htr⟩
    obtain ⟨ev, c', t', hs, hab', rfl⟩ := hab.running_inv
    obtain ⟨rfl, hav⟩ := hinv' _ _ hs
    exact hav ⟨t', p, q, inj, hsplit, hinj, hab', by simpa using htr⟩
  cases b with
  | aborts trY =>
    exact hab trY fun ev c' hs => hinv ev c' hs
  | terminates trY vY memY =>
    refine ⟨hab trY fun ev c' hs => ⟨(hinv ev c' hs).1, (hinv ev c' hs).2.1⟩, ?_⟩
    intro trX retX memX inj hinj hT htr hv hm
    cases hT with
    | step hs hrest =>
      obtain ⟨rfl, hav⟩ := hinv _ _ hs
      exact hav.2 _ retX memX inj hinj hrest (by simpa using htr) hv hm

/-- A deterministic silent step (the shape of the `Step.*_iff` lemmas, as
`Config.IsRefinedBy.of_det_step_right` takes them). -/
theorem Config.Avoids.of_det_step {callerIds : List AllocId} {st : MachineState} {c1 : Config}
    {b : TargetBehaviour}
    (hdet : ∀ ev c', Step (.running st) ev c' ↔ ev = none ∧ c' = c1)
    (h : Config.Avoids callerIds c1 b) :
    Config.Avoids callerIds (.running st) b :=
  Config.Avoids.of_step_forall fun ev c' hs => by
    obtain ⟨rfl, rfl⟩ := (hdet ev c').mp hs
    exact ⟨rfl, h⟩

/-- `freeze` of poison: every value it may take (the dual of
`Config.IsRefinedBy.of_freeze_poison_right`). -/
theorem Config.Avoids.of_freeze_poison {callerIds : List AllocId}
    {st : MachineState} {frame : CallFrame} {callers : List CallFrame}
    {iid : AST.InstructionId} {ty : AST.LlvmType} {e : AST.Exp} {rest : AST.Code} {w : Nat}
    {b : TargetBehaviour}
    (hf : st.frames = frame :: callers)
    (hc : frame.remainingCode = (iid, .freeze (ty, e)) :: rest)
    (h1 : evalPureLeafExp? st.dataLayout st.config frame.registers st.memory ty e =
      some (.ok (.bv w .poison)))
    (hcont : ∀ x : BitVec w, (st.config.freezeMode = .zero → x = BitVec.ofNat w 0) →
      Config.Avoids callerIds (finishRegInstr st frame callers rest iid (.bv w (.value x)) st.memory) b) :
    Config.Avoids callerIds (.running st) b :=
  Config.Avoids.of_step_forall fun ev c' hs => by
    obtain ⟨rfl, x, hm, rfl⟩ := Step.freeze_bv_poison_inv hf hc h1 hs
    exact ⟨rfl, hcont x hm⟩

/-- `Avoids` depends on a configuration only up to error messages (`Config.erase`). -/
theorem Config.Avoids.of_erase {callerIds : List AllocId} {c c0 : Config} {b : TargetBehaviour}
    (he : c.erase = c0.erase) (h : Config.Avoids callerIds c0 b) : Config.Avoids callerIds c b := by
  have hab : ∀ t, ¬ Config.AbortsBefore callerIds c0 t → ¬ Config.AbortsBefore callerIds c t := by
    rintro t h0 ⟨trX, p, q, inj, hs, hi, hab, htr⟩
    rcases AbortsAfter.of_erase he hab with h1 | h1
    · exact h0 ⟨trX, p, q, inj, hs, hi, h1, htr⟩
    · exact h0 (Config.AbortsBefore.of_silent h1)
  cases b with
  | aborts t => exact hab t h
  | terminates trY vY memY =>
    exact ⟨hab trY h.1, fun trX r m inj hi hT ht hv hm =>
      h.2 trX r m inj hi (Terminates.of_erase he hT) ht hv hm⟩

/-- **Any choice-free step, by the interpreter**: when the next step takes no choice the
interpreter's oracle does not cover (`Config.nextChoiceFree`), every step is the interpreter's
step under some oracle (`Step.exec_complete`), so it suffices that every oracle's step is silent
and leads to a configuration that avoids `b`. The oracle's draws (NaN payloads and signs, signs
of zeros under `nsz`, ...) are then case-split where the step depends on them. -/
theorem Config.Avoids.of_exec {callerIds : List AllocId} {st : MachineState} {b : TargetBehaviour}
    (hcf : (Config.running st).nextChoiceFree = true)
    (h : ∀ o, (execStep o (.running st)).1 = none ∧
      Config.Avoids callerIds (execStep o (.running st)).2.1 b) :
    Config.Avoids callerIds (.running st) b :=
  Config.Avoids.of_step_forall fun ev c' hs => by
    obtain ⟨o, hev, he⟩ := Step.exec_complete hcf hs
    obtain ⟨h1, h2⟩ := h o
    exact ⟨hev ▸ h1, Config.Avoids.of_erase he.symm h2⟩

/-- A halted configuration whose value does not refine to the target's avoids its termination. -/
theorem Config.Avoids.of_halted {callerIds : List AllocId} {v : RegisterValue} {m : MemoryState}
    {trY : List TraceEvent} {vY : RegisterValue} {memY : MemoryState}
    (h : notRefinesB v vY = true) :
    Config.Avoids callerIds (.halted v m) (.terminates trY vY memY) := by
  refine ⟨?_, ?_⟩
  · rintro ⟨trX, p, q, inj, _, _, hab, _⟩
    exact not_abortsAfter_halted hab
  · intro trX retX memX inj _ hT _ hv _
    obtain ⟨rfl, rfl, rfl⟩ := Terminates.halted_iff.mp hT
    exact not_isRefinedBy_of_notRefinesB _ _ h inj hv

/-- A halted configuration does not abort. -/
theorem Config.Avoids.of_halted_aborts {callerIds : List AllocId} {v : RegisterValue} {m : MemoryState}
    {trY : List TraceEvent} : Config.Avoids callerIds (.halted v m) (.aborts trY) := by
  rintro ⟨trX, p, q, inj, _, _, hab, _⟩
  exact not_abortsAfter_halted hab

/-- `notRefinesB` of two integer values, as a statement about bit vectors. -/
@[simp] theorem notRefinesB_bv_value {w : Nat} (a b : BitVec w) :
    notRefinesB (.bv w (.value a)) (.bv w (.value b)) = !(a == b) := by
  simp only [notRefinesB, beq_self_eq_true, Bool.not_true, Bool.false_or]
  cases h : a == b
  · have : a ≠ b := by simpa using h
    have : a.toNat ≠ b.toNat := fun h' => this (BitVec.eq_of_toNat_eq h')
    simpa using this
  · have : a = b := by simpa using h
    subst this; simp

@[simp] theorem notRefinesB_bv_poison_left {w w' : Nat} (y : PoisonOr (BitVec w')) :
    notRefinesB (.bv w .poison) (.bv w' y) = !(w == w') := by
  cases y using PoisonOr.casesOn' <;> simp [notRefinesB]

@[simp] theorem notRefinesB_bv_value_poison {w : Nat} (a : BitVec w) :
    notRefinesB (.bv w (.value a)) (.bv w .poison) = true := by
  simp [notRefinesB]

end LeanNanoLlvm.Refinement
