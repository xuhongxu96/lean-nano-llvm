import LeanNanoLlvm.Refinement.Lemmas
import LeanNanoLlvm.Semantics.Exec
import LeanNanoLlvm.Semantics.DeterminismInstr

/-! # Kernel-Pure Refutation Lemmas for `llvm_disprove`

Pure Lean lemmas that turn a concrete diverging execution into a proof of `¬ (src ⊒ tgt)`.
No meta code lives here, so the heuristics in `Disprove.Search` and `Disprove.Stepper`
can change without rebuilding these lemmas. -/

namespace LeanNanoLlvm.Refinement

open LeanNanoLlvm AST Semantics

/-! ## Section 1: Kernel-Pure Refutation Lemmas -/

/-- A halted configuration cannot abort. -/
theorem CanAbort.not_halted {v : RegisterValue} {m : MemoryState} :
    ¬ CanAbort (.halted v m) := by
  rintro (⟨tr, msg, hstar⟩ | ⟨tr, err, hstar⟩)
  all_goals
    cases hstar with
    | step hs _ => cases hs

/-- A halted configuration terminates uniquely at `(v, m)` with empty trace. -/
theorem Terminates.halted_iff {v : RegisterValue} {m : MemoryState}
    {tr : List TraceEvent} {ret : RegisterValue} {mem : MemoryState} :
    Terminates (.halted v m) tr ret mem ↔ tr = [] ∧ ret = v ∧ mem = m := by
  constructor
  · intro h
    cases h with
    | refl => exact ⟨rfl, rfl, rfl⟩
    | step hs _ => cases hs
  · rintro ⟨rfl, rfl, rfl⟩
    exact StarStep.refl _

/-- Deterministic silent step on the source side preserves `Config.IsRefinedBy`. -/
theorem Config.IsRefinedBy.det_step_left {callerIds : List AllocId}
    {stX : MachineState} {cX' cY : Config}
    (hdetX : ∀ ev c', Step (.running stX) ev c' ↔ ev = none ∧ c' = cX')
    (h : Config.IsRefinedBy callerIds (.running stX) cY) :
    Config.IsRefinedBy callerIds cX' cY := by
  refine Config.IsRefinedBy.of_left_transfer (fun t ht => Or.inl (AbortsAfter.of_det_step hdetX ht))
    (fun t r m ht => (terminates_of_det_step_none hdetX).mp ht) ?_ ?_ h
  · intro t ht
    obtain ⟨ev, c', t', hs, hd, rfl⟩ := ht.running_inv
    obtain ⟨rfl, rfl⟩ := (hdetX _ _).mp hs
    simpa using hd
  · intro T hT
    obtain ⟨ev, c', hs, hcase⟩ := hT.step_inv
    obtain ⟨rfl, rfl⟩ := (hdetX _ _).mp hs
    rcases hcase with ⟨_, h'⟩ | ⟨h', _⟩
    · exact h'
    · cases h'

/-- Contrapositive form of `det_step_left` for refutation goals `⊢ ¬ Config.IsRefinedBy ...`. -/
theorem Config.IsRefinedBy.not_of_det_step_left {callerIds : List AllocId}
    {stX : MachineState} {cX' cY : Config}
    (hdetX : ∀ ev c', Step (.running stX) ev c' ↔ ev = none ∧ c' = cX')
    (hnot : ¬ Config.IsRefinedBy callerIds cX' cY) :
    ¬ Config.IsRefinedBy callerIds (.running stX) cY :=
  fun h => hnot (Config.IsRefinedBy.det_step_left hdetX h)

/-- Any silent step on the target side preserves `Config.IsRefinedBy`. -/
theorem Config.IsRefinedBy.step_right {callerIds : List AllocId} {cX cY cY' : Config}
    (hsY : Step cY none cY')
    (h : Config.IsRefinedBy callerIds cX cY) :
    Config.IsRefinedBy callerIds cX cY' := by
  obtain ⟨hab, hterm, hdiv, hre⟩ := h
  refine ⟨fun t ht => by simpa using hab _ (AbortsAfter.of_step hsY ht), ?_, ?_, ?_⟩
  · intro trY retY memY htY'
    exact hterm trY retY memY (StarStep.step (ev := none) hsY htY')
  · intro t ht
    simpa using hdiv _ (DivergesAfter.of_step hsY ht)
  · intro T hT
    exact hre T (Reacts.of_step_silent hsY hT)

/-- Contrapositive form of `step_right` for refutation goals `⊢ ¬ Config.IsRefinedBy ...`. -/
theorem Config.IsRefinedBy.not_of_step_right {callerIds : List AllocId} {cX cY cY' : Config}
    (hsY : Step cY none cY')
    (hnot : ¬ Config.IsRefinedBy callerIds cX cY') :
    ¬ Config.IsRefinedBy callerIds cX cY :=
  fun h => hnot (Config.IsRefinedBy.step_right hsY h)

/-- A halted source configuration cannot be refined by a target configuration that can abort. -/
theorem Config.IsRefinedBy.not_of_halted_left_canAbort_right {callerIds : List AllocId}
    {vX : RegisterValue} {mX : MemoryState} {cY : Config}
    (habY : CanAbort cY) :
    ¬ Config.IsRefinedBy callerIds (.halted vX mX) cY := by
  rintro ⟨hab, _, _⟩
  obtain ⟨t, ht⟩ := habY.exists_abortsAfter
  exact CanAbort.not_halted (hab t ht).canAbort

/-- A halted source configuration cannot be refined by an immediate UB target configuration. -/
theorem Config.IsRefinedBy.not_of_halted_ub {callerIds : List AllocId}
    {vX : RegisterValue} {mX : MemoryState} {msg : String} :
    ¬ Config.IsRefinedBy callerIds (.halted vX mX) (.ub msg) :=
  Config.IsRefinedBy.not_of_halted_left_canAbort_right (Or.inl ⟨[], msg, StarStep.refl _⟩)

/-- Halted-vs-halted refinement implies `RegisterValue.IsRefinedBy` on the return values. -/
theorem Config.IsRefinedBy.halted_halted_ret {callerIds : List AllocId}
    {vX vY : RegisterValue} {mX mY : MemoryState}
    (h : Config.IsRefinedBy callerIds (.halted vX mX) (.halted vY mY)) :
    ∃ inj, RegisterValue.IsRefinedBy inj vX vY := by
  obtain ⟨_, hterm, _⟩ := h
  rcases hterm [] vY mY (StarStep.refl _) with ⟨trX, retX, memX, inj, _, htermX, _, hret, _⟩ | habX
  · rw [Terminates.halted_iff] at htermX
    obtain ⟨_, rfl, _⟩ := htermX
    exact ⟨inj, hret⟩
  · exact False.elim (CanAbort.not_halted habX.canAbort)

/-- Halted-vs-halted bitvector refinement failure. -/
theorem Config.IsRefinedBy.not_of_halted_bv {callerIds : List AllocId}
    {w : Nat} {pX pY : PoisonOr (BitVec w)} {mX mY : MemoryState}
    (hnot : ¬ PoisonOr.IsRefinedBy pX pY) :
    ¬ Config.IsRefinedBy callerIds (.halted (.bv w pX) mX) (.halted (.bv w pY) mY) := by
  intro h
  obtain ⟨_, hret⟩ := Config.IsRefinedBy.halted_halted_ret h
  cases pX <;> cases pY <;> simp [RegisterValue.IsRefinedBy, PoisonOr.IsRefinedBy] at hret hnot
  exact hnot hret

/-- Halted-vs-halted float refinement failure. -/
theorem Config.IsRefinedBy.not_of_halted_float {callerIds : List AllocId}
    {ft : FloatType} {pX pY : PoisonOr (IEEEFloat ft.format)} {mX mY : MemoryState}
    (hnot : ¬ PoisonOr.IsRefinedBy pX pY) :
    ¬ Config.IsRefinedBy callerIds (.halted (.float ft pX) mX) (.halted (.float ft pY) mY) := by
  intro h
  obtain ⟨_, hret⟩ := Config.IsRefinedBy.halted_halted_ret h
  cases pX <;> cases pY <;> simp [RegisterValue.IsRefinedBy, PoisonOr.IsRefinedBy] at hret hnot
  exact hnot hret

/-- A scalar value (an integer, a float, `void`): refined by itself under every injection. -/
def _root_.LeanNanoLlvm.Semantics.RegisterValue.scalarB : RegisterValue → Bool
  | .bv .. | .float .. | .void => true
  | _ => false

theorem RegisterValue.isRefinedBy_self_of_scalarB (inj : MemoryInjection) :
    ∀ v : RegisterValue, v.scalarB = true → RegisterValue.IsRefinedBy inj v v
  | .bv _ x, _ => by cases x using PoisonOr.casesOn' <;> simp [RegisterValue.IsRefinedBy]
  | .float _ x, _ => by cases x using PoisonOr.casesOn' <;> simp [RegisterValue.IsRefinedBy]
  | .void, _ => trivial
  | .byte .., h | .ptr .., h | .vector .., h | .array .., h | .struct .., h => by
    simp [RegisterValue.scalarB] at h

/-- A counterexample's environment (`ExtEnv.ofResults`) with scalar results is monotone: what it
returns depends on how many calls were made only. -/
theorem ExtEnv.ofResults_monotone (rs : List RegisterValue) (h : rs.all RegisterValue.scalarB = true) :
    (ExtEnv.ofResults rs).Monotone := by
  refine ⟨fun inj hX hY hh => ?_, fun _ _ _ _ => trivial, fun _ _ _ _ => trivial⟩
  simp only [ExtEnv.ofResults]
  rw [hh.length_eq]
  apply RegisterValue.isRefinedBy_self_of_scalarB
  rw [List.all_eq_true] at h
  rw [List.getD_eq_getElem?_getD]
  cases hg : rs[hY.length - 1]? with
  | none => rfl
  | some r => exact h r (List.mem_of_getElem? hg)

/-- Refute `x ⊒ y` by exhibiting a single well-formed concrete argument list on empty memory. -/
theorem Definition.IsRefinedBy.not_of_witness {x y : AST.Definition}
    (args : List RegisterValue)
    (hargs : Semantics.Definition.ArgValuesWellFormed SemanticsConfig.modern.vscale x args)
    (hptrw : RegisterValue.ptrWidthsOkListB AST.DataLayout.default64LE args = true)
    (hids : ({} : MemoryState).noFutureIdsB args = true)
    (hnot : ¬ Config.IsRefinedBy ({} : MemoryState).allocIds
      (initCallConfig .modern .default64LE {} ∅ ∅ x args)
      (initCallConfig .modern .default64LE {} ∅ ∅ y args)) :
    ¬ (x ⊒ y) := by
  intro h
  exact hnot (h.2 {} args {} MemoryState.empty_wf hargs ExtEnv.default_monotone hptrw hids)

/-- Refute `x ⊒⟨env⟩ y` (any configuration, layout and module) by a witness: a well-formed initial
memory (the empty one, or a module's globals, `moduleMem`), a monotone external environment and
a well-formed argument list. `x ⊒ y` and `x ⊒[cfg] y` are instances. -/
theorem Definition.IsRefinedByIn.not_of_witness {env : RefinementEnv} {x y : AST.Definition}
    {ext : ExtEnv} {initMem : MemoryState} (hwf : initMem.WellFormed) (args : List RegisterValue)
    (hargs : Semantics.Definition.ArgValuesWellFormed env.cfg.vscale x args)
    (hmono : ext.Monotone)
    (hptrw : RegisterValue.ptrWidthsOkListB env.dl args = true)
    (hids : initMem.noFutureIdsB args = true)
    (hnot : ¬ Config.IsRefinedBy initMem.allocIds
      (initCallConfig env.cfg env.dl initMem env.fns env.decls x args ext)
      (initCallConfig env.cfg env.dl initMem env.fns env.decls y args ext)) :
    ¬ Definition.IsRefinedByIn env x y := by
  intro h
  exact hnot (h.2 initMem args ext hwf hargs hmono hptrw hids)

/-- `sdiv`/`udiv`/`srem`/`urem` division-by-zero or signed overflow immediately aborts. -/
theorem Step.intBinaryOp_ub_canAbort {st frame callers iid op ty e1 e2 rest v1 v2 msg}
    (hf : st.frames = frame :: callers)
    (hc : frame.remainingCode = (iid, .intBinaryOp op ty e1 e2) :: rest)
    (he1 : evalPureLeafExp? st.dataLayout st.config frame.registers st.memory ty e1 = some (.ok v1))
    (he2 : evalPureLeafExp? st.dataLayout st.config frame.registers st.memory ty e2 = some (.ok v2))
    (hop : liftBinaryPure ty.scalarType v1 v2 (evalIntBinaryScalarPure op) = .error (.immediateUB msg)) :
    CanAbort (.running st) := by
  have hstep : Step (.running st) none (.ub msg) := by
    have hs := Step.instr hf hc (StepInstr.intBinaryOp_eval_err (.leaf_ok he1) (.leaf_ok he2) hop)
    simpa [Config.ofError] using hs
  exact Or.inl ⟨[], msg, StarStep.single hstep⟩


/-! ## Section 2: Target Behaviours From the Executable Interpreter

A refutation needs one behaviour of the target that the source cannot match. Any run of the
executable interpreter is such a behaviour (`runSteps_sound`), so the target side is certified by
evaluating `runSteps` in the kernel, whatever instructions it executes; only the source side,
whose behaviours must all be known, is stepped with deterministic-step lemmas. -/

/-- `c` is an abort (immediate UB or a resource error). -/
def _root_.LeanNanoLlvm.Semantics.Config.isAbortB : Config → Bool
  | .ub _ | .resourceError _ => true
  | _ => false

/-- The return value of a halted configuration. -/
def _root_.LeanNanoLlvm.Semantics.Config.haltedVal? : Config → Option RegisterValue
  | .halted v _ => some v
  | _ => none

/-- The initial configuration of a call on well-formed memory is well-formed. -/
theorem initCallConfig_wf {mem : MemoryState} (hwf : mem.WellFormed) (cfg : SemanticsConfig)
    (dl : DataLayout) (fns : AssocMap FunctionId AST.Definition)
    (decls : AssocMap FunctionId AST.Declaration) (defn : AST.Definition)
    (args : List RegisterValue) (ext : ExtEnv) :
    Config.WellFormed (initCallConfig cfg dl mem fns decls defn args ext) := by
  unfold initCallConfig
  cases h : mkEntryFrameWithMem dl cfg mem defn args with
  | ok r =>
    obtain ⟨frame', mem'⟩ := r
    exact mkEntryFrameWithMem_preserves_wf hwf h
  | error e => cases e <;> trivial

/-- The initial configuration of a call on empty memory is well-formed. -/
theorem initCallConfig_empty_wf (cfg : SemanticsConfig) (dl : DataLayout)
    (fns : AssocMap FunctionId AST.Definition) (decls : AssocMap FunctionId AST.Declaration)
    (defn : AST.Definition) (args : List RegisterValue) (ext : ExtEnv) :
    Config.WellFormed (initCallConfig cfg dl {} fns decls defn args ext) := by
  unfold initCallConfig
  cases h : mkEntryFrameWithMem dl cfg {} defn args with
  | ok r =>
    obtain ⟨frame', mem'⟩ := r
    exact mkEntryFrameWithMem_preserves_wf MemoryState.empty_wf h
  | error e => cases e <;> trivial

/-- An interpreter run that aborts shows that the configuration can abort. -/
theorem CanAbort.of_runSteps (fuel : Nat) (o : OracleState) {c : Config}
    (hwf : Config.WellFormed c) (h : (runSteps fuel o c).2.1.isAbortB = true) : CanAbort c := by
  have hs := runSteps_sound fuel o c hwf
  revert h hs
  generalize (runSteps fuel o c).2.1 = cf
  generalize (runSteps fuel o c).1 = tr
  intro h hs
  cases cf with
  | ub msg => exact Or.inl ⟨tr, msg, hs⟩
  | resourceError err => exact Or.inr ⟨tr, err, hs⟩
  | _ => simp [Config.isAbortB] at h

/-- An interpreter run that halts with `v` emitting no events is a termination. -/
theorem Terminates.of_runSteps (fuel : Nat) (o : OracleState) {c : Config} {v : RegisterValue}
    (hwf : Config.WellFormed c) (htr : (runSteps fuel o c).1 = [])
    (h : (runSteps fuel o c).2.1.haltedVal? = some v) : ∃ m, Terminates c [] v m := by
  have hs := runSteps_sound fuel o c hwf
  rw [htr] at hs
  revert h hs
  generalize (runSteps fuel o c).2.1 = cf
  intro h hs
  cases cf with
  | halted v' m =>
    simp only [Config.haltedVal?, Option.some.injEq] at h
    subst h
    exact ⟨m, hs⟩
  | _ => simp [Config.haltedVal?] at h

/-- A source refined by an immediate-UB target is one that aborts before emitting anything. -/
theorem Config.IsRefinedBy.ub_iff {callerIds : List AllocId} {cX : Config} {msg : String} :
    Config.IsRefinedBy callerIds cX (.ub msg) ↔ AbortsAfter cX [] := by
  constructor
  · rintro ⟨hab, _, _⟩
    obtain ⟨trX, p, q, inj, hpq, _, habX, hr⟩ := hab [] (AbortsAfter.ub msg)
    obtain ⟨rfl, rfl⟩ := List.append_eq_nil_iff.mp hpq.symm
    cases trX with
    | nil => exact habX
    | cons _ _ => exact False.elim hr
  · exact Config.IsRefinedBy.of_canAbort

/-- If the target can abort before emitting anything, refuting against it is refuting against an
immediate-UB target: both are refined exactly when the source aborts before emitting anything. -/
theorem Config.IsRefinedBy.not_of_canAbort_right {callerIds : List AllocId} {cX cY : Config}
    (habY : AbortsAfter cY []) (h : ¬ Config.IsRefinedBy callerIds cX (.ub "")) :
    ¬ Config.IsRefinedBy callerIds cX cY := by
  rintro ⟨hab, _, _⟩
  obtain ⟨trX, p, q, inj, hpq, _, habX, hr⟩ := hab [] habY
  obtain ⟨rfl, rfl⟩ := List.append_eq_nil_iff.mp hpq.symm
  cases trX with
  | nil => exact h (Config.IsRefinedBy.of_canAbort habX)
  | cons _ _ => exact hr

/-- If the target can terminate with `vY` (no events), refuting against it reduces to refuting
against a target that has halted with `vY`, whatever its memory. -/
theorem Config.IsRefinedBy.not_of_terminates_right {callerIds : List AllocId} {cX cY : Config}
    {vY : RegisterValue} (hT : ∃ m, Terminates cY [] vY m)
    (h : ∀ m, ¬ Config.IsRefinedBy callerIds cX (.halted vY m)) :
    ¬ Config.IsRefinedBy callerIds cX cY := by
  obtain ⟨mY, hT⟩ := hT
  rintro ⟨_, hterm, _⟩
  refine h mY (Config.IsRefinedBy.of_no_diverge not_diverges_halted
    (fun t ht => absurd ht.canAbort CanAbort.not_halted) ?_)
  intro trY retY memY ht
  rw [Terminates.halted_iff] at ht
  obtain ⟨rfl, rfl, rfl⟩ := ht
  exact hterm _ _ _ hT


/-! ## Section 3: Deterministic Intrinsic Calls on the Source Side -/

/-- The values of call arguments that are all pure leaves (constants or registers) with
attributes that do not fail; `none` otherwise. -/
def leafCallArgs? (dl : DataLayout) (cfg : SemanticsConfig) (regs : AssocMap AST.Identifier RegisterValue)
    (mem : MemoryState) : List (AST.LlvmType × AST.Exp × List AST.ValueAttr) → Option (List RegisterValue)
  | [] => some []
  | (ty, e, attrs) :: rest =>
    match evalPureLeafExp? dl cfg regs mem ty e with
    | some (.ok rawV) =>
      match applyValueAttrsPure dl mem ty rawV (byvalDeferredAttrs attrs) with
      | .ok v => (leafCallArgs? dl cfg regs mem rest).map (v :: ·)
      | .error _ => none
    | _ => none

theorem EvalCallArgs.leaf_iff {dl cfg regs mem} :
    ∀ {args : List (AST.LlvmType × AST.Exp × List AST.ValueAttr)} {vs : List RegisterValue},
    leafCallArgs? dl cfg regs mem args = some vs →
    ∀ res, EvalCallArgs dl cfg regs mem args res ↔ res = .ok (vs, mem)
  | [], vs, h, res => by
    simp only [leafCallArgs?, Option.some.injEq] at h
    subst h
    constructor
    · intro he; cases he; rfl
    · rintro rfl; exact EvalCallArgs.nil
  | (ty, e, attrs) :: rest, vs, h, res => by
    simp only [leafCallArgs?] at h
    split at h
    · rename_i rawV hleaf
      split at h
      · rename_i v hattr
        cases hrest : leafCallArgs? dl cfg regs mem rest with
        | none => rw [hrest] at h; cases h
        | some vs' =>
          rw [hrest] at h
          simp only [Option.map_some, Option.some.injEq] at h
          subst h
          have ih := EvalCallArgs.leaf_iff hrest
          constructor
          · intro he
            cases he with
            | cons_ok he1 ha hr =>
              have := (EvalExp.leaf_iff hleaf _).mp he1; cases this
              rw [hattr] at ha; cases ha
              have := (ih _).mp hr; cases this; rfl
            | cons_exp_err he1 => have := (EvalExp.leaf_iff hleaf _).mp he1; cases this
            | cons_attr_err he1 ha =>
              have := (EvalExp.leaf_iff hleaf _).mp he1; cases this
              rw [hattr] at ha; cases ha
            | cons_tail_err he1 ha hr =>
              have := (EvalExp.leaf_iff hleaf _).mp he1; cases this
              rw [hattr] at ha; cases ha
              have := (ih _).mp hr; cases this
          · rintro rfl
            exact EvalCallArgs.cons_ok (EvalExp.leaf_ok hleaf) hattr ((ih _).mpr rfl)
      · cases h
    · cases h

theorem EvalCallee.direct_iff {dl cfg regs mem} (fid : FunctionId) (res) :
    EvalCallee dl cfg regs mem (.identifier (.global_id fid)) res ↔ res = .ok (fid, mem) := by
  constructor
  · intro h
    cases h with
    | direct => rfl
    | indirect_ok hne _ _ => exact absurd rfl (hne fid)
    | indirect_exp_err hne _ => exact absurd rfl (hne fid)
    | indirect_poison hne _ => exact absurd rfl (hne fid)
    | indirect_bad_addr hne _ _ => exact absurd rfl (hne fid)
    | indirect_nonptr hne _ _ => exact absurd rfl (hne fid)
  · rintro rfl; exact EvalCallee.direct

theorem EvalAssumeBundles.nil_iff {dl cfg regs mem} (res) :
    EvalAssumeBundles dl cfg regs mem [] res ↔ res = .ok mem := by
  constructor
  · intro h; cases h; rfl
  · rintro rfl; exact EvalAssumeBundles.nil

/-- Deterministic inversion for a direct call of a non-allocating intrinsic with leaf arguments,
no evaluated operand bundles, and a result that does not depend on the oracle. -/
theorem Step.call_intrinsic_leaf_iff {st frame callers iid rest retTy fmf fid args retAttrs bundles
      isNoRet site vs rawRet m3}
    (hf : st.frames = frame :: callers)
    (hc : frame.remainingCode =
      (iid, .call retTy fmf (.identifier (.global_id fid)) args retAttrs bundles isNoRet site) :: rest)
    (hargs : leafCallArgs? st.dataLayout st.config frame.registers
      (st.memory.hide (tailHidden site frame)) args = some vs)
    (hna : (st.allowLibcallsFor fid && isAllocLibcall fid.toString) = false)
    (hspec : specLoadOracleCall? st (st.memory.hide (tailHidden site frame)) fid.toString vs = none)
    (hb : (if strEq fid.toString "llvm.assume" then bundles else []) = [])
    (hint : ∀ o, ∃ o', evalNonAllocIntrinsicExec? st.dataLayout (frameDenormalCfg st frame)
      (st.memory.hide (tailHidden site frame)) fid.toString retTy fmf vs o (st.allowLibcallsFor fid)
      (args.map (fun a => a.2.2)) = some (.ok (rawRet, m3, o')))
    (ev : Option TraceEvent) (c' : Config) :
    Step (.running st) ev c' ↔
      ev = none ∧
      c' = match applyRetFMFAndAttrsPure st.dataLayout m3 retTy fmf retAttrs rawRet with
           | .ok fr => finishCallResult st frame callers rest iid retTy fr (m3.unhide (tailHidden site frame))
           | .error err => Config.ofError err := by
  rw [Step.instr_iff hf hc]
  have hA := EvalCallArgs.leaf_iff hargs
  constructor
  · intro hi
    cases hi with
    | call_args_err ha => cases (hA _).mp ha
    | call_callee_err ha hcl => cases (hA _).mp ha; cases (EvalCallee.direct_iff _ _).mp hcl
    | call_alloc_ok ha hcl hal =>
      cases (hA _).mp ha; cases (EvalCallee.direct_iff _ _).mp hcl; rw [hna] at hal; cases hal
    | call_alloc_retattr_err ha hcl hal =>
      cases (hA _).mp ha; cases (EvalCallee.direct_iff _ _).mp hcl; rw [hna] at hal; cases hal
    | call_alloc_err ha hcl hal =>
      cases (hA _).mp ha; cases (EvalCallee.direct_iff _ _).mp hcl; rw [hna] at hal; cases hal
    | call_intrinsic_ok ha hcl _ hi hbund hret =>
      cases (hA _).mp ha; cases (EvalCallee.direct_iff _ _).mp hcl
      obtain ⟨o, o1, hi⟩ := hi
      obtain ⟨o2, hi2⟩ := hint o
      rw [hi2] at hi; cases hi
      rw [hb] at hbund; cases (EvalAssumeBundles.nil_iff _).mp hbund
      rw [hret]; exact ⟨rfl, rfl⟩
    | call_intrinsic_bundle_err ha hcl _ hi hbund =>
      cases (hA _).mp ha; cases (EvalCallee.direct_iff _ _).mp hcl
      obtain ⟨o, o1, hi⟩ := hi
      obtain ⟨o2, hi2⟩ := hint o
      rw [hi2] at hi; cases hi
      rw [hb] at hbund; cases (EvalAssumeBundles.nil_iff _).mp hbund
    | call_intrinsic_retattr_err ha hcl _ hi hbund hret =>
      cases (hA _).mp ha; cases (EvalCallee.direct_iff _ _).mp hcl
      obtain ⟨o, o1, hi⟩ := hi
      obtain ⟨o2, hi2⟩ := hint o
      rw [hi2] at hi; cases hi
      rw [hb] at hbund; cases (EvalAssumeBundles.nil_iff _).mp hbund
      rw [hret]; exact ⟨rfl, rfl⟩
    | call_intrinsic_err ha hcl _ hi =>
      cases (hA _).mp ha; cases (EvalCallee.direct_iff _ _).mp hcl
      obtain ⟨o, hi⟩ := hi
      obtain ⟨o2, hi2⟩ := hint o
      rw [hi2] at hi; cases hi
    | call_user_ok ha hcl _ hnone =>
      cases (hA _).mp ha; cases (EvalCallee.direct_iff _ _).mp hcl
      obtain ⟨o2, hi2⟩ := hint default; rw [hnone] at hi2; cases hi2
    | call_user_entry_err ha hcl _ hnone =>
      cases (hA _).mp ha; cases (EvalCallee.direct_iff _ _).mp hcl
      obtain ⟨o2, hi2⟩ := hint default; rw [hnone] at hi2; cases hi2
    | call_user_overflow ha hcl _ hnone =>
      cases (hA _).mp ha; cases (EvalCallee.direct_iff _ _).mp hcl
      obtain ⟨o2, hi2⟩ := hint default; rw [hnone] at hi2; cases hi2
    | call_spec_oracle_ok ha hcl _ hs =>
      cases (hA _).mp ha; cases (EvalCallee.direct_iff _ _).mp hcl; rw [hspec] at hs; cases hs
    | call_spec_oracle_entry_err ha hcl _ hs =>
      cases (hA _).mp ha; cases (EvalCallee.direct_iff _ _).mp hcl; rw [hspec] at hs; cases hs
    | call_spec_oracle_overflow ha hcl _ hs =>
      cases (hA _).mp ha; cases (EvalCallee.direct_iff _ _).mp hcl; rw [hspec] at hs; cases hs
    | call_external_err ha hcl _ hnone =>
      cases (hA _).mp ha; cases (EvalCallee.direct_iff _ _).mp hcl
      obtain ⟨o2, hi2⟩ := hint default; rw [hnone] at hi2; cases hi2
  · rintro ⟨rfl, rfl⟩
    have hbund : EvalAssumeBundles st.dataLayout st.config frame.registers m3
        (if strEq fid.toString "llvm.assume" then bundles else []) (.ok m3) := by
      rw [hb]; exact EvalAssumeBundles.nil
    cases hret : applyRetFMFAndAttrsPure st.dataLayout m3 retTy fmf retAttrs rawRet with
    | ok fr =>
      exact StepInstr.call_intrinsic_ok ((hA _).mpr rfl) EvalCallee.direct hna
        ⟨default, hint default⟩ hbund hret
    | error err =>
      exact StepInstr.call_intrinsic_retattr_err ((hA _).mpr rfl) EvalCallee.direct hna
        ⟨default, hint default⟩ hbund hret

/-- Deterministic inversion for a direct intrinsic call (leaf arguments) that fails with `err`
for every oracle state (e.g. `llvm.assume(false)`: immediate UB). -/
theorem Step.call_intrinsic_leaf_err_iff {st frame callers iid rest retTy fmf fid args retAttrs
      bundles isNoRet site vs err}
    (hf : st.frames = frame :: callers)
    (hc : frame.remainingCode =
      (iid, .call retTy fmf (.identifier (.global_id fid)) args retAttrs bundles isNoRet site) :: rest)
    (hargs : leafCallArgs? st.dataLayout st.config frame.registers
      (st.memory.hide (tailHidden site frame)) args = some vs)
    (hna : (st.allowLibcallsFor fid && isAllocLibcall fid.toString) = false)
    (hspec : specLoadOracleCall? st (st.memory.hide (tailHidden site frame)) fid.toString vs = none)
    (hint : ∀ o, evalNonAllocIntrinsicExec? st.dataLayout (frameDenormalCfg st frame)
      (st.memory.hide (tailHidden site frame)) fid.toString retTy fmf vs o (st.allowLibcallsFor fid)
      (args.map (fun a => a.2.2)) = some (.error err))
    (ev : Option TraceEvent) (c' : Config) :
    Step (.running st) ev c' ↔ ev = none ∧ c' = Config.ofError err := by
  rw [Step.instr_iff hf hc]
  have hA := EvalCallArgs.leaf_iff hargs
  constructor
  · intro hi
    cases hi with
    | call_args_err ha => cases (hA _).mp ha
    | call_callee_err ha hcl => cases (hA _).mp ha; cases (EvalCallee.direct_iff _ _).mp hcl
    | call_alloc_ok ha hcl hal =>
      cases (hA _).mp ha; cases (EvalCallee.direct_iff _ _).mp hcl; rw [hna] at hal; cases hal
    | call_alloc_retattr_err ha hcl hal =>
      cases (hA _).mp ha; cases (EvalCallee.direct_iff _ _).mp hcl; rw [hna] at hal; cases hal
    | call_alloc_err ha hcl hal =>
      cases (hA _).mp ha; cases (EvalCallee.direct_iff _ _).mp hcl; rw [hna] at hal; cases hal
    | call_intrinsic_ok ha hcl _ hi =>
      cases (hA _).mp ha; cases (EvalCallee.direct_iff _ _).mp hcl
      obtain ⟨o, o1, hi⟩ := hi; rw [hint o] at hi; cases hi
    | call_intrinsic_bundle_err ha hcl _ hi =>
      cases (hA _).mp ha; cases (EvalCallee.direct_iff _ _).mp hcl
      obtain ⟨o, o1, hi⟩ := hi; rw [hint o] at hi; cases hi
    | call_intrinsic_retattr_err ha hcl _ hi =>
      cases (hA _).mp ha; cases (EvalCallee.direct_iff _ _).mp hcl
      obtain ⟨o, o1, hi⟩ := hi; rw [hint o] at hi; cases hi
    | call_intrinsic_err ha hcl _ hi =>
      cases (hA _).mp ha; cases (EvalCallee.direct_iff _ _).mp hcl
      obtain ⟨o, hi⟩ := hi; rw [hint o] at hi; cases hi; exact ⟨rfl, rfl⟩
    | call_user_ok ha hcl _ hnone =>
      cases (hA _).mp ha; cases (EvalCallee.direct_iff _ _).mp hcl
      have := hint default; rw [hnone] at this; cases this
    | call_user_entry_err ha hcl _ hnone =>
      cases (hA _).mp ha; cases (EvalCallee.direct_iff _ _).mp hcl
      have := hint default; rw [hnone] at this; cases this
    | call_user_overflow ha hcl _ hnone =>
      cases (hA _).mp ha; cases (EvalCallee.direct_iff _ _).mp hcl
      have := hint default; rw [hnone] at this; cases this
    | call_spec_oracle_ok ha hcl _ hs =>
      cases (hA _).mp ha; cases (EvalCallee.direct_iff _ _).mp hcl; rw [hspec] at hs; cases hs
    | call_spec_oracle_entry_err ha hcl _ hs =>
      cases (hA _).mp ha; cases (EvalCallee.direct_iff _ _).mp hcl; rw [hspec] at hs; cases hs
    | call_spec_oracle_overflow ha hcl _ hs =>
      cases (hA _).mp ha; cases (EvalCallee.direct_iff _ _).mp hcl; rw [hspec] at hs; cases hs
    | call_external_err ha hcl _ hnone =>
      cases (hA _).mp ha; cases (EvalCallee.direct_iff _ _).mp hcl
      have := hint default; rw [hnone] at this; cases this
  · rintro ⟨rfl, rfl⟩
    exact StepInstr.call_intrinsic_err ((hA _).mpr rfl) EvalCallee.direct hna ⟨default, hint default⟩


/-- Deterministic inversion for `extractvalue` with a pure leaf aggregate operand. -/
theorem Step.extractvalue_leaf_iff {st frame callers iid rest aggTy aggExp idxs aggV}
    (hf : st.frames = frame :: callers)
    (hc : frame.remainingCode = (iid, .extractvalue aggTy aggExp idxs) :: rest)
    (h1 : evalPureLeafExp? st.dataLayout st.config frame.registers st.memory aggTy aggExp = some (.ok aggV))
    (ev : Option TraceEvent) (c' : Config) :
    Step (.running st) ev c' ↔
      ev = none ∧
      c' = match extractValueAux aggV idxs with
           | .ok res => finishRegInstr st frame callers rest iid res st.memory
           | .error err => Config.ofError err := by
  rw [Step.instr_iff hf hc]
  constructor
  · intro hi
    cases hi with
    | extractvalue_ok he hx =>
      cases (EvalExp.leaf_iff h1 _).mp he; rw [hx]; exact ⟨rfl, rfl⟩
    | extractvalue_e_err he => cases (EvalExp.leaf_iff h1 _).mp he
    | extractvalue_eval_err he hx =>
      cases (EvalExp.leaf_iff h1 _).mp he; rw [hx]; exact ⟨rfl, rfl⟩
  · rintro ⟨rfl, rfl⟩
    cases hx : extractValueAux aggV idxs with
    | ok res => exact StepInstr.extractvalue_ok (EvalExp.leaf_ok h1) hx
    | error err => exact StepInstr.extractvalue_eval_err (EvalExp.leaf_ok h1) hx

/-- Deterministic inversion for `fcmp` with pure leaf operands and an oracle-independent result. -/
theorem Step.fcmp_leaf_iff {st frame callers iid rest fmf pred ty e1 e2 v1 v2 res}
    (hf : st.frames = frame :: callers)
    (hc : frame.remainingCode = (iid, .fcmp fmf pred ty e1 e2) :: rest)
    (h1 : evalPureLeafExp? st.dataLayout st.config frame.registers st.memory ty e1 = some (.ok v1))
    (h2 : evalPureLeafExp? st.dataLayout st.config frame.registers st.memory ty e2 = some (.ok v2))
    (hcmp : ∀ o, ∃ o', evalFCmpExec (frameDenormalCfg st frame) fmf pred v1 v2 o = .ok (res, o'))
    (ev : Option TraceEvent) (c' : Config) :
    Step (.running st) ev c' ↔
      ev = none ∧ c' = finishRegInstr st frame callers rest iid res st.memory := by
  rw [Step.instr_iff hf hc]
  constructor
  · intro hi
    cases hi with
    | fcmp_ok he1 he2 hx =>
      cases (EvalExp.leaf_iff h1 _).mp he1; cases (EvalExp.leaf_iff h2 _).mp he2
      obtain ⟨o, o1, hx⟩ := hx; obtain ⟨o2, hx2⟩ := hcmp o
      rw [hx2] at hx; cases hx; exact ⟨rfl, rfl⟩
    | fcmp_e1_err he1 => cases (EvalExp.leaf_iff h1 _).mp he1
    | fcmp_e2_err he1 he2 =>
      cases (EvalExp.leaf_iff h1 _).mp he1; cases (EvalExp.leaf_iff h2 _).mp he2
    | fcmp_eval_err he1 he2 hx =>
      cases (EvalExp.leaf_iff h1 _).mp he1; cases (EvalExp.leaf_iff h2 _).mp he2
      obtain ⟨o, hx⟩ := hx; obtain ⟨o2, hx2⟩ := hcmp o
      rw [hx2] at hx; cases hx
  · rintro ⟨rfl, rfl⟩
    exact StepInstr.fcmp_ok (EvalExp.leaf_ok h1) (EvalExp.leaf_ok h2) ⟨default, hcmp default⟩


/-! ## Section 4: Sources Certified by Execution

A refutation must know every behaviour of the source. Where a step of the source is choice-free
and its interpreter result does not depend on the oracle (`Step.det_of_exec`), that result is its
only successor (up to error messages, which no refinement observes), so refuting against the
source reduces to refuting against the successor; a run of such steps reduces it to the run's
final configuration (`Config.IsRefinedBy.not_of_detRun_left`). -/

theorem Step.running_of {c ev c'} (h : Step c ev c') : ∃ st, c = .running st := by
  cases h <;> exact ⟨_, rfl⟩

/-- A configuration that cannot step only reaches itself. -/
theorem StarStep.eq_of_stuck {c tr c'} (h : StarStep c tr c') (hs : ∀ st, c ≠ .running st) :
    tr = [] ∧ c' = c := by
  cases h with
  | refl => exact ⟨rfl, rfl⟩
  | step h1 _ => obtain ⟨st, rfl⟩ := Step.running_of h1; exact absurd rfl (hs st)

theorem Config.eq_of_erase_running {c : Config} {s : MachineState}
    (h : c.erase = (Config.running s).erase) : c = .running s := by
  cases c <;> simp_all [Config.erase]

theorem Config.eq_of_erase_halted {c : Config} {v m}
    (h : c.erase = (Config.halted v m).erase) : c = .halted v m := by
  cases c <;> simp_all [Config.erase]

theorem Config.stuck_of_erase_static {c : Config} {msg}
    (h : c.erase = (Config.staticError msg).erase) : ∀ st, c ≠ .running st := by
  cases c <;> simp_all [Config.erase]

theorem Config.stuck_of_erase_ub {c : Config} {msg}
    (h : c.erase = (Config.ub msg).erase) : ∀ st, c ≠ .running st := by
  cases c <;> simp_all [Config.erase]

theorem Config.stuck_of_erase_res {c : Config} {e}
    (h : c.erase = (Config.resourceError e).erase) : ∀ st, c ≠ .running st := by
  cases c <;> simp_all [Config.erase]

/-- An abort of a configuration equal to `c0` up to error messages is one of `c0`, or `c0` has
aborted already. -/
theorem AbortsAfter.of_erase {c c0 : Config} {t : List TraceEvent} (he : c.erase = c0.erase)
    (h : AbortsAfter c t) : AbortsAfter c0 t ∨ AbortsAfter c0 [] := by
  cases c0 with
  | running s0 => rw [Config.eq_of_erase_running he] at h; exact Or.inl h
  | halted v m => rw [Config.eq_of_erase_halted he] at h; exact absurd h not_abortsAfter_halted
  | ub m => exact Or.inr (AbortsAfter.ub m)
  | resourceError e => exact Or.inr (AbortsAfter.resourceError e)
  | staticError m =>
    rcases h with ⟨_, h⟩ | ⟨_, h⟩
    · obtain ⟨_, rfl⟩ := StarStep.eq_of_stuck h (Config.stuck_of_erase_static he); simp [Config.erase] at he
    · obtain ⟨_, rfl⟩ := StarStep.eq_of_stuck h (Config.stuck_of_erase_static he); simp [Config.erase] at he

theorem Terminates.of_erase {c c0 : Config} {t : List TraceEvent} {r : RegisterValue} {m : MemoryState}
    (he : c.erase = c0.erase) (h : Terminates c t r m) : Terminates c0 t r m := by
  cases c0 with
  | running s0 => rw [Config.eq_of_erase_running he] at h; exact h
  | halted v m' => rw [Config.eq_of_erase_halted he] at h; exact h
  | ub m0 =>
    obtain ⟨_, h⟩ := StarStep.eq_of_stuck h (Config.stuck_of_erase_ub he); subst h; simp_all [Config.erase]
  | staticError m0 =>
    obtain ⟨_, h⟩ := StarStep.eq_of_stuck h (Config.stuck_of_erase_static he); subst h; simp_all [Config.erase]
  | resourceError e0 =>
    obtain ⟨_, h⟩ := StarStep.eq_of_stuck h (Config.stuck_of_erase_res he); subst h; simp_all [Config.erase]

/-- If every step of the source leads, without an event, to `c0` (up to error messages), the
source is refined by what `c0` is refined by. -/
theorem DivergesAfter.of_erase {c c0 : Config} {t : List TraceEvent} (he : c.erase = c0.erase)
    (h : DivergesAfter c t) : DivergesAfter c0 t := by
  cases c0 with
  | running s0 => rw [Config.eq_of_erase_running he] at h; exact h
  | halted v m => rw [Config.eq_of_erase_halted he] at h; exact absurd h.diverges not_diverges_halted
  | _ => cases c <;> simp [Config.erase] at he <;>
      first
      | exact absurd h.diverges not_diverges_ub
      | exact absurd h.diverges not_diverges_staticError
      | exact absurd h.diverges not_diverges_resourceError

theorem Reacts.of_erase {c c0 : Config} {T : Nat → TraceEvent} (he : c.erase = c0.erase)
    (h : Reacts c T) : Reacts c0 T := by
  cases c0 with
  | running s0 => rw [Config.eq_of_erase_running he] at h; exact h
  | halted v m => rw [Config.eq_of_erase_halted he] at h; exact absurd h.diverges not_diverges_halted
  | _ => cases c <;> simp [Config.erase] at he <;>
      first
      | exact absurd h.diverges not_diverges_ub
      | exact absurd h.diverges not_diverges_staticError
      | exact absurd h.diverges not_diverges_resourceError

/-- If every step of the source leads, without an event, to `c0` (up to error messages), the
source is refined by what `c0` is refined by. -/
theorem Config.IsRefinedBy.of_succ_left {callerIds : List AllocId} {st : MachineState} {c0 cY : Config}
    (hdet : ∀ ev c', Step (.running st) ev c' → ev = none ∧ c'.erase = c0.erase)
    (h : Config.IsRefinedBy callerIds (.running st) cY) : Config.IsRefinedBy callerIds c0 cY := by
  refine Config.IsRefinedBy.of_left_transfer ?_ ?_ ?_ ?_ h
  · intro t ht
    obtain ⟨ev, c', t', hs, hab', rfl⟩ := ht.running_inv
    obtain ⟨rfl, he⟩ := hdet _ _ hs
    simpa using AbortsAfter.of_erase he hab'
  · intro t r m ht
    cases ht with
    | step h1 hrest =>
      obtain ⟨rfl, he⟩ := hdet _ _ h1
      simpa using Terminates.of_erase he hrest
  · intro t ht
    obtain ⟨ev, c', t', hs, hd, rfl⟩ := ht.running_inv
    obtain ⟨rfl, he⟩ := hdet _ _ hs
    simpa using DivergesAfter.of_erase he hd
  · intro T hT
    obtain ⟨ev, c', hs, hcase⟩ := hT.step_inv
    obtain ⟨rfl, he⟩ := hdet _ _ hs
    rcases hcase with ⟨_, h'⟩ | ⟨h', _⟩
    · exact Reacts.of_erase he h'
    · cases h'


def _root_.LeanNanoLlvm.Semantics.Config.isRunningB : Config → Bool
  | .running _ => true
  | _ => false

def _root_.LeanNanoLlvm.Semantics.Config.isStaticB : Config → Bool
  | .staticError _ => true
  | _ => false

/-- One source step certified by execution: `c` is running, its step is choice-free and emits no
event, and the interpreter's result is the same for every oracle (kernel-checked with the oracle a
free variable). -/
theorem Config.IsRefinedBy.not_of_exec_step_left {callerIds : List AllocId} {c cY : Config}
    (hrun : c.isRunningB = true) (hcf : c.nextChoiceFree = true)
    (hev : (execStep default c).1 = none)
    (hind : ∀ o, (execStep o c).1 = (execStep default c).1 ∧
      (execStep o c).2.1.erase = (execStep default c).2.1.erase)
    (h : ¬ Config.IsRefinedBy callerIds (execStep default c).2.1 cY) :
    ¬ Config.IsRefinedBy callerIds c cY := by
  cases c with
  | running st =>
    intro hr
    apply h
    refine Config.IsRefinedBy.of_succ_left (fun ev c' hs => ?_) hr
    obtain ⟨h1, h2⟩ := Step.det_of_exec hcf hind hs
    exact ⟨h1.trans hev, h2⟩
  | _ => simp [Config.isRunningB] at hrun

/-- A halted source does not refine an aborting target. -/
theorem Config.IsRefinedBy.not_of_haltedB_ub {callerIds : List AllocId} {c : Config} {msg : String}
    (h : c.haltedVal?.isSome = true) : ¬ Config.IsRefinedBy callerIds c (.ub msg) := by
  cases c with
  | halted v m => exact Config.IsRefinedBy.not_of_halted_ub
  | _ => simp [Config.haltedVal?] at h

/-- A stuck source (static error) does not refine an aborting target. -/
theorem Config.IsRefinedBy.not_of_static_ub {callerIds : List AllocId} {c : Config} {msg : String}
    (h : c.isStaticB = true) : ¬ Config.IsRefinedBy callerIds c (.ub msg) := by
  cases c with
  | staticError m =>
    rw [Config.IsRefinedBy.ub_iff]
    rintro (⟨m', hs⟩ | ⟨e, hs⟩)
    · obtain ⟨_, h⟩ := StarStep.eq_of_stuck hs (fun _ h => by cases h); cases h
    · obtain ⟨_, h⟩ := StarStep.eq_of_stuck hs (fun _ h => by cases h); cases h
  | _ => simp [Config.isStaticB] at h

/-- A halted source returning `vX` does not refine a target halted with `vY` if no injection
relates the values. -/
theorem Config.IsRefinedBy.not_of_haltedVal_halted {callerIds : List AllocId} {c : Config}
    {vX vY : RegisterValue} {m : MemoryState} (h : c.haltedVal? = some vX)
    (hne : ∀ inj, ¬ RegisterValue.IsRefinedBy inj vX vY) :
    ¬ Config.IsRefinedBy callerIds c (.halted vY m) := by
  cases c with
  | halted v mX =>
    simp only [Config.haltedVal?, Option.some.injEq] at h; subst h
    intro hr
    obtain ⟨inj, hri⟩ := Config.IsRefinedBy.halted_halted_ret hr
    exact hne inj hri
  | _ => simp [Config.haltedVal?] at h

/-- A stuck source does not refine a halted target. -/
theorem Config.IsRefinedBy.not_of_static_halted {callerIds : List AllocId} {c : Config}
    {vY : RegisterValue} {m : MemoryState} (h : c.isStaticB = true) :
    ¬ Config.IsRefinedBy callerIds c (.halted vY m) := by
  cases c with
  | staticError msg =>
    rintro ⟨_, hterm, _⟩
    rcases hterm [] vY m (StarStep.refl _) with ⟨trX, retX, memX, _, _, htX, _⟩ | habX
    · obtain ⟨_, h⟩ := StarStep.eq_of_stuck htX (fun _ h => by cases h); cases h
    · obtain ⟨_, _, _, _, _, _, (⟨_, hs⟩ | ⟨_, hs⟩), _⟩ := habX
      · obtain ⟨_, h⟩ := StarStep.eq_of_stuck hs (fun _ h => by cases h); cases h
      · obtain ⟨_, h⟩ := StarStep.eq_of_stuck hs (fun _ h => by cases h); cases h
  | _ => simp [Config.isStaticB] at h


/-- The configuration the interpreter (default oracle) reaches from `c` after `n` steps. -/
def finalRun : Nat → Config → Config
  | 0, c => c
  | n + 1, c => finalRun n (execStep default c).2.1

/-- Each of the first `n` interpreter steps from `c` is a certified deterministic source step
(see `Config.IsRefinedBy.not_of_exec_step_left`). -/
def DetRun : Nat → Config → Prop
  | 0, _ => True
  | n + 1, c => c.isRunningB = true ∧ c.nextChoiceFree = true ∧ (execStep default c).1 = none ∧
      (∀ o, (execStep o c).1 = (execStep default c).1 ∧
        (execStep o c).2.1.erase = (execStep default c).2.1.erase) ∧
      DetRun n (execStep default c).2.1

theorem DetRun.cons {n : Nat} {c : Config} (h1 : c.isRunningB = true) (h2 : c.nextChoiceFree = true)
    (h3 : (execStep default c).1 = none)
    (h4 : ∀ o, (execStep o c).1 = (execStep default c).1 ∧
      (execStep o c).2.1.erase = (execStep default c).2.1.erase)
    (h5 : DetRun n (execStep default c).2.1) : DetRun (n + 1) c := ⟨h1, h2, h3, h4, h5⟩

/-- A certified run of the source reduces a refutation against it to one against its final
configuration. -/
theorem Config.IsRefinedBy.not_of_detRun_left {callerIds : List AllocId} :
    ∀ (n : Nat) {cX cY : Config}, DetRun n cX →
      ¬ Config.IsRefinedBy callerIds (finalRun n cX) cY → ¬ Config.IsRefinedBy callerIds cX cY
  | 0, _, _, _, h => h
  | n + 1, _, _, ⟨h1, h2, h3, h4, h5⟩, h =>
    Config.IsRefinedBy.not_of_exec_step_left h1 h2 h3 h4
      (Config.IsRefinedBy.not_of_detRun_left n h5 h)


/-- Small names for the terms the certificate of a source run is built from. -/
def succCfg (c : Config) : Config := (execStep default c).2.1
def stepEvOf (o : OracleState) (c : Config) : Option TraceEvent := (execStep o c).1
def stepCfgErased (o : OracleState) (c : Config) : Config := (execStep o c).2.1.erase


/-- Whether a scalar (or `void`) return value may be refined by another; `true` (no conclusion)
for values involving memory (pointers, bytes, aggregates). Decided by evaluation. -/
def scalarRefinesB : RegisterValue → RegisterValue → Bool
  | .bv wx vx, .bv wy vy =>
    match vx, vy with
    | .poison, _ => wx == wy
    | .value a, .value b => wx == wy && a.toNat == b.toNat
    | .value _, .poison => false
  | .float ftx fx, .float fty fy =>
    match fx, fy with
    | .poison, _ => ftx == fty
    | .value a, .value b => if h : ftx = fty then (h ▸ a) == b else false
    | .value _, .poison => false
  | .void, .void => true
  | .bv .., .float .. | .float .., .bv .. | .bv .., .void | .void, .bv ..
  | .float .., .void | .void, .float .. => false
  | _, _ => true

theorem not_isRefinedBy_of_scalarRefinesB {vX vY : RegisterValue} (h : scalarRefinesB vX vY = false) :
    ∀ inj, ¬ RegisterValue.IsRefinedBy inj vX vY := by
  intro inj hr
  cases vX <;> cases vY <;> simp_all [scalarRefinesB, RegisterValue.IsRefinedBy]
  all_goals first
    | (rename_i w1 x w2 y; cases x using PoisonOr.casesOn' <;> cases y using PoisonOr.casesOn' <;>
        simp_all [scalarRefinesB, RegisterValue.IsRefinedBy])
    | skip
  all_goals (obtain ⟨hw, hv⟩ := hr; subst hw; exact h rfl (by rw [← hv]))


/-- The configuration and the events of an interpreter run (default oracle), as small names for
kernel-checked certificates. -/
def runCfg (fuel : Nat) (c : Config) : Config := (runSteps fuel default c).2.1
def runTrace (fuel : Nat) (c : Config) : List TraceEvent := (runSteps fuel default c).1

theorem CanAbort.of_runCfg (fuel : Nat) {c : Config} (hwf : Config.WellFormed c)
    (h : (runCfg fuel c).isAbortB = true) : CanAbort c := CanAbort.of_runSteps fuel default hwf h

theorem Terminates.of_runCfg (fuel : Nat) {c : Config} {v : RegisterValue} (hwf : Config.WellFormed c)
    (htr : runTrace fuel c = []) (h : (runCfg fuel c).haltedVal? = some v) :
    ∃ m, Terminates c [] v m := Terminates.of_runSteps fuel default hwf htr h

/-- The interpreter run for any oracle: every oracle's run is a behaviour (`runSteps_sound`), so the
target may be run with whichever oracle exhibits a behaviour the source lacks. -/
def runCfgO (o : OracleState) (fuel : Nat) (c : Config) : Config := (runSteps fuel o c).2.1
def runTraceO (o : OracleState) (fuel : Nat) (c : Config) : List TraceEvent := (runSteps fuel o c).1

theorem CanAbort.of_runCfgO (o : OracleState) (fuel : Nat) {c : Config} (hwf : Config.WellFormed c)
    (h : (runCfgO o fuel c).isAbortB = true) : CanAbort c := CanAbort.of_runSteps fuel o hwf h

/-- An interpreter run that aborts: an abort after the run's events. -/
theorem AbortsAfter.of_runCfgO (o : OracleState) (fuel : Nat) {c : Config}
    (hwf : Config.WellFormed c) (h : (runCfgO o fuel c).isAbortB = true) :
    AbortsAfter c (runTraceO o fuel c) := by
  have hs := runSteps_sound fuel o c hwf
  unfold runCfgO runTraceO at *
  revert h hs
  generalize (runSteps fuel o c).2.1 = cf
  intro h hs
  cases cf with
  | ub msg => exact Or.inl ⟨msg, hs⟩
  | resourceError err => exact Or.inr ⟨err, hs⟩
  | _ => simp [Config.isAbortB] at h

/-- An interpreter run that aborts without emitting events is a silent abort. -/
theorem AbortsAfter.of_runCfgO_nil (o : OracleState) (fuel : Nat) {c : Config}
    (hwf : Config.WellFormed c) (htr : runTraceO o fuel c = [])
    (h : (runCfgO o fuel c).isAbortB = true) : AbortsAfter c [] := by
  have hs := runSteps_sound fuel o c hwf
  unfold runCfgO runTraceO at *
  rw [htr] at hs
  revert h hs
  generalize (runSteps fuel o c).2.1 = cf
  intro h hs
  cases cf with
  | ub msg => exact Or.inl ⟨msg, hs⟩
  | resourceError err => exact Or.inr ⟨err, hs⟩
  | _ => simp [Config.isAbortB] at h

theorem Terminates.of_runCfgO (o : OracleState) (fuel : Nat) {c : Config} {v : RegisterValue}
    (hwf : Config.WellFormed c) (htr : runTraceO o fuel c = [])
    (h : (runCfgO o fuel c).haltedVal? = some v) :
    ∃ m, Terminates c [] v m := Terminates.of_runSteps fuel o hwf htr h

/-- The message of an immediate-UB configuration (for naming it in a certificate). -/
def _root_.LeanNanoLlvm.Semantics.Config.ubMsg! : Config → String
  | .ub m => m
  | _ => ""

/-- The returned value of a halted configuration (for naming it in a certificate without quoting). -/
def _root_.LeanNanoLlvm.Semantics.Config.haltedVal! : Config → RegisterValue
  | .halted v _ => v
  | _ => .void

/-- `true` only if no memory injection relates the provenances: different kinds (an object's
against none, a wildcard against a concrete one), or a wildcard resolved to an object against an
unresolved one. -/
def provNotRefinesB : Provenance → Provenance → Bool
  | .nullary, .nullary => false
  | .concrete _, .concrete _ => false
  | .wildcard _ ks _, .wildcard _ kt _ => ks.isSome && kt.isNone
  | _, _ => true

theorem not_provIsRefinedBy_of_provNotRefinesB {pS pT : Provenance}
    (h : provNotRefinesB pS pT = true) (inj : MemoryInjection) : ¬ Provenance.IsRefinedBy inj pS pT := by
  cases pS with
  | nullary => cases pT <;> simp_all [provNotRefinesB, Provenance.IsRefinedBy]
  | concrete a => cases pT <;> simp_all [provNotRefinesB, Provenance.IsRefinedBy]
  | wildcard g ks w =>
    cases pT with
    | wildcard g' kt w' =>
      cases ks <;> cases kt <;> simp_all [provNotRefinesB, Provenance.IsRefinedBy]
    | _ => simp_all [provNotRefinesB, Provenance.IsRefinedBy]

mutual
/-- `true` only if no memory injection relates the values (decided by evaluation): different
shapes, a defined value against poison, different integers, floats, addresses or kinds of
provenance (`provNotRefinesB`). Bytes are not compared (`false`, no conclusion). -/
def notRefinesB : RegisterValue → RegisterValue → Bool
  | .bv wx vx, .bv wy vy =>
    !(wx == wy) ||
    match vx, vy with
    | .value a, .value b => a.toNat != b.toNat
    | .value _, .poison => true
    | .poison, _ => false
  | .float ftx fx, .float fty fy =>
    !(ftx == fty) ||
    match fx, fy with
    | .value a, .value b => a.bits.toNat != b.bits.toNat
    | .value _, .poison => true
    | .poison, _ => false
  | .ptr asx px, .ptr asy py =>
    !(asx == asy) ||
    match px, py with
    | .value a, .value b =>
      a.addrWidth != b.addrWidth || a.addr.toNat != b.addr.toNat || provNotRefinesB a.prov b.prov
    | .value _, .poison => true
    | .poison, _ => false
  | .vector tx esx, .vector ty esy => !(decide (tx = ty)) || notRefinesListB esx esy
  | .array tx esx, .array ty esy => !(decide (tx = ty)) || notRefinesListB esx esy
  | .struct px tsx fsx, .struct py tsy fsy =>
    !(px == py) || !(decide (tsx = tsy)) || notRefinesListB fsx fsy
  | .void, .void => false
  | .byte _ _, .byte _ _ => false
  | _, _ => true
def notRefinesListB : List RegisterValue → List RegisterValue → Bool
  | [], [] => false
  | x :: xs, y :: ys => notRefinesB x y || notRefinesListB xs ys
  | _, _ => true
end

mutual
theorem not_isRefinedBy_of_notRefinesB : ∀ (vX vY : RegisterValue), notRefinesB vX vY = true →
    ∀ inj, ¬ RegisterValue.IsRefinedBy inj vX vY
  | .bv wx vx, .bv wy vy, h, inj, hr => by
    cases vx using PoisonOr.casesOn' <;> cases vy using PoisonOr.casesOn' <;>
      simp_all [notRefinesB, RegisterValue.IsRefinedBy]
    all_goals first
      | (obtain ⟨rfl, rfl⟩ := hr; simp_all)
      | skip
  | .float fx a, .float fy b, h, inj, hr => by
    cases a using PoisonOr.casesOn' <;> cases b using PoisonOr.casesOn' <;>
      simp_all [notRefinesB, RegisterValue.IsRefinedBy]
    all_goals first
      | (obtain ⟨rfl, rfl⟩ := hr; simp_all)
      | skip
  | .ptr asx px, .ptr asy py, h, inj, hr => by
    cases px using PoisonOr.casesOn' <;> cases py using PoisonOr.casesOn' <;>
      simp_all [notRefinesB, RegisterValue.IsRefinedBy, Pointer.IsRefinedBy]
    all_goals first
      | (rename_i a b
         obtain ⟨_, ⟨hw, ha⟩, hp⟩ := hr
         obtain ⟨pa, wa, xa⟩ := a; obtain ⟨pb, wb, xb⟩ := b
         simp only at hw ha h hp
         subst hw; subst ha
         rcases h with (h | h) | h
         · simp_all
         · simp_all
         · exact not_provIsRefinedBy_of_provNotRefinesB h inj hp)
      | skip
  | .vector tx esx, .vector ty esy, h, inj, hr => by
    simp only [notRefinesB, Bool.or_eq_true, Bool.not_eq_true'] at h
    simp only [RegisterValue.IsRefinedBy] at hr
    rcases h with h | h
    · exact absurd hr.1 (by simpa using h)
    · exact not_isRefinedByList_of_notRefinesListB esx esy h inj hr.2
  | .array tx esx, .array ty esy, h, inj, hr => by
    simp only [notRefinesB, Bool.or_eq_true, Bool.not_eq_true'] at h
    simp only [RegisterValue.IsRefinedBy] at hr
    rcases h with h | h
    · exact absurd hr.1 (by simpa using h)
    · exact not_isRefinedByList_of_notRefinesListB esx esy h inj hr.2
  | .struct px tsx fsx, .struct py tsy fsy, h, inj, hr => by
    simp only [notRefinesB, Bool.or_eq_true, Bool.not_eq_true'] at h
    simp only [RegisterValue.IsRefinedBy] at hr
    rcases h with (h | h) | h
    · exact absurd hr.1 (ne_of_beq_false h)
    · exact absurd hr.2.1 (by simpa using h)
    · exact not_isRefinedByList_of_notRefinesListB fsx fsy h inj hr.2.2
  | .void, .void, h, _, _ => by simp [notRefinesB] at h
  | .byte _ _, .byte _ _, h, _, _ => by simp [notRefinesB] at h
  | .bv _ _, .byte _ _, _, _, hr | .bv _ _, .float _ _, _, _, hr | .bv _ _, .ptr _ _, _, _, hr
  | .bv _ _, .vector _ _, _, _, hr | .bv _ _, .array _ _, _, _, hr | .bv _ _, .struct _ _ _, _, _, hr
  | .bv _ _, .void, _, _, hr => by simp [RegisterValue.IsRefinedBy] at hr
  | .byte _ _, .bv _ _, _, _, hr | .byte _ _, .float _ _, _, _, hr | .byte _ _, .ptr _ _, _, _, hr
  | .byte _ _, .vector _ _, _, _, hr | .byte _ _, .array _ _, _, _, hr | .byte _ _, .struct _ _ _, _, _, hr
  | .byte _ _, .void, _, _, hr => by simp [RegisterValue.IsRefinedBy] at hr
  | .float _ _, .bv _ _, _, _, hr | .float _ _, .byte _ _, _, _, hr | .float _ _, .ptr _ _, _, _, hr
  | .float _ _, .vector _ _, _, _, hr | .float _ _, .array _ _, _, _, hr | .float _ _, .struct _ _ _, _, _, hr
  | .float _ _, .void, _, _, hr => by simp [RegisterValue.IsRefinedBy] at hr
  | .ptr _ _, .bv _ _, _, _, hr | .ptr _ _, .byte _ _, _, _, hr | .ptr _ _, .float _ _, _, _, hr
  | .ptr _ _, .vector _ _, _, _, hr | .ptr _ _, .array _ _, _, _, hr | .ptr _ _, .struct _ _ _, _, _, hr
  | .ptr _ _, .void, _, _, hr => by simp [RegisterValue.IsRefinedBy] at hr
  | .vector _ _, .bv _ _, _, _, hr | .vector _ _, .byte _ _, _, _, hr | .vector _ _, .float _ _, _, _, hr
  | .vector _ _, .ptr _ _, _, _, hr | .vector _ _, .array _ _, _, _, hr | .vector _ _, .struct _ _ _, _, _, hr
  | .vector _ _, .void, _, _, hr => by simp [RegisterValue.IsRefinedBy] at hr
  | .array _ _, .bv _ _, _, _, hr | .array _ _, .byte _ _, _, _, hr | .array _ _, .float _ _, _, _, hr
  | .array _ _, .ptr _ _, _, _, hr | .array _ _, .vector _ _, _, _, hr | .array _ _, .struct _ _ _, _, _, hr
  | .array _ _, .void, _, _, hr => by simp [RegisterValue.IsRefinedBy] at hr
  | .struct _ _ _, .bv _ _, _, _, hr | .struct _ _ _, .byte _ _, _, _, hr | .struct _ _ _, .float _ _, _, _, hr
  | .struct _ _ _, .ptr _ _, _, _, hr | .struct _ _ _, .vector _ _, _, _, hr | .struct _ _ _, .array _ _, _, _, hr
  | .struct _ _ _, .void, _, _, hr => by simp [RegisterValue.IsRefinedBy] at hr
  | .void, .bv _ _, _, _, hr | .void, .byte _ _, _, _, hr | .void, .float _ _, _, _, hr
  | .void, .ptr _ _, _, _, hr | .void, .vector _ _, _, _, hr | .void, .array _ _, _, _, hr
  | .void, .struct _ _ _, _, _, hr => by simp [RegisterValue.IsRefinedBy] at hr
theorem not_isRefinedByList_of_notRefinesListB : ∀ (xs ys : List RegisterValue),
    notRefinesListB xs ys = true → ∀ inj, ¬ RegisterValue.IsRefinedByList inj xs ys
  | [], [], h, _, _ => by simp [notRefinesListB] at h
  | x :: xs, y :: ys, h, inj, hr => by
    simp only [notRefinesListB, Bool.or_eq_true] at h
    simp only [RegisterValue.IsRefinedByList] at hr
    rcases h with h | h
    · exact not_isRefinedBy_of_notRefinesB x y h inj hr.1
    · exact not_isRefinedByList_of_notRefinesListB xs ys h inj hr.2
  | [], _ :: _, _, _, hr => by simp [RegisterValue.IsRefinedByList] at hr
  | _ :: _, [], _, _, hr => by simp [RegisterValue.IsRefinedByList] at hr
end

/-- The oracles a refutation tries for the target's choices (`undef`, `freeze`, NaN payloads, ...):
the default, all ones, all bits set, then linear-congruential streams. Kernel-reducible. -/
def searchOracle : Nat → OracleState
  | 0 => default
  | 1 => { oracle := NondetOracle.const 1 }
  | 2 => { oracle := NondetOracle.const (2 ^ 64 - 1) }
  | i + 3 => { oracle := fun n => (6364136223846793005 * (n + 7919 * (i + 1)) + 1442695040888963407) % 2 ^ 64 }

/-- An oracle answering `c` to every draw: every `undef` (≤ 64 bits) is `c` modulo its width. -/
def constOracle (c : Nat) : OracleState := { oracle := NondetOracle.const c }

/-- How many of the `searchOracle` candidates a refutation tries. -/
def searchOracleCount : Nat := 64

end LeanNanoLlvm.Refinement
