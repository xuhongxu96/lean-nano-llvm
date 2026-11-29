import LeanNanoLlvm.Refinement.Disprove.Avoids

/-! # Steps by the interpreter (`execStep`) in refinement proofs

A generic fallback for steps the instruction-specific lemmas of the symbolic executor do not
cover (vector operations, aggregates, intrinsic calls, ...). On the source side of a refinement
(an existential side), the interpreter's step is a step (`execStep_sound`). On a universally
quantified side (the target of a refinement, the source of a refutation), a step that is
choice-free (`Config.nextChoiceFree`) and whose interpreter result does not depend on the oracle
is the only step, up to error messages (`Step.exec_complete`). The tactic proves the independence
by `fun _ => rfl` and then reads the successor off `(execStep default c).2.1`.
-/

namespace LeanNanoLlvm.Refinement

open LeanNanoLlvm AST Semantics

/-- Refinement depends on the target only up to error messages (`Config.erase`). -/
theorem Config.IsRefinedBy.of_erase_right {callerIds : List AllocId} {cX cY cY0 : Config}
    (he : cY.erase = cY0.erase) (h : Config.IsRefinedBy callerIds cX cY0) :
    Config.IsRefinedBy callerIds cX cY := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro t hab
    rcases AbortsAfter.of_erase he hab with h1 | h1
    · exact h.1 t h1
    · simpa using (h.1 [] h1).append t
  · intro t r m hT
    exact h.2.1 t r m (Terminates.of_erase he hT)
  · intro t hd
    exact h.2.2.1 t (DivergesAfter.of_erase he hd)
  · intro T hr
    exact h.2.2.2 T (Reacts.of_erase he hr)

/-- The source's step by the interpreter (default oracle), when it is silent. -/
theorem Config.IsRefinedBy.of_exec_left {callerIds : List AllocId} {st : MachineState} {cY : Config}
    (hwf : MemoryState.WellFormed st.memory)
    (hev : (execStep default (.running st)).1 = none)
    (h : Config.IsRefinedBy callerIds (execStep default (.running st)).2.1 cY) :
    Config.IsRefinedBy callerIds (.running st) cY := by
  have hs := execStep_sound (o := default) (ev := (execStep default (.running st)).1)
    (c' := (execStep default (.running st)).2.1) (o' := (execStep default (.running st)).2.2) hwf rfl
  rw [hev] at hs
  exact Config.IsRefinedBy.of_step_left hs h

/-- The target's only step: choice-free, the same for every oracle. -/
theorem Config.IsRefinedBy.of_exec_right {callerIds : List AllocId} {cX : Config} {st : MachineState}
    (hcf : (Config.running st).nextChoiceFree = true)
    (hdet : ∀ o, ((execStep o (.running st)).1, (execStep o (.running st)).2.1) =
      ((execStep default (.running st)).1, (execStep default (.running st)).2.1))
    (hev : (execStep default (.running st)).1 = none)
    (h : Config.IsRefinedBy callerIds cX (execStep default (.running st)).2.1) :
    Config.IsRefinedBy callerIds cX (.running st) :=
  Config.IsRefinedBy.of_step_right_forall fun ev c' hs => by
    obtain ⟨o, hev', he⟩ := Step.exec_complete hcf hs
    obtain ⟨h1, h2⟩ := Prod.mk.inj (hdet o)
    rw [h1] at hev'
    rw [h2] at he
    exact ⟨by rw [← hev']; exact hev, Config.IsRefinedBy.of_erase_right he.symm h⟩

/-- The same for the source of a refutation (`Config.Avoids`). -/
theorem Config.Avoids.of_exec_det {callerIds : List AllocId} {st : MachineState} {b : TargetBehaviour}
    (hcf : (Config.running st).nextChoiceFree = true)
    (hdet : ∀ o, ((execStep o (.running st)).1, (execStep o (.running st)).2.1) =
      ((execStep default (.running st)).1, (execStep default (.running st)).2.1))
    (hev : (execStep default (.running st)).1 = none)
    (h : Config.Avoids callerIds (execStep default (.running st)).2.1 b) :
    Config.Avoids callerIds (.running st) b :=
  Config.Avoids.of_exec hcf fun o => by
    obtain ⟨h1, h2⟩ := Prod.mk.inj (hdet o)
    rw [h1, h2]; exact ⟨hev, h⟩

end LeanNanoLlvm.Refinement
