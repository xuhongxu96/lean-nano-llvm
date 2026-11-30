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

namespace LeanNanoLlvm.Semantics

/-! ## Events that refine themselves -/

mutual
/-- The value contains no pointer (integers, floats, vectors and aggregates of them): it is
refined by itself under every memory injection. -/
def RegisterValue.ptrFree : RegisterValue → Bool
  | .bv .. | .float .. | .void => true
  | .vector _ es | .array _ es | .struct _ _ es => RegisterValue.ptrFreeList es
  | .byte .. | .ptr .. => false
def RegisterValue.ptrFreeList : List RegisterValue → Bool
  | [] => true
  | v :: vs => RegisterValue.ptrFree v && RegisterValue.ptrFreeList vs
end

mutual
theorem RegisterValue.isRefinedBy_self_of_ptrFree (inj : MemoryInjection) :
    ∀ v : RegisterValue, v.ptrFree = true → RegisterValue.IsRefinedBy inj v v
  | .bv w x, _ => by cases x using PoisonOr.casesOn' <;> simp [RegisterValue.IsRefinedBy]
  | .float ft x, _ => by cases x using PoisonOr.casesOn' <;> simp [RegisterValue.IsRefinedBy]
  | .void, _ => trivial
  | .vector t es, h => ⟨rfl, RegisterValue.isRefinedByList_self_of_ptrFree inj es (by simpa [RegisterValue.ptrFree] using h)⟩
  | .array t es, h => ⟨rfl, RegisterValue.isRefinedByList_self_of_ptrFree inj es (by simpa [RegisterValue.ptrFree] using h)⟩
  | .struct p ts es, h => ⟨rfl, rfl, RegisterValue.isRefinedByList_self_of_ptrFree inj es (by simpa [RegisterValue.ptrFree] using h)⟩
  | .byte .., h => by simp [RegisterValue.ptrFree] at h
  | .ptr .., h => by simp [RegisterValue.ptrFree] at h
theorem RegisterValue.isRefinedByList_self_of_ptrFree (inj : MemoryInjection) :
    ∀ vs : List RegisterValue, RegisterValue.ptrFreeList vs = true → RegisterValue.IsRefinedByList inj vs vs
  | [], _ => trivial
  | v :: vs, h => by
    simp only [RegisterValue.ptrFreeList, Bool.and_eq_true] at h
    exact ⟨RegisterValue.isRefinedBy_self_of_ptrFree inj v h.1,
      RegisterValue.isRefinedByList_self_of_ptrFree inj vs h.2⟩
end

/-- An external call whose arguments carry no pointer. -/
def TraceEvent.ptrFree : TraceEvent → Bool
  | .externalCall _ args => RegisterValue.ptrFreeList args
  | _ => false

theorem TraceEvent.isRefinedBy_self_of_ptrFree {e : TraceEvent} (h : e.ptrFree = true)
    (inj : MemoryInjection) : TraceEvent.IsRefinedBy inj e e := by
  cases e with
  | externalCall n args => exact ⟨rfl, RegisterValue.isRefinedByList_self_of_ptrFree inj args h⟩
  | _ => simp [TraceEvent.ptrFree] at h

end LeanNanoLlvm.Semantics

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

/-- The source's step by the interpreter (default oracle), when it is silent. The successor's
memory is well formed again (`Step.preserves_wf`), for the source's next step. -/
theorem Config.IsRefinedBy.of_exec_left {callerIds : List AllocId} {st : MachineState} {cY : Config}
    (hwf : Config.WellFormed (.running st))
    (hev : (execStep default (.running st)).1 = none)
    (h : Config.WellFormed (execStep default (.running st)).2.1 →
      Config.IsRefinedBy callerIds (execStep default (.running st)).2.1 cY) :
    Config.IsRefinedBy callerIds (.running st) cY := by
  have hs := execStep_sound (o := default) (ev := (execStep default (.running st)).1)
    (c' := (execStep default (.running st)).2.1) (o' := (execStep default (.running st)).2.2) hwf rfl
  have hwf' := Step.preserves_wf hwf hs
  rw [hev] at hs
  exact Config.IsRefinedBy.of_step_left hs (h hwf')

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

/-- **A step with the same event on both sides** (an external call, a volatile access): the
source takes a step emitting `e`, the target's only step emits `e` too (up to error messages),
and `e` is refined by itself under every injection the relation allows (it carries no pointer
the injection could move). The continuations' refinement is then the whole's: every target
behaviour starts with `e`, which the source matches step for step. -/
theorem Config.IsRefinedBy.of_event_step_both {callerIds : List AllocId} {cX cX' cY' : Config}
    {stY : MachineState} {e : TraceEvent}
    (hX : Step cX (some e) cX')
    (hY : ∀ ev c', Step (.running stY) ev c' → ev = some e ∧ c'.erase = cY'.erase)
    (he : ∀ inj, MemoryInjection.IdOn inj callerIds → TraceEvent.IsRefinedBy inj e e)
    (h : Config.IsRefinedBy callerIds cX' cY') :
    Config.IsRefinedBy callerIds cX (.running stY) := by
  have liftAb : ∀ t, Config.AbortsBefore callerIds cX' t → Config.AbortsBefore callerIds cX (e :: t) := by
    rintro t ⟨trX, p, q, inj, rfl, hid, hab, hr⟩
    exact ⟨e :: trX, e :: p, q, inj, rfl, hid, by simpa using AbortsAfter.of_step hX hab,
      ⟨he inj hid, hr⟩⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro t hab
    obtain ⟨ev, c', t', hs, hab', rfl⟩ := hab.running_inv
    obtain ⟨rfl, hce⟩ := hY ev c' hs
    rcases AbortsAfter.of_erase hce hab' with h1 | h1
    · simpa using liftAb t' (h.1 t' h1)
    · simpa using (liftAb [] (h.1 [] h1)).append t'
  · intro t r m hT
    cases hT with
    | step hs hrest =>
      obtain ⟨rfl, hce⟩ := hY _ _ hs
      rcases h.2.1 _ r m (Terminates.of_erase hce hrest) with
        ⟨trX, rX, mX, inj, hid, hTX, htr, hv, hm⟩ | hab
      · left
        exact ⟨e :: trX, rX, mX, inj, hid, by simpa using StarStep.step hX hTX,
          ⟨he inj hid, htr⟩, hv, hm⟩
      · right; simpa using liftAb _ hab
  · intro t hd
    obtain ⟨ev, c', t', hs, hd', rfl⟩ := hd.running_inv
    obtain ⟨rfl, hce⟩ := hY ev c' hs
    rcases h.2.2.1 t' (DivergesAfter.of_erase hce hd') with ⟨trX, inj, hid, hdX, htr⟩ | hab
    · left
      exact ⟨e :: trX, inj, hid, by simpa using DivergesAfter.of_step hX hdX, ⟨he inj hid, htr⟩⟩
    · right; simpa using liftAb t' hab
  · intro T hr
    obtain ⟨ev, c', hs, hcase⟩ := hr.step_inv
    obtain ⟨rfl, hce⟩ := hY ev c' hs
    rcases hcase with ⟨h0, _⟩ | ⟨hT0, hr'⟩
    · cases h0
    · have hT0' : T 0 = e := (Option.some.inj hT0).symm
      rcases h.2.2.2 _ (Reacts.of_erase hce hr') with ⟨TX, hrX, hst⟩ | ⟨n, hab⟩
      · left
        refine ⟨streamCons e TX, Reacts.of_step_event hX hrX, ?_⟩
        intro n
        cases n with
        | zero => exact ⟨.id, MemoryInjection.id_idOn _, trivial⟩
        | succ n =>
          obtain ⟨inj, hid, htr⟩ := hst n
          refine ⟨inj, hid, ?_⟩
          rw [streamTake_succ, streamTake_succ, hT0']
          exact ⟨he inj hid, htr⟩
      · right
        refine ⟨n + 1, ?_⟩
        rw [streamTake_succ, hT0']
        exact liftAb _ hab

/-- The same with both steps by the interpreter: the source's (default oracle), and the target's
only step (choice-free, the same for every oracle), emitting the same event. -/
theorem Config.IsRefinedBy.of_exec_event_both {callerIds : List AllocId} {stX stY : MachineState}
    {e : TraceEvent}
    (hwf : Config.WellFormed (.running stX))
    (hevX : (execStep default (.running stX)).1 = some e)
    (hcf : (Config.running stY).nextChoiceFree = true)
    (hdet : ∀ o, ((execStep o (.running stY)).1, (execStep o (.running stY)).2.1) =
      ((execStep default (.running stY)).1, (execStep default (.running stY)).2.1))
    (hevY : (execStep default (.running stY)).1 = some e)
    (he : ∀ inj, MemoryInjection.IdOn inj callerIds → TraceEvent.IsRefinedBy inj e e)
    (h : Config.WellFormed (execStep default (.running stX)).2.1 →
      Config.IsRefinedBy callerIds (execStep default (.running stX)).2.1
      (execStep default (.running stY)).2.1) :
    Config.IsRefinedBy callerIds (.running stX) (.running stY) := by
  have hs := execStep_sound (o := default) (ev := (execStep default (.running stX)).1)
    (c' := (execStep default (.running stX)).2.1) (o' := (execStep default (.running stX)).2.2) hwf rfl
  have hwf' := Step.preserves_wf hwf hs
  rw [hevX] at hs
  refine Config.IsRefinedBy.of_event_step_both hs (fun ev c' hsY => ?_) he (h hwf')
  obtain ⟨o, hev', hce⟩ := Step.exec_complete hcf hsY
  obtain ⟨h1, h2⟩ := Prod.mk.inj (hdet o)
  rw [h1] at hev'
  rw [h2] at hce
  exact ⟨by rw [← hev']; exact hevY, hce.symm⟩

/-- `of_exec_event_both` for an event without pointers. -/
theorem Config.IsRefinedBy.of_exec_event_both_ptrFree {callerIds : List AllocId}
    {stX stY : MachineState} {e : TraceEvent}
    (hwf : Config.WellFormed (.running stX))
    (hevX : (execStep default (.running stX)).1 = some e)
    (hcf : (Config.running stY).nextChoiceFree = true)
    (hdet : ∀ o, ((execStep o (.running stY)).1, (execStep o (.running stY)).2.1) =
      ((execStep default (.running stY)).1, (execStep default (.running stY)).2.1))
    (hevY : (execStep default (.running stY)).1 = some e)
    (hpf : e.ptrFree = true)
    (h : Config.WellFormed (execStep default (.running stX)).2.1 →
      Config.IsRefinedBy callerIds (execStep default (.running stX)).2.1
      (execStep default (.running stY)).2.1) :
    Config.IsRefinedBy callerIds (.running stX) (.running stY) :=
  Config.IsRefinedBy.of_exec_event_both hwf hevX hcf hdet hevY
    (fun inj _ => TraceEvent.isRefinedBy_self_of_ptrFree hpf inj) h

end LeanNanoLlvm.Refinement
