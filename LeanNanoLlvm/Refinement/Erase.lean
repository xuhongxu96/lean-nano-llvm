import LeanNanoLlvm.Refinement.Lemmas
import LeanNanoLlvm.Semantics.DeterminismInstr

/-! # Behaviour preservation under `Config.erase`

Configurations equal up to error messages (`Config.erase`) have the same aborting, terminating,
diverging, and reactive behaviours. Kept in a small leaf module so `Refinement.ExecStep` does not
need to import `Refinement.Refutation.Lemmas`.
-/

namespace LeanNanoLlvm.Refinement

open LeanNanoLlvm Semantics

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

end LeanNanoLlvm.Refinement
