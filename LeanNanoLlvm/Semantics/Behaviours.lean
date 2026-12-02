import LeanNanoLlvm.Semantics.StepLemmas

/-!
# Infinite behaviours

An infinite run of a program either emits finitely many events and then runs forever silently,
or emits infinitely many (as in CompCert's `Diverges t` and `Reacts T`). Refinement compares the
events of infinite runs too, so they are distinguished here:

* `DivergesAfter c t`: `c` emits `t` and then runs forever without emitting anything;
* `Reacts c T`: an infinite run of `c` emits the infinite stream `T 0, T 1, ...`: each segment is
  finitely many silent steps and one step emitting the next event.

`Diverges` (any infinite run) is implied by both.
-/

namespace LeanNanoLlvm.Semantics

/-- An infinite run of `c` that emits no event. -/
def DivergesSilently (c : Config) : Prop :=
  ∃ f : Nat → Config, f 0 = c ∧ ∀ n, Step (f n) none (f (n + 1))

/-- `c` emits `t` and then runs forever without emitting anything. -/
def DivergesAfter (c : Config) (t : List TraceEvent) : Prop :=
  ∃ c', StarStep c t c' ∧ DivergesSilently c'

/-- An infinite run of `c` emitting infinitely many events, `T 0, T 1, ...` in order: a sequence
of finite runs each emitting exactly the next event. -/
def Reacts (c : Config) (T : Nat → TraceEvent) : Prop :=
  ∃ f : Nat → Config, f 0 = c ∧ ∀ n, StarStep (f n) [T n] (f (n + 1))

/-- A stream without its first event. -/
def streamTail (T : Nat → TraceEvent) : Nat → TraceEvent := fun n => T (n + 1)

/-- `e` in front of a stream. -/
def streamCons (e : TraceEvent) (T : Nat → TraceEvent) : Nat → TraceEvent
  | 0 => e
  | n + 1 => T n

/-- The first `n` events of a stream. -/
def streamTake (T : Nat → TraceEvent) : Nat → List TraceEvent
  | 0 => []
  | n + 1 => T 0 :: streamTake (streamTail T) n

@[simp] theorem streamTake_zero (T : Nat → TraceEvent) : streamTake T 0 = [] := rfl
@[simp] theorem streamTake_succ (T : Nat → TraceEvent) (n : Nat) :
    streamTake T (n + 1) = T 0 :: streamTake (streamTail T) n := rfl
@[simp] theorem streamTail_cons (e : TraceEvent) (T : Nat → TraceEvent) :
    streamTail (streamCons e T) = T := rfl
@[simp] theorem streamCons_zero (e : TraceEvent) (T : Nat → TraceEvent) : streamCons e T 0 = e := rfl

/-! ## Silent divergence -/

theorem toList_append_eq_nil {ev : Option TraceEvent} {tr : List TraceEvent}
    (h : ev.toList ++ tr = []) : ev = none ∧ tr = [] := by
  cases ev with
  | none => exact ⟨rfl, by simpa using h⟩
  | some e => simp at h

/-- A run with an empty trace is made of silent steps. -/
theorem StarStep.nil_cases {c c' : Config} {t : List TraceEvent} (h : StarStep c t c') (ht : t = []) :
    c' = c ∨ ∃ c1, Step c none c1 ∧ StarStep c1 [] c' := by
  cases h with
  | refl => exact Or.inl rfl
  | @step _ c1 _ ev tr hs hrest =>
    obtain ⟨rfl, rfl⟩ := toList_append_eq_nil ht
    exact Or.inr ⟨c1, hs, hrest⟩

theorem DivergesSilently.diverges {c : Config} (h : DivergesSilently c) : Diverges c := by
  obtain ⟨f, h0, hs⟩ := h
  exact ⟨f, fun _ => none, h0, hs⟩

theorem DivergesSilently.step_inv {c : Config} (h : DivergesSilently c) :
    ∃ c', Step c none c' ∧ DivergesSilently c' := by
  obtain ⟨f, h0, hs⟩ := h
  exact ⟨f 1, h0 ▸ hs 0, fun n => f (n + 1), rfl, fun n => hs (n + 1)⟩

theorem DivergesSilently.of_step {c c' : Config} (hs : Step c none c') (h : DivergesSilently c') :
    DivergesSilently c := by
  obtain ⟨f, h0, hf⟩ := h
  refine ⟨fun n => match n with | 0 => c | k + 1 => f k, rfl, ?_⟩
  intro n
  cases n with
  | zero => simpa [h0] using hs
  | succ k => exact hf k

theorem DivergesSilently.of_starStep {c c' : Config} {t : List TraceEvent} (hs : StarStep c t c')
    (ht : t = []) (h : DivergesSilently c') : DivergesSilently c := by
  induction hs with
  | refl => exact h
  | @step _ _ _ ev tr h1 _ ih =>
    obtain ⟨rfl, rfl⟩ := toList_append_eq_nil ht
    exact DivergesSilently.of_step h1 (ih rfl h)

theorem not_divergesSilently_halted {v m} : ¬ DivergesSilently (.halted v m) :=
  fun h => not_diverges_halted h.diverges

/-- Silent divergence from progress: each configuration satisfying `P` silently steps to another. -/
theorem DivergesSilently.of_progress {P : Config → Prop}
    (hprog : ∀ c, P c → ∃ c', Step c none c' ∧ P c') {c0 : Config} (h0 : P c0) :
    DivergesSilently c0 := by
  let stepNext : { c : Config // P c } → { c : Config // P c } :=
    fun s => ⟨Classical.choose (hprog s.1 s.2), (Classical.choose_spec (hprog s.1 s.2)).2⟩
  let seq : Nat → { c : Config // P c } := Nat.rec ⟨c0, h0⟩ (fun _ prev => stepNext prev)
  exact ⟨fun n => (seq n).1, rfl, fun n => (Classical.choose_spec (hprog (seq n).1 (seq n).2)).1⟩

/-- Silent divergence from progress by silent `PlusStep`s. -/
theorem DivergesSilently.of_plusStep_progress {P : Config → Prop}
    (hprog : ∀ c, P c → ∃ c', PlusStep c [] c' ∧ P c') {c0 : Config} (h0 : P c0) :
    DivergesSilently c0 := by
  let Q : Config → Prop := fun c => ∃ cEnd, StarStep c [] cEnd ∧ P cEnd
  refine DivergesSilently.of_progress (P := Q) ?_ ⟨c0, StarStep.refl c0, h0⟩
  rintro c ⟨cEnd, hstar, hp⟩
  rcases StarStep.nil_cases hstar rfl with heq | ⟨c1, hs, hrest⟩
  · subst heq
    obtain ⟨c', ⟨ev, cm, tr2, hs, hrest, htr⟩, hp'⟩ := hprog cEnd hp
    obtain ⟨rfl, rfl⟩ := toList_append_eq_nil htr.symm
    exact ⟨cm, hs, c', hrest, hp'⟩
  · exact ⟨c1, hs, cEnd, hrest, hp⟩

/-! ## Divergence after events -/

theorem Diverges.of_starStep {c1 tr c2} (hstar : StarStep c1 tr c2) (hd : Diverges c2) :
    Diverges c1 := by
  induction hstar with
  | refl _ => exact hd
  | step hs _ ih => exact Diverges.of_step hs (ih hd)

theorem DivergesAfter.diverges {c : Config} {t : List TraceEvent} (h : DivergesAfter c t) :
    Diverges c := by
  obtain ⟨c', hs, hd⟩ := h
  exact Diverges.of_starStep hs hd.diverges

theorem DivergesAfter.of_starStep {c c' : Config} {t1 t2 : List TraceEvent} (hs : StarStep c t1 c')
    (h : DivergesAfter c' t2) : DivergesAfter c (t1 ++ t2) := by
  obtain ⟨c'', hs', hd⟩ := h
  exact ⟨c'', StarStep.trans hs hs', hd⟩

theorem DivergesAfter.of_step {c c' : Config} {ev : Option TraceEvent} {t : List TraceEvent}
    (hs : Step c ev c') (h : DivergesAfter c' t) : DivergesAfter c (ev.toList ++ t) := by
  obtain ⟨c'', hs', hd⟩ := h
  exact ⟨c'', StarStep.step hs hs', hd⟩

/-- A divergence of a running configuration starts with a step. -/
theorem DivergesAfter.running_inv {st : MachineState} {t : List TraceEvent}
    (h : DivergesAfter (.running st) t) :
    ∃ ev c' t', Step (.running st) ev c' ∧ DivergesAfter c' t' ∧ t = ev.toList ++ t' := by
  obtain ⟨c'', hs, hd⟩ := h
  cases hs with
  | refl =>
    obtain ⟨c1, h1, hd1⟩ := hd.step_inv
    exact ⟨none, c1, [], h1, ⟨c1, StarStep.refl _, hd1⟩, rfl⟩
  | step h1 hrest => exact ⟨_, _, _, h1, ⟨c'', hrest, hd⟩, rfl⟩

/-! ## Reactions -/

theorem streamTake_succ_right (T : Nat → TraceEvent) :
    ∀ n, streamTake T (n + 1) = streamTake T n ++ [T n]
  | 0 => rfl
  | n + 1 => by
    rw [streamTake_succ, streamTake_succ_right (streamTail T) n]
    rfl

theorem length_streamTake (T : Nat → TraceEvent) : ∀ n, (streamTake T n).length = n
  | 0 => rfl
  | n + 1 => by simp [length_streamTake (streamTail T) n]

/-- A run emitting one event: silent steps, the event, silent steps. -/
theorem StarStep.single_event_inv {c c' : Config} {t : List TraceEvent} {e : TraceEvent}
    (h : StarStep c t c') (ht : t = [e]) :
    ∃ c1 c2, StarStep c [] c1 ∧ Step c1 (some e) c2 ∧ StarStep c2 [] c' := by
  induction h with
  | refl => simp at ht
  | @step c0 c1 _ ev tr hs hrest ih =>
    cases ev with
    | none =>
      obtain ⟨d1, d2, h1, h2, h3⟩ := ih (by simpa using ht)
      exact ⟨d1, d2, StarStep.step (ev := none) hs h1, h2, h3⟩
    | some e' =>
      simp only [Option.toList, List.cons_append, List.nil_append, List.cons.injEq] at ht
      obtain ⟨rfl, rfl⟩ := ht
      exact ⟨c0, c1, StarStep.refl _, hs, hrest⟩

/-- A reaction of a configuration starts with a step: a silent one, still reacting with `T`, or
one emitting `T 0`, reacting with the rest. -/
theorem Reacts.step_inv {c : Config} {T : Nat → TraceEvent} (h : Reacts c T) :
    ∃ ev c', Step c ev c' ∧
      ((ev = none ∧ Reacts c' T) ∨ (ev = some (T 0) ∧ Reacts c' (streamTail T))) := by
  obtain ⟨f, h0, hseg⟩ := h
  subst h0
  obtain ⟨c1, c2, h1, h2, h3⟩ := StarStep.single_event_inv (hseg 0) rfl
  rcases StarStep.nil_cases h1 rfl with heq | ⟨d, hd, hrest⟩
  · subst heq
    refine ⟨_, c2, h2, Or.inr ⟨rfl, fun n => match n with | 0 => c2 | k + 1 => f (k + 2), rfl, ?_⟩⟩
    intro n
    cases n with
    | zero => simpa [streamTail] using StarStep.trans h3 (hseg 1)
    | succ k => exact hseg (k + 2)
  · refine ⟨none, d, hd, Or.inl ⟨rfl, fun n => match n with | 0 => d | k + 1 => f (k + 1), rfl, ?_⟩⟩
    intro n
    cases n with
    | zero => simpa using StarStep.trans hrest (StarStep.step h2 h3)
    | succ k => exact hseg (k + 1)

theorem Reacts.diverges {c : Config} {T : Nat → TraceEvent} (h : Reacts c T) : Diverges c := by
  refine Diverges.of_progress (P := fun c => ∃ T, Reacts c T) ?_ ⟨T, h⟩
  rintro c ⟨T, h⟩
  obtain ⟨ev, c', hs, (⟨_, h'⟩ | ⟨_, h'⟩)⟩ := h.step_inv
  · exact ⟨ev, c', hs, _, h'⟩
  · exact ⟨ev, c', hs, _, h'⟩

theorem Reacts.of_starStep_silent {c c' : Config} {t : List TraceEvent} {T : Nat → TraceEvent}
    (hs : StarStep c t c') (ht : t = []) (h : Reacts c' T) : Reacts c T := by
  obtain ⟨f, h0, hseg⟩ := h
  subst h0
  subst ht
  refine ⟨fun n => match n with | 0 => c | k + 1 => f (k + 1), rfl, ?_⟩
  intro n
  cases n with
  | zero => simpa using StarStep.trans hs (hseg 0)
  | succ k => exact hseg (k + 1)

theorem Reacts.of_step_silent {c c' : Config} {T : Nat → TraceEvent} (hs : Step c none c')
    (h : Reacts c' T) : Reacts c T :=
  Reacts.of_starStep_silent (StarStep.single hs) rfl h

theorem Reacts.of_step_event {c c' : Config} {e : TraceEvent} {T : Nat → TraceEvent}
    (hs : Step c (some e) c') (h : Reacts c' T) : Reacts c (streamCons e T) := by
  obtain ⟨f, h0, hseg⟩ := h
  subst h0
  refine ⟨fun n => match n with | 0 => c | k + 1 => f k, rfl, ?_⟩
  intro n
  cases n with
  | zero => exact StarStep.single hs
  | succ k => exact hseg k

end LeanNanoLlvm.Semantics
