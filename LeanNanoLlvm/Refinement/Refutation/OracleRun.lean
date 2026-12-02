import LeanNanoLlvm.Refinement.Refutation.Reloc

/-! # Source Runs over Every Oracle (`OracleRun`)

A source whose steps take choices the interpreter's oracle resolves (NaN payloads and signs,
signs of zeros under `nsz`, flushing of denormals, ...) has many runs, not one. On a step whose
next instruction is choice-free in the syntactic sense (`Config.nextChoiceFree`: no `undef`
operands, no allocation, ...), every relational step is the interpreter's step under *some* oracle
(`Step.exec_complete`). So every run of the source is the interpreter's run `runOs os` for some
sequence `os` of oracles, one per step.

A refutation checks the runs for every sequence at once: `oracleRunCheck` is decided by the
kernel with `os` a free variable. The interpreter evaluates as long as no decision depends on a
choice (the value chosen stays an unevaluated term inside its constructor, e.g. the bits of a NaN
in `.float ft (.value _)`), and the final comparison often does not either (a NaN of any payload
is not poison). If something does depend on a choice, the kernel cannot evaluate the check and
the certificate is rejected. This subsumes `DetRun` (where every step's result is the same for
all oracles).
-/

namespace LeanNanoLlvm.Refinement

open LeanNanoLlvm AST Semantics

/-- The interpreter's run of `n` steps with oracle `os k` at step `k`: its events and the
configuration reached. -/
def runOs (os : Nat → OracleState) : Nat → Config → List TraceEvent × Config
  | 0, c => ([], c)
  | n + 1, c =>
    match c with
    | .running _ =>
      let r := execStep (os 0) c
      let rest := runOs (fun k => os (k + 1)) n r.2.1
      (r.1.toList ++ rest.1, rest.2)
    | _ => ([], c)

/-- Each of the first `n` steps (with oracle `os k` at step `k`) is from a running configuration
whose next step is choice-free, and the run is then halted. -/
def oracleRunOk (os : Nat → OracleState) : Nat → Config → Bool
  | 0, c => c.isHaltedB
  | n + 1, c =>
    c.isRunningB && c.nextChoiceFree && oracleRunOk (fun k => os (k + 1)) n (execStep (os 0) c).2.1

/-- The check of a refutation by the source's runs: for the oracles `os`, the run is choice-free
for `n` steps and halts with events or a value no refinement relates to the target's `trY`, `vY`. -/
def oracleRunCheck (n : Nat) (c : Config) (trY : List TraceEvent) (vY : RegisterValue)
    (os : Nat → OracleState) : Bool :=
  oracleRunOk os n c &&
    match runOs os n c with
    | (tr, .halted v _) => traceNotRefinesB tr trY || notRefinesB v vY
    | _ => false

/-- `os` with `o` in front. -/
def consOs (o : OracleState) (os : Nat → OracleState) : Nat → OracleState
  | 0 => o
  | k + 1 => os k

@[simp] theorem consOs_zero (o : OracleState) (os : Nat → OracleState) : consOs o os 0 = o := rfl
@[simp] theorem consOs_succ (o : OracleState) (os : Nat → OracleState) :
    (fun k => consOs o os (k + 1)) = os := rfl

theorem oracleRunOk_running {os : Nat → OracleState} {n : Nat} {c : Config}
    (h : oracleRunOk os (n + 1) c = true) :
    c.isRunningB = true ∧ c.nextChoiceFree = true ∧
      oracleRunOk (fun k => os (k + 1)) n (execStep (os 0) c).2.1 = true := by
  simp only [oracleRunOk, Bool.and_eq_true] at h
  exact ⟨h.1.1, h.1.2, h.2⟩

theorem not_running_of_isHaltedB {c : Config} (h : c.isHaltedB = true) : ∀ st, c ≠ .running st := by
  intro st hc; subst hc; simp [Config.isHaltedB] at h

/-- **Every run of the source is an oracle run**: if the check holds for every oracle sequence,
every configuration the source reaches (with its events) is reached by the interpreter under
some sequence, within the first `n` steps. -/
theorem OracleRun.reach :
    ∀ (n : Nat) (c : Config), (∀ os, oracleRunOk os n c = true) →
      ∀ tr x, StarStep c tr x → ∃ os j, j ≤ n ∧ runOs os j c = (tr, x)
  | 0, c, hok, tr, x, hs => by
    have hh : c.isHaltedB = true := by simpa [oracleRunOk] using hok (fun _ => default)
    obtain ⟨rfl, rfl⟩ := StarStep.eq_of_stuck hs (not_running_of_isHaltedB hh)
    exact ⟨fun _ => default, 0, Nat.le_refl _, rfl⟩
  | n + 1, c, hok, tr, x, hs => by
    cases hs with
    | refl => exact ⟨fun _ => default, 0, Nat.zero_le _, rfl⟩
    | step h1 hrest =>
      rename_i y ev tr'
      obtain ⟨hrun, hcf, _⟩ := oracleRunOk_running (hok (fun _ => default))
      obtain ⟨st, rfl⟩ : ∃ st, c = .running st := by
        cases c <;> simp_all [Config.isRunningB]
      obtain ⟨o, hev, hy⟩ := Step.exec_complete hcf h1
      -- the step's successor is the interpreter's (both running or halted: equal, not only erased)
      have hok' : ∀ os, oracleRunOk os n (execStep o (.running st)).2.1 = true := by
        intro os
        have := (oracleRunOk_running (hok (consOs o os))).2.2
        simpa using this
      have hyeq : y = (execStep o (.running st)).2.1 := by
        cases n with
        | zero =>
          have hh : (execStep o (.running st)).2.1.isHaltedB = true := by
            simpa [oracleRunOk] using hok' (fun _ => default)
          cases hc : (execStep o (.running st)).2.1 <;> rw [hc] at hh <;> simp [Config.isHaltedB] at hh
          rw [hc] at hy; exact Config.eq_of_erase_halted hy.symm
        | succ n =>
          obtain ⟨hr, _, _⟩ := oracleRunOk_running (hok' (fun _ => default))
          cases hc : (execStep o (.running st)).2.1 <;> rw [hc] at hr <;> simp [Config.isRunningB] at hr
          rw [hc] at hy; exact Config.eq_of_erase_running hy.symm
      subst hyeq
      obtain ⟨os, j, hj, hrun'⟩ := OracleRun.reach n _ hok' tr' x hrest
      refine ⟨consOs o os, j + 1, by omega, ?_⟩
      simp only [runOs, consOs_zero, consOs_succ, hrun', hev]

/-- The runs of `j < n` steps end in a running configuration. -/
theorem OracleRun.running_before :
    ∀ (n : Nat) (c : Config) (os : Nat → OracleState), oracleRunOk os n c = true →
      ∀ j, j < n → (runOs os j c).2.isRunningB = true
  | 0, _, _, _, j, hj => absurd hj (Nat.not_lt_zero _)
  | n + 1, c, os, hok, j, hj => by
    obtain ⟨hrun, _, hrest⟩ := oracleRunOk_running hok
    cases j with
    | zero => simpa [runOs] using hrun
    | succ j =>
      obtain ⟨st, rfl⟩ : ∃ st, c = .running st := by
        cases c <;> simp_all [Config.isRunningB]
      have := OracleRun.running_before n _ _ hrest j (by omega)
      simpa [runOs] using this

/-- **Refutation by every run of the source**: the target terminates with `(trY, vY)`; every run
of the source cannot abort, and terminates with events or a value that refine neither. -/
theorem Config.IsRefinedBy.not_of_oracleRun {callerIds : List AllocId} {n : Nat}
    {cX cY : Config} {trY : List TraceEvent} {vY : RegisterValue} {mY : MemoryState}
    (hchk : ∀ os, oracleRunCheck n cX trY vY os = true)
    (hT : Terminates cY trY vY mY) :
    ¬ Config.IsRefinedBy callerIds cX cY := by
  have hok : ∀ os, oracleRunOk os n cX = true := fun os => by
    have := hchk os; simp only [oracleRunCheck, Bool.and_eq_true] at this; exact this.1
  -- what a run of the source ends in
  have hend : ∀ tr x, StarStep cX tr x →
      (∃ st, x = .running st) ∨ ∃ os, runOs os n cX = (tr, x) := by
    intro tr x hs
    obtain ⟨os, j, hj, hr⟩ := OracleRun.reach n cX hok tr x hs
    rcases Nat.lt_or_eq_of_le hj with hlt | rfl
    · have := OracleRun.running_before n cX os (hok os) j hlt
      rw [hr] at this
      left; cases x <;> simp_all [Config.isRunningB]
    · exact Or.inr ⟨os, hr⟩
  have hnoab : ¬ CanAbort cX := by
    rintro (⟨tr, msg, hs⟩ | ⟨tr, e, hs⟩)
    · rcases hend tr _ hs with ⟨st, h⟩ | ⟨os, hr⟩
      · cases h
      · have := hchk os; simp [oracleRunCheck, hr] at this
    · rcases hend tr _ hs with ⟨st, h⟩ | ⟨os, hr⟩
      · cases h
      · have := hchk os; simp [oracleRunCheck, hr] at this
  intro hrf
  obtain ⟨trX, retX, memX, inj, _, htX, htr, hret, _⟩ := hrf.term_of_noAbort hnoab hT
  rcases hend trX _ htX with ⟨st, h⟩ | ⟨os, hr⟩
  · cases h
  · have := hchk os
    simp only [oracleRunCheck, hr, Bool.and_eq_true, Bool.or_eq_true] at this
    rcases this.2 with h | h
    · exact not_traceRefinedBy_of_traceNotRefinesB _ _ h inj htr
    · exact not_isRefinedBy_of_notRefinesB _ _ h inj hret

/-- The check against an aborting target: every run of the source halts. -/
def oracleRunHalts (n : Nat) (c : Config) (os : Nat → OracleState) : Bool :=
  oracleRunOk os n c

/-- An aborting target against a source every run of which halts. -/
theorem Config.IsRefinedBy.not_of_oracleRun_abort {callerIds : List AllocId} {n : Nat}
    {cX cY : Config} (hchk : ∀ os, oracleRunHalts n cX os = true) (hY : CanAbort cY) :
    ¬ Config.IsRefinedBy callerIds cX cY := by
  have hend : ∀ tr x, StarStep cX tr x → (∃ st, x = .running st) ∨ x.isHaltedB = true := by
    intro tr x hs
    obtain ⟨os, j, hj, hr⟩ := OracleRun.reach n cX hchk tr x hs
    rcases Nat.lt_or_eq_of_le hj with hlt | rfl
    · have := OracleRun.running_before n cX os (hchk os) j hlt
      rw [hr] at this
      left; cases x <;> simp_all [Config.isRunningB]
    · right
      have hfin : ∀ (m : Nat) (c : Config) (os : Nat → OracleState), oracleRunOk os m c = true →
          (runOs os m c).2.isHaltedB = true := by
        intro m
        induction m with
        | zero => intro c os h; simpa [runOs, oracleRunOk] using h
        | succ m ih =>
          intro c os h
          obtain ⟨hrun, _, hrest⟩ := oracleRunOk_running h
          obtain ⟨st, rfl⟩ : ∃ st, c = .running st := by
            cases c <;> simp_all [Config.isRunningB]
          simpa [runOs] using ih _ _ hrest
      have := hfin j cX os (hchk os); rw [hr] at this; exact this
  have hnoab : ¬ CanAbort cX := by
    rintro (⟨tr, msg, hs⟩ | ⟨tr, e, hs⟩)
    · rcases hend tr _ hs with ⟨st, h⟩ | h
      · cases h
      · simp [Config.isHaltedB] at h
    · rcases hend tr _ hs with ⟨st, h⟩ | h
      · cases h
      · simp [Config.isHaltedB] at h
  intro hrf
  exact hrf.noAbort_right hnoab hY

end LeanNanoLlvm.Refinement
