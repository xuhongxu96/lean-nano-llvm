import LeanNanoLlvm.Tactic.Symexec
import LeanNanoLlvm.Refinement.ExecStep
import LeanNanoLlvm.AST.Syntax

/-!
# Tactic Unit Tests: `Symexec` Edge Cases & Direct Helper Coverage

Covers remaining reachable edge branches in `LeanNanoLlvm/Tactic/Symexec.lean`:
`tryFinishHalted` general `of_halted` fallback, `revealConfigArg` error paths (`ite`, non-config),
`inspectConfig` non-constructor configs, `trySubstClosedEqs`, `trySplitSwitch` empty/duplicate
cases, `llvm_exec_step` modes, and `llvm_guard` runtime-exception catching.
-/

namespace LeanNanoLlvm.Tests.Tactic.SymexecEdge

open LeanNanoLlvm Semantics Refinement
open scoped LeanNanoLlvm.AST.Syntax

/-- `tryFinishHalted`: halted-vs-halted with distinct symbolic memories falls through
`of_halted_same_mem`, `of_halted_same_objects`, and refined-writes to `apply Config.IsRefinedBy.of_halted`. -/
example (ids : List AllocId) (v : RegisterValue) (m1 m2 : MemoryState)
    (hm : MemoryState.IsRefinedBy MemoryInjection.id ids m1 m2) :
    Config.IsRefinedBy ids (Config.halted v m1) (Config.halted v m2) := by
  llvm_symexec
  · exact RegisterValue.IsRefinedBy.refl _
  · exact hm

/-- `inspectConfig`: symbolic `MachineState`, empty `frames`, symbolic `CallFrame`, and symbolic
`remainingCode` return `.unknown` cleanly without failing. -/
example (ids : List AllocId) (st : MachineState) :
    Config.IsRefinedBy ids (Config.running st) (Config.running st) := by
  llvm_symexec
  exact Config.IsRefinedBy.refl _ _

example (ids : List AllocId) (m : MemoryState) (ext : ExtEnv) :
    Config.IsRefinedBy ids
      (Config.running { frames := [], memory := m, ext := ext })
      (Config.running { frames := [], memory := m, ext := ext }) := by
  llvm_symexec
  exact Config.IsRefinedBy.refl _ _

example (ids : List AllocId) (fr : CallFrame) (m : MemoryState) (ext : ExtEnv) :
    Config.IsRefinedBy ids
      (Config.running { frames := [fr], memory := m, ext := ext })
      (Config.running { frames := [fr], memory := m, ext := ext }) := by
  llvm_symexec
  exact Config.IsRefinedBy.refl _ _

/-- `revealConfigArg` rejects an `ite` config and a non-`Config` expression cleanly. -/
example (ids : List AllocId) (c : Bool) :
    Config.IsRefinedBy ids
      (if c then Config.ub "a" else Config.ub "b")
      (Config.ub "a") := by
  fail_if_success llvm_reveal_config 1
  cases c <;> exact Config.IsRefinedBy.of_ub_left

example : (1 : Nat) = 1 := by
  fail_if_success llvm_reveal_config 1
  rfl

/-- `trySplitSwitch` with an empty case list (`cases.isEmpty`) still steps cleanly. -/
theorem switch_empty_cases :
    [llvm-definition|
      define i8 @f(i8 %x) {
      entry:
        switch i8 %x, label %d []
      d:
        ret i8 7
      }
    ] ⊒ [llvm-definition|
      define i8 @f(i8 %x) {
      entry:
        switch i8 %x, label %d []
      d:
        ret i8 7
      }
    ] := by
  llvm_intro
  llvm_symexec
  exact RegisterValue.IsRefinedBy.refl _

/-- `trySubstClosedEqs`: a `switch` branch (`h_sw : arg0 = 0#8`) followed by `ptrtoint`
substitutes `arg0` in the `stepLastResort` path. -/
theorem switch_then_ptrtoint :
    [llvm-definition|
      define i8 @f(i8 %x, ptr %p) {
      entry:
        switch i8 %x, label %d [i8 0, label %z]
      z:
        %q = ptrtoint ptr %p to i64
        ret i8 %x
      d:
        ret i8 1
      }
    ] ⊒ [llvm-definition|
      define i8 @f(i8 %x, ptr %p) {
      entry:
        switch i8 %x, label %d [i8 0, label %z]
      z:
        ret i8 0
      d:
        ret i8 1
      }
    ] := by
  llvm_intro
  llvm_symexec
  all_goals exact RegisterValue.IsRefinedBy.refl _

/-- `llvm_exec_step` negative tests for `"right"`, `"event"`, `"event-refined"`, `"avoid"`,
and `"avoid-event"` on a non-applicable goal. -/
example : True := by
  fail_if_success llvm_exec_step "right"
  fail_if_success llvm_exec_step "event"
  fail_if_success llvm_exec_step "event-refined"
  fail_if_success llvm_exec_step "avoid"
  fail_if_success llvm_exec_step "avoid-event"
  trivial

/-- `trySplitSwitch` with duplicate case values hits the `already` skip branch. -/
theorem switch_duplicate_cases :
    [llvm-definition|
      define i8 @f(i8 %x) {
      entry:
        switch i8 %x, label %d [i8 0, label %z i8 0, label %z]
      z:
        ret i8 1
      d:
        ret i8 2
      }
    ] ⊒ [llvm-definition|
      define i8 @f(i8 %x) {
      entry:
        switch i8 %x, label %d [i8 0, label %z i8 0, label %z]
      z:
        ret i8 1
      d:
        ret i8 2
      }
    ] := by
  llvm_intro
  llvm_symexec
  all_goals exact RegisterValue.IsRefinedBy.refl _

/-- `trySplitStoredBit1` / `trySplitOneBoolBv`: `alloca i1` + `store` + `load` + `br i1`. -/
theorem stored_bit_branch :
    [llvm-definition|
      define i8 @f(i1 %c) {
      entry:
        %p = alloca i1
        store i1 %c, ptr %p
        %v = load i1, ptr %p
        br i1 %v, label %t, label %f
      t:
        ret i8 1
      f:
        ret i8 2
      }
    ] ⊒ [llvm-definition|
      define i8 @f(i1 %c) {
      entry:
        %p = alloca i1
        store i1 %c, ptr %p
        %v = load i1, ptr %p
        br i1 %v, label %t, label %f
      t:
        ret i8 1
      f:
        ret i8 2
      }
    ] := by
  llvm_intro
  llvm_symexec
  all_goals first | exact RegisterValue.IsRefinedBy.refl _ | exact Config.IsRefinedBy.refl _ _

/-- `trySplitOneBoolBv`: `freeze` on a `select` of a `BitVec 1` local (after `PoisonOr` is
already split) triggers `trySplitOneBoolBv`. -/
theorem freeze_select_of_bit :
    [llvm-definition|
      define i8 @f(i1 %c) {
      entry:
        %s = select i1 %c, i8 1, i8 2
        %z = freeze i8 %s
        ret i8 %z
      }
    ] ⊒ [llvm-definition|
      define i8 @f(i1 %c) {
      entry:
        %s = select i1 %c, i8 1, i8 2
        %z = freeze i8 %s
        ret i8 %z
      }
    ] := by
  llvm_intro
  cases arg0 using PoisonOr.casesOn'
  · llvm_symexec
    exact RegisterValue.IsRefinedBy.refl _
  · llvm_symexec
    all_goals exact RegisterValue.IsRefinedBy.refl _

end LeanNanoLlvm.Tests.Tactic.SymexecEdge
