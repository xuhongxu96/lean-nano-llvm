import LeanNanoLlvm.Tactic.Disprove
import LeanNanoLlvm.AST.Syntax

/-!
# Tactic Unit Tests: `Disprove/Search`

Focused tests exercising every branch of `LeanNanoLlvm/Tactic/Disprove/Search.lean`:
AST integer collection (`select`, `phi`, `switch`, `unreachable`), zero-width and >64-bit
candidate generation (`i0`, `i128`), float value/poison counterexamples, step-chunked execution
and `maxSteps` cutoff, budget exhaustion in `searchByPrioritySum` and `runForSearch` (source and
target), non-function prototypes, and non-integer parameters.
-/

namespace LeanNanoLlvm.Tests.Tactic.DisproveSearch

open LeanNanoLlvm Semantics Refinement
open scoped LeanNanoLlvm.AST.Syntax

/-- `collectDefInts`: exercises `select`, `phi`, `switch`, and `unreachable`. -/
private def defWithAllConstForms : AST.Definition := [llvm-definition|
  define i8 @f(i8 %x) {
  entry:
    %c = icmp eq i8 %x, 1
    %s = select i1 %c, i8 5, i8 6
    switch i8 %s, label %dead [i8 5, label %merge]
  merge:
    %p = phi i8 [3, %entry]
    ret i8 %p
  dead:
    unreachable
  }
]

#guard (collectDefInts defWithAllConstForms).contains 5
#guard (collectDefInts defWithAllConstForms).contains 3

/-- `w > 64` candidate generation (`i128`) in `buildCandidatesForWidth`. -/
theorem search_i128_candidates : ¬ ([llvm-definition|
      define i128 @f(i128 %x) {
      entry:
        %y = add i128 %x, 1
        ret i128 %y
      }
    ] ⊒ [llvm-definition|
      define i128 @f(i128 %x) {
      entry:
        ret i128 %x
      }
    ]) := by
  llvm_disprove

/-- Float value vs float value counterexample (`isCounterexampleConfig` float-value branch). -/
theorem search_float_value : ¬ ([llvm-definition|
      define float @f() {
      entry:
        ret float 1.0
      }
    ] ⊒ [llvm-definition|
      define float @f() {
      entry:
        ret float 2.0
      }
    ]) := by
  llvm_disprove

/-- Float value vs float poison counterexample (`isCounterexampleConfig` float-poison branch). -/
theorem search_float_poison : ¬ ([llvm-definition|
      define float @f() {
      entry:
        ret float 1.0
      }
    ] ⊒ [llvm-definition|
      define float @f() {
      entry:
        ret float poison
      }
    ]) := by
  llvm_disprove

/-- Direct `findCounterexample` tests for edge cases (`i0`, non-int param, non-function prototype,
    `runToFinal` fuel=0 / `maxSteps`, source non-halting, and budget cutoff in `runForSearch` &
    `searchByPrioritySum`). -/
private def loopDef : AST.Definition := [llvm-definition|
  define i8 @loop() {
  entry:
    br label %entry
  }
]

private def retZeroDef : AST.Definition := [llvm-definition|
  define i8 @ret0() {
  entry:
    ret i8 0
  }
]

private def i0Def : AST.Definition := {
  prototype := {
    name := .name "f0"
    «type» := .function (.ret (.int 0)) [.int 0]
  }
  args := [.name "x"]
  blocks := [{
    id := .name "entry"
    code := []
    terminator := (.void 0, .ret (.int 0, .int 0))
  }]
}

private def nonFnProtoDef : AST.Definition := {
  prototype := { name := .name "bad", «type» := .int 8 }
  args := []
  blocks := []
}

private def floatParamDef : AST.Definition := [llvm-definition|
  define float @fp(float %x) {
  entry:
    ret float %x
  }
]

open Lean Elab Tactic in
example : True := by
  run_tac do
    let expectStop (want : SearchStop) (msg : String) (r : Except SearchStop (List RegisterValue)) : TacticM Unit := do
      match r with
      | .error s => if s != want then throwError msg
      | .ok _ => throwError msg
    -- 1. `w == 0` (`i0`) candidate pool
    expectStop .exhausted "expected exhausted on i0" (← findCounterexample i0Def i0Def { heartbeats := 200 })
    -- 2. Non-function prototype (`| _ => []`)
    expectStop .exhausted "expected exhausted on non-function prototype"
      (← findCounterexample nonFnProtoDef nonFnProtoDef { heartbeats := 200 })
    -- 3. Non-integer parameter (`| _ => return .error .exhausted`)
    expectStop .exhausted "expected exhausted on float param"
      (← findCounterexample floatParamDef floatParamDef { heartbeats := 200 })
    -- 4. `runToFinal` fuel=0 (`chunkSteps=64`), `done >= cfg.maxSteps`, and non-halted source (`| _ => return false`)
    let smallEnv : RefinementEnv := { cfg := { SemanticsConfig.alive2 with maxSteps := 64 } }
    expectStop .exhausted "expected exhausted on looping source"
      (← findCounterexample loopDef retZeroDef { heartbeats := 2000, env := smallEnv })
    -- 5. `outOfBudget` at `searchByPrioritySum` `rem = []` (`deadlineMs? := some 0`)
    expectStop .wallClock "expected wallClock at rem = []"
      (← findCounterexample retZeroDef retZeroDef { heartbeats := 2000, deadlineMs? := some 0 })
    -- 6. `outOfBudget` inside `runForSearch` on source (`heartbeats := 1` with looping source)
    let bigEnv : RefinementEnv := { cfg := { SemanticsConfig.alive2 with maxSteps := 10000 } }
    expectStop .heartbeats "expected heartbeats on looping source"
      (← findCounterexample loopDef retZeroDef { heartbeats := 1, env := bigEnv })
    -- 7. `outOfBudget` inside `runForSearch` on target (`heartbeats := 1` with halted source + looping target)
    expectStop .heartbeats "expected heartbeats on looping target"
      (← findCounterexample retZeroDef loopDef { heartbeats := 1, env := bigEnv })
  trivial

end LeanNanoLlvm.Tests.Tactic.DisproveSearch
