import LeanNanoLlvm.Tactic.Symexec
import LeanNanoLlvm.Refinement.ExecStep
import LeanNanoLlvm.AST.Syntax

/-!
# Tactic Unit Tests: `Symexec` External Calls, `ExecStep` Fallback, and Edge Branches

Split from `Tests/Tactic/SymexecExtra.lean` so each tactic test module stays fast (≤ 10s).
Exercises `stepByExec` (`"left"`, `"event"`, `"event-refined"`), `trySplitExtResult`,
`splitExtResultCase`, `tryFinishHalted` (`of_halted_same_objects`, refined writes),
`getRefinementDefConsts` on `Definition.IsRefinedBy`, `trySplitOneBoolBv`, and
`llvm_split_ext_result`.
-/

namespace LeanNanoLlvm.Tests.Tactic.SymexecExt

open LeanNanoLlvm Semantics Refinement
open scoped LeanNanoLlvm.AST.Syntax

/-- `llvm_split_ext_result` fails cleanly on a non-external-call goal. -/
example : True := by
  fail_if_success llvm_split_ext_result
  trivial

/-- `getRefinementDefConsts` on `Definition.IsRefinedBy` directly (2-arg form). -/
private def zeroDef : AST.Definition := [llvm-definition|
  define i8 @f() {
  entry:
    ret i8 0
  }
]

example : Definition.IsRefinedBy zeroDef zeroDef := by
  llvm_intro
  exact Config.IsRefinedBy.refl _ _

/-- `trySplitOneBoolBv`: `condBr` on a `BitVec 1` local after `PoisonOr` is already split. -/
theorem branch_on_split_bit :
    [llvm-definition|
      define i8 @f(i1 %c) {
      entry:
        br i1 %c, label %t, label %f
      t:
        ret i8 1
      f:
        ret i8 2
      }
    ] ⊒ [llvm-definition|
      define i8 @f(i1 %c) {
      entry:
        br i1 %c, label %t, label %f
      t:
        ret i8 1
      f:
        ret i8 2
      }
    ] := by
  llvm_intro
  cases arg0 using PoisonOr.casesOn'
  · llvm_symexec
  · llvm_symexec
    · exact RegisterValue.IsRefinedBy.refl _
    · exact RegisterValue.IsRefinedBy.refl _

/-- External call whose return value is used in arithmetic exercises `trySplitExtResult` and
`splitExtResultCase`. -/
theorem call_result_in_arithmetic :
    [llvm-definition|
      define i8 @f() {
      entry:
        %r = call i8 @ext()
        %y = add i8 %r, 0
        ret i8 %y
      }
    ] ⊒⟨RefinementEnv.ofTopLevel ⟨[.declaration [llvm-declaration| declare i8 @ext()]]⟩ .alive2⟩
    [llvm-definition|
      define i8 @f() {
      entry:
        %r = call i8 @ext()
        %y = add i8 %r, 0
        ret i8 %y
      }
    ] := by
  llvm_intro
  llvm_symexec
  all_goals first | exact RegisterValue.IsRefinedBy.refl _ | exact Config.IsRefinedBy.refl _ _

/-- Refined external call (`add i8 %x, 0` vs `%x` argument) exercises `stepByExec "event-refined"`
and `tryFinishHalted` refined writes (`ExtEnv.Monotone`). -/
theorem call_refined_argument :
    [llvm-definition|
      define void @f(i8 %x) {
      entry:
        %y = add i8 %x, 0
        call void @ext(i8 %y)
        ret void
      }
    ] ⊒⟨RefinementEnv.ofTopLevel ⟨[.declaration [llvm-declaration| declare void @ext(i8)]]⟩ .alive2⟩
    [llvm-definition|
      define void @f(i8 %x) {
      entry:
        call void @ext(i8 %x)
        ret void
      }
    ] := by
  llvm_intro
  cases arg0 using PoisonOr.casesOn'
  · llvm_symexec
    exact RegisterValue.IsRefinedBy.refl _
  · llvm_symexec

/-- `ptrtoint` on source exercises `stepByExec "left"` and `tryFinishHalted`
(`of_halted_same_objects` / `MemoryState.exposeProvenance_objects`). -/
theorem source_ptrtoint :
    [llvm-definition|
      define i64 @f(ptr %p) {
      entry:
        %x = ptrtoint ptr %p to i64
        ret i64 0
      }
    ] ⊒ [llvm-definition|
      define i64 @f(ptr %p) {
      entry:
        ret i64 0
      }
    ] := by
  llvm_intro
  llvm_symexec
  · exact RegisterValue.IsRefinedBy.refl _
  · exact RegisterValue.IsRefinedBy.refl _

end LeanNanoLlvm.Tests.Tactic.SymexecExt
