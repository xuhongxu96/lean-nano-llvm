import LeanNanoLlvm.Refinement.Tactic
import LeanNanoLlvm.Refinement.LlText

/-!
# Alive2 issue #1180: Function incorrectly assumed not to capture the address?

<https://github.com/AliveToolkit/alive2/issues/1180>: f may capture both addresses.
-/

namespace LeanNanoLlvm.Tests.Alive2Issues

open LeanNanoLlvm Semantics Refinement

/-- The issue's claim: `@tgt` does not refine `@src`. Not yet decided (`llvm_disprove`): external
calls with pointer arguments (capture) are not yet stepped by the refutation. -/
def alive2_1180_claim : Prop :=
  ¬ ll_refines% "define void @src() {
start:
  %a = alloca [1000 x i8], align 1
  %b = alloca [1000 x i8], align 1
  call void @f(ptr %a)
  call void @f(ptr %b)
  ret void
}

define void @tgt() {
start:
  %a = alloca [1000 x i8], align 1
  call void @f(ptr %a)
  call void @f(ptr %a)
  ret void
}

declare void @f(ptr)
"

end LeanNanoLlvm.Tests.Alive2Issues
