import LeanNanoLlvm.Refinement.Tactic
import LeanNanoLlvm.Refinement.LlText

/-!
# Alive2 issue #556: A failure due to an issue related with escaped local block 

<https://github.com/AliveToolkit/alive2/issues/556>: unused alloca removed.
-/

namespace LeanNanoLlvm.Tests.Alive2Issues

open LeanNanoLlvm Semantics Refinement

/-- The issue's claim: `@tgt` refines `@src`. Not yet decided (`llvm_refine`): `llvm_refine` leaves
goals about external calls with pointer arguments. -/
def alive2_556_claim : Prop :=
  ll_refines% "define i32 @src(ptr %dummy, ptr %pCur1) {
entry:
  %retval = alloca i32, align 4
  %i = load ptr, ptr %pCur1, align 8
  %call16 = call ptr @f(ptr %i)
  call void @g(ptr %call16)
  ret i32 0
}

define i32 @tgt(ptr %dummy, ptr %pCur1) {
entry:
  %i = load ptr, ptr %pCur1, align 8
  %call16 = call ptr @f(ptr %i)
  call void @g(ptr %call16)
  ret i32 0
}

declare ptr @f(ptr)
declare void @g(ptr)
"

end LeanNanoLlvm.Tests.Alive2Issues
