import LeanNanoLlvm.Refinement.Tactic
import LeanNanoLlvm.Refinement.LlText

/-!
# Alive2 issue #1392: Load from a constant global becomes UB once the function is `memory(none)`, but only if the function also observes a pointer (false positive)

<https://github.com/AliveToolkit/alive2/issues/1392>: memory(none) with a load from constant memory.
-/

namespace LeanNanoLlvm.Tests.Alive2Issues

open LeanNanoLlvm Semantics Refinement

/-- The issue's claim: `@tgt` refines `@src`. Not yet decided (`llvm_refine`): `llvm_refine` leaves
goals about a load from an external constant global. -/
def alive2_1392_claim : Prop :=
  ll_refines% "@g = external constant i32

define i32 @src() {
  %v = load i32, ptr @g
  %i = ptrtoint ptr null to i64
  %t = trunc i64 %i to i32
  %r = or i32 %v, %t
  ret i32 %r
}

define i32 @tgt() memory(none) {
  %v = load i32, ptr @g
  %i = ptrtoint ptr null to i64
  %t = trunc i64 %i to i32
  %r = or i32 %v, %t
  ret i32 %r
}
"

end LeanNanoLlvm.Tests.Alive2Issues
