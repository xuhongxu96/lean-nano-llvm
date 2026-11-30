import LeanNanoLlvm.Refinement.Tactic
import LeanNanoLlvm.Refinement.LlText

/-!
# Alive2 issue #1378: Correct transformation related to dead_on_return reported as incorrect

<https://github.com/AliveToolkit/alive2/issues/1378>: load after a dead_on_return call is poison.
-/

namespace LeanNanoLlvm.Tests.Alive2Issues

open LeanNanoLlvm Semantics Refinement

/-- The issue's claim: `@tgt` refines `@src`. Not yet decided (`llvm_refine`): `llvm_refine` leaves
goals about an external call taking a local pointer. -/
def alive2_1378_claim : Prop :=
  ll_refines% "declare void @foo(ptr dead_on_return)

define i8 @src() {
  %p = alloca i8
  store i8 0, ptr %p
  call void @foo(ptr dead_on_return %p)
  %x = load i8, ptr %p
  ret i8 %x
}

define i8 @tgt() {
  %p = alloca i8
  store i8 0, ptr %p
  call void @foo(ptr dead_on_return %p)
  ret i8 poison
}
"

end LeanNanoLlvm.Tests.Alive2Issues
