import LeanNanoLlvm.Refinement.Tactic
import LeanNanoLlvm.Refinement.LlText

/-!
# Alive2 issue #650: writeonly fns cannot read memory, but fninputRefined violates it

<https://github.com/AliveToolkit/alive2/issues/650>: identity with a writeonly callee.
-/

namespace LeanNanoLlvm.Tests.Alive2Issues

open LeanNanoLlvm Semantics Refinement

/-- The issue's claim: `@tgt` refines `@src`. Not yet decided (`llvm_refine`): `llvm_refine` leaves
goals about external calls with pointer arguments. -/
def alive2_650_claim : Prop :=
  ll_refines% "define void @src(ptr %p) {
  %call = call ptr @g1(ptr %p)
  call void @g2(ptr %call)
  ret void
}

declare ptr @g1(ptr)
declare void @g2(ptr) writeonly

define void @tgt(ptr %p) {
  %call = call ptr @g1(ptr %p)
  call void @g2(ptr %call)
  ret void
}
"

end LeanNanoLlvm.Tests.Alive2Issues
