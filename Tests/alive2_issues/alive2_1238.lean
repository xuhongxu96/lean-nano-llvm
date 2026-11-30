import LeanNanoLlvm.Refinement.Tactic
import LeanNanoLlvm.Refinement.LlText

/-!
# Alive2 issue #1238: Add support for allockind without allocsize

<https://github.com/AliveToolkit/alive2/issues/1238>: objectsize of an unknown allocation is -1.
-/

namespace LeanNanoLlvm.Tests.Alive2Issues

open LeanNanoLlvm Semantics Refinement

/-- The issue's claim: `@tgt` refines `@src`. Not yet decided (`llvm_refine`): `allockind` is not
modelled (as in `llubi`): `@myalloc` is an opaque external call, whose removal changes the
trace, so under our model the claim does not hold. -/
def alive2_1238_claim : Prop :=
  ll_refines% "define i64 @src() {
  %stack = call ptr @myalloc()
  %sz = call i64 @llvm.objectsize.i64.p0(ptr %stack, i1 false, i1 false, i1 false)
  ret i64 %sz
}

define i64 @tgt() {
  ret i64 -1
}

declare ptr @myalloc() allockind(\"alloc\")
declare i64 @llvm.objectsize.i64.p0(ptr, i1, i1, i1)
"

end LeanNanoLlvm.Tests.Alive2Issues
