import LeanNanoLlvm.Refinement.Tactic
import LeanNanoLlvm.Refinement.LlText

/-!
# Alive2 issue #929: ptrmask(p, 0) -> null considered valid refinement

<https://github.com/AliveToolkit/alive2/issues/929>: ptrmask(p, 0) keeps p's provenance.
-/

namespace LeanNanoLlvm.Tests.Alive2Issues

open LeanNanoLlvm Semantics Refinement

/-- The issue's claim: `@tgt` does not refine `@src`. Not yet decided (`llvm_disprove`): pointer
arguments: the refutation needs an argument pointing into an object. -/
def alive2_929_claim : Prop :=
  ¬ ll_refines% "declare ptr @llvm.ptrmask.p0.i64(ptr, i64)
define ptr @src(ptr %p) {
  %r = call ptr @llvm.ptrmask.p0.i64(ptr %p, i64 0)
  ret ptr %r
}
define ptr @tgt(ptr %p) {
  ret ptr null
}
"

end LeanNanoLlvm.Tests.Alive2Issues
