import LeanNanoLlvm.Refinement.Tactic
import LeanNanoLlvm.Refinement.Disprove
import LeanNanoLlvm.Refinement.LlText

/-!
# Alive2 issue #929: ptrmask(p, 0) -> null considered valid refinement

<https://github.com/AliveToolkit/alive2/issues/929>: ptrmask(p, 0) keeps p's provenance.
-/

namespace LeanNanoLlvm.Tests.Alive2Issues

open LeanNanoLlvm Semantics Refinement

set_option maxHeartbeats 1000000 in
/-- `@tgt` does not refine `@src`, as the issue says. -/
theorem alive2_929 :
    ¬ ll_refines% "declare ptr @llvm.ptrmask.p0.i64(ptr, i64)
define ptr @src(ptr %p) {
  %r = call ptr @llvm.ptrmask.p0.i64(ptr %p, i64 0)
  ret ptr %r
}
define ptr @tgt(ptr %p) {
  ret ptr null
}
" := by
  -- `ptrmask(p, 0)` keeps the provenance of `p`; `null` has none
  llvm_disprove [RegisterValue.ptr 0 (PoisonOr.value { prov := .concrete 1, addrWidth := 64, addr := 16 })]

end LeanNanoLlvm.Tests.Alive2Issues
