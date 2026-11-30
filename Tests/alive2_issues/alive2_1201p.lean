import LeanNanoLlvm.Refinement.Tactic
import LeanNanoLlvm.Refinement.Disprove
import LeanNanoLlvm.Refinement.LlText

/-!
# Alive2 issue #1201: bug in minnum and maxnum

<https://github.com/AliveToolkit/alive2/issues/1201>: maxnum(+0, -0) is +0.
-/

namespace LeanNanoLlvm.Tests.Alive2Issues

open LeanNanoLlvm Semantics Refinement

set_option maxHeartbeats 1000000 in
/-- `@tgt` does not refine `@src`, as the issue says. -/
theorem alive2_1201p :
    ¬ ll_refines% "declare float @llvm.maxnum.f32(float, float)
define float @src() {
  %r = call float @llvm.maxnum.f32(float 0.0, float -0.0)
  ret float %r
}
define float @tgt() {
  ret float -0.0
}
" := by
  llvm_disprove

end LeanNanoLlvm.Tests.Alive2Issues
