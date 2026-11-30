import LeanNanoLlvm.Refinement.Tactic
import LeanNanoLlvm.Refinement.LlText

/-!
# Alive2 issue #1262: ldexp intrinsic not understood

<https://github.com/AliveToolkit/alive2/issues/1262>: ldexp exponent changed.
-/

namespace LeanNanoLlvm.Tests.Alive2Issues

open LeanNanoLlvm Semantics Refinement

/-- The issue's claim: `@tgt` does not refine `@src`. Not yet decided (`llvm_disprove`): the
refutation search does not find floating-point witnesses for `ldexp`. -/
def alive2_1262_claim : Prop :=
  ¬ ll_refines% "declare float @llvm.ldexp.f32.i32(float, i32)
define float @src(float %x, i32 %y) {
  %z = call float @llvm.ldexp.f32.i32(float %x, i32 %y)
  ret float %z
}
define float @tgt(float %x, i32 %y) {
  %z = call float @llvm.ldexp.f32.i32(float %x, i32 0)
  ret float %z
}
"

end LeanNanoLlvm.Tests.Alive2Issues
