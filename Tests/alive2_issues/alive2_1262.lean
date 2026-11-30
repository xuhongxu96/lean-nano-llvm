import LeanNanoLlvm.Refinement.Tactic
import LeanNanoLlvm.Refinement.Disprove
import LeanNanoLlvm.Refinement.LlText

/-!
# Alive2 issue #1262: ldexp intrinsic not understood

<https://github.com/AliveToolkit/alive2/issues/1262>: ldexp exponent changed.
-/

namespace LeanNanoLlvm.Tests.Alive2Issues

open LeanNanoLlvm Semantics Refinement

/-- `@tgt` does not refine `@src`, as the issue says: `ldexp(1.0, 1)` is `2.0` in `@src` and
`ldexp(1.0, 0)` is `1.0` in `@tgt`. -/
theorem alive2_1262 :
    ¬ ll_refines% "declare float @llvm.ldexp.f32.i32(float, i32)
define float @src(float %x, i32 %y) {
  %z = call float @llvm.ldexp.f32.i32(float %x, i32 %y)
  ret float %z
}
define float @tgt(float %x, i32 %y) {
  %z = call float @llvm.ldexp.f32.i32(float %x, i32 0)
  ret float %z
}
" := by
  llvm_disprove [RegisterValue.float AST.FloatType.float (PoisonOr.value { bits := 0x3f800000 }),
    RegisterValue.bv 32 (PoisonOr.value 1)]

end LeanNanoLlvm.Tests.Alive2Issues
