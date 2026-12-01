import LeanNanoLlvm.Refinement.Tactic
import LeanNanoLlvm.Refinement.Disprove
import LeanNanoLlvm.Refinement.LlText

/-!
# Alive2 issue #1279: Mismatch reported for nan values for promotion of half operation to float

<https://github.com/AliveToolkit/alive2/issues/1279>: half op promoted to float (double rounding is exact for half).
-/

namespace LeanNanoLlvm.Tests.Alive2Issues

open LeanNanoLlvm Semantics Refinement

/-- `@tgt` does not refine `@src`: computing `x * y + z` in `float` and rounding once to `half` is
more precise than `@src`'s two `half` roundings, and the results differ: for `x = 0x3926`
(0.6436), `y = 0xa170` (-0.01062), `z = 0xa09f` (-0.009026), `@src` returns `0xa410` (-0.015869)
and `@tgt` `0xa40f` (-0.015854). -/
theorem alive2_1279 :
    ¬ ll_refines% "define half @src(half noundef %x, half noundef %y, half noundef %z) {
  %mul = fmul half %x, %y
  %result = fadd half %mul, %z
  ret half %result
}

define half @tgt(half %x, half %y, half %z) {
  %x.ext = fpext half %x to float
  %y.ext = fpext half %y to float
  %z.ext = fpext half %z to float
  %mul = fmul float %x.ext, %y.ext
  %add = fadd float %mul, %z.ext
  %result = fptrunc float %add to half
  ret half %result
}
" := by
  llvm_disprove [.float .half (.value (IEEEFloat.ofNatBits 0x3926)), .float .half (.value (IEEEFloat.ofNatBits 0xa170)),
    .float .half (.value (IEEEFloat.ofNatBits 0xa09f))]

end LeanNanoLlvm.Tests.Alive2Issues
