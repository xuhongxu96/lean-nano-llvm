import LeanNanoLlvm.Refinement.Tactic
import LeanNanoLlvm.Refinement.LlText

/-!
# Alive2 issue #1279: Mismatch reported for nan values for promotion of half operation to float

<https://github.com/AliveToolkit/alive2/issues/1279>: half op promoted to float (double rounding is exact for half).
-/

namespace LeanNanoLlvm.Tests.Alive2Issues

open LeanNanoLlvm Semantics Refinement

/-- The issue's claim: `@tgt` refines `@src`. Not yet decided (`llvm_refine`): symbolic floating-
point arithmetic (`bv_decide` is not used in tests). -/
def alive2_1279_claim : Prop :=
  ll_refines% "define half @src(half noundef %x, half noundef %y, half noundef %z) {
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
"

end LeanNanoLlvm.Tests.Alive2Issues
