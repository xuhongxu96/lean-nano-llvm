import LeanNanoLlvm.Refinement.Tactic
import LeanNanoLlvm.Refinement.LlText

/-!
# Alive2 issue #326: Alive2 assumes an input can be fully undef only

<https://github.com/AliveToolkit/alive2/issues/326>: an input may be partially undef (outside our model: the claim is reversed, see below).
-/

namespace LeanNanoLlvm.Tests.Alive2Issues

open LeanNanoLlvm Semantics Refinement

/-- The issue's counterexample needs an argument that is partly `undef` (`%b` with only its low bit
defined). Arguments in our relation are values or `poison` (as in Alive2 with
`--disable-undef-input`), and there `@tgt` refines `@src`: where `%a` is `poison`, `@src` passes
`poison` to `@foo` and `@tgt` a frozen value, which a callee (a monotone environment,
`ExtEnv.Monotone`) cannot tell apart from it; otherwise `a - sdiv a b * b = srem a b`
(`BitVec.sub_sdiv_mul_eq_srem`), and `@tgt`'s overflow (`%a.fr = INT_MIN`, `%b = -1`) is
`@src`'s too (a `poison` dividend with `-1` is UB). -/
theorem alive2_326 :
    ll_refines% "define void @src(i8 %a, i8 %b) {
  %rem = srem i8 %a, %b
  %div = sdiv i8 %a, %b
  call void @foo(i8 %rem, i8 %div)
  ret void
}

define void @tgt(i8 %a, i8 %b) {
  %a.fr = freeze i8 %a
  %div = sdiv i8 %a.fr, %b
  %1 = mul i8 %div, %b
  %2 = sub i8 %a.fr, %1
  call void @foo(i8 %2, i8 %div)
  ret void
}
declare void @foo(i8, i8)
" := by
  llvm_refine

end LeanNanoLlvm.Tests.Alive2Issues
