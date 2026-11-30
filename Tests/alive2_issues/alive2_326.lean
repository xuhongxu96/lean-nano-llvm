import LeanNanoLlvm.Refinement.Tactic
import LeanNanoLlvm.Refinement.LlText

/-!
# Alive2 issue #326: Alive2 assumes an input can be fully undef only

<https://github.com/AliveToolkit/alive2/issues/326>: an input may be partially undef (undef mode).
-/

namespace LeanNanoLlvm.Tests.Alive2Issues

open LeanNanoLlvm Semantics Refinement

/-- The issue's claim: `@tgt` does not refine `@src`. Not yet decided (`llvm_disprove`): inputs are
not partially `undef` in the relation. -/
def alive2_326_claim : Prop :=
  ¬ ll_refines% "define void @src(i8 %a, i8 %b) {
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
"

end LeanNanoLlvm.Tests.Alive2Issues
