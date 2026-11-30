import LeanNanoLlvm.Refinement.Tactic
import LeanNanoLlvm.Refinement.LlText

/-!
# Alive2 issue #1067: Uninitialized memory treated as poison

<https://github.com/AliveToolkit/alive2/issues/1067>: uninitialized memory is not poison (LLVM).
-/

namespace LeanNanoLlvm.Tests.Alive2Issues

open LeanNanoLlvm Semantics Refinement

/-- The issue's claim: `@tgt` does not refine `@src`. Not yet decided (`llvm_disprove`): the
refutation search does not use uninitialized memory as `undef`. -/
def alive2_1067_claim : Prop :=
  ¬ (ll_def% "define i8 @src() {
  %a = alloca i8, align 1
  %v = load i8, ptr %a, align 1
  ret i8 %v
}

define i8 @tgt() {
  ret i8 poison
}
" "src" ⊒[SemanticsConfig.withUndef] ll_def% "define i8 @src() {
  %a = alloca i8, align 1
  %v = load i8, ptr %a, align 1
  ret i8 %v
}

define i8 @tgt() {
  ret i8 poison
}
" "tgt")

end LeanNanoLlvm.Tests.Alive2Issues
