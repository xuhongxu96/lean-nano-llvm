import LeanNanoLlvm.Refinement.Tactic
import LeanNanoLlvm.Refinement.LlText

/-!
# Alive2 issue #810: False negative with compare of GEPs

<https://github.com/AliveToolkit/alive2/issues/810>: gep beyond the object compared with its end.
-/

namespace LeanNanoLlvm.Tests.Alive2Issues

open LeanNanoLlvm Semantics Refinement

/-- The issue's claim: `@tgt` does not refine `@src`. Not yet decided (`llvm_disprove`): the
refutation cannot yet choose an allocation address. -/
def alive2_810_claim : Prop :=
  ¬ ll_refines% "define i1 @src() {
entry:
  %arr = alloca [3 x i8]
  %upper = getelementptr inbounds [3 x i8], ptr %arr, i64 0, i64 3
  %gep.2 = getelementptr [3 x i8], ptr %arr, i64 1, i64 1
  %c = icmp ugt ptr %gep.2, %upper
  ret i1 %c
}

define i1 @tgt() {
entry:
  ret i1 false
}
"

end LeanNanoLlvm.Tests.Alive2Issues
