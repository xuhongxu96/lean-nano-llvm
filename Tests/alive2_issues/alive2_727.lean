import LeanNanoLlvm.Refinement.Tactic
import LeanNanoLlvm.Refinement.LlText

/-!
# Alive2 issue #727: False negative for function with loop, only fails with sufficiently large unroll factor.

<https://github.com/AliveToolkit/alive2/issues/727>: nsw added to a wrapping induction variable.
-/

namespace LeanNanoLlvm.Tests.Alive2Issues

open LeanNanoLlvm Semantics Refinement

/-- The issue's claim: `@tgt` does not refine `@src`. Not yet decided (`llvm_disprove`): the
refutation search does not cover this loop with a pointer argument. -/
def alive2_727_claim : Prop :=
  ¬ ll_refines% "define void @src(i4 %a, i4 %b, i4 %c, ptr %ptr, i4 %n) {
 entry:
  %u = urem i4 %n, 4
  %cc = icmp eq i4 %u, 0
  br i1 %cc, label %loop, label %exit

loop:
  %iv = phi i4 [ 0, %entry ], [ %iv.next, %loop ]
  %gep = getelementptr i4, ptr %ptr, i4 %iv
  store i4 0, ptr %gep
  %iv.next = add i4 %iv, 4
  %ec = icmp eq i4 %iv.next, %n
  br i1 %ec, label %exit, label %loop

exit:
  ret void
}

define void @tgt(i4 %a, i4 %b, i4 %c, ptr %ptr, i4 %n) {
entry:
  %u = urem i4 %n, 4
  %cc = icmp eq i4 %u, 0
  br i1 %cc, label %loop, label %exit

loop:
  %iv = phi i4 [ 0, %entry ], [ %iv.next, %loop ]
  %gep = getelementptr i4, ptr %ptr, i4 %iv
  store i4 0, ptr %gep
  %iv.next = add nsw i4 %iv, 4
  %ec = icmp eq i4 %iv.next, %n
  br i1 %ec, label %exit, label %loop

exit:
  ret void
}
"

end LeanNanoLlvm.Tests.Alive2Issues
