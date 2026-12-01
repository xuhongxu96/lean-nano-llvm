import LeanNanoLlvm.Refinement.Tactic
import LeanNanoLlvm.Refinement.Disprove
import LeanNanoLlvm.Refinement.LlText

/-!
# Alive2 issue #727: False negative for function with loop, only fails with sufficiently large unroll factor.

<https://github.com/AliveToolkit/alive2/issues/727>: nsw added to a wrapping induction variable.
-/

namespace LeanNanoLlvm.Tests.Alive2Issues

open LeanNanoLlvm Semantics Refinement

/-- `@tgt` does not refine `@src`, as the issue says. -/
theorem alive2_727 :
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
" := by
  -- `%n = 0`: `%iv` runs 0, 4, 8, 12 and wraps to 0; `@tgt`'s `add nsw` overflows at 4 + 4 (a
  -- `poison` branch condition, UB) while `@src` terminates. `%ptr` points 8 bytes into a
  -- 16-byte global, so the stores (offsets -8 to 4) are in bounds.
  llvm_disprove [.bv 4 (.value 0#4), .bv 4 (.value 0#4), .bv 4 (.value 0#4),
    ll_global_ptr% "@w = global [16 x i8] zeroinitializer" "w" 8, .bv 4 (.value 0#4)]
    (module := ll_mod% "@w = global [16 x i8] zeroinitializer")

end LeanNanoLlvm.Tests.Alive2Issues
