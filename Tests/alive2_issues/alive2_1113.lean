import LeanNanoLlvm.Refinement.Tactic
import LeanNanoLlvm.Refinement.LlText

/-!
# Alive2 issue #1113: Comparison of escaped pointers too non-deterministic

<https://github.com/AliveToolkit/alive2/issues/1113>: allocas may be adjacent.
-/

namespace LeanNanoLlvm.Tests.Alive2Issues

open LeanNanoLlvm Semantics Refinement

/-- The issue's claim: `@tgt` does not refine `@src`. Not yet decided (`llvm_disprove`): the
refutation search does not choose allocation addresses (adjacent allocas). -/
def alive2_1113_claim : Prop :=
  ¬ ll_refines% "define i1 @src() {
    %a = alloca i64
    %a2 = alloca i32
    %gep = getelementptr i8, ptr %a, i64 8
    %cmp = icmp eq ptr %gep, %a2
    call void @escape(ptr %a, ptr %a2)
    ret i1 %cmp
}

define i1 @tgt() {
    %a = alloca i64
    %a2 = alloca i32
    %gep = getelementptr i8, ptr %a, i64 8
    %cmp = icmp eq ptr %gep, %a2
    call void @escape(ptr %a, ptr %a2)
    ret i1 false
}

declare void @escape(ptr, ptr)
"

end LeanNanoLlvm.Tests.Alive2Issues
