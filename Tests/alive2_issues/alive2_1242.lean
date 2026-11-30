import LeanNanoLlvm.Refinement.Tactic
import LeanNanoLlvm.Refinement.Disprove
import LeanNanoLlvm.Refinement.LlText

/-!
# Alive2 issue #1242: read from dead alloc should return poison

<https://github.com/AliveToolkit/alive2/issues/1242>: read of a dead alloca is poison, not UB.
-/

namespace LeanNanoLlvm.Tests.Alive2Issues

open LeanNanoLlvm Semantics Refinement

set_option maxHeartbeats 1000000 in
/-- `@tgt` does not refine `@src`, as the issue says. -/
theorem alive2_1242 :
    ¬ ll_refines% "define i8 @src() {
  %p = alloca i8
  call void @llvm.lifetime.start.p0(ptr %p)
  call void @llvm.lifetime.end.p0(ptr %p)
  %v = load i8, ptr %p
  ret i8 %v
}

define i8 @tgt() {
  unreachable
}

declare void @llvm.lifetime.start.p0(ptr)
declare void @llvm.lifetime.end.p0(ptr)
" := by
  llvm_disprove

end LeanNanoLlvm.Tests.Alive2Issues
