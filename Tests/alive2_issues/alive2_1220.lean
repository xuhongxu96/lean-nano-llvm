import LeanNanoLlvm.Refinement.Tactic
import LeanNanoLlvm.Refinement.LlText

/-!
# Alive2 issue #1220: `initializes` causes severe Z3 error

<https://github.com/AliveToolkit/alive2/issues/1220>: src loads from null: UB.
-/

namespace LeanNanoLlvm.Tests.Alive2Issues

open LeanNanoLlvm Semantics Refinement

set_option maxHeartbeats 1000000 in
/-- `@tgt` refines `@src`, as the issue says. -/
theorem alive2_1220 :
    ll_refines% "declare void @llvm.memset.p0.i64(ptr writeonly captures(none), i8, i64, i1 immarg)

define void @src(ptr initializes((0, 24), (40, 48), (56, 64)) %pReadr) {
entry:
  %0 = load ptr, ptr null, align 8
  call void @llvm.memset.p0.i64(ptr align 8 null, i8 0, i64 80, i1 false)
  ret void
}

define void @tgt(ptr initializes((0, 24), (40, 48), (56, 64)) %pReadr) {
entry:
  call void @llvm.memset.p0.i64(ptr align 8 null, i8 0, i64 80, i1 false)
  ret void
}
" := by
  llvm_refine

end LeanNanoLlvm.Tests.Alive2Issues
