import LeanNanoLlvm.Refinement.Tactic
import LeanNanoLlvm.Refinement.Disprove
import LeanNanoLlvm.Refinement.LlText

/-!
# Alive2 issue #1185: `extern_weak` globals may be nullptr

<https://github.com/AliveToolkit/alive2/issues/1185>: an extern_weak global may be null.
-/

namespace LeanNanoLlvm.Tests.Alive2Issues

open LeanNanoLlvm Semantics Refinement

set_option maxHeartbeats 1000000 in
/-- `@tgt` does not refine `@src`, as the issue says. -/
theorem alive2_1185 :
    ¬ ll_refines% "@GLIBC_PRIVATE = extern_weak global {}

define noundef zeroext i1 @src() unnamed_addr {
start:
  %_ptr = ptrtoint ptr @GLIBC_PRIVATE to i64
  %_0 = icmp eq i64 %_ptr, 0
  ret i1 %_0
}

define noundef zeroext i1 @tgt() unnamed_addr {
start:
  ret i1 false
}
" := by
  -- the `extern_weak` global at null: `@src` returns `true`, `@tgt` `false`
  llvm_disprove [] (globalAddrs := [("GLIBC_PRIVATE", Pointer.null AST.DataLayout.default64LE 0)])

end LeanNanoLlvm.Tests.Alive2Issues
