import LeanNanoLlvm.Refinement.Tactic
import LeanNanoLlvm.Refinement.LlText

/-!
# Alive2 issue #1185: `extern_weak` globals may be nullptr

<https://github.com/AliveToolkit/alive2/issues/1185>: an extern_weak global may be null.
-/

namespace LeanNanoLlvm.Tests.Alive2Issues

open LeanNanoLlvm Semantics Refinement

/-- The issue's claim: `@tgt` does not refine `@src`. Not yet decided (`llvm_disprove`): the
refutation search does not try an initial memory with the global at null. -/
def alive2_1185_claim : Prop :=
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
"

end LeanNanoLlvm.Tests.Alive2Issues
