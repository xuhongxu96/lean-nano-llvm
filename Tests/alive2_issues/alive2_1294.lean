import LeanNanoLlvm.Refinement.Tactic
import LeanNanoLlvm.Refinement.LlText

/-!
# Alive2 issue #1294: FnCall::toSMT asserts when allocsize(0) is used with aggregate return type

<https://github.com/AliveToolkit/alive2/issues/1294>: identical calls.
-/

namespace LeanNanoLlvm.Tests.Alive2Issues

open LeanNanoLlvm Semantics Refinement

set_option maxHeartbeats 1000000 in
/-- `@tgt` refines `@src`, as the issue says. -/
theorem alive2_1294 :
    ll_refines% "define void @src() {
  %call3 = call {ptr, i64} @__size_returning_new(i64 10) #0
  ret void
}

define void @tgt() {
  %call3 = call {ptr, i64} @__size_returning_new(i64 10) #0
  ret void
}

declare { ptr, i64 } @__size_returning_new(i64)

attributes #0 = { allocsize(0)  }
" := by
  llvm_refine

end LeanNanoLlvm.Tests.Alive2Issues
