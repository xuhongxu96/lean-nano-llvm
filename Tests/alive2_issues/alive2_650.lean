import LeanNanoLlvm.Refinement.Tactic
import LeanNanoLlvm.Refinement.LlText

/-!
# Alive2 issue #650: writeonly fns cannot read memory, but fninputRefined violates it

<https://github.com/AliveToolkit/alive2/issues/650>: identity with a writeonly callee.
-/

namespace LeanNanoLlvm.Tests.Alive2Issues

open LeanNanoLlvm Semantics Refinement

set_option maxHeartbeats 1000000 in
/-- `@tgt` refines `@src`, as the issue says. -/
theorem alive2_650 :
    ll_refines% "define void @src(ptr %p) {
  %call = call ptr @g1(ptr %p)
  call void @g2(ptr %call)
  ret void
}

declare ptr @g1(ptr)
declare void @g2(ptr) writeonly

define void @tgt(ptr %p) {
  %call = call ptr @g1(ptr %p)
  call void @g2(ptr %call)
  ret void
}
" := by
  llvm_refine

end LeanNanoLlvm.Tests.Alive2Issues
