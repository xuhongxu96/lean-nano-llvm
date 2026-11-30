import LeanNanoLlvm.Refinement.Tactic
import LeanNanoLlvm.Refinement.Disprove
import LeanNanoLlvm.Refinement.LlText

/-!
# Alive2 issue #1180: Function incorrectly assumed not to capture the address?

<https://github.com/AliveToolkit/alive2/issues/1180>: f may capture both addresses.
-/

namespace LeanNanoLlvm.Tests.Alive2Issues

open LeanNanoLlvm Semantics Refinement

set_option maxHeartbeats 1000000 in
/-- `@tgt` does not refine `@src`, as the issue says. -/
theorem alive2_1180 :
    ¬ ll_refines% "define void @src() {
start:
  %a = alloca [1000 x i8], align 1
  %b = alloca [1000 x i8], align 1
  call void @f(ptr %a)
  call void @f(ptr %b)
  ret void
}

define void @tgt() {
start:
  %a = alloca [1000 x i8], align 1
  call void @f(ptr %a)
  call void @f(ptr %a)
  ret void
}

declare void @f(ptr)
" := by
  -- `@src` passes two objects, `@tgt` one object twice: no injection relates the calls
  llvm_disprove []

end LeanNanoLlvm.Tests.Alive2Issues
