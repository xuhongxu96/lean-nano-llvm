import LeanNanoLlvm.Refinement.Tactic
import LeanNanoLlvm.Refinement.Disprove
import LeanNanoLlvm.Refinement.LlText

/-!
# Alive2 issue #1295: byval unsoundness

<https://github.com/AliveToolkit/alive2/issues/1295>: byval copies the pointed-to value.
-/

namespace LeanNanoLlvm.Tests.Alive2Issues

open LeanNanoLlvm Semantics Refinement

set_option maxHeartbeats 1000000 in
/-- `@tgt` does not refine `@src`, as the issue says. -/
theorem alive2_1295 :
    ¬ ll_refines% "declare i32 @g(ptr byval(i32))

define i32 @src() {
entry:
  %p = alloca i32, align 4
  %q = alloca i32, align 4
  store i32 1, ptr %p, align 4
  store i32 2, ptr %q, align 4
  %r = call i32 @g(ptr byval(i32) %p)
  ret i32 %r
}

define i32 @tgt() {
entry:
  %p = alloca i32, align 4
  %q = alloca i32, align 4
  store i32 1, ptr %p, align 4
  store i32 2, ptr %q, align 4
  %r = call i32 @g(ptr byval(i32) %q)
  ret i32 %r
}
" := by
  -- the `byval` copies hold 1 and 2: the call to `@g` observes different memory
  llvm_disprove []

end LeanNanoLlvm.Tests.Alive2Issues
