import LeanNanoLlvm.Refinement.Tactic
import LeanNanoLlvm.Refinement.LlText

/-!
# Alive2 issue #1392: Load from a constant global becomes UB once the function is `memory(none)`, but only if the function also observes a pointer (false positive)

<https://github.com/AliveToolkit/alive2/issues/1392>: memory(none) with a load from constant memory.
-/

namespace LeanNanoLlvm.Tests.Alive2Issues

open LeanNanoLlvm Semantics Refinement

set_option maxHeartbeats 1000000 in
/-- `@tgt` refines `@src`, as the issue says. -/
theorem alive2_1392 :
    ll_refines% "@g = external constant i32

define i32 @src() {
  %v = load i32, ptr @g
  %i = ptrtoint ptr null to i64
  %t = trunc i64 %i to i32
  %r = or i32 %v, %t
  ret i32 %r
}

define i32 @tgt() memory(none) {
  %v = load i32, ptr @g
  %i = ptrtoint ptr null to i64
  %t = trunc i64 %i to i32
  %r = or i32 %v, %t
  ret i32 %r
}
" := by
  -- the attribute `memory(none)` has no semantics: the two functions are the same
  exact Definition.IsRefinedByIn.refl _ _

end LeanNanoLlvm.Tests.Alive2Issues
