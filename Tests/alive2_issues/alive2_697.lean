import LeanNanoLlvm.Refinement.Tactic
import LeanNanoLlvm.Refinement.LlText

/-!
# Alive2 issue #697: False-positive with function call & undef pointer input

<https://github.com/AliveToolkit/alive2/issues/697>: identity with an undef pointer argument.
-/

namespace LeanNanoLlvm.Tests.Alive2Issues

open LeanNanoLlvm Semantics Refinement

set_option maxHeartbeats 1000000 in
/-- `@tgt` refines `@src`, as the issue says. -/
theorem alive2_697 :
    ll_refines% "@glb = global ptr null, align 8

define void @src(ptr %p) {
  %tobool = icmp ne ptr %p, null
  br i1 %tobool, label %if.then, label %if.end

if.then:
  call void @g(ptr undef)
  br label %if.end

if.end:
  %q = load ptr, ptr @glb, align 8
  ret void
}

declare void @g(ptr)


define void @tgt(ptr %p) {
  %tobool = icmp ne ptr %p, null
  br i1 %tobool, label %if.then, label %if.end

if.then:
  call void @g(ptr undef)
  br label %if.end

if.end:
  %q = load ptr, ptr @glb, align 8
  ret void
}
" := by
  -- the targets' attributes have no semantics here (as in `llubi`): the functions are the same
  exact Definition.IsRefinedByIn.refl _ _

end LeanNanoLlvm.Tests.Alive2Issues
