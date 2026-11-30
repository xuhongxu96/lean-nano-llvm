import LeanNanoLlvm.Refinement.Tactic
import LeanNanoLlvm.Refinement.LlText

/-!
# Alive2 issue #697: False-positive with function call & undef pointer input

<https://github.com/AliveToolkit/alive2/issues/697>: identity with an undef pointer argument.
-/

namespace LeanNanoLlvm.Tests.Alive2Issues

open LeanNanoLlvm Semantics Refinement

/-- The issue's claim: `@tgt` refines `@src`. Not yet decided (`llvm_refine`): `llvm_refine` leaves
goals about an external call with an `undef` pointer. -/
def alive2_697_claim : Prop :=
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
"

end LeanNanoLlvm.Tests.Alive2Issues
