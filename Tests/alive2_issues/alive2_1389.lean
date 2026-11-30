import LeanNanoLlvm.Refinement.Tactic
import LeanNanoLlvm.Refinement.LlText

/-!
# Alive2 issue #1389: Over-aligned load from an external global is UB when the offset is constant but not when it is symbolic (false positive)

<https://github.com/AliveToolkit/alive2/issues/1389>: over-aligned load: same address, same verdict.
-/

namespace LeanNanoLlvm.Tests.Alive2Issues

open LeanNanoLlvm Semantics Refinement

/-- The issue's claim: `@tgt` refines `@src`. Not yet decided (`llvm_refine`): `llvm_refine` leaves
goals about the alignment of an external global. -/
def alive2_1389_claim : Prop :=
  ll_refines% "@t = external global [4 x i32]

define i32 @src(i64 %i) {
  %z = icmp eq i64 %i, 0
  br i1 %z, label %a, label %b
a:
  %p = getelementptr inbounds i32, ptr @t, i64 %i
  %v = load i32, ptr %p, align 16
  ret i32 %v
b:
  ret i32 0
}

define i32 @tgt(i64 %i) {
  %z = icmp eq i64 %i, 0
  br i1 %z, label %a, label %b
a:
  %v = load i32, ptr @t, align 16
  ret i32 %v
b:
  ret i32 0
}
"

end LeanNanoLlvm.Tests.Alive2Issues
