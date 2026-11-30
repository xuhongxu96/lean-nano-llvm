import LeanNanoLlvm.Refinement.Tactic
import LeanNanoLlvm.Refinement.LlText

/-!
# Alive2 issue #1183: Possible false positive when combining `initializes` with `memory(...)`

<https://github.com/AliveToolkit/alive2/issues/1183>: initializes + memory inferred by FunctionAttrs.
-/

namespace LeanNanoLlvm.Tests.Alive2Issues

open LeanNanoLlvm Semantics Refinement

/-- The issue's claim: `@tgt` refines `@src`. Not yet decided (`llvm_refine`): `llvm_refine` leaves
goals about memory reached through pointer arguments. -/
def alive2_1183_claim : Prop :=
  ll_refines% "define void @src(ptr nocapture noundef %0) {
  %2 = getelementptr inbounds nuw i8, ptr %0, i64 8
  %3 = load ptr, ptr %2, align 8
  %4 = getelementptr inbounds nuw i8, ptr %3, i64 20
  %5 = load i32, ptr %4, align 4
  store i32 %5, ptr %0, align 8
  ret void
}

define void @tgt(ptr nocapture noundef initializes((0, 4)) %0) memory(read, argmem: readwrite, inaccessiblemem: none) {
  %2 = getelementptr inbounds nuw i8, ptr %0, i64 8
  %3 = load ptr, ptr %2, align 8
  %4 = getelementptr inbounds nuw i8, ptr %3, i64 20
  %5 = load i32, ptr %4, align 4
  store i32 %5, ptr %0, align 8
  ret void
}
"

end LeanNanoLlvm.Tests.Alive2Issues
