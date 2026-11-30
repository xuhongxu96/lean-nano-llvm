import LeanNanoLlvm.Refinement.Tactic
import LeanNanoLlvm.Refinement.LlText

/-!
# Alive2 issue #1202: possible bug in `initializes` semantics

<https://github.com/AliveToolkit/alive2/issues/1202>: initializes may alias another argument.
-/

namespace LeanNanoLlvm.Tests.Alive2Issues

open LeanNanoLlvm Semantics Refinement

/-- The issue's claim: `@tgt` refines `@src`. Not yet decided (`llvm_refine`): `llvm_refine` leaves
goals about memory reached through pointer arguments. -/
def alive2_1202_claim : Prop :=
  ll_refines% "define void @src(ptr %0, ptr %1) {
  %3 = load i64, ptr %1, align 4
  store i64 %3, ptr %0, align 4
  ret void
}
define void @tgt(ptr noread initializes((0, 8)) %0, ptr nowrite %1) {
  %3 = load i64, ptr %1, align 4
  store i64 %3, ptr %0, align 4
  ret void
}
"

end LeanNanoLlvm.Tests.Alive2Issues
