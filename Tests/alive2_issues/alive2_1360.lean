import LeanNanoLlvm.Refinement.Tactic
import LeanNanoLlvm.Refinement.LlText

/-!
# Alive2 issue #1360: missed alarm bug

<https://github.com/AliveToolkit/alive2/issues/1360>: frozen value passed to a call and returned.
-/

namespace LeanNanoLlvm.Tests.Alive2Issues

open LeanNanoLlvm Semantics Refinement

/-- The issue's claim: `@tgt` does not refine `@src`. Not yet decided (`llvm_disprove`): the
refutation cannot yet relate a frozen value to an external call's argument. -/
def alive2_1360_claim : Prop :=
  ¬ ll_refines% "declare void @g(i32)

define i32 @src() {
  %x = freeze i32 poison
  call void @g(i32 %x)
  ret i32 %x
}

define i32 @tgt() {
  call void @g(i32 0)
  ret i32 1
}
"

end LeanNanoLlvm.Tests.Alive2Issues
