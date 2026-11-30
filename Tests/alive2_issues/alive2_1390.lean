import LeanNanoLlvm.Refinement.Tactic
import LeanNanoLlvm.Refinement.LlText

/-!
# Alive2 issue #1390: Store through `inttoptr 0` is treated as defined when the function also has a never-executed `inttoptr` store

<https://github.com/AliveToolkit/alive2/issues/1390>: src stores to address 0: UB.
-/

namespace LeanNanoLlvm.Tests.Alive2Issues

open LeanNanoLlvm Semantics Refinement

/-- The issue's claim: `@tgt` refines `@src`. Not yet decided (`llvm_refine`): `llvm_refine` leaves
goals about a store through `inttoptr 0`. -/
def alive2_1390_claim : Prop :=
  ll_refines% "define void @src() {
entry:
  %p = inttoptr i64 0 to ptr
  store i8 0, ptr %p, align 1
  br i1 true, label %exit, label %dead

dead:
  store i8 0, ptr inttoptr (i64 1 to ptr), align 1
  br label %exit

exit:
  ret void
}

define void @tgt() {
entry:
  store i8 0, ptr null, align 1
  ret void
}
"

end LeanNanoLlvm.Tests.Alive2Issues
