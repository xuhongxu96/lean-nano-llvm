import LeanNanoLlvm.Refinement.Tactic
import LeanNanoLlvm.Refinement.LlText

/-!
# Alive2 issue #1251: getelementptr nuw appears not limited to index bits

<https://github.com/AliveToolkit/alive2/issues/1251>: gep nuw with a 32-bit index width.
-/

namespace LeanNanoLlvm.Tests.Alive2Issues

open LeanNanoLlvm Semantics Refinement

/-- The issue's claim: `@tgt` refines `@src`. Not yet decided (`llvm_refine`): `llvm_refine` leaves
goals about `ptrtoint` of a symbolic pointer. -/
def alive2_1251_claim : Prop :=
  ll_refines% "target datalayout = \"p:64:64:64:32\"
define i1 @src(ptr %p, i32 %offset) {
  %p2 = getelementptr nuw i8, ptr %p, i32 %offset
  %p.addr = ptrtoint ptr %p to i32
  %p2.addr = ptrtoint ptr %p2 to i32
  %cmp = icmp uge i32 %p2.addr, %p.addr
  ret i1 %cmp
}

define i1 @tgt(ptr %p, i32 %offset) {
  ret i1 true
}
"

end LeanNanoLlvm.Tests.Alive2Issues
