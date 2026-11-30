import LeanNanoLlvm.Refinement.Tactic
import LeanNanoLlvm.Refinement.LlText

/-!
# Alive2 issue #1372: `range` return is ignored on some library calls

<https://github.com/AliveToolkit/alive2/issues/1372>: range return excludes 0.
-/

namespace LeanNanoLlvm.Tests.Alive2Issues

open LeanNanoLlvm Semantics Refinement

/-- The issue's claim: `@tgt` refines `@src`. Not yet decided (`llvm_refine`): `llvm_refine` leaves
goals about a library call with a `range` result. -/
def alive2_1372_claim : Prop :=
  ll_refines% "declare i32 @bcmp(ptr, ptr, i64)

define i1 @src(ptr %a, ptr %b, i64 %n) {
    %c = call range(i32 -2147483648, 0) i32 @bcmp(ptr %a, ptr %b, i64 %n)
    %r = icmp eq i32 %c, 0
    ret i1 %r
}

define i1 @tgt(ptr %a, ptr %b, i64 %n) {
    %c = call range(i32 -2147483648, 0) i32 @bcmp(ptr %a, ptr %b, i64 %n)
    ret i1 0
}
"

end LeanNanoLlvm.Tests.Alive2Issues
