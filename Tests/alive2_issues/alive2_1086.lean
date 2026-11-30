import LeanNanoLlvm.Refinement.Tactic
import LeanNanoLlvm.Refinement.LlText

/-!
# Alive2 issue #1086: False positive with nocapture

<https://github.com/AliveToolkit/alive2/issues/1086>: memcpy to a local then read-only nocapture call.
-/

namespace LeanNanoLlvm.Tests.Alive2Issues

open LeanNanoLlvm Semantics Refinement

/-- The issue's claim: `@tgt` refines `@src`. Not yet decided (`llvm_refine`): `llvm_refine` cannot
yet relate memory across an external call taking a local pointer. -/
def alive2_1086_claim : Prop :=
  ll_refines% "define void @src(ptr align 4 %val) {
  %val1 = alloca i32, align 4
  call void @llvm.memcpy.p0.p0.i64(ptr align 4 %val1, ptr align 4 %val, i64 4, i1 false)
  call void @f(ptr align 4 nocapture readonly %val1) memory(argmem: read)
  ret void
}

define void @tgt(ptr align 4 %val) {
  call void @f(ptr align 4 nocapture readonly %val) memory(argmem: read)
  ret void
}

declare void @f(ptr)

declare void @llvm.memcpy.p0.p0.i64(ptr, ptr, i64, i1)
"

end LeanNanoLlvm.Tests.Alive2Issues
