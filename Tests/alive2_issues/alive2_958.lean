import LeanNanoLlvm.Refinement.Tactic
import LeanNanoLlvm.Refinement.LlText

/-!
# Alive2 issue #958: False positive with function argument refinement: local -> non-local

<https://github.com/AliveToolkit/alive2/issues/958>: argument refinement local -> non-local.
-/

namespace LeanNanoLlvm.Tests.Alive2Issues

open LeanNanoLlvm Semantics Refinement

/-- The issue's claim: `@tgt` refines `@src`. Not yet decided: with `nocapture` modelled
(`SemanticsConfig.capturesNone`, in the `alive2` preset), the external call no longer sees the
pointer's address, only the bytes around it; the proof needs the source's `memcpy` over symbolic
memory and a lock-step call with refined (not equal) events. -/
def alive2_958_claim : Prop :=
  ll_refines% "define void @src(ptr align 4 dereferenceable(128) %dst) {
  %src = alloca [128 x i8], align 4
  call void @accept_ptr(ptr nocapture %src) memory(argmem: readwrite)
  call void @llvm.memcpy.p0.p0.i64(ptr align 4 %dst, ptr %src, i64 128, i1 false)
  ret void
}

define void @tgt(ptr align 4 dereferenceable(128) %dst) {
  call void @accept_ptr(ptr nocapture %dst) memory(argmem: readwrite)
  ret void
}


declare void @accept_ptr(ptr)
declare void @llvm.memcpy.p0.p0.i64(ptr, ptr, i64, i1)
"

end LeanNanoLlvm.Tests.Alive2Issues
