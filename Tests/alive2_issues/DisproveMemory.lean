import LeanNanoLlvm.Tactic.Refine
import LeanNanoLlvm.Tactic.Disprove
import LeanNanoLlvm.Refinement.LlText

namespace LeanNanoLlvm.Tests.Alive2Issues

open LeanNanoLlvm Semantics Refinement
/-!
# Alive2 issue #727: False negative for function with loop, only fails with sufficiently large unroll factor.

<https://github.com/AliveToolkit/alive2/issues/727>: nsw added to a wrapping induction variable.
-/



/-- `@tgt` does not refine `@src`, as the issue says. -/
theorem alive2_727 :
    ¬ ll_refines% "define void @src(i4 %a, i4 %b, i4 %c, ptr %ptr, i4 %n) {
 entry:
  %u = urem i4 %n, 4
  %cc = icmp eq i4 %u, 0
  br i1 %cc, label %loop, label %exit

loop:
  %iv = phi i4 [ 0, %entry ], [ %iv.next, %loop ]
  %gep = getelementptr i4, ptr %ptr, i4 %iv
  store i4 0, ptr %gep
  %iv.next = add i4 %iv, 4
  %ec = icmp eq i4 %iv.next, %n
  br i1 %ec, label %exit, label %loop

exit:
  ret void
}

define void @tgt(i4 %a, i4 %b, i4 %c, ptr %ptr, i4 %n) {
entry:
  %u = urem i4 %n, 4
  %cc = icmp eq i4 %u, 0
  br i1 %cc, label %loop, label %exit

loop:
  %iv = phi i4 [ 0, %entry ], [ %iv.next, %loop ]
  %gep = getelementptr i4, ptr %ptr, i4 %iv
  store i4 0, ptr %gep
  %iv.next = add nsw i4 %iv, 4
  %ec = icmp eq i4 %iv.next, %n
  br i1 %ec, label %exit, label %loop

exit:
  ret void
}
" := by
  -- `%n = 0`: `%iv` runs 0, 4, 8, 12 and wraps to 0; `@tgt`'s `add nsw` overflows at 4 + 4 (a
  -- `poison` branch condition, UB) while `@src` terminates. `%ptr` points 8 bytes into a
  -- 16-byte global, so the stores (offsets -8 to 4) are in bounds.
  llvm_disprove [.bv 4 (.value 0#4), .bv 4 (.value 0#4), .bv 4 (.value 0#4),
    ll_global_ptr% "@w = global [16 x i8] zeroinitializer" "w" 8, .bv 4 (.value 0#4)]
    (module := ll_mod% "@w = global [16 x i8] zeroinitializer")

/-!
# Alive2 issue #929: ptrmask(p, 0) -> null considered valid refinement

<https://github.com/AliveToolkit/alive2/issues/929>: ptrmask(p, 0) keeps p's provenance.
-/



set_option maxHeartbeats 1000000 in
/-- `@tgt` does not refine `@src`, as the issue says. -/
theorem alive2_929 :
    ¬ ll_refines% "declare ptr @llvm.ptrmask.p0.i64(ptr, i64)
define ptr @src(ptr %p) {
  %r = call ptr @llvm.ptrmask.p0.i64(ptr %p, i64 0)
  ret ptr %r
}
define ptr @tgt(ptr %p) {
  ret ptr null
}
" := by
  -- `ptrmask(p, 0)` keeps the provenance of `p`; `null` has none
  llvm_disprove [RegisterValue.ptr 0 (PoisonOr.value { prov := .concrete 1, addrWidth := 64, addr := 16 })]

/-!
# Alive2 issue #1180: Function incorrectly assumed not to capture the address?

<https://github.com/AliveToolkit/alive2/issues/1180>: f may capture both addresses.
-/



set_option maxHeartbeats 1000000 in
/-- `@tgt` does not refine `@src`, as the issue says. -/
theorem alive2_1180 :
    ¬ ll_refines% "define void @src() {
start:
  %a = alloca [1000 x i8], align 1
  %b = alloca [1000 x i8], align 1
  call void @f(ptr %a)
  call void @f(ptr %b)
  ret void
}

define void @tgt() {
start:
  %a = alloca [1000 x i8], align 1
  call void @f(ptr %a)
  call void @f(ptr %a)
  ret void
}

declare void @f(ptr)
" := by
  -- `@src` passes two objects, `@tgt` one object twice: no injection relates the calls
  llvm_disprove []

/-!
# Alive2 issue #1185: `extern_weak` globals may be nullptr

<https://github.com/AliveToolkit/alive2/issues/1185>: an extern_weak global may be null.
-/



set_option maxHeartbeats 1000000 in
/-- `@tgt` does not refine `@src`, as the issue says. -/
theorem alive2_1185 :
    ¬ ll_refines% "@GLIBC_PRIVATE = extern_weak global {}

define noundef zeroext i1 @src() unnamed_addr {
start:
  %_ptr = ptrtoint ptr @GLIBC_PRIVATE to i64
  %_0 = icmp eq i64 %_ptr, 0
  ret i1 %_0
}

define noundef zeroext i1 @tgt() unnamed_addr {
start:
  ret i1 false
}
" := by
  -- the `extern_weak` global at null: `@src` returns `true`, `@tgt` `false`
  llvm_disprove [] (globalAddrs := [("GLIBC_PRIVATE", Pointer.null AST.DataLayout.default64LE 0)])

/-!
# Alive2 issue #1238: Add support for allockind without allocsize

<https://github.com/AliveToolkit/alive2/issues/1238>: objectsize of an unknown allocation is -1.
-/



/-- Under our semantics `@tgt` does not refine `@src` (the issue's claim, which assumes
`allockind("alloc")` makes `@myalloc` an allocator, is reversed): `allockind` has no effect here,
as in `llubi` (`difftest/BUGS.md` M7), so `@myalloc` is an external call, an event `@src` emits
and `@tgt` does not. A switch modelling `allockind` as Alive2 does (an allocation of unknown size,
no event) would make the claim hold: `llvm.objectsize`'s maximum form may then return `-1`. -/
theorem alive2_1238 :
    ¬ ll_refines% "define i64 @src() {
  %stack = call ptr @myalloc()
  %sz = call i64 @llvm.objectsize.i64.p0(ptr %stack, i1 false, i1 false, i1 false)
  ret i64 %sz
}

define i64 @tgt() {
  ret i64 -1
}

declare ptr @myalloc() allockind(\"alloc\")
declare i64 @llvm.objectsize.i64.p0(ptr, i1, i1, i1)
" := by
  llvm_disprove []

/-!
# Alive2 issue #1242: read from dead alloc should return poison

<https://github.com/AliveToolkit/alive2/issues/1242>: read of a dead alloca is poison, not UB.
-/



set_option maxHeartbeats 1000000 in
/-- `@tgt` does not refine `@src`, as the issue says. -/
theorem alive2_1242 :
    ¬ ll_refines% "define i8 @src() {
  %p = alloca i8
  call void @llvm.lifetime.start.p0(ptr %p)
  call void @llvm.lifetime.end.p0(ptr %p)
  %v = load i8, ptr %p
  ret i8 %v
}

define i8 @tgt() {
  unreachable
}

declare void @llvm.lifetime.start.p0(ptr)
declare void @llvm.lifetime.end.p0(ptr)
" := by
  llvm_disprove

end LeanNanoLlvm.Tests.Alive2Issues
