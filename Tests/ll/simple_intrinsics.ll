; EXPECT_EXIT: 0
; EXPECT_OUT: OK: i32 42
;
; Intrinsics without effect on the semantics (not supported by the pinned llubi): llvm.sideeffect
; and llvm.invariant.end do nothing, llvm.annotation, llvm.launder.invariant.group,
; llvm.strip.invariant.group and llvm.threadlocal.address return their first argument,
; llvm.invariant.start returns a descriptor, llvm.is.constant may answer either way (a choice).

declare void @llvm.sideeffect()
declare i32 @llvm.annotation.i32.p0(i32, ptr, ptr, i32)
declare ptr @llvm.launder.invariant.group.p0(ptr)
declare ptr @llvm.strip.invariant.group.p0(ptr)
declare ptr @llvm.threadlocal.address.p0(ptr)
declare ptr @llvm.invariant.start.p0(i64, ptr)
declare void @llvm.invariant.end.p0(ptr, i64, ptr)
declare i1 @llvm.is.constant.i32(i32)

define i32 @main() {
  %p = alloca i32
  store i32 40, ptr %p
  call void @llvm.sideeffect()
  %inv = call ptr @llvm.invariant.start.p0(i64 4, ptr %p)
  %q = call ptr @llvm.launder.invariant.group.p0(ptr %p)
  %r = call ptr @llvm.strip.invariant.group.p0(ptr %q)
  %t = call ptr @llvm.threadlocal.address.p0(ptr %r)
  %v = load i32, ptr %t
  call void @llvm.invariant.end.p0(ptr %inv, i64 4, ptr %p)
  %a = call i32 @llvm.annotation.i32.p0(i32 %v, ptr null, ptr null, i32 0)
  %c = call i1 @llvm.is.constant.i32(i32 %a)
  %ci = zext i1 %c to i32
  ; is.constant may be 0 or 1: add 2 either way
  %two = select i1 %c, i32 2, i32 2
  %s = add i32 %a, %two
  %u = mul i32 %ci, 0
  %w = add i32 %s, %u
  ret i32 %w
}
