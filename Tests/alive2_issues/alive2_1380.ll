; Alive2 issue #1380: Maximum objectsize is smaller than the actual object
; https://github.com/AliveToolkit/alive2/issues/1380
; maximum objectsize of a 16-byte alloca is >= 16
; EXPECT_EXIT: 0
; EXPECT_OUT: i32 0

declare i64 @llvm.objectsize.i64.p0(ptr, i1 immarg, i1 immarg, i1 immarg)
define i32 @main() {
  %p = alloca [16 x i8]
  %s = call i64 @llvm.objectsize.i64.p0(ptr %p, i1 false, i1 true, i1 false)
  %bad = icmp ult i64 %s, 16
  %r = zext i1 %bad to i32
  ret i32 %r
}
