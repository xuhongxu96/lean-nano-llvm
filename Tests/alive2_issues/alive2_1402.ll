; Alive2 issue #1402: Zero-length memcpy is incorrectly reported as undefined behavior
; https://github.com/AliveToolkit/alive2/issues/1402
; zero-length memcpy of poison pointers is a no-op
; EXPECT_EXIT: 0
; EXPECT_OUT: i32 0

declare void @llvm.memcpy.p0.p0.i64(ptr, ptr, i64, i1 immarg)
define i32 @main() {
  call void @llvm.memcpy.p0.p0.i64(ptr poison, ptr poison, i64 0, i1 false)
  ret i32 0
}
