; Alive2 issue #1395: GEP does not produce the required 32-bit index truncation result
; https://github.com/AliveToolkit/alive2/issues/1395
; GEP offset truncated to the 32-bit index width
; EXPECT_EXIT: 0
; EXPECT_OUT: i32 1

target datalayout = "e-p:64:64:64:32"
define i32 @main() {
  %p = inttoptr i64 1234 to ptr
  %q = getelementptr i8, ptr %p, i64 4294967296
  %c = icmp eq ptr %p, %q
  %r = zext i1 %c to i32
  ret i32 %r
}
