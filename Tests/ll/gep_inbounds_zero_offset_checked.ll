; LangRef: with a non-zero index the base of an inbounds GEP must be in bounds, even if the offset is 0.
; EXPECT_EXIT: 2
; EXPECT_ERR: resulted in poison return value
target datalayout = "e-p:64:64"

define i32 @main() {
  %a = alloca i8, align 1
  %bad = getelementptr i8, ptr %a, i64 2
  %p = getelementptr inbounds [0 x i8], ptr %bad, i64 1, i64 0
  %same = icmp eq ptr %p, %bad
  %r = zext i1 %same to i32
  ret i32 %r
}
