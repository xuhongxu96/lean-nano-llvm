; EXPECT_EXIT: 0
; EXPECT_OUT: OK: i32 4
;
; llvm.objectsize (not supported by the pinned llubi): the minimum form may return any size up to
; the bytes left in the object, the maximum form any size from it on (LangRef). Each check holds
; whatever the choice: 4 checks, each contributing 1.

declare i64 @llvm.objectsize.i64.p0(ptr, i1, i1, i1)

define i32 @main() {
  %p = alloca i32
  %min = call i64 @llvm.objectsize.i64.p0(ptr %p, i1 true, i1 false, i1 false)
  %c1 = icmp ule i64 %min, 4
  %end = getelementptr i8, ptr %p, i64 4
  %minEnd = call i64 @llvm.objectsize.i64.p0(ptr %end, i1 true, i1 false, i1 false)
  %c2 = icmp eq i64 %minEnd, 0
  %minNull = call i64 @llvm.objectsize.i64.p0(ptr null, i1 true, i1 false, i1 false)
  %c3 = icmp eq i64 %minNull, 0
  %max = call i64 @llvm.objectsize.i64.p0(ptr %p, i1 false, i1 false, i1 false)
  %c4 = icmp uge i64 %max, 4
  %a = zext i1 %c1 to i32
  %b = zext i1 %c2 to i32
  %c = zext i1 %c3 to i32
  %d = zext i1 %c4 to i32
  %s1 = add i32 %a, %b
  %s2 = add i32 %s1, %c
  %s3 = add i32 %s2, %d
  ret i32 %s3
}
