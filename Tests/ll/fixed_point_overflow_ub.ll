; EXPECT_EXIT: 1
; EXPECT_ERR: does not fit the fixed-point type
;
; A non-saturating fixed-point result out of range is UB (LangRef `llvm.umul.fix`): 15 * 2 = 30.

declare i4 @llvm.umul.fix.i4(i4, i4, i32)

define i32 @main() {
  %r = call i4 @llvm.umul.fix.i4(i4 15, i4 2, i32 0)
  %e = zext i4 %r to i32
  ret i32 %e
}
