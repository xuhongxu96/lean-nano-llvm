; EXPECT_EXIT: 1
; EXPECT_ERR: Division by zero
;
; Fixed-point division by zero is UB (LangRef `llvm.udiv.fix.sat`).

declare i4 @llvm.udiv.fix.sat.i4(i4, i4, i32)

define i32 @main() {
  %r = call i4 @llvm.udiv.fix.sat.i4(i4 3, i4 0, i32 1)
  %e = zext i4 %r to i32
  ret i32 %e
}
