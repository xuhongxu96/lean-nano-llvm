; EXPECT_EXIT: 0
; EXPECT_OUT: OK: i32 21257
;
; Fixed-point intrinsics, LangRef's examples (not supported by the pinned llubi). An inexact result
; is rounded up or down (unspecified: a choice; the default oracle rounds down); saturating forms
; clamp. Each result r is packed as (r + 8) into a base-16 digit of the returned value.

declare i4 @llvm.smul.fix.i4(i4, i4, i32)
declare i4 @llvm.umul.fix.i4(i4, i4, i32)
declare i4 @llvm.smul.fix.sat.i4(i4, i4, i32)
declare i4 @llvm.sdiv.fix.i4(i4, i4, i32)

define i32 @digit(i32 %acc, i4 %r) {
  %e = sext i4 %r to i32
  %d = add i32 %e, 8
  %s = mul i32 %acc, 16
  %t = add i32 %s, %d
  ret i32 %t
}

define i32 @main() {
  %a = call i4 @llvm.smul.fix.i4(i4 3, i4 -2, i32 1)      ; -3 (1.5 * -1 = -1.5)
  %b = call i4 @llvm.smul.fix.i4(i4 3, i4 -3, i32 1)      ; -5 (-2.25, rounded down)
  %c = call i4 @llvm.smul.fix.sat.i4(i4 -8, i4 5, i32 2)  ; -8 (saturated)
  %d = call i4 @llvm.sdiv.fix.i4(i4 3, i4 4, i32 1)       ; 1 (0.75, rounded down to 0.5)
  %s1 = call i32 @digit(i32 0, i4 %a)                     ; 5
  %s2 = call i32 @digit(i32 %s1, i4 %b)                   ; 5*16 + 3 = 83
  %s3 = call i32 @digit(i32 %s2, i4 %c)                   ; 83*16 + 0 = 1328
  %s4 = call i32 @digit(i32 %s3, i4 %d)                   ; 1328*16 + 9 = 21257
  ret i32 %s4
}
