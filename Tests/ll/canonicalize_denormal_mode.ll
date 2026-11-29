; EXPECT_EXIT: 0
; EXPECT_OUT: OK: i32 3
;
; difftest (phase 2, B14): `llvm.canonicalize` flushes denormals as the function's denormal mode
; says (LangRef): the input by the input mode, the result by the output mode. It ignored the mode
; (14 Alive2-correct opt pairs refuted, e.g. 0275a01b0e7903f6). Not supported by the pinned llubi.

declare float @llvm.canonicalize.f32(float)

; preserve-sign input: the negative denormal becomes -0.0 (bits 0x80000000)
define i32 @flush_in() #0 {
  %c = call float @llvm.canonicalize.f32(float f0x807FFFFF)
  %b = bitcast float %c to i32
  %r = icmp eq i32 %b, -2147483648
  %z = zext i1 %r to i32
  ret i32 %z
}

; ieee (default): the denormal is kept
define i32 @keep() {
  %c = call float @llvm.canonicalize.f32(float f0x007FFFFF)
  %b = bitcast float %c to i32
  %r = icmp eq i32 %b, 8388607
  %z = zext i1 %r to i32
  ret i32 %z
}

; positive-zero for both: the denormal becomes +0.0
define i32 @flush_pz() #1 {
  %c = call float @llvm.canonicalize.f32(float f0x807FFFFF)
  %b = bitcast float %c to i32
  %r = icmp eq i32 %b, 0
  %z = zext i1 %r to i32
  ret i32 %z
}

define i32 @main() {
  %a = call i32 @flush_in()
  %b = call i32 @keep()
  %c = call i32 @flush_pz()
  %s = add i32 %a, %b
  %t = add i32 %s, %c
  ret i32 %t
}

attributes #0 = { denormal_fpenv(positivezero|preservesign) }
attributes #1 = { denormal_fpenv(positivezero) }
