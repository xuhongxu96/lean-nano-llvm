; EXPECT_EXIT: 0
; EXPECT_OUT: OK: i32 86
;
; llvm.frexp (scalar and vector), llvm.ptrmask and llvm.fake.use (unsupported by the pinned llubi,
; so no LLUBI expectations).

declare { float, i32 } @llvm.frexp.f32.i32(float)
declare { <2 x float>, <2 x i32> } @llvm.frexp.v2f32.v2i32(<2 x float>)
declare ptr @llvm.ptrmask.p0.i64(ptr, i64)
declare void @llvm.fake.use(...)

define i32 @main() {
entry:
  ; 12.0 = 0.75 * 2^4
  %fr = call { float, i32 } @llvm.frexp.f32.i32(float 12.0)
  %m = extractvalue { float, i32 } %fr, 0
  %e = extractvalue { float, i32 } %fr, 1
  %m100 = fmul float %m, 100.0
  %mi = fptosi float %m100 to i32
  %a = add i32 %mi, %e                       ; 75 + 4 = 79
  ; -0.0: exponent 0
  %fz = call { float, i32 } @llvm.frexp.f32.i32(float -0.0)
  %ez = extractvalue { float, i32 } %fz, 1
  %b = add i32 %a, %ez                       ; 79
  ; <1.0, 3.0> = <0.5 * 2^1, 0.75 * 2^2>
  %fv = call { <2 x float>, <2 x i32> } @llvm.frexp.v2f32.v2i32(<2 x float> <float 1.0, float 3.0>)
  %ev = extractvalue { <2 x float>, <2 x i32> } %fv, 1
  %e0 = extractelement <2 x i32> %ev, i32 0
  %e1 = extractelement <2 x i32> %ev, i32 1
  %c0 = add i32 %b, %e0
  %c = add i32 %c0, %e1                      ; 79 + 1 + 2 = 82
  ; ptrmask clears the low bits of an address inside a 16-aligned object
  %p = alloca [32 x i8], align 16
  %p3 = getelementptr i8, ptr %p, i64 3
  %q = call ptr @llvm.ptrmask.p0.i64(ptr %p3, i64 -16)
  %same = icmp eq ptr %q, %p
  %s = zext i1 %same to i32
  %d = add i32 %c, %s                        ; 83
  ; the masked pointer keeps its provenance: storing through it writes the object
  store i8 3, ptr %q
  %v = load i8, ptr %p
  %vi = zext i8 %v to i32
  %r = add i32 %d, %vi                       ; 86
  call void (...) @llvm.fake.use(i32 %r)
  ret i32 %r
}
