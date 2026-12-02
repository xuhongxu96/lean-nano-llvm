; EXPECT_EXIT: 0
; EXPECT_OUT: OK: i32 4095
;
; libm intrinsics are correctly rounded (the exact value rounded to nearest, ties to even);
; each check contributes one bit. Expected bit patterns: the correctly rounded doubles.

declare double @llvm.sin.f64(double)
declare double @llvm.exp.f64(double)
declare double @llvm.log.f64(double)
declare double @llvm.pow.f64(double, double)
declare double @llvm.atan2.f64(double, double)
declare float @llvm.exp2.f32(float)
declare double @llvm.log10.f64(double)
declare <2 x double> @llvm.cos.v2f64(<2 x double>)
declare double @llvm.powi.f64.i32(double, i32)
declare { double, double } @llvm.modf.f64(double)
declare i64 @llvm.lround.i64.f64(double)
declare { float, float } @llvm.sincos.f32(float)

define i32 @bit(i1 %c, i32 %k) {
  %z = zext i1 %c to i32
  %s = shl i32 %z, %k
  ret i32 %s
}

define i32 @main() {
  ; sin(1) = 0x3FEAED548F090CEE
  %a = call double @llvm.sin.f64(double 1.0)
  %ab = bitcast double %a to i64
  %c0 = icmp eq i64 %ab, u0x3FEAED548F090CEE
  ; exp(1) = 0x4005BF0A8B145769
  %b = call double @llvm.exp.f64(double 1.0)
  %bb = bitcast double %b to i64
  %c1 = icmp eq i64 %bb, u0x4005BF0A8B145769
  ; log(2) = 0x3FE62E42FEFA39EF
  %c = call double @llvm.log.f64(double 2.0)
  %cb = bitcast double %c to i64
  %c2 = icmp eq i64 %cb, u0x3FE62E42FEFA39EF
  ; pow(2, 0.5) = sqrt 2 = 0x3FF6A09E667F3BCD; pow(3, 2) = 9 exactly
  %d = call double @llvm.pow.f64(double 2.0, double 0.5)
  %db = bitcast double %d to i64
  %c3 = icmp eq i64 %db, u0x3FF6A09E667F3BCD
  %e = call double @llvm.pow.f64(double 3.0, double 2.0)
  %c4 = fcmp oeq double %e, 9.0
  ; atan2(1, -1) = 3π/4 = 0x4002D97C7F3321D2
  %f = call double @llvm.atan2.f64(double 1.0, double -1.0)
  %fb = bitcast double %f to i64
  %c5 = icmp eq i64 %fb, u0x4002D97C7F3321D2
  ; exp2(10) = 1024 exactly; log10(1000) = 3 exactly
  %g = call float @llvm.exp2.f32(float 10.0)
  %c6 = fcmp oeq float %g, 1024.0
  %h = call double @llvm.log10.f64(double 1000.0)
  %c7 = fcmp oeq double %h, 3.0
  ; cos <0, π> = <1, -1> (cos of the double nearest π rounds to -1)
  %v = call <2 x double> @llvm.cos.v2f64(<2 x double> <double 0.0, double 0x400921FB54442D18>)
  %v0 = extractelement <2 x double> %v, i32 0
  %v1 = extractelement <2 x double> %v, i32 1
  %c8a = fcmp oeq double %v0, 1.0
  %c8b = fcmp oeq double %v1, -1.0
  %c8 = and i1 %c8a, %c8b
  ; powi(2, -3) = 0.125 exactly (both evaluations agree)
  %p = call double @llvm.powi.f64.i32(double 2.0, i32 -3)
  %c9 = fcmp oeq double %p, 0.125
  ; modf(-2.75) = {-0.75, -2}; lround(2.5) = 3 (ties away from zero)
  %m = call { double, double } @llvm.modf.f64(double -2.75)
  %mf = extractvalue { double, double } %m, 0
  %mi = extractvalue { double, double } %m, 1
  %c10a = fcmp oeq double %mf, -0.75
  %c10b = fcmp oeq double %mi, -2.0
  %c10c = and i1 %c10a, %c10b
  %l = call i64 @llvm.lround.i64.f64(double 2.5)
  %c10d = icmp eq i64 %l, 3
  %c10 = and i1 %c10c, %c10d
  ; sincos(0) = {0, 1}
  %sc = call { float, float } @llvm.sincos.f32(float 0.0)
  %s0 = extractvalue { float, float } %sc, 0
  %s1 = extractvalue { float, float } %sc, 1
  %c11a = fcmp oeq float %s0, 0.0
  %c11b = fcmp oeq float %s1, 1.0
  %c11 = and i1 %c11a, %c11b
  %r0 = call i32 @bit(i1 %c0, i32 0)
  %r1 = call i32 @bit(i1 %c1, i32 1)
  %r2 = call i32 @bit(i1 %c2, i32 2)
  %r3 = call i32 @bit(i1 %c3, i32 3)
  %r4 = call i32 @bit(i1 %c4, i32 4)
  %r5 = call i32 @bit(i1 %c5, i32 5)
  %r6 = call i32 @bit(i1 %c6, i32 6)
  %r7 = call i32 @bit(i1 %c7, i32 7)
  %r8 = call i32 @bit(i1 %c8, i32 8)
  %r9 = call i32 @bit(i1 %c9, i32 9)
  %r10 = call i32 @bit(i1 %c10, i32 10)
  %r11 = call i32 @bit(i1 %c11, i32 11)
  %t1 = or i32 %r0, %r1
  %t2 = or i32 %t1, %r2
  %t3 = or i32 %t2, %r3
  %t4 = or i32 %t3, %r4
  %t5 = or i32 %t4, %r5
  %t6 = or i32 %t5, %r6
  %t7 = or i32 %t6, %r7
  %t8 = or i32 %t7, %r8
  %t9 = or i32 %t8, %r9
  %t10 = or i32 %t9, %r10
  %t11 = or i32 %t10, %r11
  ret i32 %t11
}
