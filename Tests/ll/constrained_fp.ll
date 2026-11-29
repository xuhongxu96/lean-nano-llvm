; EXPECT_EXIT: 0
; EXPECT_OUT: OK: i32 63
;
; Constrained FP intrinsics compute their operation in the dynamic rounding mode (round to
; nearest here); the exception behaviour does not change the value. Each check is one bit.

declare double @llvm.experimental.constrained.fadd.f64(double, double, metadata, metadata)
declare double @llvm.experimental.constrained.fdiv.f64(double, double, metadata, metadata)
declare i1 @llvm.experimental.constrained.fcmp.f64(double, double, metadata, metadata)
declare double @llvm.experimental.constrained.sitofp.f64.i32(i32, metadata, metadata)
declare i32 @llvm.experimental.constrained.fptosi.i32.f64(double, metadata)
declare double @llvm.experimental.constrained.sin.f64(double, metadata, metadata)
declare double @llvm.experimental.constrained.floor.f64(double, metadata)

define i32 @bit(i1 %c, i32 %k) {
  %z = zext i1 %c to i32
  %s = shl i32 %z, %k
  ret i32 %s
}

define i32 @main() strictfp {
  %a = call double @llvm.experimental.constrained.fadd.f64(double 0.1, double 0.2, metadata !"round.dynamic", metadata !"fpexcept.strict") strictfp
  %c0 = fcmp oeq double %a, 0x3FD3333333333334
  %d = call double @llvm.experimental.constrained.fdiv.f64(double 1.0, double 3.0, metadata !"round.tonearest", metadata !"fpexcept.ignore") strictfp
  %c1 = fcmp oeq double %d, 0x3FD5555555555555
  %c2 = call i1 @llvm.experimental.constrained.fcmp.f64(double 1.0, double 2.0, metadata !"olt", metadata !"fpexcept.strict") strictfp
  %i = call double @llvm.experimental.constrained.sitofp.f64.i32(i32 -7, metadata !"round.dynamic", metadata !"fpexcept.strict") strictfp
  %c3 = fcmp oeq double %i, -7.0
  %t = call i32 @llvm.experimental.constrained.fptosi.i32.f64(double -2.75, metadata !"fpexcept.strict") strictfp
  %c4 = icmp eq i32 %t, -2
  %s = call double @llvm.experimental.constrained.sin.f64(double 1.0, metadata !"round.dynamic", metadata !"fpexcept.maytrap") strictfp
  %f = call double @llvm.experimental.constrained.floor.f64(double -0.5, metadata !"fpexcept.strict") strictfp
  %sb = bitcast double %s to i64
  %c5a = icmp eq i64 %sb, u0x3FEAED548F090CEE
  %c5b = fcmp oeq double %f, -1.0
  %c5 = and i1 %c5a, %c5b
  %r0 = call i32 @bit(i1 %c0, i32 0)
  %r1 = call i32 @bit(i1 %c1, i32 1)
  %r2 = call i32 @bit(i1 %c2, i32 2)
  %r3 = call i32 @bit(i1 %c3, i32 3)
  %r4 = call i32 @bit(i1 %c4, i32 4)
  %r5 = call i32 @bit(i1 %c5, i32 5)
  %t1 = or i32 %r0, %r1
  %t2 = or i32 %t1, %r2
  %t3 = or i32 %t2, %r3
  %t4 = or i32 %t3, %r4
  %t5 = or i32 %t4, %r5
  ret i32 %t5
}
