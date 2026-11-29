; EXPECT_EXIT: 1
; EXPECT_ERR: is not the dynamic rounding mode
;
; A constrained intrinsic's static rounding mode must be the dynamic one (round to nearest here):
; "a specific non-dynamic rounding mode which does not match the actual rounding mode at runtime
; results in undefined behavior" (LangRef).

declare double @llvm.experimental.constrained.fadd.f64(double, double, metadata, metadata)

define i32 @main() strictfp {
  %a = call double @llvm.experimental.constrained.fadd.f64(double 1.0, double 2.0, metadata !"round.towardzero", metadata !"fpexcept.ignore") strictfp
  %b = fptosi double %a to i32
  ret i32 %b
}
