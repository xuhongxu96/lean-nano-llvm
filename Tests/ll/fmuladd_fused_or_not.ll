; LangRef: fmuladd is fused or not, unspecified. (1 + 2^-12)^2 - (1 + 2^-11) is 2^-24 when fused
; and 0 when the product is rounded first.
; OUTCOMES: OK: i1 0 | OK: i1 1
declare float @llvm.fmuladd.f32(float, float, float)
define i1 @main() {
  %x = bitcast i32 1065355264 to float
  %z = bitcast i32 -1082126336 to float
  %v = call float @llvm.fmuladd.f32(float %x, float %x, float %z)
  %r = fcmp oeq float %v, 0.0
  ret i1 %r
}
