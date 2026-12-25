; LangRef: with reassoc the order of the reduction is unspecified, so
; ((2^60 + 1) - 2^60) + 1 = 1, (2^60 - 2^60) + (1 + 1) = 2 and
; (2^60 + 1) + (-2^60 + 1) = 0 are all allowed (1 is lost next to 2^60).
; OUTCOMES: OK: i32 0 | OK: i32 1 | OK: i32 2
; SEEDS: 32
declare float @llvm.vector.reduce.fadd.v4f32(float, <4 x float>)

define i32 @main() {
  %v = bitcast <4 x i32> <i32 1621981420, i32 1065353216,
                           i32 3769465068, i32 1065353216> to <4 x float>
  %sum = call reassoc float @llvm.vector.reduce.fadd.v4f32(float -0.0, <4 x float> %v)
  %r = fptosi float %sum to i32
  ret i32 %r
}
