; Alive2 issue #1201: bug in minnum and maxnum
; https://github.com/AliveToolkit/alive2/issues/1201
; maxnum(+0, -0) = +0 (-0 < +0)
; EXPECT_EXIT: 0
; EXPECT_OUT: float 0x00000000

declare float @llvm.min.f32(float, float)
declare float @llvm.max.f32(float, float)

declare float @llvm.minnum.f32(float, float)
declare float @llvm.maxnum.f32(float, float)

declare float @llvm.minimum.f32(float, float)
declare float @llvm.maximum.f32(float, float)

declare float @llvm.minimumnum.f32(float, float)
declare float @llvm.maximumnum.f32(float, float)

define float @main() {
  %2 = call float @llvm.maxnum.f32(float 0x0000000000000000, float 0x8000000000000000)
  ret float %2
}
