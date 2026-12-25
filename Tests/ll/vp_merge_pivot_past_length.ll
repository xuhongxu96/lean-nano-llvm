; LangRef: the pivot is an unsigned integer; a pivot past the length selects no extra lane.
; EXPECT_EXIT: 0
; EXPECT_OUT: OK: i32 11
declare <4 x i32> @llvm.vp.merge.v4i32(<4 x i1>, <4 x i32>, <4 x i32>, i32)

define i32 @main() {
  %r = call <4 x i32> @llvm.vp.merge.v4i32(
    <4 x i1> <i1 true, i1 true, i1 true, i1 true>,
    <4 x i32> <i32 11, i32 22, i32 33, i32 44>,
    <4 x i32> <i32 1, i32 2, i32 3, i32 4>,
    i32 5)
  %first = extractelement <4 x i32> %r, i32 0
  ret i32 %first
}
