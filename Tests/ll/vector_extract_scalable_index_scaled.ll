; LangRef: the index of a scalable subvector is scaled by vscale.
; EXPECT_EXIT: 0
; EXPECT_OUT: OK: i32 8
; ARGS: --vscale=4
declare <vscale x 4 x i32> @llvm.stepvector.nxv4i32()
declare <vscale x 2 x i32> @llvm.vector.extract.nxv2i32.nxv4i32(<vscale x 4 x i32>, i64 immarg)
define i32 @main() vscale_range(4,4) {
  %v = call <vscale x 4 x i32> @llvm.stepvector.nxv4i32()
  %sub = call <vscale x 2 x i32> @llvm.vector.extract.nxv2i32.nxv4i32(<vscale x 4 x i32> %v, i64 2)
  %r = extractelement <vscale x 2 x i32> %sub, i32 0
  ret i32 %r
}
