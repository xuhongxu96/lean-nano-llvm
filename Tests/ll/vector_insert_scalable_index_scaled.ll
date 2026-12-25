; LangRef: the index of a scalable subvector is scaled by vscale.
; EXPECT_EXIT: 0
; EXPECT_OUT: OK: i32 0
; ARGS: --vscale=4
declare <vscale x 2 x i32> @llvm.stepvector.nxv2i32()
declare <vscale x 4 x i32> @llvm.vector.insert.nxv4i32.nxv2i32(<vscale x 4 x i32>, <vscale x 2 x i32>, i64 immarg)
define i32 @main() vscale_range(4,4) {
  %v = call <vscale x 2 x i32> @llvm.stepvector.nxv2i32()
  %out = call <vscale x 4 x i32> @llvm.vector.insert.nxv4i32.nxv2i32(<vscale x 4 x i32> zeroinitializer, <vscale x 2 x i32> %v, i64 2)
  %r = extractelement <vscale x 4 x i32> %out, i32 3
  ret i32 %r
}
