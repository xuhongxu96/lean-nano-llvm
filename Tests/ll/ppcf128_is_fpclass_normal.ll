; LangRef: 1.0 is a normal ppc_fp128.
; EXPECT_EXIT: 0
; EXPECT_OUT: OK: i32 1
declare i1 @llvm.is.fpclass.ppcf128(ppc_fp128, i32 immarg)

define i32 @main() {
  %v = fpext double 1.0 to ppc_fp128
  %is_normal = call i1 @llvm.is.fpclass.ppcf128(ppc_fp128 %v, i32 256)
  %result = zext i1 %is_normal to i32
  ret i32 %result
}
