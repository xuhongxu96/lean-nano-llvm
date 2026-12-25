; LangRef: minnum(NaN, 1.0) = 1.0, in the double-double format too.
; EXPECT_EXIT: 0
; EXPECT_OUT: OK: i1 1
declare ppc_fp128 @llvm.minnum.ppcf128(ppc_fp128, ppc_fp128)
define i1 @main() {
  %x = bitcast i128 9221120237041090560 to ppc_fp128
  %one = fpext double 1.0 to ppc_fp128
  %m = call ppc_fp128 @llvm.minnum.ppcf128(ppc_fp128 %x, ppc_fp128 %one)
  %r = fcmp oeq ppc_fp128 %m, %one
  ret i1 %r
}
