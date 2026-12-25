; LangRef: a ppc_fp128 is the sum of two doubles, so ceil(2^60 + 0.5) = 2^60 + 1.
; EXPECT_EXIT: 0
; EXPECT_OUT: OK: i1 1
declare ppc_fp128 @llvm.ceil.ppcf128(ppc_fp128)
define i1 @main() {
  %x = bitcast i128 84904438230761501386608074371849256960 to ppc_fp128
  %y = bitcast i128 84987514980498058628664562313116778496 to ppc_fp128
  %c = call ppc_fp128 @llvm.ceil.ppcf128(ppc_fp128 %x)
  %r = fcmp oeq ppc_fp128 %c, %y
  ret i1 %r
}
