; LangRef: a value of an excluded class is poison.
; EXPECT_EXIT: 2
; EXPECT_ERR: resulted in poison return value
declare i1 @llvm.is.fpclass.ppcf128(ppc_fp128, i32 immarg)

define nofpclass(256) ppc_fp128 @f() {
  %v = fpext double 1.0 to ppc_fp128
  ret ppc_fp128 %v
}

define i32 @main() {
  %v = call ppc_fp128 @f()
  %is_normal = call i1 @llvm.is.fpclass.ppcf128(ppc_fp128 %v, i32 256)
  %result = zext i1 %is_normal to i32
  ret i32 %result
}
