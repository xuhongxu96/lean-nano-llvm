; LangRef: an nnan call that returns a NaN gives poison; a ppc_fp128 is a NaN when its high
; double is. Found by difftest/bin/langref.
; EXPECT_EXIT: 2
; EXPECT_ERR: resulted in poison return value
define ppc_fp128 @f(ppc_fp128 %x) {
  ret ppc_fp128 %x
}
define i1 @main() {
  %x = bitcast i128 9221120237041090560 to ppc_fp128
  %v = call nnan ppc_fp128 @f(ppc_fp128 %x)
  %r = fcmp uno ppc_fp128 %v, %v
  ret i1 %r
}
