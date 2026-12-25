; LangRef: the result is poison when the element count does not fit the result type.
; EXPECT_EXIT: 2
; EXPECT_ERR: resulted in poison return value
declare i2 @llvm.experimental.cttz.elts.i2.v4i8(<4 x i8>, i1 immarg)

define i32 @main() {
  %r = call i2 @llvm.experimental.cttz.elts.i2.v4i8(<4 x i8> <i8 0, i8 0, i8 0, i8 1>, i1 false)
  %z = zext i2 %r to i32
  ret i32 %z
}
