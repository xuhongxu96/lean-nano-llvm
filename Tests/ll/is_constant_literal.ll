; LangRef: the result is true for a constant argument.
; OUTCOMES: OK: i32 1
declare i1 @llvm.is.constant.i32(i32)

define i32 @main() {
  %known = call i1 @llvm.is.constant.i32(i32 42)
  %r = zext i1 %known to i32
  ret i32 %r
}
