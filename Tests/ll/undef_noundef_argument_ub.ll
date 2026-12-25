; LangRef: passing undef to a noundef parameter is UB.
; OUTCOMES: UB
; ARGS: --undef
define i32 @f(i32 noundef %x) {
  ret i32 0
}
define i32 @main() {
  %r = call i32 @f(i32 undef)
  ret i32 %r
}
