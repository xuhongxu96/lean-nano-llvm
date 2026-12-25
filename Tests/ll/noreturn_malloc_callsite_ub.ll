; LangRef: a noreturn call that returns is immediate UB.
; EXPECT_EXIT: 1
; EXPECT_ERR: UB: Return from a noreturn call
declare ptr @malloc(i64)

define i32 @main() {
  %p = call ptr @malloc(i64 1) noreturn
  ret i32 42
}
