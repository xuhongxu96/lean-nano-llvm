; LangRef: a noreturn call that returns is immediate UB.
; EXPECT_EXIT: 1
; EXPECT_ERR: UB: Return from a noreturn call
declare i32 @llvm.bswap.i32(i32)

define i32 @main() {
  %x = call i32 @llvm.bswap.i32(i32 1) noreturn
  ret i32 %x
}
