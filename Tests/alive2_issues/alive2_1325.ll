; Alive2 issue #1325: alive-exec crashes with an assertion failure on a valid LLVM IR program
; https://github.com/AliveToolkit/alive2/issues/1325
; globals initialized from other globals; aggregate load
; EXPECT_EXIT: 0
; EXPECT_OUT: i32 0

target datalayout = "e-p:64:64:64-i32:32:32"

@value = global i32 41
@value_ptr = global ptr @value
@aggregate = global { i32, [2 x i8] } { i32 7, [2 x i8] c"hi" }

define i32 @main() {
  %initial = load i32, ptr @value
  store i32 42, ptr @value
  %ptr = load ptr, ptr @value_ptr
  %updated = load i32, ptr %ptr
  %aggregate_value = load { i32, [2 x i8] }, ptr @aggregate
  ret i32 0
}
