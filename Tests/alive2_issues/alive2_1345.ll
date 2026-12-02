; Alive2 issue #1345: alive-exec returns poison for load from freshly calloc-ed memory
; https://github.com/AliveToolkit/alive2/issues/1345
; calloc memory is zero
; EXPECT_EXIT: 0
; EXPECT_OUT: i32 0

declare ptr @calloc(i64, i64)

define i32 @main() {
  %p = call ptr @calloc(i64 1, i64 8)
  %v = load i32, ptr %p
  ret i32 %v
}
