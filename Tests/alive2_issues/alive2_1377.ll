; Alive2 issue #1377: Returning poison from a noundef function is accepted
; https://github.com/AliveToolkit/alive2/issues/1377
; returning poison from a noundef function
; EXPECT_EXIT: 1
; EXPECT_ERR: UB:

define noundef i32 @main() {
  ret i32 poison
}
