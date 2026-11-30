; Alive2 issue #1374: Conditional branch returns an impossible value
; https://github.com/AliveToolkit/alive2/issues/1374
; frozen branch condition used consistently
; ARGS: --deterministic
; EXPECT_EXIT: 0
; EXPECT_OUT: i32 8

define i32 @main() {
entry:
  %c = freeze i1 poison
  br i1 %c, label %yes, label %no
yes:
  %v = select i1 %c, i32 7, i32 99
  ret i32 %v
no:
  ret i32 8
}
