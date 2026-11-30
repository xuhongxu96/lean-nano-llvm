; Alive2 issue #1381: Loop PHI swap produces an incorrect result
; https://github.com/AliveToolkit/alive2/issues/1381
; phis of a block are evaluated simultaneously
; EXPECT_EXIT: 0
; EXPECT_OUT: i32 1

define i32 @main() {
entry:
  br label %loop
loop:
  %a = phi i32 [1, %entry], [%b, %loop]
  %b = phi i32 [2, %entry], [%a, %loop]
  %i = phi i32 [0, %entry], [%n, %loop]
  %n = add i32 %i, 1
  %c = icmp ult i32 %n, 2
  br i1 %c, label %loop, label %exit
exit:
  %d = sub i32 %a, %b
  ret i32 %d
}
