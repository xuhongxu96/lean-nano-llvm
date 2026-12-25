; LangRef: results are monotonically nonincreasing over a loop that consumes the count.
; OUTCOMES: OK: i32 0
declare i32 @llvm.experimental.get.vector.length.i32(i32, i32 immarg, i1 immarg)

define i32 @main() {
entry:
  br label %loop

loop:
  %cnt = phi i32 [9, %entry], [%next, %loop]
  %prev = phi i32 [4, %entry], [%len, %loop]
  %badprev = phi i1 [false, %entry], [%badnext, %loop]
  %len = call i32 @llvm.experimental.get.vector.length.i32(i32 %cnt, i32 4, i1 false)
  %bad = icmp ugt i32 %len, %prev
  %badnext = or i1 %badprev, %bad
  %next = sub i32 %cnt, %len
  %done = icmp eq i32 %next, 0
  br i1 %done, label %exit, label %loop

exit:
  %result = zext i1 %badnext to i32
  ret i32 %result
}
