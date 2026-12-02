; EXPECT_EXIT: 1
; EXPECT_ERR: UB:
;
; An alloca made after a llvm.stacksave is freed by the matching llvm.stackrestore: using it after
; is UB.

declare ptr @llvm.stacksave.p0()
declare void @llvm.stackrestore.p0(ptr)

define i32 @main() {
  %sp = call ptr @llvm.stacksave.p0()
  %tmp = alloca i32
  store i32 1, ptr %tmp
  call void @llvm.stackrestore.p0(ptr %sp)
  %v = load i32, ptr %tmp
  ret i32 %v
}
