; EXPECT_EXIT: 0
; EXPECT_OUT: OK: i32 7
;
; llvm.stackrestore frees the allocas made since the matching llvm.stacksave (LangRef); the
; allocas made before stay (not supported by the pinned llubi).

declare ptr @llvm.stacksave.p0()
declare void @llvm.stackrestore.p0(ptr)

define i32 @main() {
  %keep = alloca i32
  store i32 7, ptr %keep
  %sp = call ptr @llvm.stacksave.p0()
  %tmp = alloca i32
  store i32 1, ptr %tmp
  call void @llvm.stackrestore.p0(ptr %sp)
  %v = load i32, ptr %keep
  ret i32 %v
}
