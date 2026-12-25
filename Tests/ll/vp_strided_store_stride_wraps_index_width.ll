; LangRef: the stride is applied in the index width of the address space.
; EXPECT_EXIT: 0
; EXPECT_OUT: OK: i32 42
target datalayout = "e-p:64:64-p1:64:64:64:8"

@g = addrspace(1) global i8 0, align 1

declare void @llvm.experimental.vp.strided.store.v2i8.p1.i64(<2 x i8>, ptr addrspace(1), i64, <2 x i1>, i32)

define i32 @main() {
entry:
  call void @llvm.experimental.vp.strided.store.v2i8.p1.i64(<2 x i8> <i8 0, i8 42>, ptr addrspace(1) @g, i64 256, <2 x i1> <i1 false, i1 true>, i32 2)
  %x = load i8, ptr addrspace(1) @g, align 1
  %r = zext i8 %x to i32
  ret i32 %r
}
