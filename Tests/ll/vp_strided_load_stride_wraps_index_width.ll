; LangRef: the stride is applied in the index width of the address space.
; EXPECT_EXIT: 0
; EXPECT_OUT: OK: i32 42
target datalayout = "e-p:64:64-p1:64:64:64:8"

@g = addrspace(1) global i8 42, align 1

declare <2 x i8> @llvm.experimental.vp.strided.load.v2i8.p1.i64(ptr addrspace(1), i64, <2 x i1>, i32)

define i32 @main() {
entry:
  %v = call <2 x i8> @llvm.experimental.vp.strided.load.v2i8.p1.i64(ptr addrspace(1) @g, i64 256, <2 x i1> <i1 true, i1 true>, i32 2)
  %x = extractelement <2 x i8> %v, i32 1
  %r = zext i8 %x to i32
  ret i32 %r
}
