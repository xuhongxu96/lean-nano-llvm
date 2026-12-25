; LangRef: column pointers are computed like a GEP, in the index width.
; EXPECT_EXIT: 0
; EXPECT_OUT: OK: i32 42
target datalayout = "e-p:64:64:64:8"

@pad1 = global [123 x i8] zeroinitializer, align 1
@pad2 = global [123 x i8] zeroinitializer, align 1
@g = global [16 x i8] zeroinitializer, align 1

declare void @llvm.matrix.column.major.store.v2i8.i32(<2 x i8>, ptr, i32, i1, i32, i32)

define i32 @main() {
entry:
  %p = getelementptr i8, ptr @g, i64 2
  call void @llvm.matrix.column.major.store.v2i8.i32(<2 x i8> <i8 0, i8 42>, ptr %p, i32 254, i1 false, i32 1, i32 2)
  %q = getelementptr i8, ptr @g, i64 0
  %x = load i8, ptr %q, align 1
  %r = zext i8 %x to i32
  ret i32 %r
}
