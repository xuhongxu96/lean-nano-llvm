; LangRef: lanes with equal addresses update one bucket, whatever their provenance.
; EXPECT_EXIT: 0
; EXPECT_OUT: OK: i32 7
declare void @llvm.experimental.vector.histogram.add.v2p0.i32(<2 x ptr>, i32, <2 x i1>)

define i32 @main() {
  %p = alloca i32, align 4
  store i32 5, ptr %p, align 4
  %addr = ptrtoint ptr %p to i64
  %q = inttoptr i64 %addr to ptr
  %v0 = insertelement <2 x ptr> poison, ptr %p, i32 0
  %v1 = insertelement <2 x ptr> %v0, ptr %q, i32 1
  call void @llvm.experimental.vector.histogram.add.v2p0.i32(<2 x ptr> %v1, i32 1, <2 x i1> <i1 true, i1 true>)
  %result = load volatile i32, ptr %p, align 4
  ret i32 %result
}
