; LangRef: pointer bits above the index width are unchanged.
; EXPECT_EXIT: 0
; EXPECT_OUT: OK: i32 1
target datalayout = "e-p:64:64-p1:64:64:64:32"

declare ptr addrspace(1) @llvm.ptrmask.p1.i32(ptr addrspace(1), i32)

define i32 @main() {
  %p = inttoptr i64 4294967296 to ptr addrspace(1)
  %masked = call ptr addrspace(1) @llvm.ptrmask.p1.i32(ptr addrspace(1) %p, i32 -1)
  %bits = ptrtoint ptr addrspace(1) %masked to i64
  %high = lshr i64 %bits, 32
  %r = trunc i64 %high to i32
  ret i32 %r
}
