; EXPECT_EXIT: 1
; EXPECT_ERR: outside the function's vscale_range
;
; difftest (phase 2, B15): `vscale_range(min, max)` is an assumption of the function: running it
; on a machine whose vscale (here the default, 4) is outside the range is UB, observed when
; `llvm.vscale` is read. It was ignored (e.g. pair 3d9712f1b70b3ef1, `vscale_range(2,2)`, where
; `llvm.vscale` is folded to 2). The pinned llubi ignores the attribute.

declare i32 @llvm.vscale.i32()

define i32 @f() #0 {
  %v = call i32 @llvm.vscale.i32()
  ret i32 %v
}

define i32 @main() {
  %r = call i32 @f()
  ret i32 %r
}

attributes #0 = { vscale_range(2,2) }
