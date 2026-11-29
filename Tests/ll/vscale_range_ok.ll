; EXPECT_EXIT: 0
; EXPECT_OUT: OK: i32 4
;
; difftest (phase 2, B15): within the range, `llvm.vscale` is the machine's vscale (4).

declare i32 @llvm.vscale.i32()

define i32 @main() vscale_range(1,16) {
  %v = call i32 @llvm.vscale.i32()
  ret i32 %v
}
