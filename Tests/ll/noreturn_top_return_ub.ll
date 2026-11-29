; EXPECT_EXIT: 1
; EXPECT_ERR: UB:
;
; difftest (phase 2, B16): returning from a `noreturn` function is UB (LangRef), also from the
; function a run starts in. It was UB only when returning to a caller (Alive2 test
; 4481e8dd0f7f28ee: `ret void` in a noreturn @src is refined by `unreachable`).

define i32 @main() noreturn {
  ret i32 0
}
