; Alive2 issue #1396: A load outside an inrange subrange is accepted
; https://github.com/AliveToolkit/alive2/issues/1396
; load outside the inrange range of a constant GEP
; LangRef: loading outside the inrange range is UB; `llubi` does not model `inrange`
; (a TODO there) and neither do we (difftest/BUGS.md M6), so the load reads 'c' (99).
; EXPECT_EXIT: 0
; EXPECT_OUT: i32 99

@g = private constant [4 x i8] c"abcd"
define i32 @main() {
  %q = getelementptr i8, ptr getelementptr inrange(0, 1) ([4 x i8], ptr @g, i64 0, i64 0), i64 2
  %x = load i8, ptr %q
  %r = zext i8 %x to i32
  ret i32 %r
}
