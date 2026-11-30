; Alive2 issue #1403: A valid null value fails dereferenceable_or_null metadata
; https://github.com/AliveToolkit/alive2/issues/1403
; null satisfies dereferenceable_or_null
; EXPECT_EXIT: 0
; EXPECT_OUT: i32 0

@p = private constant ptr null
define i32 @main() {
  %v = load ptr, ptr @p, !dereferenceable_or_null !0
  ret i32 0
}
!0 = !{i64 4}
