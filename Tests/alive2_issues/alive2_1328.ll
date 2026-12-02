; Alive2 issue #1328: Alive fails to typecheck valid LLVM program with struct padding
; https://github.com/AliveToolkit/alive2/issues/1328
; insertvalue into a padded struct
; EXPECT_EXIT: 0
; EXPECT_OUT: i32 0

target datalayout = "e-m:e-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-f80:128-n8:16:32:64-S128"
target triple = "x86_64-unknown-linux-gnu"

define { i1, i64, i1, i64 } @f0() {
  %r0 = insertvalue { i1, i64, i1, i64 } poison, i64 0, 3
  ret { i1, i64, i1, i64 } %r0
}

define i32 @main() {
  %s = call { i1, i64, i1, i64 } @f0()
  %x = extractvalue { i1, i64, i1, i64 } %s, 3
  %r = trunc i64 %x to i32
  ret i32 %r
}
