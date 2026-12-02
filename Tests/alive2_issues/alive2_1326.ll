; Alive2 issue #1326: Alive fails to typecheck valid LLVM program
; https://github.com/AliveToolkit/alive2/issues/1326
; struct of large vectors
; EXPECT_EXIT: 0
; EXPECT_OUT: i32 0

target datalayout = "e-m:e-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-f80:128-n8:16:32:64-S128"
target triple = "x86_64-unknown-linux-gnu"

define { <64 x i64>, <32 x i32>, i1, <16 x i32> } @do_stuff() {
  ret { <64 x i64>, <32 x i32>, i1, <16 x i32> } zeroinitializer
}

define i32 @main() {
  %s = call { <64 x i64>, <32 x i32>, i1, <16 x i32> } @do_stuff()
  %v = extractvalue { <64 x i64>, <32 x i32>, i1, <16 x i32> } %s, 3
  %x = extractelement <16 x i32> %v, i32 15
  ret i32 %x
}
