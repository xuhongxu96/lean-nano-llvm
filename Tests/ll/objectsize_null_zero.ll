; LangRef: null has size 0 unless null is unknown size.
; EXPECT_EXIT: 0
; EXPECT_OUT: OK: i32 0
; ARGS: --seed 0
declare i64 @llvm.objectsize.i64.p0(ptr, i1 immarg, i1 immarg, i1 immarg)

define i32 @main() {
  %n = call i64 @llvm.objectsize.i64.p0(ptr null, i1 false, i1 false, i1 false)
  %low = trunc i64 %n to i32
  ret i32 %low
}
