; Alive2 issue #1391: Big-endian memory access returns the wrong byte
; https://github.com/AliveToolkit/alive2/issues/1391
; big-endian: first byte of 0x01020304 is 1
; EXPECT_EXIT: 0
; EXPECT_OUT: i32 1

target datalayout = "E-p:64:64"
define i32 @main() {
  %p = alloca i32, align 4
  store i32 16909060, ptr %p, align 4
  %x = load i8, ptr %p, align 1
  %r = zext i8 %x to i32
  ret i32 %r
}
