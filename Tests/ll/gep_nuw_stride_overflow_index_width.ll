; LangRef: with nuw, truncating the type size to the index type must preserve its value.
; EXPECT_EXIT: 2
; EXPECT_ERR: resulted in poison return value
target datalayout = "e-p:64:64:64:8"

define i32 @main() {
  %a = inttoptr i64 1000 to ptr
  %p = getelementptr nuw [257 x i8], ptr %a, i8 1
  %ai = ptrtoint ptr %a to i64
  %pi = ptrtoint ptr %p to i64
  %d = sub i64 %pi, %ai
  %r = trunc i64 %d to i32
  ret i32 %r
}
