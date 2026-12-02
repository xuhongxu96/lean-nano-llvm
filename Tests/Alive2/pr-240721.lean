import LeanNanoLlvm.Tactic.Refine
import LeanNanoLlvm.AST.Syntax

/-!
# LLVM PR #240721: `[InstCombine] fold sext(x) - sext(x +nsw C) to -sext(C)`
https://github.com/llvm/llvm-project/pull/240721
Alive2: https://alive2.llvm.org/ce/z/8KSNP3
-/

namespace LeanNanoLlvm.Tests.Alive2

open LeanNanoLlvm Semantics Refinement
open scoped LeanNanoLlvm.AST.Syntax

theorem pr_240721 :
    [llvm-definition|
      define i64 @f(i32 %x, i32 %C) {
      entry:
        %ext = sext i32 %x to i64
        %plus = add nsw i32 %x, %C
        %extplus = sext i32 %plus to i64
        %s0 = sub nsw i64 %ext, %extplus
        ret i64 %s0
      }
    ] ⊒ [llvm-definition|
      define i64 @f(i32 %x, i32 %C) {
      entry:
        %ext = sext i32 %C to i64
        %negext = sub i64 0, %ext
        ret i64 %negext
      }
    ] := by
  llvm_refine
  have hx := arg0.le_toInt; have hx2 := arg0.toInt_lt
  have hc := arg1.le_toInt; have hc2 := arg1.toInt_lt
  apply BitVec.eq_of_toInt_eq
  simp [BitVec.saddOverflow] at h
  simp only [BitVec.toInt_sub, BitVec.toInt_signExtend, BitVec.toInt_add, BitVec.toInt_neg,
    show min 64 32 = 32 from rfl]
  have hb0 : arg0.toInt.bmod (2 ^ 32) = arg0.toInt := Int.bmod_eq_of_le (by omega) (by omega)
  have hb1 : arg1.toInt.bmod (2 ^ 32) = arg1.toInt := Int.bmod_eq_of_le (by omega) (by omega)
  have hb2 : (arg0.toInt + arg1.toInt).bmod (2 ^ 32) = arg0.toInt + arg1.toInt :=
    Int.bmod_eq_of_le (by omega) (by omega)
  rw [hb0, hb1, hb2, hb2]
  congr 1
  omega

end LeanNanoLlvm.Tests.Alive2
