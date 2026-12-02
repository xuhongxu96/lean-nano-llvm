import LeanNanoLlvm.Tactic.Refine
import LeanNanoLlvm.AST.Syntax
import Tests.Rewrites.Common

namespace LeanNanoLlvm.Tests.Alive2

open LeanNanoLlvm Semantics Refinement
open LeanNanoLlvm.Tests.Rewrites
open scoped LeanNanoLlvm.AST.Syntax
/-!
# LLVM Issue #238952: `[InstCombine] Missed unsigned division elimination for a zero-extended divisor`
https://github.com/llvm/llvm-project/issues/238952
Alive2: https://alive2.llvm.org/ce/z/vdnMOu
-/



theorem issue_238952 :
    [llvm-definition|
      define i1 @f(i32 %a, i16 %y) {
      entry:
        %b = zext i16 %y to i32
        %d = udiv i32 %a, %b
        %c = icmp ugt i32 %d, 1
        ret i1 %c
      }
    ] ⊒ [llvm-definition|
      define i1 @f(i32 %a, i16 %y) {
      entry:
        %b = zext i16 %y to i32
        %t = shl i32 %b, 1
        %c = icmp uge i32 %a, %t
        ret i1 %c
      }
    ] := by
  llvm_refine
  have hy0 : 0 < arg1.toNat := by
    have : arg1.toNat ≠ 0 := by
      intro h0; apply h_ite_sym; apply BitVec.eq_of_toNat_eq; simp [h0]
    omega
  have hylt := arg1.isLt
  simp only [BitVec.lt_def, BitVec.le_def, BitVec.toNat_udiv, BitVec.toNat_shiftLeft,
    BitVec.toNat_setWidth, BitVec.toNat_ofNat]
  rw [Nat.mod_eq_of_lt (by omega : arg1.toNat < 2 ^ 32),
      Nat.shiftLeft_eq,
      Nat.mod_eq_of_lt (by omega : arg1.toNat * 2 ^ 1 < 2 ^ 32)]
  rw [Nat.lt_div_iff_mul_lt hy0]; omega

-- LLVM Issue #239497: `[ConstraintElimination] Missing relational proofs across signed and unsigned comparisons`
-- https://github.com/llvm/llvm-project/issues/239497



theorem issue_239497 :
    [llvm-definition|
      define i1 @f(i32 %x, i32 %y) {
      entry:
        %u0 = icmp ult i32 %x, %y
        %xpos = icmp slt i32 0, %x
        %xy = and i1 %u0, %xpos
        %ypos = icmp slt i32 0, %y
        %guard = and i1 %xy, %ypos
        br i1 %guard, label %if_then, label %if_else
      if_then:
        %s0 = icmp slt i32 %x, %y
        ret i1 %s0
      if_else:
        ret i1 true
      }
    ] ⊒ [llvm-definition|
      define i1 @f(i32 %x, i32 %y) {
      entry:
        ret i1 true
      }
    ] := by llvm_refine

/-!
# LLVM Issue #240711: `Missed optimization about difference between sext(x) and sext(x + C)`
https://github.com/llvm/llvm-project/issues/240711
Alive2: https://alive2.llvm.org/ce/z/DnQuNQ
-/



theorem issue_240711 :
    [llvm-definition|
      define i64 @f(i32 %x) {
      entry:
        %ext = sext i32 %x to i64
        %plus = add nsw i32 %x, 1
        %extplus = sext i32 %plus to i64
        %s0 = sub nsw i64 %ext, %extplus
        ret i64 %s0
      }
    ] ⊒ [llvm-definition|
      define i64 @f(i32 %x) {
      entry:
        ret i64 -1
      }
    ] := by
  llvm_refine
  have hx := arg0.le_toInt; have hx2 := arg0.toInt_lt
  apply BitVec.eq_of_toInt_eq
  simp [BitVec.saddOverflow] at h
  simp [BitVec.toInt_sub, BitVec.toInt_signExtend, BitVec.toInt_add, Int.bmod_def]
  omega

-- LLVM Issue #243056: `[SelectionDAG] Borrow of 0 - zext(i1 c) in expanded i16 compare`
-- https://github.com/llvm/llvm-project/issues/243056
-- Alive2: https://alive2.llvm.org/ce/z/-AbaDY



theorem issue_243056 :
    [llvm-definition|
      define i1 @f(i8 %x0, i8 %x1, i8 %y0, i8 %y1) {
      entry:
        %b = icmp ult i8 %x0, %y0
        %x1z = zext i8 %x1 to i16
        %x = shl nuw i16 %x1z, 8
        %y1z = zext i8 %y1 to i16
        %y1s = shl nuw i16 %y1z, 8
        %bz = zext i1 %b to i16
        %y = or disjoint i16 %y1s, %bz
        %r = icmp slt i16 %x, %y
        ret i1 %r
      }
    ] ⊒ [llvm-definition|
      define i1 @f(i8 %x0, i8 %x1, i8 %y0, i8 %y1) {
      entry:
        %x0z = zext i8 %x0 to i16
        %x1z = zext i8 %x1 to i16
        %x1s = shl nuw i16 %x1z, 8
        %x = or disjoint i16 %x1s, %x0z
        %y0z = zext i8 %y0 to i16
        %y1z = zext i8 %y1 to i16
        %y1s = shl nuw i16 %y1z, 8
        %y = or disjoint i16 %y1s, %y0z
        %r = icmp slt i16 %x, %y
        ret i1 %r
      }
    ] := by
  llvm_refine
  -- `h_2`, `h_4`, `h_6` say the `or disjoint` operands are disjoint, so each `or` is an `add`.
  rw [bv_or_eq_add_sub_and, h_2, BitVec.sub_zero, bv_or_eq_add_sub_and, h_4, BitVec.sub_zero,
    bv_or_eq_add_sub_and, h_6, BitVec.sub_zero]
  rw [Bool.eq_iff_iff]
  have h0 := arg0.isLt; have h1 := arg1.isLt; have h2 := arg2.isLt; have h3 := arg3.isLt
  simp [BitVec.slt, BitVec.lt_def, BitVec.toInt_eq_toNat_cond, BitVec.toNat_add,
    BitVec.toNat_shiftLeft, BitVec.toNat_setWidth, Nat.shiftLeft_eq]
  by_cases hcmp : arg0.toNat < arg2.toNat <;>
    simp [hcmp,
      Nat.mod_eq_of_lt (by omega : arg1.toNat * 256 < 65536),
      Nat.mod_eq_of_lt (by omega : arg3.toNat * 256 < 65536),
      Nat.mod_eq_of_lt (by omega : arg1.toNat * 256 + arg0.toNat < 65536),
      Nat.mod_eq_of_lt (by omega : arg3.toNat * 256 + arg2.toNat < 65536),
      Nat.mod_eq_of_lt (by omega : arg3.toNat * 256 + 1 < 65536),
      Int.emod_eq_of_lt (by omega : (0 : Int) ≤ arg1.toNat * 256) (by omega : (arg1.toNat : Int) * 256 < 65536),
      Int.emod_eq_of_lt (by omega : (0 : Int) ≤ arg3.toNat * 256) (by omega : (arg3.toNat : Int) * 256 < 65536),
      Int.emod_eq_of_lt (by omega : (0 : Int) ≤ arg1.toNat * 256 + arg0.toNat) (by omega : (arg1.toNat : Int) * 256 + arg0.toNat < 65536),
      Int.emod_eq_of_lt (by omega : (0 : Int) ≤ arg3.toNat * 256 + arg2.toNat) (by omega : (arg3.toNat : Int) * 256 + arg2.toNat < 65536),
      Int.emod_eq_of_lt (by omega : (0 : Int) ≤ arg3.toNat * 256 + 1) (by omega : (arg3.toNat : Int) * 256 + 1 < 65536)] <;>
    omega

/-!
# LLVM Issue #243259: `[InstCombine] Missed optimization: ((x & 1) + 9) >> 1 -> (x & 1) + 4`
https://github.com/llvm/llvm-project/issues/243259
Alive2: https://alive2.llvm.org/ce/z/_CB6nx
-/



theorem issue_243259 :
    [llvm-definition|
      define i32 @f(i32 %x) {
      entry:
        %a = and i32 %x, 1
        %b = add nuw nsw i32 %a, 9
        %c = lshr i32 %b, 1
        ret i32 %c
      }
    ] ⊒ [llvm-definition|
      define i32 @f(i32 %x) {
      entry:
        %a = and i32 %x, 1
        %c = add nuw nsw i32 %a, 4
        ret i32 %c
      }
    ] := by
  llvm_refine
  all_goals
    have hlt : (arg0 &&& 1#32).toNat < 2 := by
      rw [BitVec.toNat_and]; exact Nat.lt_of_le_of_lt (Nat.and_le_right) (by decide)
    have h01 : arg0 &&& 1#32 = 0#32 ∨ arg0 &&& 1#32 = 1#32 := by
      rcases (show (arg0 &&& 1#32).toNat = 0 ∨ (arg0 &&& 1#32).toNat = 1 by omega) with h | h
      · left; exact BitVec.eq_of_toNat_eq h
      · right; exact BitVec.eq_of_toNat_eq h
    rcases h01 with h01 | h01 <;> rw [h01] <;> simp [BitVec.saddOverflow, BitVec.uaddOverflow]

/-!
# LLVM Issue #244086: `[InstCombine] Missed fold: sdiv (mul X, X+1), 2 -> ashr (mul X, X+1), 1`
https://github.com/llvm/llvm-project/issues/244086

Since `x` and `x + 1` are consecutive integers, `x * (x + 1)` is always even, so signed
division by `2` equals arithmetic right shift by `1`.
-/



theorem issue_244086 :
    [llvm-definition|
      define i32 @f(i32 %x) {
      entry:
        %a = add i32 %x, 1
        %m = mul i32 %a, %x
        %d = sdiv i32 %m, 2
        ret i32 %d
      }
    ] ⊒ [llvm-definition|
      define i32 @f(i32 %x) {
      entry:
        %a = add i32 %x, 1
        %m = mul i32 %a, %x
        %d = ashr i32 %m, 1
        ret i32 %d
      }
    ] := by
  llvm_refine
  have heven : ((arg0 + 1#32) * arg0).toNat % 2 = 0 := by
    simp only [BitVec.toNat_mul, BitVec.toNat_add, BitVec.toNat_ofNat]
    have : arg0.toNat % 2 = 0 ∨ arg0.toNat % 2 = 1 := by omega
    rcases this with h | h <;> simp [Nat.mul_mod, Nat.add_mod, h]
  generalize hm : (arg0 + 1#32) * arg0 = m at heven ⊢
  apply BitVec.eq_of_toInt_eq
  rw [BitVec.toInt_sdiv_of_ne_or_ne m 2#32 (Or.inr (by decide)), BitVec.toInt_sshiftRight]
  have h2 : (2 : Int) ∣ m.toInt := by
    rw [BitVec.toInt_eq_toNat_cond]; split <;> omega
  rw [show (2#32).toInt = 2 by rfl, Int.tdiv_eq_ediv_of_dvd h2, Int.shiftRight_eq_div_pow]
  rfl

/-!
# LLVM Issue #244101: `[InstCombine] Missed optimization: (2 << X) | -(2 << X) -> -2 << X`
https://github.com/llvm/llvm-project/issues/244101
-/



theorem issue_244101 :
    [llvm-definition|
      define i32 @f(i32 %x) {
      entry:
        %p = shl i32 2, %x
        %n = sub i32 0, %p
        %r = or i32 %p, %n
        ret i32 %r
      }
    ] ⊒ [llvm-definition|
      define i32 @f(i32 %x) {
      entry:
        %r = shl i32 -2, %x
        ret i32 %r
      }
    ] := by
  llvm_refine
  have h32 : arg0.toNat < 32 := by simp [BitVec.lt_def] at h; exact h
  have : ∀ k : Fin 32, (2#32 <<< k.val) ||| -(2#32 <<< k.val) = 4294967294#32 <<< k.val := by decide
  exact this ⟨arg0.toNat, h32⟩

/-!
# LLVM Issue #244708: `[InstCombine] Missed fold: or (select C, (X & 112), 112), (X & -113) -> or X, (select C, 0, 112)`
https://github.com/llvm/llvm-project/issues/244708
Alive2: https://alive2.llvm.org/ce/z/5ixcjc
-/



theorem issue_244708 :
    [llvm-definition|
      define i8 @f(i1 %c, i8 %x) {
      entry:
        %m = and i8 %x, 112
        %s = select i1 %c, i8 %m, i8 112
        %lo = and i8 %x, -113
        %r = or disjoint i8 %s, %lo
        ret i8 %r
      }
    ] ⊒ [llvm-definition|
      define i8 @f(i1 %c, i8 %x) {
      entry:
        %s = select i1 %c, i8 0, i8 112
        %r = or i8 %x, %s
        ret i8 %r
      }
    ] := by
  llvm_refine <;> (
    ext i hi
    have hcomp : (112#8)[i]'hi = !((143#8)[i]'hi) := by revert i hi; decide
    grind)

/-!
# LLVM Issue #245520: `[InstCombine] Missed optimization: (1 << X) ^ -(1 << X) -> -2 << X`
https://github.com/llvm/llvm-project/issues/245520
Alive2: https://alive2.llvm.org/ce/z/Z8kXMP
-/



theorem issue_245520 :
    [llvm-definition|
      define i64 @f(i64 %x) {
      entry:
        %p = shl nuw i64 1, %x
        %n = sub i64 0, %p
        %r = xor i64 %p, %n
        ret i64 %r
      }
    ] ⊒ [llvm-definition|
      define i64 @f(i64 %x) {
      entry:
        %r = shl i64 -2, %x
        ret i64 %r
      }
    ] := by
  llvm_refine
  have hneg : -(1#64 <<< arg0.toNat) = (-1#64) <<< arg0.toNat := by
    rw [BitVec.shiftLeft_eq_mul_twoPow, BitVec.shiftLeft_eq_mul_twoPow, BitVec.one_mul,
      BitVec.neg_mul, BitVec.one_mul]
  rw [hneg, ← BitVec.shiftLeft_xor_distrib]; rfl

-- LLVM Issue #245770: `[InstCombine] (x == c1 && y == c1) || (x == c2 && y == c2) => (x == c1 || x == c2) && (x == y)`
-- https://github.com/llvm/llvm-project/issues/245770
-- Alive2: https://alive2.llvm.org/ce/z/hcg_tW



theorem issue_245770 (w : Nat) (c1 c2 : Int) :
    [llvm-definition|
      define i1 @f(i$(w) %x, i$(w) %y) {
      entry:
        %cmp = icmp eq i$(w) %x, <c1:int>
        %cmp1 = icmp eq i$(w) %y, <c1:int>
        %cond0 = and i1 %cmp, %cmp1
        br i1 %cond0, label %lor_end, label %lor_rhs
      lor_rhs:
        %cmp2 = icmp eq i$(w) %x, <c2:int>
        %cmp3 = icmp eq i$(w) %y, <c2:int>
        %v0 = and i1 %cmp2, %cmp3
        br label %lor_end
      lor_end:
        %r = phi i1 [true, %entry], [%v0, %lor_rhs]
        ret i1 %r
      }
    ] ⊒ [llvm-definition|
      define i1 @f(i$(w) %x, i$(w) %y) {
      entry:
        %cmp = icmp eq i$(w) %x, <c1:int>
        %cmp1 = icmp eq i$(w) %x, <c2:int>
        %cond0 = or i1 %cmp, %cmp1
        %cmp2 = icmp eq i$(w) %x, %y
        %r = and i1 %cond0, %cmp2
        ret i1 %r
      }
    ] := by llvm_refine

end LeanNanoLlvm.Tests.Alive2
