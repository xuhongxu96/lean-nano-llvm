import LeanNanoLlvm.Tactic.Refine
import LeanNanoLlvm.AST.Syntax
import Tests.Rewrites.Common

namespace LeanNanoLlvm.Tests.Alive2

open LeanNanoLlvm Semantics Refinement
open LeanNanoLlvm.Tests.Rewrites
open scoped LeanNanoLlvm.AST.Syntax
-- LLVM PR #238438: `[KnownBits] Improve multiplication bounds for negative operands`
-- https://github.com/llvm/llvm-project/pull/238438
-- Alive2: https://alive2.llvm.org/ce/z/ZqV8g3



theorem pr_238438_mixed_sign_mul_i8 :
    [llvm-definition|
      define i8 @f(i8 %a, i8 %b) {
      entry:
        %x = or i8 %a, -16
        %t = and i8 %b, 7
        %y = or i8 %t, 1
        %m0 = mul i8 %x, %y
        %r = or i8 %m0, 127
        ret i8 %r
      }
    ] ⊒ [llvm-definition|
      define i8 @f(i8 %a, i8 %b) {
      entry:
        ret i8 -1
      }
    ] := by
  llvm_refine
  have hx : 240 ≤ (arg0 ||| 240#8).toNat := by
    rw [BitVec.toNat_or]; exact Nat.right_le_or
  have hy_lo : 1 ≤ (arg1 &&& 7#8 ||| 1#8).toNat := by
    rw [BitVec.toNat_or]; exact Nat.right_le_or
  have hy_hi : (arg1 &&& 7#8 ||| 1#8).toNat ≤ 7 := by
    have h1 : (arg1 &&& 7#8).toNat ≤ 7 := by rw [BitVec.toNat_and]; exact Nat.and_le_right
    have h2 : (arg1 &&& 7#8 ||| 1#8).toNat < 8 := by
      rw [BitVec.toNat_or]
      exact Nat.or_lt_two_pow (n := 3) (by omega) (by decide)
    omega
  have hx_lt := (arg0 ||| 240#8).isLt
  have hprod : 128 ≤ ((arg0 ||| 240#8) * (arg1 &&& 7#8 ||| 1#8)).toNat := by
    rw [BitVec.toNat_mul]
    let u := 256 - (arg0 ||| 240#8).toNat
    let v := (arg1 &&& 7#8 ||| 1#8).toNat
    have huv : 1 ≤ u * v ∧ u * v ≤ 112 :=
      ⟨Nat.mul_pos (by omega) (by omega), Nat.mul_le_mul (show u ≤ 16 by omega) hy_hi⟩
    have heq : (arg0 ||| 240#8).toNat * v = (v - 1) * 256 + (256 - u * v) := by
      have h1 : (arg0 ||| 240#8).toNat = 256 - u := by omega
      rw [h1, Nat.sub_mul]
      have h2 : 256 * v = (v - 1) * 256 + 256 := by
        cases hv : v with
        | zero => omega
        | succ k => rw [Nat.mul_succ, Nat.add_sub_cancel, Nat.mul_comm]
      omega
    rw [heq, Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt (by omega)]
    omega
  generalize (arg0 ||| 240#8) * (arg1 &&& 7#8 ||| 1#8) = p at hprod ⊢
  have hmsb : p[7] = true := by
    rw [BitVec.getElem_eq_testBit_toNat, Nat.testBit_eq_decide_div_mod_eq]
    have hlt := p.isLt
    simp; omega
  ext i hi
  by_cases h7 : i = 7
  · subst h7; simp [hmsb]
  · simp [show (127#8)[i]'hi = true by revert i hi h7; decide,
          show (255#8)[i]'hi = true by revert i hi; decide]

/-!
# LLVM PR #238951: `[ValueTracking] Infer nonzero for supersets of nonzero bit masks`
https://github.com/llvm/llvm-project/pull/238951
Alive2: https://alive2.llvm.org/ce/z/HKnKDk
-/



theorem pr_238951 :
    [llvm-definition|
      define i1 @f(i8 %x) {
      entry:
        %narrow = and i8 %x, 3
        %cond = icmp ne i8 %narrow, 0
        br i1 %cond, label %taken, label %exit
      taken:
        %wide = and i8 %x, 7
        %cmp = icmp ne i8 %wide, 0
        ret i1 %cmp
      exit:
        ret i1 false
      }
    ] ⊒ [llvm-definition|
      define i1 @f(i8 %x) {
      entry:
        %narrow = and i8 %x, 3
        %cond_not = icmp eq i8 %narrow, 0
        br i1 %cond_not, label %exit, label %taken
      taken:
        ret i1 true
      exit:
        ret i1 false
      }
    ] := by
  llvm_refine
  -- `h_br` is the branch condition; the `taken` side must return `true`.
  intro h0; apply h_br
  have : (arg0 &&& 7#8) &&& 3#8 = 0#8 := by rw [h0]; rfl
  simpa [BitVec.and_assoc, show (7#8 : BitVec 8) &&& 3#8 = 3#8 by decide] using this

/-!
# LLVM PR #240002: `[DivRemPairs] Recognize another "expanded rem" pattern`
https://github.com/llvm/llvm-project/pull/240002
Alive2: https://alive2.llvm.org/ce/z/drmNUV
-/



theorem pr_240002_unsigned_ne (w : Nat) :
    [llvm-definition|
      define i1 @f(i$(w) %n, i$(w) %c) {
      entry:
        %div = udiv i$(w) %n, %c
        %m0 = mul i$(w) %div, %c
        %cmp = icmp ne i$(w) %n, %m0
        ret i1 %cmp
      }
    ] ⊒ [llvm-definition|
      define i1 @f(i$(w) %n, i$(w) %c) {
      entry:
        %div = udiv i$(w) %n, %c
        %rem = urem i$(w) %n, %c
        %cmp = icmp ne i$(w) %rem, 0
        ret i1 %cmp
      }
    ] := by
  llvm_refine
  rw [Bool.eq_iff_iff]; simp only [bne_iff_ne]
  have hrel : arg0 / arg1 * arg1 + arg0 % arg1 = arg0 := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_udiv, BitVec.toNat_umod]
    have hlt := arg0.isLt
    have hle : arg0.toNat / arg1.toNat * arg1.toNat ≤ arg0.toNat := Nat.div_mul_le_self _ _
    rw [Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt hle hlt), Nat.mul_comm, Nat.div_add_mod,
        Nat.mod_eq_of_lt hlt]
  constructor <;> intro h hc
  · apply h; rw [hc, BitVec.add_zero] at hrel; exact hrel.symm
  · apply h; rw [← hc] at hrel
    have h0 := congrArg (· - arg0) hrel
    rw [BitVec.add_comm arg0] at h0
    simpa [BitVec.add_sub_cancel] using h0

/-!
# LLVM PR #240721: `[InstCombine] fold sext(x) - sext(x +nsw C) to -sext(C)`
https://github.com/llvm/llvm-project/pull/240721
Alive2: https://alive2.llvm.org/ce/z/8KSNP3
-/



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

-- LLVM PR #241093: `[InstCombine] Fold and/or of xors with a common operand and constants`
-- https://github.com/llvm/llvm-project/pull/241093
-- Alive2: https://alive2.llvm.org/ce/z/-WGc52



theorem pr_241093_or (w : Nat) :
    [llvm-definition|
      define i$(w) @f(i$(w) %x, i$(w) %c1, i$(w) %c2) {
      entry:
        %a = xor i$(w) %x, %c1
        %b = xor i$(w) %x, %c2
        %r = or i$(w) %a, %b
        ret i$(w) %r
      }
    ] ⊒ [llvm-definition|
      define i$(w) @f(i$(w) %x, i$(w) %c1, i$(w) %c2) {
      entry:
        %a = xor i$(w) %x, %c1
        %c = xor i$(w) %c1, %c2
        %r = or i$(w) %a, %c
        ret i$(w) %r
      }
    ] := by llvm_refine

theorem pr_241093_and (w : Nat) :
    [llvm-definition|
      define i$(w) @f(i$(w) %x, i$(w) %c1, i$(w) %c2) {
      entry:
        %a = xor i$(w) %x, %c1
        %b = xor i$(w) %x, %c2
        %r = and i$(w) %a, %b
        ret i$(w) %r
      }
    ] ⊒ [llvm-definition|
      define i$(w) @f(i$(w) %x, i$(w) %c1, i$(w) %c2) {
      entry:
        %a = xor i$(w) %x, %c1
        %c = xor i$(w) %c1, %c2
        %nc = xor i$(w) %c, -1
        %r = and i$(w) %a, %nc
        ret i$(w) %r
      }
    ] := by
  llvm_refine
  rw [neg_one_eq_allOnes]; ext i hi; simp
  cases arg0[i] <;> cases arg1[i] <;> cases arg2[i] <;> rfl

/-!
# LLVM PR #241985: `[AMDGPU][GlobalISel] Fold conditional increments and decrements into carry ops`
https://github.com/llvm/llvm-project/pull/241985
Alive2: https://alive2.llvm.org/ce/z/TZnU6U
-/



theorem pr_241985_inc :
    [llvm-definition|
      define i32 @f(i1 %c, i32 %x) {
      entry:
        %n = add i32 %x, 1
        %r = select i1 %c, i32 %n, i32 %x
        ret i32 %r
      }
    ] ⊒ [llvm-definition|
      define i32 @f(i1 %c, i32 %x) {
      entry:
        %z = zext i1 %c to i32
        %r = add i32 %x, %z
        ret i32 %r
      }
    ] := by llvm_refine

theorem pr_241985_inc_swapped :
    [llvm-definition|
      define i32 @f(i1 %c, i32 %x) {
      entry:
        %n = add i32 %x, 1
        %r = select i1 %c, i32 %x, i32 %n
        ret i32 %r
      }
    ] ⊒ [llvm-definition|
      define i32 @f(i1 %c, i32 %x) {
      entry:
        %z = zext i1 %c to i32
        %a = sub i32 %x, -1
        %r = sub i32 %a, %z
        ret i32 %r
      }
    ] := by llvm_refine

-- LLVM PR #242194: `[InstCombine] Treat shl X, 1 as X + X when cancelling icmp addends`
-- https://github.com/llvm/llvm-project/pull/242194
-- Alive2: https://alive2.llvm.org/ce/z/LEhB-B



theorem pr_242194 :
    [llvm-definition|
      define i1 @f(i32 %pos, i32 %n) {
      entry:
        %sum = add i32 %pos, %n
        %twice = shl i32 %n, 1
        %r = icmp eq i32 %sum, %twice
        ret i1 %r
      }
    ] ⊒ [llvm-definition|
      define i1 @f(i32 %pos, i32 %n) {
      entry:
        %r = icmp eq i32 %pos, %n
        ret i1 %r
      }
    ] := by llvm_refine

end LeanNanoLlvm.Tests.Alive2
