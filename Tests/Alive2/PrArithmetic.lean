import LeanNanoLlvm.Tactic.Refine
import LeanNanoLlvm.AST.Syntax

namespace LeanNanoLlvm.Tests.Alive2

open LeanNanoLlvm Semantics Refinement
open scoped LeanNanoLlvm.AST.Syntax
/-!
# LLVM PR #214933: `[InstCombine] Fold comparisons of urem with dividend`
https://github.com/llvm/llvm-project/pull/214933

- `(X urem Y) == X` → `X ult Y`
- `(X urem Y) != X` → `X uge Y`
(Division by zero is immediate UB in source.)
-/



theorem pr_214933_eq (w : Nat) :
    [llvm-definition|
      define i1 @f(i$(w) %x, i$(w) %y) {
      entry:
        %rem = urem i$(w) %x, %y
        %r = icmp eq i$(w) %rem, %x
        ret i1 %r
      }
    ] ⊒ [llvm-definition|
      define i1 @f(i$(w) %x, i$(w) %y) {
      entry:
        %r = icmp ult i$(w) %x, %y
        ret i1 %r
      }
    ] := by
  llvm_refine
  rw [Bool.eq_iff_iff]
  simp only [beq_iff_eq, decide_eq_true_eq, BitVec.toNat_eq, BitVec.toNat_umod, BitVec.lt_def]
  constructor
  · intro h
    have hy0 : arg1.toNat ≠ 0 := by
      intro hz; apply ‹¬ arg1 = 0#w›; apply BitVec.eq_of_toNat_eq; simpa using hz
    have hlt := Nat.mod_lt arg0.toNat (Nat.pos_of_ne_zero hy0)
    omega
  · intro h; exact Nat.mod_eq_of_lt h

theorem pr_214933_ne (w : Nat) :
    [llvm-definition|
      define i1 @f(i$(w) %x, i$(w) %y) {
      entry:
        %rem = urem i$(w) %x, %y
        %r = icmp ne i$(w) %rem, %x
        ret i1 %r
      }
    ] ⊒ [llvm-definition|
      define i1 @f(i$(w) %x, i$(w) %y) {
      entry:
        %r = icmp uge i$(w) %x, %y
        ret i1 %r
      }
    ] := by
  llvm_refine
  rw [Bool.eq_iff_iff]
  simp only [bne_iff_ne, ne_eq, decide_eq_true_eq, BitVec.toNat_eq, BitVec.toNat_umod, BitVec.le_def]
  constructor
  · intro h
    exact Classical.byContradiction fun hge => h (Nat.mod_eq_of_lt (by omega))
  · intro h heq
    have hy0 : arg1.toNat ≠ 0 := by
      intro hz; apply ‹¬ arg1 = 0#w›; apply BitVec.eq_of_toNat_eq; simpa using hz
    have hlt := Nat.mod_lt arg0.toNat (Nat.pos_of_ne_zero hy0)
    omega

/-!
# LLVM PR #221189: `[InstCombine] Fold icmp (zext X), (and (trunc Y), Mask) -> icmp X, trunc Y`
https://github.com/llvm/llvm-project/pull/221189
-/



theorem pr_221189 :
    [llvm-definition|
      define i1 @f(i8 %x, i64 %y) {
      entry:
        %zx = zext i8 %x to i32
        %ty = trunc i64 %y to i32
        %m = and i32 %ty, 255
        %r = icmp ult i32 %zx, %m
        ret i1 %r
      }
    ] ⊒ [llvm-definition|
      define i1 @f(i8 %x, i64 %y) {
      entry:
        %ty = trunc i64 %y to i8
        %r = icmp ult i8 %x, %ty
        ret i1 %r
      }
    ] := by
  llvm_refine
  simp only [BitVec.lt_def, BitVec.toNat_setWidth, BitVec.toNat_and]
  have h1 : (arg1.toNat % 2 ^ 32) &&& (255#32).toNat = (arg1.toNat % 2 ^ 32) % 2 ^ 8 :=
    Nat.and_two_pow_sub_one_eq_mod _ 8
  rw [h1]; bv_omega

/-!
# LLVM PR #224025: `[InstCombine] Fold -X / -Y to X / Y when it cannot overflow`
https://github.com/llvm/llvm-project/pull/224025

With `sub nsw 0, %x` and non-`-1` divisor (`-3`), `(-x) /s (-3) = x /s 3`.
-/



theorem pr_224025 :
    [llvm-definition|
      define i32 @f(i32 %x) {
      entry:
        %nx = sub nsw i32 0, %x
        %r = sdiv i32 %nx, -3
        ret i32 %r
      }
    ] ⊒ [llvm-definition|
      define i32 @f(i32 %x) {
      entry:
        %r = sdiv i32 %x, 3
        ret i32 %r
      }
    ] := by
  llvm_refine
  have hx := BitVec.toInt_sub_of_not_ssubOverflow (x := 0#32) (y := arg0) ‹_›
  simp only [BitVec.zero_sub, BitVec.toInt_zero, Int.zero_sub] at hx
  apply BitVec.eq_of_toInt_eq
  rw [BitVec.toInt_sdiv_of_ne_or_ne (-arg0) 4294967293#32 (Or.inr (by decide)),
      BitVec.toInt_sdiv_of_ne_or_ne arg0 3#32 (Or.inr (by decide)), hx,
      show (4294967293#32).toInt = -3 by rfl, show (3#32).toInt = 3 by rfl,
      Int.neg_tdiv, Int.tdiv_neg, Int.neg_neg]

/-!
# LLVM PR #230791: `[InstCombine] fold (A | -2) + A -> (A - 1) & -2`
https://github.com/llvm/llvm-project/pull/230791
-/



private theorem pr_230791_hi1 : ∀ j : Fin 31, (4294967294#32)[j.val + 1] = true := by decide
private theorem pr_230791_hi2 : ∀ j : Fin 31, (4294967295#32)[j.val + 1] = true := by decide
private theorem pr_230791_disj : ∀ j : Fin 32, ((4294967294#32)[j.val] && (1#32)[j.val]) = false := by decide
private theorem pr_230791_cov : ∀ j : Fin 32, ((4294967294#32)[j.val] || (1#32)[j.val]) = true := by decide

theorem pr_230791 :
    [llvm-definition|
      define i32 @f(i32 %a) {
      entry:
        %o = or i32 %a, -2
        %r = add i32 %o, %a
        ret i32 %r
      }
    ] ⊒ [llvm-definition|
      define i32 @f(i32 %a) {
      entry:
        %s = sub i32 %a, 1
        %r = and i32 %s, -2
        ret i32 %r
      }
    ] := by
  llvm_refine
  have h1 : arg0 ||| 4294967294#32 = if arg0.toNat % 2 = 0 then 4294967294#32 else 4294967295#32 := by
    ext i hi
    cases i with
    | zero =>
      simp only [BitVec.getElem_eq_testBit_toNat, Nat.testBit_zero]
      split <;> simp_all
    | succ k =>
      have hk1 := pr_230791_hi1 ⟨k, by omega⟩
      have hk2 := pr_230791_hi2 ⟨k, by omega⟩
      split <;> simp [hk1, hk2]
  have h2 : (arg0 - 1#32) &&& 4294967294#32 = if arg0.toNat % 2 = 0 then arg0 - 2#32 else arg0 - 1#32 := by
    have hand : ∀ x : BitVec 32, (x &&& 4294967294#32) + (x &&& 1#32) = x := by
      intro x
      have hdisj : (x &&& 4294967294#32) &&& (x &&& 1#32) = 0#32 := by
        ext i hi
        have hz := pr_230791_disj ⟨i, hi⟩
        simp only [BitVec.getElem_and, BitVec.getElem_zero]; grind
      rw [BitVec.add_eq_or_of_and_eq_zero _ _ hdisj]
      ext i hi
      have ho := pr_230791_cov ⟨i, hi⟩
      simp only [BitVec.getElem_or, BitVec.getElem_and]; grind
    have hbit : ((arg0 - 1#32) &&& 1#32) = if arg0.toNat % 2 = 0 then 1#32 else 0#32 := by
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_and, show (1#32).toNat = 2 ^ 1 - 1 by rfl, Nat.and_two_pow_sub_one_eq_mod]
      split <;> bv_omega
    have hs := hand (arg0 - 1#32)
    rw [hbit] at hs
    by_cases hp : arg0.toNat % 2 = 0 <;> simp only [hp, ↓reduceIte] at hs ⊢ <;> grind
  rw [h1, h2]
  split <;> (apply BitVec.eq_of_toNat_eq; bv_omega)

/-!
# LLVM PR #230796: `[InstCombine] fold ((X + C) & ~C) - X -> X & C where C is a power of 2`
https://github.com/llvm/llvm-project/pull/230796

Instantiated with `C = 8` (`~C = -9`) on `i32`.
-/



private theorem pr_230796_disj : ∀ j : Fin 32, ((4294967287#32)[j.val] && (8#32)[j.val]) = false := by decide
private theorem pr_230796_cov : ∀ j : Fin 32, ((4294967287#32)[j.val] || (8#32)[j.val]) = true := by decide

theorem pr_230796 :
    [llvm-definition|
      define i32 @f(i32 %x) {
      entry:
        %a = add i32 %x, 8
        %m = and i32 %a, -9
        %r = sub i32 %m, %x
        ret i32 %r
      }
    ] ⊒ [llvm-definition|
      define i32 @f(i32 %x) {
      entry:
        %r = and i32 %x, 8
        ret i32 %r
      }
    ] := by
  llvm_refine
  have h1 : (arg0 &&& 8#32) = if arg0[3] = true then 8#32 else 0#32 := by
    ext i hi
    simp only [BitVec.getElem_and]
    by_cases h3 : i = 3
    · subst h3; split <;> simp_all
    · have : (8#32)[i] = false := by revert i hi h3; decide
      split <;> simp [this]
  have h2 : ((arg0 + 8#32) &&& 4294967287#32) = if arg0[3] = true then arg0 + 8#32 else arg0 := by
    have hsplit : ∀ y : BitVec 32, (y &&& 4294967287#32) + (y &&& 8#32) = y := by
      intro y
      have hdisj : (y &&& 4294967287#32) &&& (y &&& 8#32) = 0#32 := by
        ext i hi
        have hz := pr_230796_disj ⟨i, hi⟩
        simp only [BitVec.getElem_and, BitVec.getElem_zero]; grind
      rw [BitVec.add_eq_or_of_and_eq_zero _ _ hdisj]
      ext i hi
      have ho := pr_230796_cov ⟨i, hi⟩
      simp only [BitVec.getElem_or, BitVec.getElem_and]; grind
    have hbit : (arg0 + 8#32)[3] = !arg0[3] := by
      simp only [BitVec.getElem_eq_testBit_toNat, BitVec.toNat_add, BitVec.toNat_ofNat,
        Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.one_and_eq_mod_two]
      have hx := arg0.isLt
      have h8 : (8 % 2 ^ 32 : Nat) = 8 := by omega
      have hdiv : ((arg0.toNat + 8) % 2 ^ 32) / 2 ^ 3 % 2 = (arg0.toNat / 2 ^ 3 + 1) % 2 := by omega
      rw [h8, hdiv]
      cases h : ((arg0.toNat / 2 ^ 3) % 2 == 0) <;> simp_all <;> omega
    have hadd8 : ((arg0 + 8#32) &&& 8#32) = if arg0[3] = true then 0#32 else 8#32 := by
      ext i hi
      simp only [BitVec.getElem_and]
      by_cases h3 : i = 3
      · subst h3; rw [hbit]; split <;> simp_all
      · have : (8#32)[i] = false := by revert i hi h3; decide
        split <;> simp [this]
    have hs := hsplit (arg0 + 8#32)
    rw [hadd8] at hs
    by_cases h3 : arg0[3] = true <;> simp only [h3, ↓reduceIte] at hs ⊢ <;> grind
  rw [h1, h2]; by_cases h3 : arg0[3] = true <;> simp only [h3, ↓reduceIte] <;> grind

/-!
# LLVM PR #231358: `[InstCombine] Fold sub nuw (and X, LowMask), (zext Y) to zext (sub nuw (trunc X), Y)`
https://github.com/llvm/llvm-project/pull/231358
-/



theorem pr_231358 :
    [llvm-definition|
      define i32 @f(i32 %x, i16 %y) {
      entry:
        %m = and i32 %x, 65535
        %zy = zext i16 %y to i32
        %r = sub nuw i32 %m, %zy
        ret i32 %r
      }
    ] ⊒ [llvm-definition|
      define i32 @f(i32 %x, i16 %y) {
      entry:
        %tx = trunc i32 %x to i16
        %s = sub nuw i16 %tx, %y
        %r = zext i16 %s to i32
        ret i32 %r
      }
    ] := by
  llvm_refine
  all_goals
    have hm : (arg0 &&& 65535#32).toNat = arg0.toNat % 2 ^ 16 := by
      rw [BitVec.toNat_and]; exact Nat.and_two_pow_sub_one_eq_mod _ 16
  · simp [BitVec.usubOverflow, hm] at h ⊢; bv_omega
  · apply BitVec.eq_of_toNat_eq
    simp [BitVec.usubOverflow, hm] at h h_1
    simp [-BitVec.toNat_sub]
    bv_omega

-- LLVM PR #237549: `[InstCombine] Fold guarded comparisons of OR/XOR`
-- https://github.com/llvm/llvm-project/pull/237549
-- Alive2: https://alive2.llvm.org/ce/z/2tGc-W



theorem pr_237549 :
    [llvm-definition|
      define i1 @f(i32 %a, i32 %b) {
      entry:
        %guard = icmp ult i32 %a, 19
        %bits = xor i32 %a, %b
        %test = icmp ule i32 %bits, 4863
        %result = and i1 %guard, %test
        ret i1 %result
      }
    ] ⊒ [llvm-definition|
      define i1 @f(i32 %a, i32 %b) {
      entry:
        %guard = icmp ult i32 %a, 19
        %test = icmp ule i32 %b, 4863
        %result = and i1 %guard, %test
        ret i1 %result
      }
    ] := by
  llvm_refine
  rw [Bool.eq_iff_iff]; simp only [Bool.and_eq_true, decide_eq_true_eq]
  constructor <;> rintro ⟨ha, hle⟩ <;> refine ⟨ha, ?_⟩
  all_goals
    have ha32 : arg0.toNat < 32 := by
      have : arg0.toNat < 19 := by simpa [BitVec.lt_def] using ha
      omega
    have ha_hi : arg0 >>> 5 = 0#32 := by
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, BitVec.toNat_ofNat]
      omega
    have hshr : (arg0 ^^^ arg1) >>> 5 = arg1 >>> 5 := by
      have hdist : (arg0 ^^^ arg1) >>> 5 = (arg0 >>> 5) ^^^ (arg1 >>> 5) := by
        ext i hi; by_cases h : i + 5 < 32 <;> simp
      rw [hdist, ha_hi, BitVec.zero_xor]
    have hto := congrArg BitVec.toNat hshr
    simp only [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow] at hto
    simp only [BitVec.le_def, BitVec.toNat_ofNat] at hle ⊢
    omega

end LeanNanoLlvm.Tests.Alive2
