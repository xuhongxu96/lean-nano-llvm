import LeanNanoLlvm.Tactic.Refine
import LeanNanoLlvm.AST.Syntax

namespace LeanNanoLlvm.Tests.Rewrites

open LeanNanoLlvm Semantics Refinement
open scoped LeanNanoLlvm.AST.Syntax
theorem linear_comb_mul (w : Nat) :
    [llvm-definition|
      define i$(w) @f(i$(w) %x) {
      entry:
        %a = mul i$(w) %x, 3
        %b = mul i$(w) %x, 5
        %r = add i$(w) %a, %b
        ret i$(w) %r
      }
    ] ⊒ [llvm-definition|
      define i$(w) @f(i$(w) %x) {
      entry:
        %r = mul i$(w) %x, 8
        ret i$(w) %r
      }
    ] := by llvm_refine

theorem mul_add_factor (w : Nat) :
    [llvm-definition|
      define i$(w) @f(i$(w) %x, i$(w) %y, i$(w) %z) {
      entry:
        %a = mul i$(w) %x, %y
        %b = mul i$(w) %x, %z
        %r = add i$(w) %a, %b
        ret i$(w) %r
      }
    ] ⊒ [llvm-definition|
      define i$(w) @f(i$(w) %x, i$(w) %y, i$(w) %z) {
      entry:
        %s = add i$(w) %y, %z
        %r = mul i$(w) %x, %s
        ret i$(w) %r
      }
    ] := by llvm_refine

theorem mul_neg_one_to_sub (w : Nat) :
    [llvm-definition|
      define i$(w) @f(i$(w) %x) {
      entry:
        %r = mul i$(w) %x, -1
        ret i$(w) %r
      }
    ] ⊒ [llvm-definition|
      define i$(w) @f(i$(w) %x) {
      entry:
        %r = sub i$(w) 0, %x
        ret i$(w) %r
      }
    ] := by llvm_refine

theorem mul_nuw_nsw_drop (w : Nat) :
    [llvm-definition|
      define i$(w) @f(i$(w) %x, i$(w) %y) {
      entry:
        %r = mul nuw nsw i$(w) %x, %y
        ret i$(w) %r
      }
    ] ⊒ [llvm-definition|
      define i$(w) @f(i$(w) %x, i$(w) %y) {
      entry:
        %r = mul i$(w) %x, %y
        ret i$(w) %r
      }
    ] := by llvm_refine

theorem mul_one (w : Nat) :
    [llvm-definition|
      define i$(w) @f(i$(w) %x) {
      entry:
        %r = mul i$(w) %x, 1
        ret i$(w) %r
      }
    ] ⊒ [llvm-definition|
      define i$(w) @f(i$(w) %x) {
      entry:
        ret i$(w) %x
      }
    ] := by llvm_refine

theorem mul_pow2_to_shl_16 :
    [llvm-definition|
      define i64 @f(i64 %x) {
      entry:
        %r = mul i64 %x, 16
        ret i64 %r
      }
    ] ⊒ [llvm-definition|
      define i64 @f(i64 %x) {
      entry:
        %r = shl i64 %x, 4
        ret i64 %r
      }
    ] := by llvm_refine

theorem mul_pow2_to_shl_8 :
    [llvm-definition|
      define i32 @f(i32 %x) {
      entry:
        %r = mul i32 %x, 8
        ret i32 %r
      }
    ] ⊒ [llvm-definition|
      define i32 @f(i32 %x) {
      entry:
        %r = shl i32 %x, 3
        ret i32 %r
      }
    ] := by llvm_refine

theorem mul_sub_cancel (w : Nat) :
    [llvm-definition|
      define i$(w) @f(i$(w) %x, i$(w) %y, i$(w) %z) {
      entry:
        %s = add i$(w) %x, %y
        %p = mul i$(w) %s, %z
        %q = mul i$(w) %y, %z
        %r = sub i$(w) %p, %q
        ret i$(w) %r
      }
    ] ⊒ [llvm-definition|
      define i$(w) @f(i$(w) %x, i$(w) %y, i$(w) %z) {
      entry:
        %r = mul i$(w) %x, %z
        ret i$(w) %r
      }
    ] := by llvm_refine

theorem mul_two_to_add (w : Nat) :
    [llvm-definition|
      define i$(w) @f(i$(w) %x) {
      entry:
        %r = mul i$(w) %x, 2
        ret i$(w) %r
      }
    ] ⊒ [llvm-definition|
      define i$(w) @f(i$(w) %x) {
      entry:
        %r = add i$(w) %x, %x
        ret i$(w) %r
      }
    ] := by llvm_refine

theorem mul_zero (w : Nat) :
    [llvm-definition|
      define i$(w) @f(i$(w) %x) {
      entry:
        %r = mul i$(w) %x, 0
        ret i$(w) %r
      }
    ] ⊒ [llvm-definition|
      define i$(w) @f(i$(w) %x) {
      entry:
        ret i$(w) 0
      }
    ] := by llvm_refine

theorem sdiv_by_zero_ub (w : Nat) :
    [llvm-definition|
      define i$(w) @f(i$(w) %x) {
      entry:
        %r = sdiv i$(w) %x, 0
        ret i$(w) %r
      }
    ] ⊒ [llvm-definition|
      define i$(w) @f(i$(w) %x) {
      entry:
        ret i$(w) 0
      }
    ] := by llvm_refine

theorem sdiv_computed_sub_self_ub (w : Nat) :
    [llvm-definition|
      define i$(w) @f(i$(w) %x, i$(w) %y) {
      entry:
        %z = sub i$(w) %y, %y
        %r = sdiv i$(w) %x, %z
        ret i$(w) %r
      }
    ] ⊒ [llvm-definition|
      define i$(w) @f(i$(w) %x, i$(w) %y) {
      entry:
        ret i$(w) 0
      }
    ] := by llvm_refine

theorem udiv_by_zero_ub (w : Nat) :
    [llvm-definition|
      define i$(w) @f(i$(w) %x) {
      entry:
        %r = udiv i$(w) %x, 0
        ret i$(w) %r
      }
    ] ⊒ [llvm-definition|
      define i$(w) @f(i$(w) %x) {
      entry:
        ret i$(w) 42
      }
    ] := by llvm_refine

theorem udiv_computed_zero_ub (w : Nat) :
    [llvm-definition|
      define i$(w) @f(i$(w) %x, i$(w) %y) {
      entry:
        %z = and i$(w) %y, 0
        %r = udiv i$(w) %x, %z
        ret i$(w) %r
      }
    ] ⊒ [llvm-definition|
      define i$(w) @f(i$(w) %x, i$(w) %y) {
      entry:
        ret i$(w) 42
      }
    ] := by llvm_refine

theorem udiv_exact_mul_cancel_2 :
    [llvm-definition|
      define i32 @f(i32 %x) {
      entry:
        %a = udiv exact i32 %x, 2
        %r = mul i32 %a, 2
        ret i32 %r
      }
    ] ⊒ [llvm-definition|
      define i32 @f(i32 %x) {
      entry:
        ret i32 %x
      }
    ] := by
  llvm_refine
  apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_eq] at h; simp; omega

theorem udiv_exact_mul_cancel_7 :
    [llvm-definition|
      define i32 @f(i32 %x) {
      entry:
        %a = udiv exact i32 %x, 7
        %r = mul i32 %a, 7
        ret i32 %r
      }
    ] ⊒ [llvm-definition|
      define i32 @f(i32 %x) {
      entry:
        ret i32 %x
      }
    ] := by
  llvm_refine
  apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_eq] at h; simp; omega

theorem udiv_mul_nuw_cancel_3 :
    [llvm-definition|
      define i32 @f(i32 %x) {
      entry:
        %a = mul nuw i32 %x, 3
        %r = udiv i32 %a, 3
        ret i32 %r
      }
    ] ⊒ [llvm-definition|
      define i32 @f(i32 %x) {
      entry:
        ret i32 %x
      }
    ] := by
  llvm_refine
  apply BitVec.eq_of_toNat_eq
  simp [BitVec.toNat_mul_of_not_umulOverflow ‹_›]

theorem udiv_pow2_to_lshr_16 :
    [llvm-definition|
      define i64 @f(i64 %x) {
      entry:
        %r = udiv i64 %x, 16
        ret i64 %r
      }
    ] ⊒ [llvm-definition|
      define i64 @f(i64 %x) {
      entry:
        %r = lshr i64 %x, 4
        ret i64 %r
      }
    ] := by
  llvm_refine
  apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]

theorem udiv_pow2_to_lshr_8 :
    [llvm-definition|
      define i32 @f(i32 %x) {
      entry:
        %r = udiv i32 %x, 8
        ret i32 %r
      }
    ] ⊒ [llvm-definition|
      define i32 @f(i32 %x) {
      entry:
        %r = lshr i32 %x, 3
        ret i32 %r
      }
    ] := by
  llvm_refine
  apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]

theorem urem_pow2_to_and_256 :
    [llvm-definition|
      define i32 @f(i32 %x) {
      entry:
        %r = urem i32 %x, 256
        ret i32 %r
      }
    ] ⊒ [llvm-definition|
      define i32 @f(i32 %x) {
      entry:
        %r = and i32 %x, 255
        ret i32 %r
      }
    ] := by
  llvm_refine
  apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_umod, BitVec.toNat_and]
  exact (Nat.and_two_pow_sub_one_eq_mod _ 8).symm

theorem urem_pow2_to_and_8 :
    [llvm-definition|
      define i32 @f(i32 %x) {
      entry:
        %r = urem i32 %x, 8
        ret i32 %r
      }
    ] ⊒ [llvm-definition|
      define i32 @f(i32 %x) {
      entry:
        %r = and i32 %x, 7
        ret i32 %r
      }
    ] := by
  llvm_refine
  apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_umod, BitVec.toNat_and]
  exact (Nat.and_two_pow_sub_one_eq_mod _ 3).symm

end LeanNanoLlvm.Tests.Rewrites
