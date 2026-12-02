import LeanNanoLlvm.Tactic.Refine
import LeanNanoLlvm.AST.Syntax
import Tests.Rewrites.Common

namespace LeanNanoLlvm.Tests.Alive2

open LeanNanoLlvm Semantics Refinement
open LeanNanoLlvm.Tests.Rewrites
open scoped LeanNanoLlvm.AST.Syntax
/-!
# LLVM PR #242353: `[InstCombine] Fold icmp of add of mul nuw when no multiple is in range`
https://github.com/llvm/llvm-project/pull/242353
Alive2: https://alive2.llvm.org/ce/z/g3oxsD
-/



theorem pr_242353_i32 :
    [llvm-definition|
      define i1 @f(i32 %x) {
      entry:
        %m0 = mul nuw i32 %x, 13
        %a0 = add i32 %m0, -1
        %cmp = icmp ult i32 %a0, 7
        ret i1 %cmp
      }
    ] ⊒ [llvm-definition|
      define i1 @f(i32 %x) {
      entry:
        ret i1 false
      }
    ] := by
  llvm_refine
  have hmul : arg0.toNat * 13 < 2 ^ 32 := by
    simpa [BitVec.umulOverflow] using h
  rw [show (4294967295#32 : BitVec 32) = -(1#32) by decide, ← BitVec.sub_eq_add_neg]
  by_cases h0 : arg0 = 0#32
  · rw [h0]; decide
  · have hx0 : 0 < arg0.toNat := by
      have : arg0.toNat ≠ 0 := fun h => h0 (BitVec.eq_of_toNat_eq h)
      omega
    have hge : 1#32 ≤ arg0 * 13#32 := by
      simp only [BitVec.le_def, BitVec.toNat_mul, BitVec.toNat_ofNat]
      rw [Nat.mod_eq_of_lt (by omega : 13 < 2 ^ 32), Nat.mod_eq_of_lt hmul,
          Nat.mod_eq_of_lt (by omega : 1 < 2 ^ 32)]
      omega
    rw [BitVec.le_def, BitVec.toNat_sub_of_le hge, BitVec.toNat_mul]
    simp only [BitVec.toNat_ofNat]
    rw [Nat.mod_eq_of_lt (by omega : 13 < 2 ^ 32), Nat.mod_eq_of_lt hmul,
        Nat.mod_eq_of_lt (by omega : 1 < 2 ^ 32), Nat.mod_eq_of_lt (by omega : 7 < 2 ^ 32)]
    omega

theorem pr_242353_inverse :
    [llvm-definition|
      define i1 @f(i8 %x) {
      entry:
        %m0 = mul nuw i8 %x, 13
        %a0 = add i8 %m0, -1
        %cmp = icmp ugt i8 %a0, 6
        ret i1 %cmp
      }
    ] ⊒ [llvm-definition|
      define i1 @f(i8 %x) {
      entry:
        ret i1 true
      }
    ] := by
  llvm_refine
  revert arg0; decide

/-!
# LLVM PR #243027: `[InstCombine] Fold and/or of mixed-sign icmps of the same operands`
https://github.com/llvm/llvm-project/pull/243027
Alive2: https://alive2.llvm.org/ce/z/3GAZDD
-/



theorem pr_243027_and_ult_sge :
    [llvm-definition|
      define i1 @f(i8 %x, i8 %y) {
      entry:
        %ult = icmp ult i8 %x, %y
        %sge = icmp sge i8 %x, %y
        %r = and i1 %ult, %sge
        ret i1 %r
      }
    ] ⊒ [llvm-definition|
      define i1 @f(i8 %x, i8 %y) {
      entry:
        %a = icmp sgt i8 %x, -1
        %b = icmp slt i8 %y, 0
        %r = and i1 %a, %b
        ret i1 %r
      }
    ] := by llvm_refine

theorem pr_243027_and_ugt_sle :
    [llvm-definition|
      define i1 @f(i8 %x, i8 %y) {
      entry:
        %ugt = icmp ugt i8 %x, %y
        %sle = icmp sle i8 %x, %y
        %r = and i1 %ugt, %sle
        ret i1 %r
      }
    ] ⊒ [llvm-definition|
      define i1 @f(i8 %x, i8 %y) {
      entry:
        %a = icmp slt i8 %x, 0
        %b = icmp sgt i8 %y, -1
        %r = and i1 %a, %b
        ret i1 %r
      }
    ] := by llvm_refine

/-!
# LLVM PR #243028: `[InstCombine] Fold an icmp into a chain of and/or when it folds with a leaf`
https://github.com/llvm/llvm-project/pull/243028
Alive2: https://alive2.llvm.org/ce/z/euszVD
-/



theorem pr_243028_or_chain (w : Nat) :
    [llvm-definition|
      define i1 @f(i$(w) %x, i$(w) %y, i1 %a, i1 %b) {
      entry:
        %lt = icmp ult i$(w) %x, %y
        %o1 = or i1 %lt, %a
        %o2 = or i1 %o1, %b
        %gt = icmp ugt i$(w) %x, %y
        %r = or i1 %gt, %o2
        ret i1 %r
      }
    ] ⊒ [llvm-definition|
      define i1 @f(i$(w) %x, i$(w) %y, i1 %a, i1 %b) {
      entry:
        %ne = icmp ne i$(w) %x, %y
        %o1 = or i1 %ne, %a
        %r = or i1 %o1, %b
        ret i1 %r
      }
    ] := by llvm_refine

theorem pr_243028_and_chain (w : Nat) :
    [llvm-definition|
      define i1 @f(i$(w) %x, i$(w) %y, i1 %a, i1 %b) {
      entry:
        %ge = icmp uge i$(w) %x, %y
        %a1 = and i1 %ge, %a
        %a2 = and i1 %a1, %b
        %le = icmp ule i$(w) %x, %y
        %r = and i1 %le, %a2
        ret i1 %r
      }
    ] ⊒ [llvm-definition|
      define i1 @f(i$(w) %x, i$(w) %y, i1 %a, i1 %b) {
      entry:
        %eq = icmp eq i$(w) %x, %y
        %a1 = and i1 %eq, %a
        %r = and i1 %a1, %b
        ret i1 %r
      }
    ] := by llvm_refine

/-!
# LLVM PR #243772: `[InstCombine] Fold (X & (Y << Z)) >>u Z --> (X >>u Z) & Y`
https://github.com/llvm/llvm-project/pull/243772

Valid when `Y << Z` is `nuw` (no unsigned bits shifted out).
-/



theorem pr_243772 (w : Nat) :
    [llvm-definition|
      define i$(w) @f(i$(w) %x, i$(w) %y, i$(w) %z) {
      entry:
        %s = shl nuw i$(w) %y, %z
        %a = and i$(w) %x, %s
        %r = lshr i$(w) %a, %z
        ret i$(w) %r
      }
    ] ⊒ [llvm-definition|
      define i$(w) @f(i$(w) %x, i$(w) %y, i$(w) %z) {
      entry:
        %s = lshr i$(w) %x, %z
        %r = and i$(w) %s, %y
        ret i$(w) %r
      }
    ] := by llvm_refine

/-!
# LLVM PR #244365: `[NaryReassociate] Reassociate distributive mul when operands exist`
https://github.com/llvm/llvm-project/pull/244365
Alive2: https://alive2.llvm.org/ce/z/fJjGuD
-/



theorem pr_244365 (w : Nat) :
    [llvm-definition|
      define i$(w) @f(i$(w) %a, i$(w) %b, i$(w) %c) {
      entry:
        %s = add i$(w) %a, %b
        %r = mul i$(w) %s, %c
        ret i$(w) %r
      }
    ] ⊒ [llvm-definition|
      define i$(w) @f(i$(w) %a, i$(w) %b, i$(w) %c) {
      entry:
        %ac = mul i$(w) %a, %c
        %bc = mul i$(w) %b, %c
        %r = add i$(w) %ac, %bc
        ret i$(w) %r
      }
    ] := by llvm_refine

/-!
# LLVM PR #246147: `[InstCombine] Fold mulh with different source widths`
https://github.com/llvm/llvm-project/pull/246147
Alive2: https://alive2.llvm.org/ce/z/WXp95R
-/



theorem pr_246147 :
    [llvm-definition|
      define i16 @f(i8 %a, i4 %b) {
      entry:
        %ea = zext i8 %a to i16
        %eb = zext i4 %b to i16
        %m0 = mul i16 %ea, %eb
        %shr = lshr i16 %m0, 8
        ret i16 %shr
      }
    ] ⊒ [llvm-definition|
      define i16 @f(i8 %a, i4 %b) {
      entry:
        %b8 = zext i4 %b to i8
        %wa = zext i8 %a to i16
        %wb = zext i8 %b8 to i16
        %p = mul i16 %wa, %wb
        %hi = lshr i16 %p, 8
        %m = trunc i16 %hi to i8
        %r = zext i8 %m to i16
        ret i16 %r
      }
    ] := by llvm_refine

/-!
# LLVM PR #246248: `[InstCombine] fold X & C ? (X - C) : (X | C) into X ^ C`
https://github.com/llvm/llvm-project/pull/246248
Alive2: https://alive2.llvm.org/ce/z/PL3XEf
-/



theorem pr_246248 :
    [llvm-definition|
      define i32 @f(i32 %arg0) {
      entry:
        %v0 = and i32 %arg0, 64
        %v1 = icmp eq i32 %v0, 0
        %v2 = or disjoint i32 %arg0, 64
        %v3 = add nsw i32 %arg0, -64
        %v4 = select i1 %v1, i32 %v2, i32 %v3
        ret i32 %v4
      }
    ] ⊒ [llvm-definition|
      define i32 @f(i32 %arg0) {
      entry:
        %v4_opt = xor i32 %arg0, 64
        ret i32 %v4_opt
      }
    ] := by
  -- Two `BitVec` goals remain, one per `select` arm; the `nsw` guard of the `add` arm appears as
  -- the hypothesis `h_1`.
  llvm_refine
  · -- h : arg0 &&& 64#32 = 0#32 ⊢ arg0 ||| 64#32 = arg0 ^^^ 64#32
    ext i hi
    have h0 := congrArg (fun v : BitVec 32 => v[i]'hi) h
    simp at h0 ⊢; grind
  · -- h : ¬arg0 &&& 64#32 = 0#32, h_1 : arg0.saddOverflow 4294967232#32 = false
    -- ⊢ arg0 + 4294967232#32 = arg0 ^^^ 64#32
    have hbit : arg0 &&& 64#32 = 64#32 := by
      ext i hi
      by_cases h6 : i = 6
      · subst h6
        cases hx6 : arg0[6]
        · exfalso; apply h; ext j hj
          by_cases hj6 : j = 6
          · subst hj6; simp [hx6]
          · simp [show (64#32)[j]'hj = false by revert j hj hj6; decide]
        · simp [hx6]
      · simp [show (64#32)[i]'hi = false by revert i hi h6; decide]
    have hx : (arg0 ^^^ 64#32) &&& 64#32 = 0#32 := by
      ext i hi
      have h6 := congrArg (fun v : BitVec 32 => v[i]'hi) hbit
      simp at h6 ⊢; grind
    have hadd : (arg0 ^^^ 64#32) + 64#32 = arg0 := by
      have hor : (arg0 ^^^ 64#32) ||| 64#32 = arg0 := by
        ext i hi
        have h6 := congrArg (fun v : BitVec 32 => v[i]'hi) hbit
        simp at h6 ⊢; grind
      rw [bv_or_eq_add_sub_and, hx, BitVec.sub_zero] at hor
      exact hor
    have hsub : (4294967232#32 : BitVec 32) = -(64#32) := by decide
    rw [hsub, ← BitVec.sub_eq_add_neg]
    have hres := congrArg (· - 64#32) hadd.symm
    simpa [BitVec.add_sub_cancel] using hres

end LeanNanoLlvm.Tests.Alive2
