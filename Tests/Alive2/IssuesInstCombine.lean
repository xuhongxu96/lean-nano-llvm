import LeanNanoLlvm.Tactic.Refine
import LeanNanoLlvm.AST.Syntax

namespace LeanNanoLlvm.Tests.Alive2

open LeanNanoLlvm Semantics Refinement
open scoped LeanNanoLlvm.AST.Syntax
/-!
# LLVM Issue #42398: `[InstCombine] fold clamp of 2-value range`
https://github.com/llvm/llvm-project/issues/42398

`smax(smin(x, C1), C1 - 1) -> zext(x >s C1 - 1) + (C1 - 1)` (instantiated with `C1 = 10, C2 = 9`).
-/



theorem issue_42398 :
    [llvm-definition|
      define i32 @f(i32 %num) {
      entry:
        %cmp1 = icmp slt i32 %num, 10
        %s1 = select i1 %cmp1, i32 %num, i32 10
        %cmp2 = icmp sgt i32 %s1, 9
        %r = select i1 %cmp2, i32 %s1, i32 9
        ret i32 %r
      }
    ] ⊒ [llvm-definition|
      define i32 @f(i32 %num) {
      entry:
        %cmp3 = icmp sgt i32 %num, 9
        %z = zext i1 %cmp3 to i32
        %r = add i32 %z, 9
        ret i32 %r
      }
    ] := by llvm_refine

/-!
# LLVM Issue #51744: `[InstCombine] fold multiply and equality compare with constant`
https://github.com/llvm/llvm-project/issues/51744

`(mul i32 %x, 1355350016) == 65536 -> (trunc i32 %x to i16) == 51577`
since `0x50c90000 = 0x50c9 * 2^16` and `0x50c9 * 0xc979 ≡ 1 (mod 2^16)`.
-/



theorem issue_51744 :
    [llvm-definition|
      define i1 @f(i32 %x) {
      entry:
        %m = mul i32 %x, 1355350016
        %r = icmp eq i32 %m, 65536
        ret i1 %r
      }
    ] ⊒ [llvm-definition|
      define i1 @f(i32 %x) {
      entry:
        %t = trunc i32 %x to i16
        %r = icmp eq i16 %t, 51577
        ret i1 %r
      }
    ] := by
  llvm_refine
  rw [Bool.eq_iff_iff]; simp only [beq_iff_eq]
  have hsh : ∀ a : BitVec 32, a * 65536#32 = a <<< 16 := by
    intro a; rw [BitVec.shiftLeft_eq_mul_twoPow, show BitVec.twoPow 32 16 = 65536#32 by decide]
  have hc1 : (1355350016#32 : BitVec 32) * 51577#32 = 65536#32 := by decide
  have hc2 : (1355350016#32 : BitVec 32) = 65536#32 * 20681#32 := by decide
  have hc3 : ((51577#32 : BitVec 32) <<< 16) * 20681#32 = 65536#32 := by decide
  have hbits : BitVec.setWidth 16 (51577#32) = 51577#16 := by decide
  have hiff : ∀ a b : BitVec 32,
      a <<< 16 = b <<< 16 ↔ BitVec.setWidth 16 a = BitVec.setWidth 16 b := by
    intro a b; constructor
    · intro h; ext i hi
      have hi32 : i + 16 < 32 := by omega
      have hget := congrArg (fun v : BitVec 32 => v[i + 16]'hi32) h
      simpa [hi, show ¬(i + 16 < 16) by omega, show i + 16 - 16 = i by omega] using hget
    · intro h; ext i hi
      by_cases h16 : i < 16
      · simp [h16]
      · have hi16 : i - 16 < 16 := by omega
        have hget := congrArg (fun v : BitVec 16 => v[i - 16]'hi16) h
        simpa [h16, hi16] using hget
  constructor
  · intro h
    have hmul : (arg0 * 1355350016#32) * 51577#32 = 65536#32 * 51577#32 := congrArg (· * 51577#32) h
    rw [BitVec.mul_assoc, hc1, BitVec.mul_comm 65536#32 51577#32, hsh, hsh] at hmul
    rw [← hbits]; exact (hiff arg0 51577#32).mp hmul
  · intro h
    rw [← hbits] at h
    rw [hc2, ← BitVec.mul_assoc, hsh, (hiff arg0 51577#32).mpr h, hc3]

/-!
# LLVM Issue #137161: `[InstCombine] Fold (X == 0 ? Y : 0) | X to X == 0 ? Y : X`
https://github.com/llvm/llvm-project/issues/137161
-/



theorem issue_137161 (w : Nat) :
    [llvm-definition|
      define i$(w) @f(i$(w) %x, i$(w) %y) {
      entry:
        %c = icmp eq i$(w) %x, 0
        %s = select i1 %c, i$(w) %y, i$(w) 0
        %r = or i$(w) %s, %x
        ret i$(w) %r
      }
    ] ⊒ [llvm-definition|
      define i$(w) @f(i$(w) %x, i$(w) %y) {
      entry:
        %c = icmp eq i$(w) %x, 0
        %r = select i1 %c, i$(w) %y, i$(w) %x
        ret i$(w) %r
      }
    ] := by llvm_refine

/-!
# LLVM Issue #163093: `fold max(0, a-b) + (b-x) == 0 into select(a<0 ? b : a) == x`
https://github.com/llvm/llvm-project/issues/163093
-/



theorem issue_163093 (w : Nat) :
    [llvm-definition|
      define i1 @f(i$(w) %arg0, i$(w) %v1, i$(w) %v3) {
      entry:
        %v4 = sub i$(w) %v1, %v3
        %v5 = icmp slt i$(w) %v1, 0
        %v6 = select i1 %v5, i$(w) 0, i$(w) %v4
        %v7 = sub i$(w) %v3, %arg0
        %v8 = add i$(w) %v7, %v6
        %v9 = icmp eq i$(w) %v8, 0
        ret i1 %v9
      }
    ] ⊒ [llvm-definition|
      define i1 @f(i$(w) %arg0, i$(w) %v1, i$(w) %v3) {
      entry:
        %v4 = icmp slt i$(w) %v1, 0
        %v5 = select i1 %v4, i$(w) %v3, i$(w) %v1
        %v6 = sub i$(w) %v5, %arg0
        %v7 = icmp eq i$(w) %v6, 0
        ret i1 %v7
      }
    ] := by llvm_refine

/-!
# LLVM Issue #223251: `[InstCombine] Fold range-with-hole test to direct inequality checks`
https://github.com/llvm/llvm-project/issues/223251

`((x - 8) >u 2) || ((x - 8) == 1) -> (x != 8) && (x != 10)` (on `i8`).
-/



theorem issue_223251 :
    [llvm-definition|
      define i1 @f(i8 %x) {
      entry:
        %v1 = add i8 %x, -8
        %v3 = icmp ugt i8 %v1, 2
        %v5 = icmp eq i8 %v1, 1
        %r = or i1 %v3, %v5
        ret i1 %r
      }
    ] ⊒ [llvm-definition|
      define i1 @f(i8 %x) {
      entry:
        %a = icmp ne i8 %x, 8
        %b = icmp ne i8 %x, 10
        %r = and i1 %a, %b
        ret i1 %r
      }
    ] := by llvm_refine

/-!
# LLVM Issue #223348: `[InstCombine] Fold x > -x to x > 0 without nsw`
https://github.com/llvm/llvm-project/issues/223348

Valid even without `nsw`: at `0` and `INT_MIN`, `x == -x` so `x >s -x` is `false`,
matching `x >s 0`.
-/



theorem issue_223348 :
    [llvm-definition|
      define i1 @f(i32 %x) {
      entry:
        %neg = sub i32 0, %x
        %r = icmp sgt i32 %x, %neg
        ret i1 %r
      }
    ] ⊒ [llvm-definition|
      define i1 @f(i32 %x) {
      entry:
        %r = icmp sgt i32 %x, 0
        ret i1 %r
      }
    ] := by llvm_refine

-- LLVM Issue #237771: `[InstCombine] Missed fold: two range checks differing by one bit, when each arm returns a value`
-- https://github.com/llvm/llvm-project/issues/237771



theorem issue_237771 :
    [llvm-definition|
      define i32 @f(i8 %c) {
      entry:
        %z = zext i8 %c to i32
        %a1 = add i8 %c, -97
        %c1 = icmp ult i8 %a1, 6
        br i1 %c1, label %lower, label %upper
      lower:
        %v1 = add nsw i32 %z, -87
        br label %join
      upper:
        %a2 = add i8 %c, -65
        %c2 = icmp ult i8 %a2, 6
        %v2 = add nsw i32 %z, -55
        %v3 = select i1 %c2, i32 %v2, i32 -1
        br label %join
      join:
        %r = phi i32 [%v1, %lower], [%v3, %upper]
        ret i32 %r
      }
    ] ⊒ [llvm-definition|
      define i32 @f(i8 %c) {
      entry:
        %t1 = zext i8 %c to i32
        %t2 = or i32 %t1, 32
        %t3 = add i32 %t2, -97
        %t4 = icmp ult i32 %t3, 6
        %t5 = add i32 %t2, -87
        %t6 = select i1 %t4, i32 %t5, i32 -1
        ret i32 %t6
      }
    ] := by
  llvm_bv
  -- Every leaf is about the 8-bit argument alone; the `nsw` guards are not needed. Check all 256 values.
  · revert arg0; decide
  · clear h_1; revert arg0; decide
  · clear h; revert arg0; decide

-- LLVM Issue #237772: `[CVP] X urem Y is not expanded when the largest X is exactly 2*Y`
-- https://github.com/llvm/llvm-project/issues/237772



theorem issue_237772 :
    [llvm-definition|
      define i16 @f(i8 %a, i8 %b) {
      entry:
        %x = zext i8 %a to i16
        %y = zext i8 %b to i16
        %s = add nuw nsw i16 %x, %y
        %r = urem i16 %s, 255
        ret i16 %r
      }
    ] ⊒ [llvm-definition|
      define i16 @f(i8 %a, i8 %b) {
      entry:
        %x = zext i8 %a to i16
        %y = zext i8 %b to i16
        %s = add nuw nsw i16 %x, %y
        %lt = icmp ult i16 %s, 255
        %sub0 = add nsw i16 %s, -255
        %sel = select i1 %lt, i16 %s, i16 %sub0
        %top = icmp eq i16 %s, 510
        %r = select i1 %top, i16 0, i16 %sel
        ret i16 %r
      }
    ] := by
  llvm_refine
  all_goals
    have hlt : (BitVec.setWidth 16 arg0 + BitVec.setWidth 16 arg1).toNat ≤ 510 := by
      have ha := arg0.isLt; have hb := arg1.isLt
      simp [BitVec.toNat_add, BitVec.toNat_setWidth]; omega
    generalize BitVec.setWidth 16 arg0 + BitVec.setWidth 16 arg1 = s at hlt h h_1 ⊢
    have hne510 : s.toNat ≠ 510 := fun h' => h (BitVec.eq_of_toNat_eq h')
    have hge : 255 ≤ s.toNat := by simpa [BitVec.le_def] using h_1
  · simp [BitVec.saddOverflow, BitVec.toInt_eq_toNat_cond]; omega
  · rw [show (65281#16 : BitVec 16) = -(255#16) by decide, ← BitVec.sub_eq_add_neg]
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_umod, BitVec.toNat_sub_of_le h_1]
    simp only [BitVec.toNat_ofNat]
    rw [Nat.mod_eq_of_lt (by omega : 255 < 2 ^ 16)]; omega

/-!
# LLVM Issue #238695: `[InstCombine] Missed optimization: fold ((x & (3 << n)) >> n) to ((x >> n) & 3)`
https://github.com/llvm/llvm-project/issues/238695
Alive2: https://alive2.llvm.org/ce/z/9bj492
-/



theorem issue_238695 :
    [llvm-definition|
      define i32 @f(i32 %x, i32 %n) {
      entry:
        %m = shl i32 3, %n
        %a = and i32 %x, %m
        %r = lshr i32 %a, %n
        ret i32 %r
      }
    ] ⊒ [llvm-definition|
      define i32 @f(i32 %x, i32 %n) {
      entry:
        %s = lshr i32 %x, %n
        %r = and i32 %s, 3
        ret i32 %r
      }
    ] := by llvm_refine

end LeanNanoLlvm.Tests.Alive2
