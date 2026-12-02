import LeanNanoLlvm.Tactic.Refine
import LeanNanoLlvm.AST.Syntax

namespace LeanNanoLlvm.Tests.Rewrites

open LeanNanoLlvm Semantics Refinement
open scoped LeanNanoLlvm.AST.Syntax
theorem ashr_shl_nsw_cancel (w : Nat) :
    [llvm-definition|
      define i$(w) @f(i$(w) %x, i$(w) %c) {
      entry:
        %a = shl nsw i$(w) %x, %c
        %r = ashr i$(w) %a, %c
        ret i$(w) %r
      }
    ] ⊒ [llvm-definition|
      define i$(w) @f(i$(w) %x, i$(w) %c) {
      entry:
        ret i$(w) %x
      }
    ] := by llvm_refine

theorem ashr_zero (w : Nat) :
    [llvm-definition|
      define i$(w) @f(i$(w) %x) {
      entry:
        %r = ashr i$(w) %x, 0
        ret i$(w) %r
      }
    ] ⊒ [llvm-definition|
      define i$(w) @f(i$(w) %x) {
      entry:
        ret i$(w) %x
      }
    ] := by llvm_refine

theorem lshr_exact_drop (w : Nat) :
    [llvm-definition|
      define i$(w) @f(i$(w) %x, i$(w) %y) {
      entry:
        %r = lshr exact i$(w) %x, %y
        ret i$(w) %r
      }
    ] ⊒ [llvm-definition|
      define i$(w) @f(i$(w) %x, i$(w) %y) {
      entry:
        %r = lshr i$(w) %x, %y
        ret i$(w) %r
      }
    ] := by llvm_refine

theorem lshr_shl_nuw_cancel (w : Nat) :
    [llvm-definition|
      define i$(w) @f(i$(w) %x, i$(w) %c) {
      entry:
        %a = shl nuw i$(w) %x, %c
        %r = lshr i$(w) %a, %c
        ret i$(w) %r
      }
    ] ⊒ [llvm-definition|
      define i$(w) @f(i$(w) %x, i$(w) %c) {
      entry:
        ret i$(w) %x
      }
    ] := by llvm_refine

theorem lshr_zero (w : Nat) :
    [llvm-definition|
      define i$(w) @f(i$(w) %x) {
      entry:
        %r = lshr i$(w) %x, 0
        ret i$(w) %r
      }
    ] ⊒ [llvm-definition|
      define i$(w) @f(i$(w) %x) {
      entry:
        ret i$(w) %x
      }
    ] := by llvm_refine

theorem shl_ashr_exact_cancel (w : Nat) :
    [llvm-definition|
      define i$(w) @f(i$(w) %x, i$(w) %c) {
      entry:
        %a = ashr exact i$(w) %x, %c
        %r = shl i$(w) %a, %c
        ret i$(w) %r
      }
    ] ⊒ [llvm-definition|
      define i$(w) @f(i$(w) %x, i$(w) %c) {
      entry:
        ret i$(w) %x
      }
    ] := by llvm_refine

theorem shl_lshr_exact_cancel (w : Nat) :
    [llvm-definition|
      define i$(w) @f(i$(w) %x, i$(w) %c) {
      entry:
        %a = lshr exact i$(w) %x, %c
        %r = shl i$(w) %a, %c
        ret i$(w) %r
      }
    ] ⊒ [llvm-definition|
      define i$(w) @f(i$(w) %x, i$(w) %c) {
      entry:
        ret i$(w) %x
      }
    ] := by llvm_refine

theorem shl_one_add_to_mul3 (w : Nat) :
    [llvm-definition|
      define i$(w) @f(i$(w) %x) {
      entry:
        %s = shl i$(w) %x, 1
        %r = add i$(w) %s, %x
        ret i$(w) %r
      }
    ] ⊒ [llvm-definition|
      define i$(w) @f(i$(w) %x) {
      entry:
        %r = mul i$(w) %x, 3
        ret i$(w) %r
      }
    ] := by
  llvm_refine
  cases w with
  | zero => omega
  | succ n =>
    have h1 : 1 < 2 ^ (n + 1) := Nat.one_lt_two_pow (by omega)
    rw [Nat.mod_eq_of_lt h1]
    apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]; grind

theorem shl_one_to_add (w : Nat) :
    [llvm-definition|
      define i$(w) @f(i$(w) %x) {
      entry:
        %r = shl i$(w) %x, 1
        ret i$(w) %r
      }
    ] ⊒ [llvm-definition|
      define i$(w) @f(i$(w) %x) {
      entry:
        %r = add i$(w) %x, %x
        ret i$(w) %r
      }
    ] := by
  llvm_refine
  cases w with
  | zero => omega
  | succ n =>
    have h1 : 1 < 2 ^ (n + 1) := Nat.one_lt_two_pow (by omega)
    rw [Nat.mod_eq_of_lt h1]
    apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]; grind

theorem shl_two_sub_to_mul3_i32 :
    [llvm-definition|
      define i32 @f(i32 %x) {
      entry:
        %s = shl i32 %x, 2
        %r = sub i32 %s, %x
        ret i32 %r
      }
    ] ⊒ [llvm-definition|
      define i32 @f(i32 %x) {
      entry:
        %r = mul i32 %x, 3
        ret i32 %r
      }
    ] := by llvm_refine

theorem shl_zero (w : Nat) :
    [llvm-definition|
      define i$(w) @f(i$(w) %x) {
      entry:
        %r = shl i$(w) %x, 0
        ret i$(w) %r
      }
    ] ⊒ [llvm-definition|
      define i$(w) @f(i$(w) %x) {
      entry:
        ret i$(w) %x
      }
    ] := by llvm_refine

end LeanNanoLlvm.Tests.Rewrites
