import LeanNanoLlvm.Tactic.Refine
import LeanNanoLlvm.AST.Syntax

namespace LeanNanoLlvm.Tests.Rewrites

open LeanNanoLlvm Semantics Refinement
open scoped LeanNanoLlvm.AST.Syntax
theorem icmp_eq_add_const (w : Nat) :
    [llvm-definition|
      define i1 @f(i$(w) %x) {
      entry:
        %a = add i$(w) %x, 5
        %r = icmp eq i$(w) %a, 12
        ret i1 %r
      }
    ] ⊒ [llvm-definition|
      define i1 @f(i$(w) %x) {
      entry:
        %r = icmp eq i$(w) %x, 7
        ret i1 %r
      }
    ] := by
  llvm_refine
  rw [Bool.eq_iff_iff]; simp [← BitVec.ofNat_eq_ofNat]; grind

theorem icmp_eq_add_nsw_cancel (w : Nat) :
    [llvm-definition|
      define i1 @f(i$(w) %x, i$(w) %y, i$(w) %c) {
      entry:
        %a = add nsw i$(w) %x, %c
        %b = add nsw i$(w) %y, %c
        %r = icmp eq i$(w) %a, %b
        ret i1 %r
      }
    ] ⊒ [llvm-definition|
      define i1 @f(i$(w) %x, i$(w) %y, i$(w) %c) {
      entry:
        %r = icmp eq i$(w) %x, %y
        ret i1 %r
      }
    ] := by llvm_refine

theorem icmp_eq_freeze_self (w : Nat) :
    [llvm-definition|
      define i1 @f(i$(w) %x) {
      entry:
        %fx = freeze i$(w) %x
        %r = icmp eq i$(w) %fx, %fx
        ret i1 %r
      }
    ] ⊒ [llvm-definition|
      define i1 @f(i$(w) %x) {
      entry:
        ret i1 true
      }
    ] := by llvm_refine

theorem icmp_eq_self (w : Nat) :
    [llvm-definition|
      define i1 @f(i$(w) %x) {
      entry:
        %r = icmp eq i$(w) %x, %x
        ret i1 %r
      }
    ] ⊒ [llvm-definition|
      define i1 @f(i$(w) %x) {
      entry:
        ret i1 true
      }
    ] := by llvm_refine

theorem icmp_eq_sext_injective :
    [llvm-definition|
      define i1 @f(i8 %x, i8 %y) {
      entry:
        %ex = sext i8 %x to i32
        %ey = sext i8 %y to i32
        %r = icmp eq i32 %ex, %ey
        ret i1 %r
      }
    ] ⊒ [llvm-definition|
      define i1 @f(i8 %x, i8 %y) {
      entry:
        %r = icmp eq i8 %x, %y
        ret i1 %r
      }
    ] := by
  llvm_refine
  rw [Bool.eq_iff_iff]; simp; constructor <;> intro h
  · ext i hi; have hbit := congrArg (·[i]) h; simp [BitVec.getElem_signExtend, hi] at hbit; exact hbit
  · subst h; rfl

theorem icmp_eq_sub_zero (w : Nat) :
    [llvm-definition|
      define i1 @f(i$(w) %x, i$(w) %y) {
      entry:
        %d = sub i$(w) %x, %y
        %r = icmp eq i$(w) %d, 0
        ret i1 %r
      }
    ] ⊒ [llvm-definition|
      define i1 @f(i$(w) %x, i$(w) %y) {
      entry:
        %r = icmp eq i$(w) %x, %y
        ret i1 %r
      }
    ] := by
  llvm_refine
  rw [Bool.eq_iff_iff]; simp [← BitVec.ofNat_eq_ofNat]; grind

theorem icmp_eq_xor_zero (w : Nat) :
    [llvm-definition|
      define i1 @f(i$(w) %x, i$(w) %y) {
      entry:
        %d = xor i$(w) %x, %y
        %r = icmp eq i$(w) %d, 0
        ret i1 %r
      }
    ] ⊒ [llvm-definition|
      define i1 @f(i$(w) %x, i$(w) %y) {
      entry:
        %r = icmp eq i$(w) %x, %y
        ret i1 %r
      }
    ] := by llvm_refine

theorem icmp_eq_zext_injective :
    [llvm-definition|
      define i1 @f(i8 %x, i8 %y) {
      entry:
        %ex = zext i8 %x to i32
        %ey = zext i8 %y to i32
        %r = icmp eq i32 %ex, %ey
        ret i1 %r
      }
    ] ⊒ [llvm-definition|
      define i1 @f(i8 %x, i8 %y) {
      entry:
        %r = icmp eq i8 %x, %y
        ret i1 %r
      }
    ] := by llvm_refine

theorem icmp_ne_self (w : Nat) :
    [llvm-definition|
      define i1 @f(i$(w) %x) {
      entry:
        %r = icmp ne i$(w) %x, %x
        ret i1 %r
      }
    ] ⊒ [llvm-definition|
      define i1 @f(i$(w) %x) {
      entry:
        ret i1 false
      }
    ] := by llvm_refine

theorem icmp_samesign_drop (w : Nat) :
    [llvm-definition|
      define i1 @f(i$(w) %x, i$(w) %y) {
      entry:
        %r = icmp samesign ult i$(w) %x, %y
        ret i1 %r
      }
    ] ⊒ [llvm-definition|
      define i1 @f(i$(w) %x, i$(w) %y) {
      entry:
        %r = icmp ult i$(w) %x, %y
        ret i1 %r
      }
    ] := by llvm_refine

end LeanNanoLlvm.Tests.Rewrites
