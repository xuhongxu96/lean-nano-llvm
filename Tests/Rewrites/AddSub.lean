import LeanNanoLlvm.Tactic.Refine
import LeanNanoLlvm.AST.Syntax
import Tests.Rewrites.Common

namespace LeanNanoLlvm.Tests.Rewrites

open LeanNanoLlvm Semantics Refinement
open scoped LeanNanoLlvm.AST.Syntax
theorem abs_neg_nsw (w : Nat) :
    [llvm-definition|
      define i$(w) @f(i$(w) %x) {
      entry:
        %nx = sub nsw i$(w) 0, %x
        %nnx = sub nsw i$(w) 0, %nx
        %c = icmp slt i$(w) %nx, 0
        %r = select i1 %c, i$(w) %nnx, i$(w) %nx
        ret i$(w) %r
      }
    ] ⊒ [llvm-definition|
      define i$(w) @f(i$(w) %x) {
      entry:
        %nx = sub nsw i$(w) 0, %x
        %c = icmp slt i$(w) %x, 0
        %r = select i1 %c, i$(w) %nx, i$(w) %x
        ret i$(w) %r
      }
    ] := by
  llvm_refine
  all_goals
    have hsub := BitVec.toInt_sub_of_not_ssubOverflow (x := 0#w) (y := arg0) (by simp_all)
    simp only [BitVec.zero_sub, BitVec.toInt_zero, Int.zero_sub] at hsub
    apply BitVec.eq_of_toInt_eq
    simp [BitVec.slt, hsub] at *; omega

theorem abs_nonneg_nsw (w : Nat) :
    [llvm-definition|
      define i1 @f(i$(w) %x) {
      entry:
        %neg = sub nsw i$(w) 0, %x
        %c = icmp slt i$(w) %x, 0
        %abs = select i1 %c, i$(w) %neg, i$(w) %x
        %r = icmp sge i$(w) %abs, 0
        ret i1 %r
      }
    ] ⊒ [llvm-definition|
      define i1 @f(i$(w) %x) {
      entry:
        ret i1 true
      }
    ] := by
  llvm_refine
  have hsub := BitVec.toInt_sub_of_not_ssubOverflow (x := 0#w) (y := arg0) (by simp_all)
  simp [BitVec.slt, BitVec.sle] at *; omega

theorem add_comm (w : Nat) :
    [llvm-definition|
      define i$(w) @f(i$(w) %x, i$(w) %y) {
      entry:
        %r = add i$(w) %x, %y
        ret i$(w) %r
      }
    ] ⊒ [llvm-definition|
      define i$(w) @f(i$(w) %x, i$(w) %y) {
      entry:
        %r = add i$(w) %y, %x
        ret i$(w) %r
      }
    ] := by llvm_refine

theorem add_nsw_chain_cancel (w : Nat) :
    [llvm-definition|
      define i$(w) @f(i$(w) %x) {
      entry:
        %t = add nsw i$(w) %x, 1
        %r = add nsw i$(w) %t, -1
        ret i$(w) %r
      }
    ] ⊒ [llvm-definition|
      define i$(w) @f(i$(w) %x) {
      entry:
        ret i$(w) %x
      }
    ] := by llvm_refine

theorem add_nsw_drop (w : Nat) :
    [llvm-definition|
      define i$(w) @f(i$(w) %x, i$(w) %y) {
      entry:
        %r = add nsw i$(w) %x, %y
        ret i$(w) %r
      }
    ] ⊒ [llvm-definition|
      define i$(w) @f(i$(w) %x, i$(w) %y) {
      entry:
        %r = add i$(w) %x, %y
        ret i$(w) %r
      }
    ] := by llvm_refine

theorem add_nuw_drop (w : Nat) :
    [llvm-definition|
      define i$(w) @f(i$(w) %x, i$(w) %y) {
      entry:
        %r = add nuw i$(w) %x, %y
        ret i$(w) %r
      }
    ] ⊒ [llvm-definition|
      define i$(w) @f(i$(w) %x, i$(w) %y) {
      entry:
        %r = add i$(w) %x, %y
        ret i$(w) %r
      }
    ] := by llvm_refine

theorem add_over_select (w : Nat) :
    [llvm-definition|
      define i$(w) @f(i1 %c, i$(w) %a, i$(w) %b, i$(w) %d) {
      entry:
        %s = select i1 %c, i$(w) %a, i$(w) %b
        %r = add i$(w) %s, %d
        ret i$(w) %r
      }
    ] ⊒ [llvm-definition|
      define i$(w) @f(i1 %c, i$(w) %a, i$(w) %b, i$(w) %d) {
      entry:
        %ad = add i$(w) %a, %d
        %bd = add i$(w) %b, %d
        %r = select i1 %c, i$(w) %ad, i$(w) %bd
        ret i$(w) %r
      }
    ] := by llvm_refine

theorem add_poison (w : Nat) :
    [llvm-definition|
      define i$(w) @f(i$(w) %x) {
      entry:
        %r = add i$(w) %x, poison
        ret i$(w) %r
      }
    ] ⊒ [llvm-definition|
      define i$(w) @f(i$(w) %x) {
      entry:
        ret i$(w) 0
      }
    ] := by llvm_refine

theorem add_sub_cancel (w : Nat) :
    [llvm-definition|
      define i$(w) @f(i$(w) %x, i$(w) %y) {
      entry:
        %t = sub i$(w) %x, %y
        %r = add i$(w) %t, %y
        ret i$(w) %r
      }
    ] ⊒ [llvm-definition|
      define i$(w) @f(i$(w) %x, i$(w) %y) {
      entry:
        ret i$(w) %x
      }
    ] := by llvm_refine

theorem add_sub_reassoc_cancel (w : Nat) :
    [llvm-definition|
      define i$(w) @f(i$(w) %x, i$(w) %y, i$(w) %z) {
      entry:
        %a = add i$(w) %x, %y
        %b = add i$(w) %x, %z
        %r = sub i$(w) %a, %b
        ret i$(w) %r
      }
    ] ⊒ [llvm-definition|
      define i$(w) @f(i$(w) %x, i$(w) %y, i$(w) %z) {
      entry:
        %r = sub i$(w) %y, %z
        ret i$(w) %r
      }
    ] := by llvm_refine

theorem add_zero (w : Nat) :
    [llvm-definition|
      define i$(w) @f(i$(w) %x) {
      entry:
        %r = add i$(w) %x, 0
        ret i$(w) %r
      }
    ] ⊒ [llvm-definition|
      define i$(w) @f(i$(w) %x) {
      entry:
        ret i$(w) %x
      }
    ] := by llvm_refine

theorem neg_neg (w : Nat) :
    [llvm-definition|
      define i$(w) @f(i$(w) %x) {
      entry:
        %t = sub i$(w) 0, %x
        %r = sub i$(w) 0, %t
        ret i$(w) %r
      }
    ] ⊒ [llvm-definition|
      define i$(w) @f(i$(w) %x) {
      entry:
        ret i$(w) %x
      }
    ] := by llvm_refine

theorem neg_not_to_add_one (w : Nat) :
    [llvm-definition|
      define i$(w) @f(i$(w) %x) {
      entry:
        %nx = xor i$(w) %x, -1
        %r = sub i$(w) 0, %nx
        ret i$(w) %r
      }
    ] ⊒ [llvm-definition|
      define i$(w) @f(i$(w) %x) {
      entry:
        %r = add i$(w) %x, 1
        ret i$(w) %r
      }
    ] := by
  llvm_refine
  simp only [xor_neg_one, not_eq_neg_sub_one, BitVec.sub_eq_add_neg]; grind

theorem neg_sub_swap (w : Nat) :
    [llvm-definition|
      define i$(w) @f(i$(w) %x, i$(w) %y) {
      entry:
        %d = sub i$(w) %x, %y
        %r = sub i$(w) 0, %d
        ret i$(w) %r
      }
    ] ⊒ [llvm-definition|
      define i$(w) @f(i$(w) %x, i$(w) %y) {
      entry:
        %r = sub i$(w) %y, %x
        ret i$(w) %r
      }
    ] := by llvm_refine

theorem sub_add_cancel (w : Nat) :
    [llvm-definition|
      define i$(w) @f(i$(w) %x, i$(w) %y) {
      entry:
        %t = add i$(w) %x, %y
        %r = sub i$(w) %t, %y
        ret i$(w) %r
      }
    ] ⊒ [llvm-definition|
      define i$(w) @f(i$(w) %x, i$(w) %y) {
      entry:
        ret i$(w) %x
      }
    ] := by llvm_refine

theorem sub_freeze_self (w : Nat) :
    [llvm-definition|
      define i$(w) @f(i$(w) %x) {
      entry:
        %fx = freeze i$(w) %x
        %r = sub i$(w) %fx, %fx
        ret i$(w) %r
      }
    ] ⊒ [llvm-definition|
      define i$(w) @f(i$(w) %x) {
      entry:
        ret i$(w) 0
      }
    ] := by llvm_refine

theorem sub_neg_to_add (w : Nat) :
    [llvm-definition|
      define i$(w) @f(i$(w) %x, i$(w) %y) {
      entry:
        %ny = sub i$(w) 0, %y
        %r = sub i$(w) %x, %ny
        ret i$(w) %r
      }
    ] ⊒ [llvm-definition|
      define i$(w) @f(i$(w) %x, i$(w) %y) {
      entry:
        %r = add i$(w) %x, %y
        ret i$(w) %r
      }
    ] := by llvm_refine

theorem sub_not_x_eq_add_x_1 (w : Nat) :
    [llvm-definition|
      define i$(w) @f(i$(w) %x, i$(w) %y) {
      entry:
        %nx = xor i$(w) %x, -1
        %r = sub i$(w) %y, %nx
        ret i$(w) %r
      }
    ] ⊒ [llvm-definition|
      define i$(w) @f(i$(w) %x, i$(w) %y) {
      entry:
        %a = add i$(w) %y, %x
        %r = add i$(w) %a, 1
        ret i$(w) %r
      }
    ] := by
  llvm_refine
  simp only [xor_neg_one, not_eq_neg_sub_one, BitVec.sub_eq_add_neg]; grind

theorem sub_nsw_drop (w : Nat) :
    [llvm-definition|
      define i$(w) @f(i$(w) %x, i$(w) %y) {
      entry:
        %r = sub nsw i$(w) %x, %y
        ret i$(w) %r
      }
    ] ⊒ [llvm-definition|
      define i$(w) @f(i$(w) %x, i$(w) %y) {
      entry:
        %r = sub i$(w) %x, %y
        ret i$(w) %r
      }
    ] := by llvm_refine

theorem sub_self (w : Nat) :
    [llvm-definition|
      define i$(w) @f(i$(w) %x) {
      entry:
        %r = sub i$(w) %x, %x
        ret i$(w) %r
      }
    ] ⊒ [llvm-definition|
      define i$(w) @f(i$(w) %x) {
      entry:
        ret i$(w) 0
      }
    ] := by llvm_refine

theorem sub_zero (w : Nat) :
    [llvm-definition|
      define i$(w) @f(i$(w) %x) {
      entry:
        %r = sub i$(w) %x, 0
        ret i$(w) %r
      }
    ] ⊒ [llvm-definition|
      define i$(w) @f(i$(w) %x) {
      entry:
        ret i$(w) %x
      }
    ] := by llvm_refine

end LeanNanoLlvm.Tests.Rewrites
