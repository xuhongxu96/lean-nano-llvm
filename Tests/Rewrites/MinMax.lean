import LeanNanoLlvm.Tactic.Refine
import LeanNanoLlvm.AST.Syntax

namespace LeanNanoLlvm.Tests.Rewrites

open LeanNanoLlvm Semantics Refinement
open scoped LeanNanoLlvm.AST.Syntax
theorem smax_comm (w : Nat) :
    [llvm-definition|
      define i$(w) @f(i$(w) %x, i$(w) %y) {
      entry:
        %c = icmp sgt i$(w) %x, %y
        %r = select i1 %c, i$(w) %x, i$(w) %y
        ret i$(w) %r
      }
    ] ⊒ [llvm-definition|
      define i$(w) @f(i$(w) %x, i$(w) %y) {
      entry:
        %c = icmp sgt i$(w) %y, %x
        %r = select i1 %c, i$(w) %y, i$(w) %x
        ret i$(w) %r
      }
    ] := by
  llvm_refine
  all_goals (repeat' split) <;> (try rfl) <;>
    (apply BitVec.eq_of_toInt_eq; simp [BitVec.slt] at *; omega)

theorem smin_assoc (w : Nat) :
    [llvm-definition|
      define i$(w) @f(i$(w) %x, i$(w) %y, i$(w) %z) {
      entry:
        %c1 = icmp slt i$(w) %x, %y
        %m1 = select i1 %c1, i$(w) %x, i$(w) %y
        %c2 = icmp slt i$(w) %m1, %z
        %r = select i1 %c2, i$(w) %m1, i$(w) %z
        ret i$(w) %r
      }
    ] ⊒ [llvm-definition|
      define i$(w) @f(i$(w) %x, i$(w) %y, i$(w) %z) {
      entry:
        %c1 = icmp slt i$(w) %y, %z
        %m1 = select i1 %c1, i$(w) %y, i$(w) %z
        %c2 = icmp slt i$(w) %x, %m1
        %r = select i1 %c2, i$(w) %x, i$(w) %m1
        ret i$(w) %r
      }
    ] := by
  llvm_refine
  all_goals (repeat' split) <;> (try rfl) <;>
    (apply BitVec.eq_of_toInt_eq; simp [BitVec.slt] at *; omega)

theorem smin_comm (w : Nat) :
    [llvm-definition|
      define i$(w) @f(i$(w) %x, i$(w) %y) {
      entry:
        %c = icmp slt i$(w) %x, %y
        %r = select i1 %c, i$(w) %x, i$(w) %y
        ret i$(w) %r
      }
    ] ⊒ [llvm-definition|
      define i$(w) @f(i$(w) %x, i$(w) %y) {
      entry:
        %c = icmp slt i$(w) %y, %x
        %r = select i1 %c, i$(w) %y, i$(w) %x
        ret i$(w) %r
      }
    ] := by
  llvm_refine
  all_goals (repeat' split) <;> (try rfl) <;>
    (apply BitVec.eq_of_toInt_eq; simp [BitVec.slt] at *; omega)

theorem umax_comm (w : Nat) :
    [llvm-definition|
      define i$(w) @f(i$(w) %x, i$(w) %y) {
      entry:
        %c = icmp ugt i$(w) %x, %y
        %r = select i1 %c, i$(w) %x, i$(w) %y
        ret i$(w) %r
      }
    ] ⊒ [llvm-definition|
      define i$(w) @f(i$(w) %x, i$(w) %y) {
      entry:
        %c = icmp ugt i$(w) %y, %x
        %r = select i1 %c, i$(w) %y, i$(w) %x
        ret i$(w) %r
      }
    ] := by llvm_refine

theorem umax_umin_absorb (w : Nat) :
    [llvm-definition|
      define i$(w) @f(i$(w) %x, i$(w) %y) {
      entry:
        %c1 = icmp ult i$(w) %x, %y
        %mn = select i1 %c1, i$(w) %x, i$(w) %y
        %c2 = icmp ugt i$(w) %x, %mn
        %r = select i1 %c2, i$(w) %x, i$(w) %mn
        ret i$(w) %r
      }
    ] ⊒ [llvm-definition|
      define i$(w) @f(i$(w) %x, i$(w) %y) {
      entry:
        ret i$(w) %x
      }
    ] := by llvm_refine

theorem umax_zero (w : Nat) :
    [llvm-definition|
      define i$(w) @f(i$(w) %x) {
      entry:
        %c = icmp ugt i$(w) %x, 0
        %r = select i1 %c, i$(w) %x, i$(w) 0
        ret i$(w) %r
      }
    ] ⊒ [llvm-definition|
      define i$(w) @f(i$(w) %x) {
      entry:
        ret i$(w) %x
      }
    ] := by llvm_refine

theorem umin_assoc (w : Nat) :
    [llvm-definition|
      define i$(w) @f(i$(w) %x, i$(w) %y, i$(w) %z) {
      entry:
        %c1 = icmp ult i$(w) %x, %y
        %m1 = select i1 %c1, i$(w) %x, i$(w) %y
        %c2 = icmp ult i$(w) %m1, %z
        %r = select i1 %c2, i$(w) %m1, i$(w) %z
        ret i$(w) %r
      }
    ] ⊒ [llvm-definition|
      define i$(w) @f(i$(w) %x, i$(w) %y, i$(w) %z) {
      entry:
        %c1 = icmp ult i$(w) %y, %z
        %m1 = select i1 %c1, i$(w) %y, i$(w) %z
        %c2 = icmp ult i$(w) %x, %m1
        %r = select i1 %c2, i$(w) %x, i$(w) %m1
        ret i$(w) %r
      }
    ] := by llvm_refine

theorem umin_comm (w : Nat) :
    [llvm-definition|
      define i$(w) @f(i$(w) %x, i$(w) %y) {
      entry:
        %c = icmp ult i$(w) %x, %y
        %r = select i1 %c, i$(w) %x, i$(w) %y
        ret i$(w) %r
      }
    ] ⊒ [llvm-definition|
      define i$(w) @f(i$(w) %x, i$(w) %y) {
      entry:
        %c = icmp ult i$(w) %y, %x
        %r = select i1 %c, i$(w) %y, i$(w) %x
        ret i$(w) %r
      }
    ] := by llvm_refine

theorem umin_idempotent (w : Nat) :
    [llvm-definition|
      define i$(w) @f(i$(w) %x) {
      entry:
        %c = icmp ult i$(w) %x, %x
        %r = select i1 %c, i$(w) %x, i$(w) %x
        ret i$(w) %r
      }
    ] ⊒ [llvm-definition|
      define i$(w) @f(i$(w) %x) {
      entry:
        ret i$(w) %x
      }
    ] := by llvm_refine

theorem umin_umax_absorb (w : Nat) :
    [llvm-definition|
      define i$(w) @f(i$(w) %x, i$(w) %y) {
      entry:
        %c1 = icmp ugt i$(w) %x, %y
        %mx = select i1 %c1, i$(w) %x, i$(w) %y
        %c2 = icmp ult i$(w) %x, %mx
        %r = select i1 %c2, i$(w) %x, i$(w) %mx
        ret i$(w) %r
      }
    ] ⊒ [llvm-definition|
      define i$(w) @f(i$(w) %x, i$(w) %y) {
      entry:
        ret i$(w) %x
      }
    ] := by llvm_refine

theorem umin_zero (w : Nat) :
    [llvm-definition|
      define i$(w) @f(i$(w) %x) {
      entry:
        %c = icmp ult i$(w) %x, 0
        %r = select i1 %c, i$(w) %x, i$(w) 0
        ret i$(w) %r
      }
    ] ⊒ [llvm-definition|
      define i$(w) @f(i$(w) %x) {
      entry:
        ret i$(w) 0
      }
    ] := by llvm_refine

end LeanNanoLlvm.Tests.Rewrites
