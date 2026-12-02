import LeanNanoLlvm.Tactic.Refine
import LeanNanoLlvm.AST.Syntax

namespace LeanNanoLlvm.Tests.Rewrites

open LeanNanoLlvm Semantics Refinement
open scoped LeanNanoLlvm.AST.Syntax
theorem select_add_zero (w : Nat) :
    [llvm-definition|
      define i$(w) @f(i1 %c, i$(w) %x, i$(w) %y) {
      entry:
        %s = select i1 %c, i$(w) %y, i$(w) 0
        %r = add i$(w) %x, %s
        ret i$(w) %r
      }
    ] ⊒ [llvm-definition|
      define i$(w) @f(i1 %c, i$(w) %x, i$(w) %y) {
      entry:
        %a = add i$(w) %x, %y
        %r = select i1 %c, i$(w) %a, i$(w) %x
        ret i$(w) %r
      }
    ] := by llvm_refine

theorem select_and_cond_to_nested (w : Nat) :
    [llvm-definition|
      define i$(w) @f(i1 %c1, i1 %c2, i$(w) %a, i$(w) %b) {
      entry:
        %andc = and i1 %c1, %c2
        %r = select i1 %andc, i$(w) %a, i$(w) %b
        ret i$(w) %r
      }
    ] ⊒ [llvm-definition|
      define i$(w) @f(i1 %c1, i1 %c2, i$(w) %a, i$(w) %b) {
      entry:
        %s1 = select i1 %c2, i$(w) %a, i$(w) %b
        %r = select i1 %c1, i$(w) %s1, i$(w) %b
        ret i$(w) %r
      }
    ] := by llvm_refine

theorem select_false (w : Nat) :
    [llvm-definition|
      define i$(w) @f(i$(w) %a, i$(w) %b) {
      entry:
        %r = select i1 false, i$(w) %a, i$(w) %b
        ret i$(w) %r
      }
    ] ⊒ [llvm-definition|
      define i$(w) @f(i$(w) %a, i$(w) %b) {
      entry:
        ret i$(w) %b
      }
    ] := by llvm_refine

theorem select_icmp_eq (w : Nat) :
    [llvm-definition|
      define i$(w) @f(i$(w) %x, i$(w) %y) {
      entry:
        %c = icmp eq i$(w) %x, %y
        %r = select i1 %c, i$(w) %x, i$(w) %y
        ret i$(w) %r
      }
    ] ⊒ [llvm-definition|
      define i$(w) @f(i$(w) %x, i$(w) %y) {
      entry:
        ret i$(w) %y
      }
    ] := by llvm_refine

theorem select_icmp_ne (w : Nat) :
    [llvm-definition|
      define i$(w) @f(i$(w) %x, i$(w) %y) {
      entry:
        %c = icmp ne i$(w) %x, %y
        %r = select i1 %c, i$(w) %x, i$(w) %y
        ret i$(w) %r
      }
    ] ⊒ [llvm-definition|
      define i$(w) @f(i$(w) %x, i$(w) %y) {
      entry:
        ret i$(w) %x
      }
    ] := by llvm_refine

theorem select_nested_false_arm (w : Nat) :
    [llvm-definition|
      define i$(w) @f(i1 %c, i$(w) %a, i$(w) %b, i$(w) %d) {
      entry:
        %inner = select i1 %c, i$(w) %b, i$(w) %d
        %r = select i1 %c, i$(w) %a, i$(w) %inner
        ret i$(w) %r
      }
    ] ⊒ [llvm-definition|
      define i$(w) @f(i1 %c, i$(w) %a, i$(w) %b, i$(w) %d) {
      entry:
        %r = select i1 %c, i$(w) %a, i$(w) %d
        ret i$(w) %r
      }
    ] := by llvm_refine

theorem select_nested_true_arm (w : Nat) :
    [llvm-definition|
      define i$(w) @f(i1 %c, i$(w) %a, i$(w) %b, i$(w) %d) {
      entry:
        %inner = select i1 %c, i$(w) %a, i$(w) %b
        %r = select i1 %c, i$(w) %inner, i$(w) %d
        ret i$(w) %r
      }
    ] ⊒ [llvm-definition|
      define i$(w) @f(i1 %c, i$(w) %a, i$(w) %b, i$(w) %d) {
      entry:
        %r = select i1 %c, i$(w) %a, i$(w) %d
        ret i$(w) %r
      }
    ] := by llvm_refine

theorem select_not_cond (w : Nat) :
    [llvm-definition|
      define i$(w) @f(i1 %c, i$(w) %a, i$(w) %b) {
      entry:
        %nc = xor i1 %c, true
        %r = select i1 %nc, i$(w) %a, i$(w) %b
        ret i$(w) %r
      }
    ] ⊒ [llvm-definition|
      define i$(w) @f(i1 %c, i$(w) %a, i$(w) %b) {
      entry:
        %r = select i1 %c, i$(w) %b, i$(w) %a
        ret i$(w) %r
      }
    ] := by llvm_refine

theorem select_or_cond_to_nested (w : Nat) :
    [llvm-definition|
      define i$(w) @f(i1 %c1, i1 %c2, i$(w) %a, i$(w) %b) {
      entry:
        %orc = or i1 %c1, %c2
        %r = select i1 %orc, i$(w) %a, i$(w) %b
        ret i$(w) %r
      }
    ] ⊒ [llvm-definition|
      define i$(w) @f(i1 %c1, i1 %c2, i$(w) %a, i$(w) %b) {
      entry:
        %s1 = select i1 %c2, i$(w) %a, i$(w) %b
        %r = select i1 %c1, i$(w) %a, i$(w) %s1
        ret i$(w) %r
      }
    ] := by llvm_refine

theorem select_or_zero (w : Nat) :
    [llvm-definition|
      define i$(w) @f(i1 %c, i$(w) %x, i$(w) %y) {
      entry:
        %s = select i1 %c, i$(w) %y, i$(w) 0
        %r = or i$(w) %x, %s
        ret i$(w) %r
      }
    ] ⊒ [llvm-definition|
      define i$(w) @f(i1 %c, i$(w) %x, i$(w) %y) {
      entry:
        %a = or i$(w) %x, %y
        %r = select i1 %c, i$(w) %a, i$(w) %x
        ret i$(w) %r
      }
    ] := by llvm_refine

theorem select_poison_arm (w : Nat) :
    [llvm-definition|
      define i$(w) @f(i1 %c, i$(w) %x) {
      entry:
        %r = select i1 %c, i$(w) poison, i$(w) %x
        ret i$(w) %r
      }
    ] ⊒ [llvm-definition|
      define i$(w) @f(i1 %c, i$(w) %x) {
      entry:
        ret i$(w) %x
      }
    ] := by llvm_refine

theorem select_same (w : Nat) :
    [llvm-definition|
      define i$(w) @f(i1 %c, i$(w) %x) {
      entry:
        %r = select i1 %c, i$(w) %x, i$(w) %x
        ret i$(w) %r
      }
    ] ⊒ [llvm-definition|
      define i$(w) @f(i1 %c, i$(w) %x) {
      entry:
        ret i$(w) %x
      }
    ] := by llvm_refine

theorem select_same_arms_to_freeze (w : Nat) :
    [llvm-definition|
      define i$(w) @f(i1 %c, i$(w) %x) {
      entry:
        %r = select i1 %c, i$(w) %x, i$(w) %x
        ret i$(w) %r
      }
    ] ⊒ [llvm-definition|
      define i$(w) @f(i1 %c, i$(w) %x) {
      entry:
        %fc = freeze i1 %c
        %r = select i1 %fc, i$(w) %x, i$(w) %x
        ret i$(w) %r
      }
    ] := by llvm_refine

theorem select_same_cond_false (w : Nat) :
    [llvm-definition|
      define i$(w) @f(i1 %c, i$(w) %a, i$(w) %b, i$(w) %d) {
      entry:
        %s1 = select i1 %c, i$(w) %b, i$(w) %d
        %r = select i1 %c, i$(w) %a, i$(w) %s1
        ret i$(w) %r
      }
    ] ⊒ [llvm-definition|
      define i$(w) @f(i1 %c, i$(w) %a, i$(w) %b, i$(w) %d) {
      entry:
        %r = select i1 %c, i$(w) %a, i$(w) %d
        ret i$(w) %r
      }
    ] := by llvm_refine

theorem select_same_cond_true (w : Nat) :
    [llvm-definition|
      define i$(w) @f(i1 %c, i$(w) %a, i$(w) %b, i$(w) %d) {
      entry:
        %s1 = select i1 %c, i$(w) %a, i$(w) %b
        %r = select i1 %c, i$(w) %s1, i$(w) %d
        ret i$(w) %r
      }
    ] ⊒ [llvm-definition|
      define i$(w) @f(i1 %c, i$(w) %a, i$(w) %b, i$(w) %d) {
      entry:
        %r = select i1 %c, i$(w) %a, i$(w) %d
        ret i$(w) %r
      }
    ] := by llvm_refine

theorem select_sub_zero (w : Nat) :
    [llvm-definition|
      define i$(w) @f(i1 %c, i$(w) %x, i$(w) %y) {
      entry:
        %s = select i1 %c, i$(w) %y, i$(w) 0
        %r = sub i$(w) %x, %s
        ret i$(w) %r
      }
    ] ⊒ [llvm-definition|
      define i$(w) @f(i1 %c, i$(w) %x, i$(w) %y) {
      entry:
        %a = sub i$(w) %x, %y
        %r = select i1 %c, i$(w) %a, i$(w) %x
        ret i$(w) %r
      }
    ] := by llvm_refine

theorem select_true (w : Nat) :
    [llvm-definition|
      define i$(w) @f(i$(w) %a, i$(w) %b) {
      entry:
        %r = select i1 true, i$(w) %a, i$(w) %b
        ret i$(w) %r
      }
    ] ⊒ [llvm-definition|
      define i$(w) @f(i$(w) %a, i$(w) %b) {
      entry:
        ret i$(w) %a
      }
    ] := by llvm_refine

theorem select_xor_zero (w : Nat) :
    [llvm-definition|
      define i$(w) @f(i1 %c, i$(w) %x, i$(w) %y) {
      entry:
        %s = select i1 %c, i$(w) %y, i$(w) 0
        %r = xor i$(w) %x, %s
        ret i$(w) %r
      }
    ] ⊒ [llvm-definition|
      define i$(w) @f(i1 %c, i$(w) %x, i$(w) %y) {
      entry:
        %a = xor i$(w) %x, %y
        %r = select i1 %c, i$(w) %a, i$(w) %x
        ret i$(w) %r
      }
    ] := by llvm_refine

end LeanNanoLlvm.Tests.Rewrites
