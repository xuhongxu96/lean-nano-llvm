import LeanNanoLlvm.Tactic.Refine
import LeanNanoLlvm.AST.Syntax

namespace LeanNanoLlvm.Tests.Rewrites

open LeanNanoLlvm Semantics Refinement
open scoped LeanNanoLlvm.AST.Syntax
theorem br_chain_elim (w : Nat) :
    [llvm-definition|
      define i$(w) @f(i$(w) %x) {
      entry:
        br label %mid
      mid:
        br label %exit
      exit:
        ret i$(w) %x
      }
    ] ⊒ [llvm-definition|
      define i$(w) @f(i$(w) %x) {
      entry:
        ret i$(w) %x
      }
    ] := by llvm_refine

theorem br_single_pred_phi_elim (w : Nat) :
    [llvm-definition|
      define i$(w) @f(i$(w) %x) {
      entry:
        %a = add i$(w) %x, 1
        br label %exit
      exit:
        %r = phi i$(w) [%a, %entry]
        ret i$(w) %r
      }
    ] ⊒ [llvm-definition|
      define i$(w) @f(i$(w) %x) {
      entry:
        %r = add i$(w) %x, 1
        ret i$(w) %r
      }
    ] := by llvm_refine

theorem condBr_diamond_compute_phi (w : Nat) :
    [llvm-definition|
      define i$(w) @f(i1 %c, i$(w) %x) {
      entry:
        br i1 %c, label %t, label %f
      t:
        %a = add i$(w) %x, 1
        br label %merge
      f:
        %b = sub i$(w) %x, 1
        br label %merge
      merge:
        %r = phi i$(w) [%a, %t], [%b, %f]
        ret i$(w) %r
      }
    ] ⊒ [llvm-definition|
      define i$(w) @f(i1 %c, i$(w) %x) {
      entry:
        %a = add i$(w) %x, 1
        %b = sub i$(w) %x, 1
        %r = select i1 %c, i$(w) %a, i$(w) %b
        ret i$(w) %r
      }
    ] := by llvm_refine

theorem condBr_false_fold (w : Nat) :
    [llvm-definition|
      define i$(w) @f(i$(w) %a, i$(w) %b) {
      entry:
        br i1 false, label %t, label %f
      t:
        ret i$(w) %a
      f:
        ret i$(w) %b
      }
    ] ⊒ [llvm-definition|
      define i$(w) @f(i$(w) %a, i$(w) %b) {
      entry:
        ret i$(w) %b
      }
    ] := by llvm_refine

theorem condBr_phi_to_select (w : Nat) :
    [llvm-definition|
      define i$(w) @f(i1 %c, i$(w) %a, i$(w) %b) {
      entry:
        br i1 %c, label %t, label %f
      t:
        br label %merge
      f:
        br label %merge
      merge:
        %r = phi i$(w) [%a, %t], [%b, %f]
        ret i$(w) %r
      }
    ] ⊒ [llvm-definition|
      define i$(w) @f(i1 %c, i$(w) %a, i$(w) %b) {
      entry:
        %r = select i1 %c, i$(w) %a, i$(w) %b
        ret i$(w) %r
      }
    ] := by llvm_refine

theorem condBr_poison_ub (w : Nat) :
    [llvm-definition|
      define i$(w) @f(i$(w) %x) {
      entry:
        br i1 poison, label %t, label %f
      t:
        ret i$(w) 0
      f:
        ret i$(w) 1
      }
    ] ⊒ [llvm-definition|
      define i$(w) @f(i$(w) %x) {
      entry:
        ret i$(w) %x
      }
    ] := by llvm_refine

theorem condBr_same_phi_elim (w : Nat) :
    [llvm-definition|
      define i$(w) @f(i1 %c, i$(w) %x) {
      entry:
        br i1 %c, label %t, label %f
      t:
        br label %merge
      f:
        br label %merge
      merge:
        %r = phi i$(w) [%x, %t], [%x, %f]
        ret i$(w) %r
      }
    ] ⊒ [llvm-definition|
      define i$(w) @f(i1 %c, i$(w) %x) {
      entry:
        ret i$(w) %x
      }
    ] := by llvm_refine

theorem condBr_true_fold (w : Nat) :
    [llvm-definition|
      define i$(w) @f(i$(w) %a, i$(w) %b) {
      entry:
        br i1 true, label %t, label %f
      t:
        ret i$(w) %a
      f:
        ret i$(w) %b
      }
    ] ⊒ [llvm-definition|
      define i$(w) @f(i$(w) %a, i$(w) %b) {
      entry:
        ret i$(w) %a
      }
    ] := by llvm_refine

-- The proof's symbolic execution splits on two branch conditions over a generic width and uses
-- about the default heartbeat budget (200,000); an explicit budget keeps it from failing on small
-- changes to the tactic's bookkeeping.
set_option maxHeartbeats 400000 in
theorem nested_condBr_diamond_to_select (w : Nat) :
    [llvm-definition|
      define i$(w) @f(i1 %c1, i1 %c2, i$(w) %a, i$(w) %b, i$(w) %d) {
      entry:
        br i1 %c1, label %inner, label %outer_f
      inner:
        br i1 %c2, label %t, label %f
      t:
        br label %merge
      f:
        br label %merge
      outer_f:
        br label %merge
      merge:
        %r = phi i$(w) [%a, %t], [%b, %f], [%d, %outer_f]
        ret i$(w) %r
      }
    ] ⊒ [llvm-definition|
      define i$(w) @f(i1 %c1, i1 %c2, i$(w) %a, i$(w) %b, i$(w) %d) {
      entry:
        %s1 = select i1 %c2, i$(w) %a, i$(w) %b
        %r = select i1 %c1, i$(w) %s1, i$(w) %d
        ret i$(w) %r
      }
    ] := by llvm_refine

theorem switch_const_default :
    [llvm-definition|
      define i32 @f() {
      entry:
        switch i32 99, label %dflt [i32 0, label %l0 i32 1, label %l1]
      l0:
        ret i32 10
      l1:
        ret i32 20
      dflt:
        ret i32 30
      }
    ] ⊒ [llvm-definition|
      define i32 @f() {
      entry:
        ret i32 30
      }
    ] := by llvm_refine

theorem switch_const_match :
    [llvm-definition|
      define i32 @f() {
      entry:
        switch i32 1, label %dflt [i32 0, label %l0 i32 1, label %l1]
      l0:
        ret i32 10
      l1:
        ret i32 20
      dflt:
        ret i32 30
      }
    ] ⊒ [llvm-definition|
      define i32 @f() {
      entry:
        ret i32 20
      }
    ] := by llvm_refine

theorem switch_i1_to_select (w : Nat) :
    [llvm-definition|
      define i$(w) @f(i1 %c, i$(w) %a, i$(w) %b) {
      entry:
        switch i1 %c, label %f [i1 1, label %t]
      t:
        br label %merge
      f:
        br label %merge
      merge:
        %r = phi i$(w) [%a, %t], [%b, %f]
        ret i$(w) %r
      }
    ] ⊒ [llvm-definition|
      define i$(w) @f(i1 %c, i$(w) %a, i$(w) %b) {
      entry:
        %r = select i1 %c, i$(w) %a, i$(w) %b
        ret i$(w) %r
      }
    ] := by llvm_refine

theorem switch_poison_ub :
    [llvm-definition|
      define i32 @f() {
      entry:
        switch i32 poison, label %dflt [i32 0, label %l0]
      l0:
        ret i32 10
      dflt:
        ret i32 30
      }
    ] ⊒ [llvm-definition|
      define i32 @f() {
      entry:
        ret i32 42
      }
    ] := by llvm_refine

theorem unreachable_ub (w : Nat) :
    [llvm-definition|
      define i$(w) @f(i$(w) %x) {
      entry:
        unreachable
      }
    ] ⊒ [llvm-definition|
      define i$(w) @f(i$(w) %x) {
      entry:
        ret i$(w) %x
      }
    ] := by llvm_refine

end LeanNanoLlvm.Tests.Rewrites
