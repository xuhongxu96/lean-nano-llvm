import LeanNanoLlvm.Tactic.Refine
import LeanNanoLlvm.AST.Syntax

namespace LeanNanoLlvm.Tests.Rewrites

open LeanNanoLlvm Semantics Refinement
open scoped LeanNanoLlvm.AST.Syntax
theorem fneg_fneg_double :
    [llvm-definition|
      define double @f(double %x) {
      entry:
        %t = fneg double %x
        %r = fneg double %t
        ret double %r
      }
    ] ⊒ [llvm-definition|
      define double @f(double %x) {
      entry:
        ret double %x
      }
    ] := by llvm_refine

theorem fneg_fneg_float :
    [llvm-definition|
      define float @f(float %x) {
      entry:
        %t = fneg float %x
        %r = fneg float %t
        ret float %r
      }
    ] ⊒ [llvm-definition|
      define float @f(float %x) {
      entry:
        ret float %x
      }
    ] := by llvm_refine

theorem fneg_ninf_drop :
    [llvm-definition|
      define double @f(double %x) {
      entry:
        %r = fneg ninf double %x
        ret double %r
      }
    ] ⊒ [llvm-definition|
      define double @f(double %x) {
      entry:
        %r = fneg double %x
        ret double %r
      }
    ] := by llvm_refine

theorem fneg_nnan_drop :
    [llvm-definition|
      define float @f(float %x) {
      entry:
        %r = fneg nnan float %x
        ret float %r
      }
    ] ⊒ [llvm-definition|
      define float @f(float %x) {
      entry:
        %r = fneg float %x
        ret float %r
      }
    ] := by llvm_refine

theorem freeze_add_zero (w : Nat) :
    [llvm-definition|
      define i$(w) @f(i$(w) %x) {
      entry:
        %a = add i$(w) %x, 0
        %r = freeze i$(w) %a
        ret i$(w) %r
      }
    ] ⊒ [llvm-definition|
      define i$(w) @f(i$(w) %x) {
      entry:
        %r = freeze i$(w) %x
        ret i$(w) %r
      }
    ] := by llvm_refine

theorem freeze_idempotent (w : Nat) :
    [llvm-definition|
      define i$(w) @f(i$(w) %x) {
      entry:
        %t = freeze i$(w) %x
        %r = freeze i$(w) %t
        ret i$(w) %r
      }
    ] ⊒ [llvm-definition|
      define i$(w) @f(i$(w) %x) {
      entry:
        %r = freeze i$(w) %x
        ret i$(w) %r
      }
    ] := by llvm_refine

theorem freeze_poison_to_const (w : Nat) :
    [llvm-definition|
      define i$(w) @f() {
      entry:
        %r = freeze i$(w) poison
        ret i$(w) %r
      }
    ] ⊒ [llvm-definition|
      define i$(w) @f() {
      entry:
        ret i$(w) 0
      }
    ] := by llvm_refine

theorem freeze_select_same_arms (w : Nat) :
    [llvm-definition|
      define i$(w) @f(i1 %c, i$(w) %x) {
      entry:
        %fc = freeze i1 %c
        %r = select i1 %fc, i$(w) %x, i$(w) %x
        ret i$(w) %r
      }
    ] ⊒ [llvm-definition|
      define i$(w) @f(i1 %c, i$(w) %x) {
      entry:
        ret i$(w) %x
      }
    ] := by llvm_refine

theorem poison_refines_any (w : Nat) :
    [llvm-definition|
      define i$(w) @f(i$(w) %x) {
      entry:
        ret i$(w) poison
      }
    ] ⊒ [llvm-definition|
      define i$(w) @f(i$(w) %x) {
      entry:
        ret i$(w) %x
      }
    ] := by llvm_refine

end LeanNanoLlvm.Tests.Rewrites
