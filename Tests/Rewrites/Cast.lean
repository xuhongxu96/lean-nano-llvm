import LeanNanoLlvm.Tactic.Refine
import LeanNanoLlvm.AST.Syntax

namespace LeanNanoLlvm.Tests.Rewrites

open LeanNanoLlvm Semantics Refinement
open scoped LeanNanoLlvm.AST.Syntax
theorem sext_add_nsw_inference :
    [llvm-definition|
      define i16 @f(i8 %x, i8 %y) {
      entry:
        %a = sext i8 %x to i16
        %b = sext i8 %y to i16
        %r = add i16 %a, %b
        ret i16 %r
      }
    ] ⊒ [llvm-definition|
      define i16 @f(i8 %x, i8 %y) {
      entry:
        %a = sext i8 %x to i16
        %b = sext i8 %y to i16
        %r = add nsw i16 %a, %b
        ret i16 %r
      }
    ] := by
  llvm_refine
  simp [BitVec.saddOverflow, BitVec.toInt_signExtend_of_le]
  simp [BitVec.toInt_eq_toNat_cond]; bv_omega

theorem sext_sext :
    [llvm-definition|
      define i32 @f(i8 %x) {
      entry:
        %e1 = sext i8 %x to i16
        %r = sext i16 %e1 to i32
        ret i32 %r
      }
    ] ⊒ [llvm-definition|
      define i32 @f(i8 %x) {
      entry:
        %r = sext i8 %x to i32
        ret i32 %r
      }
    ] := by llvm_refine

theorem sext_sub_nsw_inference :
    [llvm-definition|
      define i16 @f(i8 %x, i8 %y) {
      entry:
        %a = sext i8 %x to i16
        %b = sext i8 %y to i16
        %r = sub i16 %a, %b
        ret i16 %r
      }
    ] ⊒ [llvm-definition|
      define i16 @f(i8 %x, i8 %y) {
      entry:
        %a = sext i8 %x to i16
        %b = sext i8 %y to i16
        %r = sub nsw i16 %a, %b
        ret i16 %r
      }
    ] := by
  llvm_refine
  simp [BitVec.ssubOverflow, BitVec.toInt_signExtend_of_le]
  simp [BitVec.toInt_eq_toNat_cond]; bv_omega

theorem sext_trunc_nsw_cancel :
    [llvm-definition|
      define i32 @f(i32 %x) {
      entry:
        %a = trunc nsw i32 %x to i8
        %r = sext i8 %a to i32
        ret i32 %r
      }
    ] ⊒ [llvm-definition|
      define i32 @f(i32 %x) {
      entry:
        ret i32 %x
      }
    ] := by llvm_refine

theorem trunc_add_zext :
    [llvm-definition|
      define i8 @f(i8 %x, i8 %y) {
      entry:
        %ex = zext i8 %x to i32
        %ey = zext i8 %y to i32
        %s = add i32 %ex, %ey
        %r = trunc i32 %s to i8
        ret i8 %r
      }
    ] ⊒ [llvm-definition|
      define i8 @f(i8 %x, i8 %y) {
      entry:
        %r = add i8 %x, %y
        ret i8 %r
      }
    ] := by llvm_refine

theorem trunc_and_zext :
    [llvm-definition|
      define i8 @f(i8 %x, i8 %y) {
      entry:
        %ex = zext i8 %x to i32
        %ey = zext i8 %y to i32
        %s = and i32 %ex, %ey
        %r = trunc i32 %s to i8
        ret i8 %r
      }
    ] ⊒ [llvm-definition|
      define i8 @f(i8 %x, i8 %y) {
      entry:
        %r = and i8 %x, %y
        ret i8 %r
      }
    ] := by llvm_refine

theorem trunc_nuw_nsw_drop :
    [llvm-definition|
      define i8 @f(i32 %x) {
      entry:
        %r = trunc nuw nsw i32 %x to i8
        ret i8 %r
      }
    ] ⊒ [llvm-definition|
      define i8 @f(i32 %x) {
      entry:
        %r = trunc i32 %x to i8
        ret i8 %r
      }
    ] := by llvm_refine

theorem trunc_sext_self :
    [llvm-definition|
      define i8 @f(i8 %x) {
      entry:
        %e = sext i8 %x to i32
        %r = trunc i32 %e to i8
        ret i8 %r
      }
    ] ⊒ [llvm-definition|
      define i8 @f(i8 %x) {
      entry:
        ret i8 %x
      }
    ] := by llvm_refine

theorem trunc_xor_sext :
    [llvm-definition|
      define i8 @f(i8 %x, i8 %y) {
      entry:
        %ex = sext i8 %x to i32
        %ey = sext i8 %y to i32
        %s = xor i32 %ex, %ey
        %r = trunc i32 %s to i8
        ret i8 %r
      }
    ] ⊒ [llvm-definition|
      define i8 @f(i8 %x, i8 %y) {
      entry:
        %r = xor i8 %x, %y
        ret i8 %r
      }
    ] := by llvm_refine

theorem trunc_zext_self :
    [llvm-definition|
      define i8 @f(i8 %x) {
      entry:
        %e = zext i8 %x to i32
        %r = trunc i32 %e to i8
        ret i8 %r
      }
    ] ⊒ [llvm-definition|
      define i8 @f(i8 %x) {
      entry:
        ret i8 %x
      }
    ] := by llvm_refine

theorem zext_add_nuw_inference :
    [llvm-definition|
      define i16 @f(i8 %x, i8 %y) {
      entry:
        %a = zext i8 %x to i16
        %b = zext i8 %y to i16
        %r = add i16 %a, %b
        ret i16 %r
      }
    ] ⊒ [llvm-definition|
      define i16 @f(i8 %x, i8 %y) {
      entry:
        %a = zext i8 %x to i16
        %b = zext i8 %y to i16
        %r = add nuw i16 %a, %b
        ret i16 %r
      }
    ] := by
  llvm_refine
  simp [BitVec.uaddOverflow]; bv_omega

theorem zext_and_mask_redundant :
    [llvm-definition|
      define i32 @f(i8 %x) {
      entry:
        %e = zext i8 %x to i32
        %r = and i32 %e, 255
        ret i32 %r
      }
    ] ⊒ [llvm-definition|
      define i32 @f(i8 %x) {
      entry:
        %r = zext i8 %x to i32
        ret i32 %r
      }
    ] := by
  llvm_refine
  ext i hi
  simp [BitVec.getElem_setWidth, BitVec.getLsbD_eq_getElem?_getD, getElem?_def]
  split <;> simp; intro h; clear h; revert i; decide

theorem zext_nneg_drop :
    [llvm-definition|
      define i32 @f(i8 %x) {
      entry:
        %r = zext nneg i8 %x to i32
        ret i32 %r
      }
    ] ⊒ [llvm-definition|
      define i32 @f(i8 %x) {
      entry:
        %r = zext i8 %x to i32
        ret i32 %r
      }
    ] := by llvm_refine

theorem zext_nneg_to_sext (w1 w2 : Nat) :
    [llvm-definition|
      define i$(w2) @f(i$(w1) %x) {
      entry:
        %r = zext nneg i$(w1) %x to i$(w2)
        ret i$(w2) %r
      }
    ] ⊒ [llvm-definition|
      define i$(w2) @f(i$(w1) %x) {
      entry:
        %r = sext i$(w1) %x to i$(w2)
        ret i$(w2) %r
      }
    ] := by llvm_refine

theorem zext_trunc_nuw_cancel :
    [llvm-definition|
      define i32 @f(i32 %x) {
      entry:
        %a = trunc nuw i32 %x to i8
        %r = zext i8 %a to i32
        ret i32 %r
      }
    ] ⊒ [llvm-definition|
      define i32 @f(i32 %x) {
      entry:
        ret i32 %x
      }
    ] := by llvm_refine

theorem zext_zext :
    [llvm-definition|
      define i32 @f(i8 %x) {
      entry:
        %e1 = zext i8 %x to i16
        %r = zext i16 %e1 to i32
        ret i32 %r
      }
    ] ⊒ [llvm-definition|
      define i32 @f(i8 %x) {
      entry:
        %r = zext i8 %x to i32
        ret i32 %r
      }
    ] := by llvm_refine

end LeanNanoLlvm.Tests.Rewrites
