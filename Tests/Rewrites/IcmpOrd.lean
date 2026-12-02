import LeanNanoLlvm.Tactic.Refine
import LeanNanoLlvm.AST.Syntax

namespace LeanNanoLlvm.Tests.Rewrites

open LeanNanoLlvm Semantics Refinement
open scoped LeanNanoLlvm.AST.Syntax
theorem icmp_sge_zext_zero :
    [llvm-definition|
      define i1 @f(i8 %x) {
      entry:
        %a = zext i8 %x to i32
        %r = icmp sge i32 %a, 0
        ret i1 %r
      }
    ] ⊒ [llvm-definition|
      define i1 @f(i8 %x) {
      entry:
        ret i1 true
      }
    ] := by llvm_refine

theorem icmp_sgt_add_nsw_pos :
    [llvm-definition|
      define i1 @f(i32 %x) {
      entry:
        %a = add nsw i32 %x, 5
        %r = icmp sgt i32 %a, %x
        ret i1 %r
      }
    ] ⊒ [llvm-definition|
      define i1 @f(i32 %x) {
      entry:
        ret i1 true
      }
    ] := by
  llvm_refine
  simp_all [BitVec.slt, BitVec.toInt_add_of_not_saddOverflow, -BitVec.toInt_add]; omega

theorem icmp_sle_add_nsw_cancel (w : Nat) :
    [llvm-definition|
      define i1 @f(i$(w) %x, i$(w) %y, i$(w) %c) {
      entry:
        %a = add nsw i$(w) %x, %c
        %b = add nsw i$(w) %y, %c
        %r = icmp sle i$(w) %a, %b
        ret i1 %r
      }
    ] ⊒ [llvm-definition|
      define i1 @f(i$(w) %x, i$(w) %y, i$(w) %c) {
      entry:
        %r = icmp sle i$(w) %x, %y
        ret i1 %r
      }
    ] := by
  llvm_refine
  simp_all [BitVec.sle, BitVec.toInt_add_of_not_saddOverflow, -BitVec.toInt_add]

theorem icmp_sle_sext_cancel :
    [llvm-definition|
      define i1 @f(i8 %x, i8 %y) {
      entry:
        %a = sext i8 %x to i32
        %b = sext i8 %y to i32
        %r = icmp sle i32 %a, %b
        ret i1 %r
      }
    ] ⊒ [llvm-definition|
      define i1 @f(i8 %x, i8 %y) {
      entry:
        %r = icmp sle i8 %x, %y
        ret i1 %r
      }
    ] := by
  llvm_refine
  simp [BitVec.sle, BitVec.toInt_signExtend_of_le]

theorem icmp_slt_add_nsw_cancel (w : Nat) :
    [llvm-definition|
      define i1 @f(i$(w) %x, i$(w) %y, i$(w) %c) {
      entry:
        %a = add nsw i$(w) %x, %c
        %b = add nsw i$(w) %y, %c
        %r = icmp slt i$(w) %a, %b
        ret i1 %r
      }
    ] ⊒ [llvm-definition|
      define i1 @f(i$(w) %x, i$(w) %y, i$(w) %c) {
      entry:
        %r = icmp slt i$(w) %x, %y
        ret i1 %r
      }
    ] := by
  llvm_refine
  simp_all [BitVec.slt, BitVec.toInt_add_of_not_saddOverflow, -BitVec.toInt_add]

theorem icmp_slt_add_nsw_one_self :
    [llvm-definition|
      define i1 @f(i32 %x) {
      entry:
        %a = add nsw i32 %x, 1
        %r = icmp slt i32 %a, %x
        ret i1 %r
      }
    ] ⊒ [llvm-definition|
      define i1 @f(i32 %x) {
      entry:
        ret i1 false
      }
    ] := by
  llvm_refine
  simp_all [BitVec.slt, BitVec.toInt_add_of_not_saddOverflow, -BitVec.toInt_add]; omega

theorem icmp_slt_self (w : Nat) :
    [llvm-definition|
      define i1 @f(i$(w) %x) {
      entry:
        %r = icmp slt i$(w) %x, %x
        ret i1 %r
      }
    ] ⊒ [llvm-definition|
      define i1 @f(i$(w) %x) {
      entry:
        ret i1 false
      }
    ] := by llvm_refine

theorem icmp_slt_sext_cancel :
    [llvm-definition|
      define i1 @f(i8 %x, i8 %y) {
      entry:
        %a = sext i8 %x to i32
        %b = sext i8 %y to i32
        %r = icmp slt i32 %a, %b
        ret i1 %r
      }
    ] ⊒ [llvm-definition|
      define i1 @f(i8 %x, i8 %y) {
      entry:
        %r = icmp slt i8 %x, %y
        ret i1 %r
      }
    ] := by
  llvm_refine
  simp [BitVec.slt, BitVec.toInt_signExtend_of_le]

theorem icmp_slt_sub_nsw_cancel (w : Nat) :
    [llvm-definition|
      define i1 @f(i$(w) %x, i$(w) %y, i$(w) %c) {
      entry:
        %a = sub nsw i$(w) %x, %c
        %b = sub nsw i$(w) %y, %c
        %r = icmp slt i$(w) %a, %b
        ret i1 %r
      }
    ] ⊒ [llvm-definition|
      define i1 @f(i$(w) %x, i$(w) %y, i$(w) %c) {
      entry:
        %r = icmp slt i$(w) %x, %y
        ret i1 %r
      }
    ] := by
  llvm_refine
  simp_all [BitVec.slt, BitVec.toInt_sub_of_not_ssubOverflow, -BitVec.toInt_sub]

theorem icmp_slt_zext_to_ult :
    [llvm-definition|
      define i1 @f(i8 %x, i8 %y) {
      entry:
        %a = zext i8 %x to i32
        %b = zext i8 %y to i32
        %r = icmp slt i32 %a, %b
        ret i1 %r
      }
    ] ⊒ [llvm-definition|
      define i1 @f(i8 %x, i8 %y) {
      entry:
        %r = icmp ult i8 %x, %y
        ret i1 %r
      }
    ] := by llvm_refine

theorem icmp_ugt_add_nuw_one_self :
    [llvm-definition|
      define i1 @f(i32 %x) {
      entry:
        %a = add nuw i32 %x, 1
        %r = icmp ugt i32 %a, %x
        ret i1 %r
      }
    ] ⊒ [llvm-definition|
      define i1 @f(i32 %x) {
      entry:
        ret i1 true
      }
    ] := by
  llvm_refine
  simp_all [BitVec.lt_def, BitVec.toNat_add_of_not_uaddOverflow, -BitVec.toNat_add]

theorem icmp_ule_add_nuw_cancel (w : Nat) :
    [llvm-definition|
      define i1 @f(i$(w) %x, i$(w) %y, i$(w) %c) {
      entry:
        %a = add nuw i$(w) %x, %c
        %b = add nuw i$(w) %y, %c
        %r = icmp ule i$(w) %a, %b
        ret i1 %r
      }
    ] ⊒ [llvm-definition|
      define i1 @f(i$(w) %x, i$(w) %y, i$(w) %c) {
      entry:
        %r = icmp ule i$(w) %x, %y
        ret i1 %r
      }
    ] := by
  llvm_refine
  simp_all [BitVec.le_def, BitVec.toNat_add_of_not_uaddOverflow, -BitVec.toNat_add]

theorem icmp_ule_self (w : Nat) :
    [llvm-definition|
      define i1 @f(i$(w) %x) {
      entry:
        %r = icmp ule i$(w) %x, %x
        ret i1 %r
      }
    ] ⊒ [llvm-definition|
      define i1 @f(i$(w) %x) {
      entry:
        ret i1 true
      }
    ] := by llvm_refine

theorem icmp_ult_add_nuw_cancel (w : Nat) :
    [llvm-definition|
      define i1 @f(i$(w) %x, i$(w) %y, i$(w) %c) {
      entry:
        %a = add nuw i$(w) %x, %c
        %b = add nuw i$(w) %y, %c
        %r = icmp ult i$(w) %a, %b
        ret i1 %r
      }
    ] ⊒ [llvm-definition|
      define i1 @f(i$(w) %x, i$(w) %y, i$(w) %c) {
      entry:
        %r = icmp ult i$(w) %x, %y
        ret i1 %r
      }
    ] := by
  llvm_refine
  simp_all [BitVec.lt_def, BitVec.toNat_add_of_not_uaddOverflow, -BitVec.toNat_add]

theorem icmp_ult_add_nuw_const :
    [llvm-definition|
      define i1 @f(i32 %x) {
      entry:
        %a = add nuw i32 %x, 10
        %r = icmp ult i32 %a, 10
        ret i1 %r
      }
    ] ⊒ [llvm-definition|
      define i1 @f(i32 %x) {
      entry:
        ret i1 false
      }
    ] := by
  llvm_refine
  simp_all [BitVec.le_def, BitVec.toNat_add_of_not_uaddOverflow, -BitVec.toNat_add]

theorem icmp_ult_self (w : Nat) :
    [llvm-definition|
      define i1 @f(i$(w) %x) {
      entry:
        %r = icmp ult i$(w) %x, %x
        ret i1 %r
      }
    ] ⊒ [llvm-definition|
      define i1 @f(i$(w) %x) {
      entry:
        ret i1 false
      }
    ] := by llvm_refine

theorem icmp_ult_sub_nuw_cancel (w : Nat) :
    [llvm-definition|
      define i1 @f(i$(w) %x, i$(w) %y, i$(w) %c) {
      entry:
        %a = sub nuw i$(w) %x, %c
        %b = sub nuw i$(w) %y, %c
        %r = icmp ult i$(w) %a, %b
        ret i1 %r
      }
    ] ⊒ [llvm-definition|
      define i1 @f(i$(w) %x, i$(w) %y, i$(w) %c) {
      entry:
        %r = icmp ult i$(w) %x, %y
        ret i1 %r
      }
    ] := by
  llvm_refine
  simp_all [BitVec.lt_def, BitVec.usubOverflow, BitVec.toNat_sub_of_not_usubOverflow, -BitVec.toNat_sub]; omega

theorem icmp_ult_sub_nuw_one_self :
    [llvm-definition|
      define i1 @f(i32 %x) {
      entry:
        %a = sub nuw i32 %x, 1
        %r = icmp ult i32 %a, %x
        ret i1 %r
      }
    ] ⊒ [llvm-definition|
      define i1 @f(i32 %x) {
      entry:
        ret i1 true
      }
    ] := by
  llvm_refine
  simp_all [BitVec.lt_def, BitVec.usubOverflow, BitVec.toNat_sub_of_not_usubOverflow, -BitVec.toNat_sub]; omega

theorem icmp_ult_zext_cancel :
    [llvm-definition|
      define i1 @f(i8 %x, i8 %y) {
      entry:
        %a = zext i8 %x to i32
        %b = zext i8 %y to i32
        %r = icmp ult i32 %a, %b
        ret i1 %r
      }
    ] ⊒ [llvm-definition|
      define i1 @f(i8 %x, i8 %y) {
      entry:
        %r = icmp ult i8 %x, %y
        ret i1 %r
      }
    ] := by llvm_refine

end LeanNanoLlvm.Tests.Rewrites
