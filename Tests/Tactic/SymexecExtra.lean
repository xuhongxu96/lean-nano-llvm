import LeanNanoLlvm.Tactic.Symexec
import LeanNanoLlvm.Refinement.ExecStep
import LeanNanoLlvm.AST.Syntax

/-!
# Tactic Unit Tests: `Symexec` Instruction, Control-Flow, Split, and Helper Branches

Complements `Tests/Tactic/Symexec.lean` by exercising every remaining branch of
`LeanNanoLlvm/Tactic/Symexec.lean`: `icmp`, `select`, `conversionOp`, `floatUnaryOp`,
`freeze` (value + poison), `retVoid`, `br` on target, `condBr` on target, `switch` (poison +
symbolic `h_sw*`), `noundef`/`range` value attributes, `trySplitBranchValue`, `trySplitIte`,
external calls (`stepByExec`, `trySplitExtResult`, `tryFinishHalted` refined writes),
and direct helper tactics (`llvm_simp_after_step`, `llvm_norm_nocapture`, `llvm_reveal_config`,
`llvm_exec_step`).
-/

namespace LeanNanoLlvm.Tests.Tactic.SymexecExtra

open LeanNanoLlvm Semantics Refinement
open scoped LeanNanoLlvm.AST.Syntax

/-! ### Instruction & terminator branches (`stepSourceAction` & `stepTargetAction`) -/

/-- `icmp` on both source and target. -/
theorem icmp_both_sides (w : Nat) :
    [llvm-definition|
      define i1 @f(i$(w) %x) {
      entry:
        %c = icmp eq i$(w) %x, %x
        ret i1 %c
      }
    ] ⊒ [llvm-definition|
      define i1 @f(i$(w) %x) {
      entry:
        %c = icmp eq i$(w) %x, %x
        ret i1 %c
      }
    ] := by
  llvm_intro
  llvm_symexec
  exact RegisterValue.IsRefinedBy.refl _

/-- `select` on both source and target. -/
theorem select_both_sides (w : Nat) :
    [llvm-definition|
      define i$(w) @f(i1 %c, i$(w) %a, i$(w) %b) {
      entry:
        %r = select i1 %c, i$(w) %a, i$(w) %b
        ret i$(w) %r
      }
    ] ⊒ [llvm-definition|
      define i$(w) @f(i1 %c, i$(w) %a, i$(w) %b) {
      entry:
        %r = select i1 %c, i$(w) %a, i$(w) %b
        ret i$(w) %r
      }
    ] := by
  llvm_intro
  llvm_symexec
  exact RegisterValue.IsRefinedBy.refl _

/-- `conversionOp` (`zext` + `trunc`) on both source and target. -/
theorem zext_trunc_both_sides :
    [llvm-definition|
      define i8 @f(i8 %x) {
      entry:
        %a = zext i8 %x to i16
        %b = trunc i16 %a to i8
        ret i8 %b
      }
    ] ⊒ [llvm-definition|
      define i8 @f(i8 %x) {
      entry:
        %a = zext i8 %x to i16
        %b = trunc i16 %a to i8
        ret i8 %b
      }
    ] := by
  llvm_intro
  llvm_symexec
  exact RegisterValue.IsRefinedBy.refl _

/-- `floatUnaryOp` (`fneg` without `nsz`) on both source and target. -/
theorem fneg_both_sides :
    [llvm-definition|
      define float @f(float %x) {
      entry:
        %y = fneg float %x
        ret float %y
      }
    ] ⊒ [llvm-definition|
      define float @f(float %x) {
      entry:
        %y = fneg float %x
        ret float %y
      }
    ] := by
  llvm_intro
  llvm_symexec
  exact RegisterValue.IsRefinedBy.refl _

/-- `freeze` on symbolic value (splits `PoisonOr`, steps both `freeze_bv_val` and `tryStepFreezePoison`). -/
theorem freeze_symbolic :
    [llvm-definition|
      define i8 @f(i8 %x) {
      entry:
        %y = freeze i8 %x
        ret i8 %y
      }
    ] ⊒ [llvm-definition|
      define i8 @f(i8 %x) {
      entry:
        %y = freeze i8 %x
        ret i8 %y
      }
    ] := by
  llvm_intro
  llvm_symexec
  · exact RegisterValue.IsRefinedBy.refl _
  · exact RegisterValue.IsRefinedBy.refl _

/-- `retVoid` and unconditional `br` on both source and target. -/
theorem ret_void_and_br :
    [llvm-definition|
      define void @f() {
      entry:
        br label %done
      done:
        ret void
      }
    ] ⊒ [llvm-definition|
      define void @f() {
      entry:
        br label %done
      done:
        ret void
      }
    ] := by
  llvm_intro
  llvm_symexec
  exact RegisterValue.IsRefinedBy.refl _

/-- `condBr` on both source and target with a computed `icmp` condition (`trySplitBranchValue`). -/
theorem branch_on_icmp :
    [llvm-definition|
      define i8 @f(i8 %x) {
      entry:
        %c = icmp eq i8 %x, 0
        br i1 %c, label %t, label %f
      t:
        ret i8 1
      f:
        ret i8 2
      }
    ] ⊒ [llvm-definition|
      define i8 @f(i8 %x) {
      entry:
        %c = icmp eq i8 %x, 0
        br i1 %c, label %t, label %f
      t:
        ret i8 1
      f:
        ret i8 2
      }
    ] := by
  llvm_intro
  llvm_symexec
  · exact RegisterValue.IsRefinedBy.refl _
  · exact RegisterValue.IsRefinedBy.refl _

/-- `switch` on poison (UB short-circuit). -/
theorem switch_on_poison :
    [llvm-definition|
      define i8 @f() {
      entry:
        switch i8 poison, label %d [i8 0, label %z]
      z:
        ret i8 1
      d:
        ret i8 2
      }
    ] ⊒ [llvm-definition|
      define i8 @f() {
      entry:
        ret i8 0
      }
    ] := by
  llvm_intro
  llvm_symexec

/-- Symbolic `switch` on both source and target (`trySplitSwitch` + `h_sw*`). -/
theorem switch_symbolic :
    [llvm-definition|
      define i8 @f(i8 %x) {
      entry:
        switch i8 %x, label %d [i8 0, label %z i8 1, label %o]
      z:
        ret i8 10
      o:
        ret i8 20
      d:
        ret i8 30
      }
    ] ⊒ [llvm-definition|
      define i8 @f(i8 %x) {
      entry:
        switch i8 %x, label %d [i8 0, label %z i8 1, label %o]
      z:
        ret i8 10
      o:
        ret i8 20
      d:
        ret i8 30
      }
    ] := by
  llvm_intro
  llvm_symexec
  · exact RegisterValue.IsRefinedBy.refl _
  · exact RegisterValue.IsRefinedBy.refl _
  · exact RegisterValue.IsRefinedBy.refl _

/-! ### Value attributes, `trySplitIte`, external calls, and `tryFinishHalted` -/

/-- `noundef` parameter attribute (`simpValueAttrs`). -/
theorem param_noundef :
    [llvm-definition|
      define i8 @f(i8 noundef %x) {
      entry:
        ret i8 %x
      }
    ] ⊒ [llvm-definition|
      define i8 @f(i8 noundef %x) {
      entry:
        ret i8 %x
      }
    ] := by
  llvm_intro
  llvm_symexec
  exact RegisterValue.IsRefinedBy.refl _

/-- Symbolic `sdiv` hits `trySplitOnePoisonOr` and `trySplitIte`. -/
theorem sdiv_symbolic :
    [llvm-definition|
      define i8 @f(i8 %x, i8 %y) {
      entry:
        %r = sdiv i8 %x, %y
        ret i8 %r
      }
    ] ⊒ [llvm-definition|
      define i8 @f(i8 %x, i8 %y) {
      entry:
        %r = sdiv i8 %x, %y
        ret i8 %r
      }
    ] := by
  llvm_intro
  llvm_symexec
  all_goals exact RegisterValue.IsRefinedBy.refl _

/-- External call exercises `stepByExec` (`event-refined`), `trySplitExtResult`,
`llvm_norm_nocapture`, and `tryFinishHalted` (refined writes). -/
theorem external_call :
    [llvm-definition|
      define i8 @f() {
      entry:
        %r = call i8 @ext()
        ret i8 %r
      }
    ] ⊒⟨RefinementEnv.ofTopLevel ⟨[.declaration [llvm-declaration| declare i8 @ext()]]⟩ .alive2⟩
    [llvm-definition|
      define i8 @f() {
      entry:
        %r = call i8 @ext()
        ret i8 %r
      }
    ] := by
  llvm_intro
  llvm_symexec
  exact RegisterValue.IsRefinedBy.refl _

/-! ### Direct helper tactics -/

/-- `llvm_norm_nocapture` evaluates `maskNoCaptureArgs` when no arg is `nocapture`. -/
example (v : RegisterValue) :
    maskNoCaptureArgs .modern [llvm-declaration| declare i8 @ext(i8)] [] [v] = [v] := by
  llvm_norm_nocapture
  rfl

/-- With an `undef` operand the `noundef` checks of the callee (`noundefArgVals`) stay in the goal:
here the parameter is not `noundef`, so the value is still unchanged. -/
example (v : RegisterValue) :
    maskNoCaptureArgs .withUndef [llvm-declaration| declare i8 @ext(i8)] []
      (noundefArgVals .withUndef [] [(.int 8, .undef, [])] [v]) = [v] := by
  llvm_norm_nocapture
  rfl

/-- `llvm_reveal_config` reveals a `let`-wrapped `Config` at argument index 1. -/
example (ids : List AllocId) :
    Config.IsRefinedBy ids (id (Config.ub "test")) (Config.ub "test") := by
  llvm_reveal_config 1
  exact Config.IsRefinedBy.of_ub_left

/-- `llvm_exec_step` fails cleanly on a non-`Config.IsRefinedBy` goal. -/
example : True := by
  fail_if_success llvm_exec_step "left"
  trivial

/-- `llvm_reveal_config` fails cleanly when the config is already a constructor. -/
example (ids : List AllocId) : Config.IsRefinedBy ids (Config.ub "test") (Config.ub "test") := by
  fail_if_success llvm_reveal_config 1
  exact Config.IsRefinedBy.of_ub_left

end LeanNanoLlvm.Tests.Tactic.SymexecExtra
