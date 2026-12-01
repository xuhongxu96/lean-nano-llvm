import LeanNanoLlvm.Refinement.Tactic
import LeanNanoLlvm.Refinement.LlText

/-!
# Alive2 issue #1389: Over-aligned load from an external global is UB when the offset is constant but not when it is symbolic (false positive)

<https://github.com/AliveToolkit/alive2/issues/1389>: over-aligned load: same address, same verdict.
-/

namespace LeanNanoLlvm.Tests.Alive2Issues

open LeanNanoLlvm Semantics Refinement

/-- `@tgt` refines `@src`, as the issue says. `@t` is external, so where the initial memory puts it
is unknown: split on that (a global's address, a function's, or neither); in each case both sides
load from the same pointer (`Config.IsRefinedBy.of_load_both`) or fail the same way. -/
theorem alive2_1389 :
    ll_refines% "@t = external global [4 x i32]

define i32 @src(i64 %i) {
  %z = icmp eq i64 %i, 0
  br i1 %z, label %a, label %b
a:
  %p = getelementptr inbounds i32, ptr @t, i64 %i
  %v = load i32, ptr %p, align 16
  ret i32 %v
b:
  ret i32 0
}

define i32 @tgt(i64 %i) {
  %z = icmp eq i64 %i, 0
  br i1 %z, label %a, label %b
a:
  %v = load i32, ptr @t, align 16
  ret i32 %v
b:
  ret i32 0
}
" := by
  llvm_intro
  llvm_symexec
  case value.inl.h.h.hret => exact RegisterValue.IsRefinedBy.refl _
  case value.inr.h.h =>
    -- `@t` is external: where the initial memory puts it decides the step; in every case both
    -- sides load from the same pointer (or fail the same way)
    cases hg : initMem.globalAddrs.get? (AST.RawId.name "t") with
    | some p =>
      apply Config.IsRefinedBy.of_step_left
      case hsX =>
        rw [Step.instr_iff rfl rfl]
        refine StepInstr.gep_ok (res := .ptr 0 (.value p)) (idxVals := [.bv 64 (.value 0#64)])
          (baseVal := .ptr 0 (.value p)) (m2 := initMem)
          (EvalExp.leaf_ok ?_) (EvalExpList.cons_ok (v := .bv 64 (.value 0#64)) (EvalExp.leaf_ok ?_)
            EvalExpList.nil) ?_
        · simp [evalPureLeafExp?, hg]
        · rfl
        · simp (config := { decide := true }) [evalGEPValuesPure, evalGEPValuesPure.stepIdxs,
            computeScaledPtrAdd, computePtrAddStep, canonicalizeGEPIndex,
            AST.DataLayout.getIndexSizeInBits, AST.DataLayout.getPointerLayout,
            AST.LlvmType.scalarType, AST.DataLayout.typeAllocSize]
          rfl
      case h =>
        simp only [finishRegInstr, CallFrame.advance, MachineState.withFramesAndMemory]
        apply Config.IsRefinedBy.of_load_both
        case hfX => rfl
        case hcX => rfl
        case hfY => rfl
        case hcY => rfl
        case hdl => rfl
        case hcfg => rfl
        case hptr =>
          intro r hr
          have hleaf : ∀ dl cfg regs, evalPureLeafExp? dl cfg regs initMem AST.LlvmType.ptr
              (AST.Exp.identifier (AST.Identifier.global_id (AST.RawId.name "t"))) =
              some (.ok (RegisterValue.ptr 0 (PoisonOr.value p))) := by
            intro _ _ _; simp [evalPureLeafExp?, hg]
          rw [EvalExp.leaf_iff (hleaf _ _ _) r] at hr
          subst hr
          exact EvalExp.leaf_ok rfl
        case h =>
          intro val m1 pv mo
          simp only [finishRegInstr, CallFrame.advance, MachineState.withFramesAndMemory]
          llvm_symexec
          all_goals exact RegisterValue.IsRefinedBy.refl _
    | none =>
      cases hf : initMem.funcAddrs.get? (AST.RawId.name "t") with
      | some p =>
      apply Config.IsRefinedBy.of_step_left
      case hsX =>
        rw [Step.instr_iff rfl rfl]
        refine StepInstr.gep_ok (res := .ptr 0 (.value p)) (idxVals := [.bv 64 (.value 0#64)])
          (baseVal := .ptr 0 (.value p)) (m2 := initMem)
          (EvalExp.leaf_ok ?_) (EvalExpList.cons_ok (v := .bv 64 (.value 0#64)) (EvalExp.leaf_ok ?_)
            EvalExpList.nil) ?_
        · simp [evalPureLeafExp?, hg, hf]
        · rfl
        · simp (config := { decide := true }) [evalGEPValuesPure, evalGEPValuesPure.stepIdxs,
            computeScaledPtrAdd, computePtrAddStep, canonicalizeGEPIndex,
            AST.DataLayout.getIndexSizeInBits, AST.DataLayout.getPointerLayout,
            AST.LlvmType.scalarType, AST.DataLayout.typeAllocSize]
          rfl
      case h =>
        simp only [finishRegInstr, CallFrame.advance, MachineState.withFramesAndMemory]
        apply Config.IsRefinedBy.of_load_both
        case hfX => rfl
        case hcX => rfl
        case hfY => rfl
        case hcY => rfl
        case hdl => rfl
        case hcfg => rfl
        case hptr =>
          intro r hr
          have hleaf : ∀ dl cfg regs, evalPureLeafExp? dl cfg regs initMem AST.LlvmType.ptr
              (AST.Exp.identifier (AST.Identifier.global_id (AST.RawId.name "t"))) =
              some (.ok (RegisterValue.ptr 0 (PoisonOr.value p))) := by
            intro _ _ _; simp [evalPureLeafExp?, hg, hf]
          rw [EvalExp.leaf_iff (hleaf _ _ _) r] at hr
          subst hr
          exact EvalExp.leaf_ok rfl
        case h =>
          intro val m1 pv mo
          simp only [finishRegInstr, CallFrame.advance, MachineState.withFramesAndMemory]
          llvm_symexec
          all_goals exact RegisterValue.IsRefinedBy.refl _
      | none =>
        apply Config.IsRefinedBy.of_step_left
        case hsX =>
          rw [Step.instr_iff rfl rfl]
          exact StepInstr.gep_base_err (EvalExp.leaf_err (by simp [evalPureLeafExp?, hg, hf]; try rfl))
        case h =>
          exact Config.IsRefinedBy.of_load_leaf_err_right rfl rfl
            (by simp [evalPureLeafExp?, hg, hf]; try rfl) (Config.IsRefinedBy.refl _ _)

end LeanNanoLlvm.Tests.Alive2Issues
