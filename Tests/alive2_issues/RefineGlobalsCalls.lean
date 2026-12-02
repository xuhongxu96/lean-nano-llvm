import LeanNanoLlvm.Tactic.Refine
import LeanNanoLlvm.Refinement.LlText

namespace LeanNanoLlvm.Tests.Alive2Issues

open LeanNanoLlvm Semantics Refinement
/-!
# Alive2 issue #1372: `range` return is ignored on some library calls

<https://github.com/AliveToolkit/alive2/issues/1372>: range return excludes 0.
Our analogue was a gap in `llvm_symexec`: an external call's result (an arbitrary value of the
environment) blocked the checks of its type and return attributes.
-/



/-- `@tgt` refines `@src`, as the issue says. -/
theorem alive2_1372 :
    ll_refines% "declare i32 @bcmp(ptr, ptr, i64)

define i1 @src(ptr %a, ptr %b, i64 %n) {
    %c = call range(i32 -2147483648, 0) i32 @bcmp(ptr %a, ptr %b, i64 %n)
    %r = icmp eq i32 %c, 0
    ret i1 %r
}

define i1 @tgt(ptr %a, ptr %b, i64 %n) {
    %c = call range(i32 -2147483648, 0) i32 @bcmp(ptr %a, ptr %b, i64 %n)
    ret i1 0
}
" := by
  -- the call's result, split by its form; in range, it is negative, so not 0
  llvm_refine

/-!
# Alive2 issue #1383: alive-tv loop unrolling rejects valid transformations (missing or stale exit values)

<https://github.com/AliveToolkit/alive2/issues/1383>: phi folded: equal on every edge.
Our analogue was a gap in `llvm_symexec`: a `switch` on a symbolic value was not split by its
cases.
-/



/-- `@tgt` refines `@src`, as the issue says. -/
theorem alive2_1383 :
    ll_refines% "define i32 @src(i32 %0) {
entry:
  br label %H

H:
  %4 = phi i32 [ %0, %entry ], [ 0, %L ]
  switch i32 %0, label %X [
    i32 1, label %T
    i32 2, label %L
    i32 3, label %J
  ]

T:
  br label %J

L:
  %c = icmp eq i32 %4, 0
  br i1 %c, label %J, label %H

J:
  %m = phi i32 [ %4, %H ], [ %4, %T ], [ 0, %L ]
  br label %X

X:
  %r = phi i32 [ %m, %J ], [ 0, %H ]
  ret i32 %r
}

define i32 @tgt(i32 %0) {
entry:
  br label %H

H:
  %4 = phi i32 [ %0, %entry ], [ 0, %L ]
  switch i32 %0, label %X [
    i32 1, label %T
    i32 2, label %L
    i32 3, label %J
  ]

T:
  br label %J

L:
  %c = icmp eq i32 %4, 0
  br i1 %c, label %J, label %H

J:
  br label %X

X:
  %r = phi i32 [ %4, %J ], [ 0, %H ]
  ret i32 %r
}
" := by
  -- the `switch` on `%0` split by its cases: each path is at most two trips round the loop
  llvm_refine

/-!
# Alive2 issue #1389: Over-aligned load from an external global is UB when the offset is constant but not when it is symbolic (false positive)

<https://github.com/AliveToolkit/alive2/issues/1389>: over-aligned load: same address, same verdict.
-/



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

/-!
# Alive2 issue #1390: Store through `inttoptr 0` is treated as defined when the function also has a never-executed `inttoptr` store

<https://github.com/AliveToolkit/alive2/issues/1390>: src stores to address 0: UB.
-/



set_option maxHeartbeats 1000000 in
/-- `@tgt` refines `@src`, as the issue says. -/
theorem alive2_1390 :
    ll_refines% "define void @src() {
entry:
  %p = inttoptr i64 0 to ptr
  store i8 0, ptr %p, align 1
  br i1 true, label %exit, label %dead

dead:
  store i8 0, ptr inttoptr (i64 1 to ptr), align 1
  br label %exit

exit:
  ret void
}

define void @tgt() {
entry:
  store i8 0, ptr null, align 1
  ret void
}
" := by
  llvm_intro
  llvm_symexec
  -- what is left: the source at its store through `inttoptr 0`, which aborts in any
  -- well-formed memory (no object contains address 0)
  apply Config.IsRefinedBy.of_canAbort
  exact AbortsAfter.store_addr_zero (by simpa [Config.WellFormed] using hwf_exec) rfl rfl rfl rfl rfl

/-!
# Alive2 issue #1392: Load from a constant global becomes UB once the function is `memory(none)`, but only if the function also observes a pointer (false positive)

<https://github.com/AliveToolkit/alive2/issues/1392>: memory(none) with a load from constant memory.
-/



set_option maxHeartbeats 1000000 in
/-- `@tgt` refines `@src`, as the issue says. -/
theorem alive2_1392 :
    ll_refines% "@g = external constant i32

define i32 @src() {
  %v = load i32, ptr @g
  %i = ptrtoint ptr null to i64
  %t = trunc i64 %i to i32
  %r = or i32 %v, %t
  ret i32 %r
}

define i32 @tgt() memory(none) {
  %v = load i32, ptr @g
  %i = ptrtoint ptr null to i64
  %t = trunc i64 %i to i32
  %r = or i32 %v, %t
  ret i32 %r
}
" := by
  -- the attribute `memory(none)` has no semantics: the two functions are the same
  exact Definition.IsRefinedByIn.refl _ _

end LeanNanoLlvm.Tests.Alive2Issues
