import LeanNanoLlvm.Tactic.Refine
import LeanNanoLlvm.Refinement.FreshObject
import LeanNanoLlvm.Refinement.Refutation.Lemmas
import LeanNanoLlvm.Refinement.LlText

/-!
# Alive2 issue #556: A failure due to an issue related with escaped local block 

<https://github.com/AliveToolkit/alive2/issues/556>: unused alloca removed.
-/

namespace LeanNanoLlvm.Tests.Alive2Issues

open LeanNanoLlvm Semantics Refinement

/-- `@tgt` refines `@src`, as the issue says: the source's extra `alloca` creates an object nothing
names. The caller's memory and arguments name no future allocation, so the pointer loaded from
`%pCur1` does not name it; a monotone environment answers and writes only with what its history
names, so neither the pointer `@f` returns nor anything `@g` sees names it. Both sides run in
lock step, the source's memory being the target's with that one extra object (`ExtraObj`). -/
theorem alive2_556 : ll_refines% "define i32 @src(ptr %dummy, ptr %pCur1) {
entry:
  %retval = alloca i32, align 4
  %i = load ptr, ptr %pCur1, align 8
  %call16 = call ptr @f(ptr %i)
  call void @g(ptr %call16)
  ret i32 0
}

define i32 @tgt(ptr %dummy, ptr %pCur1) {
entry:
  %i = load ptr, ptr %pCur1, align 8
  %call16 = call ptr @f(ptr %i)
  call void @g(ptr %call16)
  ret i32 0
}

declare ptr @f(ptr)
declare void @g(ptr)
" := by
  llvm_intro
  dsimp only [RefinementEnv.ofTopLevel, RefinementEnv.dl, RefinementEnv.cfg,
    SemanticsConfig.alive2, SemanticsConfig.modern] at *
  cases arg1 using PoisonOr.casesOn' with
  | poison =>
    apply Config.IsRefinedBy.of_alloca_left hwfMem rfl rfl
    intro obj mem' hspec
    simp only [finishRegInstr, CallFrame.advance, MachineState.withFramesAndMemory]
    exact Config.IsRefinedBy.of_load_poison_left rfl rfl rfl
  | value arg1 =>
    apply Config.IsRefinedBy.of_alloca_left hwfMem rfl rfl
    intro obj mem' hspec
    simp only [finishRegInstr, CallFrame.advance, MachineState.withFramesAndMemory]
    simp only [Bool.and_eq_true] at hids
    obtain ⟨hidsM, hidsA⟩ := hids
    have hp : ∀ a ∈ arg1.prov.ids, a ≠ obj.allocId := by
      have h1 : arg1.prov.idsBelowB initMem.nextAllocId = true := by
        simpa [RegisterValue.idsBelowB] using hidsA.2
      intro a ha
      rw [hspec.id_eq]
      exact Nat.ne_of_lt (Provenance.idsBelowB_ids h1 a ha)
    have hrel := ExtraObj.of_allocSpec hwfMem hspec hidsM
    apply Config.IsRefinedBy.of_load_both_extra (k := obj.allocId) (p := arg1)
    case hfX => rfl
    case hcX => rfl
    case hfY => rfl
    case hcY => rfl
    case hdl => rfl
    case hcfg => rfl
    case hrel => exact hrel
    case hptrX => rfl
    case hptrY => rfl
    case hp => exact hp
    case hchk => intro _ _ _ _; rw [loadValueChecks_nil, loadValueChecks_nil]
    case h =>
      intro mo off rawVal hasU val hv hb hc
      obtain ⟨id, hidk, hg⟩ := hrel.resolve_spec hp (resolve_of_verify_ok hv)
      have hraw := loaded_ptr_idsBelowB (noFutureIdsB_objects hidsM hg) hb
      have hval : val = rawVal := by
        rw [loadValueChecks_nil] at hc; cases hc; rfl
      subst hval
      have hvalk : ∀ a ∈ val.ptrIds, a ≠ obj.allocId := fun a ha => by
        rw [hspec.id_eq]; exact Nat.ne_of_lt (RegisterValue.ptrIds_of_idsBelowB hraw a ha)
      have hrel1 := hrel.bindWildcard arg1.prov (aid := mo.allocId) (by
        rw [(hwfMem.objects_wf _ _ hg).1]; rw [hspec.id_eq]
        exact Nat.ne_of_lt (hwfMem.objects_wf _ _ hg).2.1)
      simp only [finishRegInstr, CallFrame.advance, MachineState.withFramesAndMemory]
      apply Config.IsRefinedBy.of_extcall_both_gen (fid := .name "f") (argVals := [val])
      case hfX => rfl
      case hcX => rfl
      case hfY => rfl
      case hcY => rfl
      case hargsX => exact (EvalCallArgs.leaf_iff rfl _).mpr rfl
      case hargsY => exact fun r hr => (EvalCallArgs.leaf_iff rfl _).mp hr
      case hcalleeX => intro m; exact EvalCallee.direct
      case hcalleeY => exact EvalCallee.global_eq
      case hlibX => rfl
      case hlibY => rfl
      case hintrX => intro _ _ _; rfl
      case hintrY => intro _ _ _; rfl
      case hfunX => rfl
      case hfunY => rfl
      case hspecY => intro _ _; rfl
      case hev =>
        simp only [externalCallEvent, tailHidden, MemoryState.hide_nil]
        llvm_defeq_norm
        llvm_norm_nocapture
        rw [hrel1.extSeen_eq rfl (by
          intro a ha
          simp only [List.flatMap_nil, List.nil_append, RegisterValue.ptrIdsList, List.append_nil] at ha
          exact hvalk a ha)]
        simp only [MachineState.extSeen]
      case h =>
        have hk1 : ∀ a ∈ (([] : List ExtCall).flatMap fun c => RegisterValue.ptrIdsList c.2.1) ++
            RegisterValue.ptrIdsList [val], a ≠ obj.allocId := by
          intro a ha
          simp only [List.flatMap_nil, List.nil_append, RegisterValue.ptrIdsList, List.append_nil] at ha
          exact hvalk a ha
        simp only [externalCallStep, externalCallEvent, tailHidden, MemoryState.hide_nil]
        llvm_defeq_norm
        llvm_norm_nocapture
        simp only [extSeen_eq_seenOf, ite_true, seenOf_mk_objs]
        rw [hrel1.seenOf_eq hk1]
        simp only [finishRegInstr, CallFrame.advance, MachineState.withFramesAndMemory, List.nil_append,
          Option.map_some, Option.getD_some]
        generalize hW1 : ext.writes _ = W1
        rw [deadOnReturnWrites_eq_nil (by rfl), deadOnReturnWrites_eq_nil (by rfl)]
        simp only [List.foldl_nil]
        -- the first call's event names only allocations below `k`
        have hbw : ∀ id mo', (initMem.bindWildcard arg1.prov mo.allocId).objects.get? id = some mo' →
            ∀ b ∈ mo'.bytes, b.idsBelowB initMem.nextAllocId = true := by
          intro id mo' hg'
          rw [bindWildcard_eq] at hg'
          exact noFutureIdsB_objects hidsM hg'
        have hvaln : ∀ a ∈ val.ptrIds, a < initMem.nextAllocId :=
          RegisterValue.ptrIds_of_idsBelowB hraw
        have hh1 : ∀ c ∈ [((AST.RawId.name "f").toString, [val],
            seenOf [] (initMem.bindWildcard arg1.prov mo.allocId) [val])],
            ∀ a ∈ (TraceEvent.externalCall c.1 c.2.1 c.2.2).ptrIds, a < initMem.nextAllocId := by
          intro c hc a ha
          simp only [List.mem_singleton] at hc; subst hc
          simp only [TraceEvent.ptrIds, List.mem_append] at ha
          rcases ha with ha | ha
          · simp only [RegisterValue.ptrIdsList, List.append_nil] at ha; exact hvaln a ha
          · exact seenOf_ids_lt (by
              intro a ha
              simp only [List.flatMap_nil, List.nil_append, RegisterValue.ptrIdsList,
                List.append_nil] at ha
              exact hvaln a ha) hbw a ha
        have hv16 := ExtEnv.Monotone.retPtr_ptrIds_lt hmono hh1 {} 0
        generalize (if RegisterValue.matchesType (.ptr 0) (ext.result _) = true then ext.result _
          else RegisterValue.nullOf {} (.ptr 0)) = v16 at hv16 ⊢
        have hrel2 := hrel1.foldl W1
        have hbb1 : BytesBelow initMem.nextAllocId (List.foldl
            (fun (m : MemoryState) (w : AllocId × Nat × Array MemByte) => m.writeObjectBytes w.1 w.2.1 w.2.2)
            (initMem.bindWildcard arg1.prov mo.allocId) W1) :=
          BytesBelow.foldl W1 hbw (hW1 ▸ ExtEnv.Monotone.writes_bytes_below hmono hh1)
        have hk2 : ∀ a ∈ ([((AST.RawId.name "f").toString, [val],
              seenOf [] (initMem.bindWildcard arg1.prov mo.allocId) [val])].flatMap
              fun c => RegisterValue.ptrIdsList c.2.1) ++ RegisterValue.ptrIdsList [v16],
            a ≠ obj.allocId := by
          intro a ha
          simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, RegisterValue.ptrIdsList,
            List.mem_append] at ha
          rw [hspec.id_eq]
          rcases ha with ha | ha
          · exact Nat.ne_of_lt (hvaln a ha)
          · exact Nat.ne_of_lt (hv16 a ha)
        apply Config.IsRefinedBy.of_extcall_both_gen (fid := .name "g") (argVals := [v16])
        case hfX => rfl
        case hcX => rfl
        case hfY => rfl
        case hcY => rfl
        case hargsX => exact (EvalCallArgs.leaf_iff rfl _).mpr rfl
        case hargsY => exact fun r hr => (EvalCallArgs.leaf_iff rfl _).mp hr
        case hcalleeX => intro m; exact EvalCallee.direct
        case hcalleeY => exact EvalCallee.global_eq
        case hlibX => rfl
        case hlibY => rfl
        case hintrX => intro _ _ _; rfl
        case hintrY => intro _ _ _; rfl
        case hfunX => rfl
        case hfunY => rfl
        case hspecY => intro _ _; rfl
        case hev =>
          simp only [externalCallEvent, tailHidden, MemoryState.hide_nil]
          llvm_defeq_norm
          llvm_norm_nocapture
          simp only [extSeen_eq_seenOf, ite_true, seenOf_mk_objs]
          rw [hrel2.seenOf_eq hk2]
        case h =>
          simp only [externalCallStep, externalCallEvent, tailHidden, MemoryState.hide_nil]
          llvm_defeq_norm
          llvm_norm_nocapture
          simp only [extSeen_eq_seenOf, ite_true, seenOf_mk_objs]
          rw [hrel2.seenOf_eq hk2]
          simp only [finishVoidInstr, CallFrame.advance, MachineState.withFramesAndMemory,
            Option.map_some, Option.getD_some]
          generalize hW2 : ext.writes _ = W2
          rw [deadOnReturnWrites_eq_nil (by rfl), deadOnReturnWrites_eq_nil (by rfl)]
          simp only [List.foldl_nil]
          have hrel3 := hrel2.foldl W2
          generalize List.foldl _ (List.foldl _ (mem'.bindWildcard arg1.prov mo.allocId) W1) W2 = mX
            at hrel3 ⊢
          generalize List.foldl _ (List.foldl _ (initMem.bindWildcard arg1.prov mo.allocId) W1) W2 = mY
            at hrel3 ⊢
          -- what the call to `@g` exposes avoids `k`, as do the caller's objects
          have hfin : ∀ a ∈ initMem.allocIds ++
              (TraceEvent.externalCall (AST.RawId.name "f").toString [val]
                (seenOf [] (initMem.bindWildcard arg1.prov mo.allocId) [val])).ptrIds ++
              (TraceEvent.externalCall (AST.RawId.name "g").toString [v16]
                (seenOf [((AST.RawId.name "f").toString, [val],
                    seenOf [] (initMem.bindWildcard arg1.prov mo.allocId) [val])]
                  (List.foldl (fun m w => m.writeObjectBytes w.fst w.snd.fst w.snd.snd)
                    (initMem.bindWildcard arg1.prov mo.allocId) W1) [v16])).ptrIds,
              a ≠ obj.allocId := by
            intro a ha
            rw [hspec.id_eq]
            apply Nat.ne_of_lt
            simp only [List.mem_append] at ha
            rcases ha with (ha | ha) | ha
            · exact MemoryState.allocId_lt_nextAllocId_of_mem_allocIds hwfMem ha
            · exact hh1 _ (List.mem_singleton_self _) a ha
            · simp only [TraceEvent.ptrIds, List.mem_append] at ha
              rcases ha with ha | ha
              · simp only [RegisterValue.ptrIdsList, List.append_nil] at ha; exact hv16 a ha
              · refine seenOf_ids_lt ?_ hbb1 a ha
                intro a ha
                simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, RegisterValue.ptrIdsList,
                  List.mem_append] at ha
                rcases ha with ha | ha
                · exact hvaln a ha
                · exact hv16 a ha
          apply Config.IsRefinedBy.of_det_step_both
            ((Step.ret_top_leaf_iff rfl rfl rfl rfl rfl none _).mpr ⟨rfl, rfl⟩)
            (Step.ret_top_leaf_iff rfl rfl rfl rfl rfl)
          simp only [freeAllocaList]
          exact Config.IsRefinedBy.of_halted (RegisterValue.IsRefinedBy.refl _)
            (hrel3.isRefinedBy_free hfin)

end LeanNanoLlvm.Tests.Alive2Issues
