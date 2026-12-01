import LeanNanoLlvm.Refinement.Tactic
import LeanNanoLlvm.Refinement.FreshObject
import LeanNanoLlvm.Refinement.Disprove.Lemmas
import LeanNanoLlvm.Refinement.LlText

/-!
# Alive2 issue #1086: False positive with nocapture

<https://github.com/AliveToolkit/alive2/issues/1086>: memcpy to a local then read-only nocapture call.
-/

namespace LeanNanoLlvm.Tests.Alive2Issues

open LeanNanoLlvm Semantics Refinement

theorem memcpy_exec (dl : AST.DataLayout) (cfg : SemanticsConfig) (mem : MemoryState)
    (retTy : AST.LlvmRetType) (fmf : AST.FastMathFlags) (d s l v : RegisterValue) (o : OracleState)
    (allow : Bool) (attrs : List (List AST.ValueAttr)) :
    evalNonAllocIntrinsicExec? dl cfg mem (AST.RawId.name "llvm.memcpy.p0.p0.i64").toString retTy fmf
      [d, s, l, v] o allow attrs =
      some ((execMemTransferPure mem d s l false false).map (fun m' => (.void, m', o))) := rfl

/-- `@tgt` refines `@src`, as the issue says, with `nocapture` modelled
(`SemanticsConfig.capturesNone`, in the `alive2` preset): `@f` sees its argument as `poison` and
the bytes of its object around it. `@src`'s copy has the 4 bytes `@f` may read of `%val`'s
object, a part of what `@tgt`'s argument shows (`@src`'s accesses beyond its copy would be UB);
`memory(argmem: read)` makes the call write nothing. If `%val` is `poison`, misaligned, or does
not point to 4 accessible bytes, `@src`'s `memcpy` is UB. -/
theorem alive2_1086 : ll_refines% "define void @src(ptr align 4 %val) {
  %val1 = alloca i32, align 4
  call void @llvm.memcpy.p0.p0.i64(ptr align 4 %val1, ptr align 4 %val, i64 4, i1 false)
  call void @f(ptr align 4 nocapture readonly %val1) memory(argmem: read)
  ret void
}

define void @tgt(ptr align 4 %val) {
  call void @f(ptr align 4 nocapture readonly %val) memory(argmem: read)
  ret void
}

declare void @f(ptr)

declare void @llvm.memcpy.p0.p0.i64(ptr, ptr, i64, i1)
" := by
  llvm_refine
  case poison =>
    apply Config.IsRefinedBy.of_alloca_left hwfMem rfl rfl
    intro obj mem' hspec
    simp only [finishRegInstr, CallFrame.advance, MachineState.withFramesAndMemory]
    have hal : obj.baseAddr % 4 = 0 := by
      have := hspec.addr_aligned; simpa using this
    have hlt : obj.baseAddr < 2 ^ 64 := by
      have h := hspec.addr_in_space
      simp only [reduceGetAddressSizeInBits, reduceTypeAllocSize, Nat.one_shiftLeft] at h
      omega
    apply Config.IsRefinedBy.of_intrinsic_ub_left (o := default)
      (argVals := [.ptr 0 (.value (MemoryState.derivePointer {} obj)), .ptr 0 .poison,
        .bv 64 (.value 4#64), .bv 1 (.value 0#1)])
    next => rfl
    next => rfl
    next =>
      apply (EvalCallArgs.leaf_iff ?_ _).mpr rfl
      simp [leafCallArgs?, applyValueAttrsPure, applySingleAttrPure, liftUnaryPure, byvalDeferredAttrs,
        MemoryState.derivePointer, AST.DataLayout.getPointerLayout, Nat.mod_eq_of_lt hlt, hal]
    next => exact EvalCallee.direct
    next => rfl
    next => rfl
  case value =>
    simp only [applySingleAttrPure, liftUnaryPure]
    by_cases halign : arg0.addr.toNat % 4 = 0
    · simp only [halign, bne_self_eq_false, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
      simp only [Bool.and_eq_true] at hids
      obtain ⟨hidsM, hidsA⟩ := hids
      apply Config.IsRefinedBy.of_alloca_left hwfMem rfl rfl
      intro obj mem' hspec
      simp only [finishRegInstr, CallFrame.advance, MachineState.withFramesAndMemory]
      have hal : obj.baseAddr % 4 = 0 := by
        have := hspec.addr_aligned; simpa using this
      have hlt : obj.baseAddr < 2 ^ 64 := by
        have h := hspec.addr_in_space
        simp only [reduceGetAddressSizeInBits, reduceTypeAllocSize, Nat.one_shiftLeft] at h
        omega
      have hrel := ExtraObj.of_allocSpec hwfMem hspec hidsM
      have hp : ∀ a ∈ arg0.prov.ids, a ≠ obj.allocId := by
        have h1 : arg0.prov.idsBelowB initMem.nextAllocId = true := by
          simpa [RegisterValue.idsBelowB] using hidsA
        intro a ha
        rw [hspec.id_eq]
        exact Nat.ne_of_lt (Provenance.idsBelowB_ids h1 a ha)
      -- the source's `memcpy` reads `%val` as the target's call does: UB, or the 4 bytes copied
      cases hv : initMem.verifyMemAccess arg0 4 1 false with
      | error e =>
        obtain ⟨msg, rfl⟩ := MemoryState.verifyMemAccess_error_is_ub hv
        apply Config.IsRefinedBy.of_intrinsic_ub_left (o := default) (msg := msg)
          (argVals := [.ptr 0 (.value (MemoryState.derivePointer {} obj)), .ptr 0 (.value arg0),
            .bv 64 (.value 4#64), .bv 1 (.value 0#1)])
        next => rfl
        next => rfl
        next =>
          apply (EvalCallArgs.leaf_iff ?_ _).mpr rfl
          simp [leafCallArgs?, applyValueAttrsPure, applySingleAttrPure, liftUnaryPure,
            byvalDeferredAttrs, MemoryState.derivePointer, AST.DataLayout.getPointerLayout,
            Nat.mod_eq_of_lt hlt, hal, halign]
        next => exact EvalCallee.direct
        next => rfl
        next =>
          rw [memcpy_exec]
          simp [execMemTransferPure, tailHidden, MemoryState.hide_nil, hrel.verify_eq hp, hv]
          rfl
      | ok r =>
        obtain ⟨smo, soff⟩ := r
        have hsrc : mem'.verifyMemAccess arg0 4 1 false = .ok (smo, soff) := by
          rw [hrel.verify_eq hp]; exact hv
        have hdst : mem'.verifyMemAccess (MemoryState.derivePointer {} obj) 4 1 true = .ok (obj, 0) :=
          hspec.verifyMemAccess_self (by dsimp only; decide) (by dsimp only; decide)
            (by dsimp only; decide) (by dsimp only; decide)
        obtain ⟨sid, hsid, hsg⟩ := hrel.resolve_spec hp (resolve_of_verify_ok hv)
        have hne : smo.allocId ≠ obj.allocId := hrel.allocId_ne sid smo hsg
        apply Config.IsRefinedBy.of_intrinsic_left (o := default) (o' := default)
          (argVals := [.ptr 0 (.value (MemoryState.derivePointer {} obj)), .ptr 0 (.value arg0),
            .bv 64 (.value 4#64), .bv 1 (.value 0#1)])
          (m3 := mem'.writeObjectBytes obj.allocId 0 (MemoryState.readObjectBytes smo soff 4))
          (m4 := mem'.writeObjectBytes obj.allocId 0 (MemoryState.readObjectBytes smo soff 4))
          (rawRet := .void) (finalRet := .void)
        next => rfl
        next => rfl
        next =>
          apply (EvalCallArgs.leaf_iff ?_ _).mpr rfl
          simp [leafCallArgs?, applyValueAttrsPure, applySingleAttrPure, liftUnaryPure,
            byvalDeferredAttrs, MemoryState.derivePointer, AST.DataLayout.getPointerLayout,
            Nat.mod_eq_of_lt hlt, hal, halign]
        next => exact EvalCallee.direct
        next => rfl
        next =>
          rw [memcpy_exec]
          simp [execMemTransferPure, tailHidden, MemoryState.hide_nil, hsrc, hdst, hne]
          rfl
        next => exact EvalAssumeBundles.nil
        next => rfl
        next =>
          simp only [finishCallResult, CallFrame.advance,
            MachineState.withFramesAndMemory, tailHidden, MemoryState.unhide]
          apply Config.IsRefinedBy.of_extcall_both_refined (fid := .name "f")
            (argValsX := [.ptr 0 (.value (MemoryState.derivePointer {} obj))])
            (argValsY := [.ptr 0 (.value arg0)])
          next => rfl
          next => rfl
          next => rfl
          next => rfl
          next =>
            apply (EvalCallArgs.leaf_iff ?_ _).mpr rfl
            simp [leafCallArgs?, applyValueAttrsPure, applySingleAttrPure, liftUnaryPure,
              byvalDeferredAttrs, MemoryState.derivePointer, AST.DataLayout.getPointerLayout,
              Nat.mod_eq_of_lt hlt, hal, applyValueAttrsSeq, orderValueAttrs, AST.ValueAttr.phase]
            rfl
          next =>
            refine fun r hr => (EvalCallArgs.leaf_iff ?_ _).mp hr
            simp [leafCallArgs?, applyValueAttrsPure, applySingleAttrPure, liftUnaryPure,
              byvalDeferredAttrs, halign, applyValueAttrsSeq, orderValueAttrs, AST.ValueAttr.phase]
            rfl
          next => intro m; exact EvalCallee.direct
          next => exact EvalCallee.global_eq
          next => rfl
          next => rfl
          next => intro _ _ _; rfl
          next => intro _ _ _; rfl
          next => rfl
          next => rfl
          next => intro _ _; rfl
          case hevX =>
            simp only [externalCallEvent, tailHidden, MemoryState.hide_nil]
            llvm_defeq_norm
            simp [checkDeclArgAttrs, checkDeclArgAttrs.go, applyValueAttrsPure, applySingleAttrPure,
              liftUnaryPure, byvalDeferredAttrs, withSiteAttrs, applyValueAttrsSeq, orderValueAttrs,
              AST.ValueAttr.phase, MemoryState.derivePointer, AST.DataLayout.getPointerLayout,
              Nat.mod_eq_of_lt hlt, hal, maskNoCaptureArgs, argViews, isNoCaptureArg,
              MachineState.extSeen, except_bind_ok, RegisterValue.ptrIdsList, RegisterValue.ptrIds]
            rfl
          case hevY =>
            simp only [externalCallEvent, tailHidden, MemoryState.hide_nil]
            llvm_defeq_norm
            simp [checkDeclArgAttrs, checkDeclArgAttrs.go, applyValueAttrsPure, applySingleAttrPure,
              liftUnaryPure, byvalDeferredAttrs, withSiteAttrs, applyValueAttrsSeq, orderValueAttrs,
              AST.ValueAttr.phase, halign, maskNoCaptureArgs, argViews, isNoCaptureArg,
              MachineState.extSeen, except_bind_ok, RegisterValue.ptrIdsList, RegisterValue.ptrIds]
            rfl
          case he =>
            intro inj hid
            obtain ⟨hres, hb2, h4, hoff, hle2⟩ := verify_ok_bounds hv
            have hsz : obj.size = 4 := by have := hspec.size_eq; simpa using this
            have hbsz : obj.bytes.size = 4 := by rw [hspec.bytes_eq]; simp
            have hBsz : (MemoryState.readObjectBytes smo soff 4).size = 4 := by
              unfold MemoryState.readObjectBytes; split <;> simp
            have hk : mem'.objects.get? obj.allocId = some obj := by
              rw [hspec.mem'_eq]; simp [AssocMap.get?_insert]
            have hgk := objects_get?_writeObjectBytes_self mem' obj.allocId 0
              (MemoryState.readObjectBytes smo soff 4)
            rw [hk, Option.map_some] at hgk
            have haddr : (BitVec.ofNat 64 obj.baseAddr).toNat = obj.baseAddr := by
              rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt hlt
            rw [argViewOf_eq (by simp only [MemoryState.resolveObject?]; exact hgk)
              (by simp only [haddr]; omega) (by simp only [haddr, hsz]; omega)] at hid ⊢
            rw [argViewOf_eq hres hb2 (by omega)]
            simp only [haddr, Nat.sub_self, List.range_zero, List.map_nil, hsz, Nat.sub_zero] at hid ⊢
            refine ⟨rfl, by simp [RegisterValue.IsRefinedByList, RegisterValue.IsRefinedBy], trivial,
              ⟨⟨⟨Nat.zero_le _, fun i hi => absurd hi (Nat.not_lt_zero _)⟩, ?_⟩, trivial⟩⟩
            refine ⟨by simp only [List.length_map, List.length_range]; omega, fun i hi => ?_⟩
            simp only [List.length_map, List.length_range] at hi
            simp only [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hi,
              List.getElem?_range (show i < smo.size - (arg0.addr.toNat - smo.baseAddr) by omega),
              Option.map_some, Option.getD_some, Nat.zero_add]
            rw [writeObjectBytes.go_getD _ _ _ _ _ _ (by rw [hbsz]; omega), if_pos (by rw [hBsz]; omega),
              Nat.sub_zero]
            unfold MemoryState.readObjectBytes
            split
            · simp only [Array.getD_eq_getD_getElem?, Array.getElem?_replicate, hi, ↓reduceIte,
                Option.getD_some]
              exact MemByte.isRefinedBy_poison_left _ _
            · rename_i hdead
              have hb : (Array.ofFn fun i : Fin 4 => smo.bytes.getD (soff + ↑i) MemByte.poison).getD i
                  MemByte.poison = smo.bytes.getD (soff + i) MemByte.poison := by
                simp [Array.getD_eq_getD_getElem?, hi]
              rw [hb, ← hoff]
              apply MemByte.isRefinedBy_self_of_idOn
              intro a ha
              apply hid a
              apply List.mem_append_right
              simp only [TraceEvent.ptrIds, Seen.ids, Seen.objIds, Seen.viewIds, List.flatMap_nil,
                List.flatMap_cons, List.nil_append, List.append_nil, RegisterValue.ptrIdsList,
                RegisterValue.ptrIds, List.mem_flatMap]
              refine ⟨_, List.mem_map.mpr ⟨i, List.mem_range.mpr hi, rfl⟩, ?_⟩
              rw [writeObjectBytes.go_getD _ _ _ _ _ _ (by rw [hbsz]; omega),
                if_pos (by rw [hBsz]; omega), Nat.sub_zero, Nat.zero_add]
              unfold MemoryState.readObjectBytes
              rw [if_neg hdead, hb]
              exact ha
          case h =>
            simp only [externalCallStep, tailHidden, MemoryState.hide_nil]
            llvm_defeq_norm
            simp [checkDeclArgAttrs, checkDeclArgAttrs.go, applyValueAttrsPure, applySingleAttrPure,
              liftUnaryPure, byvalDeferredAttrs, withSiteAttrs, applyValueAttrsSeq, orderValueAttrs,
              AST.ValueAttr.phase, MemoryState.derivePointer, AST.DataLayout.getPointerLayout,
              Nat.mod_eq_of_lt hlt, hal, halign, except_bind_ok, finishVoidInstr,
              CallFrame.advance, MachineState.withFramesAndMemory]
            rw [deadOnReturnWrites_eq_nil (by rfl), deadOnReturnWrites_eq_nil (by rfl)]
            simp only [List.foldl_nil]
            -- what the source's event exposes names only the caller's allocations
            have hBB : BytesBelow initMem.nextAllocId
                (mem'.writeObjectBytes obj.allocId 0 (MemoryState.readObjectBytes smo soff 4)) := by
              apply BytesBelow.write (BytesBelow.of_allocSpec (BytesBelow.of_noFutureIdsB hidsM) hspec)
              intro b hb
              rcases readObjectBytes_mem hb with hb | rfl
              · exact BytesBelow.of_noFutureIdsB hidsM sid smo hsg b hb
              · exact MemByte.idsBelowB_poison _
            apply Config.IsRefinedBy.of_det_step_both
              ((Step.retVoid_top_iff rfl rfl rfl rfl none _).mpr ⟨rfl, rfl⟩)
              (Step.retVoid_top_iff rfl rfl rfl rfl)
            simp only [freeAllocaList]
            refine Config.IsRefinedBy.of_halted trivial
              ((hrel.write_k 0 (MemoryState.readObjectBytes smo soff 4)).isRefinedBy_free ?_)
            intro a ha
            rw [hspec.id_eq]
            apply Nat.ne_of_lt
            simp only [List.mem_append] at ha
            rcases ha with ha | ha
            · exact MemoryState.allocId_lt_nextAllocId_of_mem_allocIds hwfMem ha
            · simp only [TraceEvent.ptrIds, Seen.ids, Seen.objIds, List.flatMap_nil, List.nil_append,
                RegisterValue.ptrIdsList, RegisterValue.ptrIds, List.append_nil] at ha
              exact seenViewIds_lt hBB _ a ha
    · have h4 : (arg0.addr.toNat % 4 != 0) = true := by simpa using halign
      have hc : (decide (4 > 1) && (arg0.addr.toNat % 4 != 0)) = true := by simp [h4]
      simp only [hc, ↓reduceIte]
      apply Config.IsRefinedBy.of_alloca_left hwfMem rfl rfl
      intro obj mem' hspec
      simp only [finishRegInstr, CallFrame.advance, MachineState.withFramesAndMemory]
      have hal : obj.baseAddr % 4 = 0 := by
        have := hspec.addr_aligned; simpa using this
      have hlt : obj.baseAddr < 2 ^ 64 := by
        have h := hspec.addr_in_space
        simp only [reduceGetAddressSizeInBits, reduceTypeAllocSize, Nat.one_shiftLeft] at h
        omega
      apply Config.IsRefinedBy.of_intrinsic_ub_left (o := default)
        (argVals := [.ptr 0 (.value (MemoryState.derivePointer {} obj)), .ptr 0 .poison,
          .bv 64 (.value 4#64), .bv 1 (.value 0#1)])
      next => rfl
      next => rfl
      next =>
        apply (EvalCallArgs.leaf_iff ?_ _).mpr rfl
        simp [leafCallArgs?, applyValueAttrsPure, applySingleAttrPure, liftUnaryPure, byvalDeferredAttrs,
          MemoryState.derivePointer, AST.DataLayout.getPointerLayout, Nat.mod_eq_of_lt hlt, hal]
      next => exact EvalCallee.direct
      next => rfl
      next => rfl


end LeanNanoLlvm.Tests.Alive2Issues
