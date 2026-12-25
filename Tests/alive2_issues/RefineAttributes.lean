import LeanNanoLlvm.Tactic.Refine
import LeanNanoLlvm.Refinement.LlText
import LeanNanoLlvm.Refinement.FreshObject
import LeanNanoLlvm.Refinement.Refutation.Lemmas

namespace LeanNanoLlvm.Tests.Alive2Issues

open LeanNanoLlvm Semantics Refinement
/-!
# Alive2 issue #650: writeonly fns cannot read memory, but fninputRefined violates it

<https://github.com/AliveToolkit/alive2/issues/650>: identity with a writeonly callee.
-/



set_option maxHeartbeats 1000000 in
/-- `@tgt` refines `@src`, as the issue says. -/
theorem alive2_650 :
    ll_refines% "define void @src(ptr %p) {
  %call = call ptr @g1(ptr %p)
  call void @g2(ptr %call)
  ret void
}

declare ptr @g1(ptr)
declare void @g2(ptr) writeonly

define void @tgt(ptr %p) {
  %call = call ptr @g1(ptr %p)
  call void @g2(ptr %call)
  ret void
}
" := by
  llvm_refine

/-!
# Alive2 issue #958: False positive with function argument refinement: local -> non-local

<https://github.com/AliveToolkit/alive2/issues/958>: argument refinement local -> non-local.
-/



/-- `@tgt` refines `@src`, as the issue says, with `nocapture` modelled
(`SemanticsConfig.capturesNone`, in the `alive2` preset): `@accept_ptr` sees its argument as
`poison` and the bytes of its object around it, and may write through it. `@src`'s buffer shows 128
uninitialized bytes, a part of what `@tgt`'s `%dst` shows; whatever `@accept_ptr` writes into the
buffer, `@src` copies to `%dst`, where `@tgt`'s call writes it (a write outside the buffer is UB
in `@src`). `dereferenceable(128)` makes a bad `%dst` UB at entry on both sides. -/
theorem alive2_958 : ll_refines% "define void @src(ptr align 4 dereferenceable(128) %dst) {
  %src = alloca [128 x i8], align 4
  call void @accept_ptr(ptr nocapture %src) memory(argmem: readwrite)
  call void @llvm.memcpy.p0.p0.i64(ptr align 4 %dst, ptr %src, i64 128, i1 false)
  ret void
}

define void @tgt(ptr align 4 dereferenceable(128) %dst) {
  call void @accept_ptr(ptr nocapture %dst) memory(argmem: readwrite)
  ret void
}


declare void @accept_ptr(ptr)
declare void @llvm.memcpy.p0.p0.i64(ptr, ptr, i64, i1)
" := by
  llvm_bv
  simp only [applySingleAttrPure, liftUnaryPure]
  by_cases halign : arg0.addr.toNat % 4 = 0
  · simp only [halign, bne_self_eq_false, Bool.and_false, Bool.false_eq_true, ↓reduceIte,
      except_bind_ok]
    by_cases hnull : arg0.isNull {} = true
    · simp only [hnull, ↓reduceIte, except_bind_error]
      exact Config.IsRefinedBy.of_ub_left
    simp only [hnull, Bool.false_eq_true, ↓reduceIte]
    cases hres : initMem.resolveObject? arg0 with
    | none => simp only [except_bind_error]; exact Config.IsRefinedBy.of_ub_left
    | some mo =>
      simp only []
      by_cases hbad : (mo.state == MemoryObjectState.freed || initMem.isInaccessible mo.allocId ||
          decide (128 > mo.size) || decide (arg0.addr.toNat < mo.baseAddr) ||
          decide (arg0.addr.toNat - mo.baseAddr > mo.size - 128)) = true
      · simp only [hbad, ↓reduceIte, except_bind_error]; exact Config.IsRefinedBy.of_ub_left
      simp only [hbad, Bool.false_eq_true, ↓reduceIte, except_bind_ok]
      simp only [Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq, not_or, Nat.not_lt, gt_iff_lt] at hbad
      obtain ⟨⟨⟨⟨hfreed, hinacc⟩, hsz⟩, hbase⟩, hend⟩ := hbad
      simp only [Bool.and_eq_true] at hids
      obtain ⟨hidsM, hidsA⟩ := hids
      apply Config.IsRefinedBy.of_alloca_left hwfMem rfl rfl
      intro obj mem' hspec
      generalize hik : allocaInitKind _ _ = ik at hspec
      have hik' : ik = .uninitialized := by rw [← hik]; rfl
      subst hik'
      simp only [finishRegInstr, CallFrame.advance, MachineState.withFramesAndMemory]
      have hal : obj.baseAddr % 4 = 0 := by
        have := hspec.addr_aligned; simpa using this
      have hlt : obj.baseAddr < 2 ^ 64 := by
        have h := hspec.addr_in_space
        simp only [reduceGetAddressSizeInBits, reduceTypeAllocSize, Nat.one_shiftLeft] at h
        omega
      have hp : ∀ a ∈ arg0.prov.ids, a ≠ obj.allocId := by
        have h1 : arg0.prov.idsBelowB initMem.nextAllocId = true := by
          simpa [RegisterValue.idsBelowB] using hidsA
        intro a ha
        rw [hspec.id_eq]
        exact Nat.ne_of_lt (Provenance.idsBelowB_ids h1 a ha)
      have hosz : obj.size = 128 := by have := hspec.size_eq; simpa using this
      have hok : mem'.objects.get? obj.allocId = some obj := by
        rw [hspec.mem'_eq]; simp [AssocMap.get?_insert]
      have hoaddr : (BitVec.ofNat 64 obj.baseAddr).toNat = obj.baseAddr := by
        rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt hlt
      have hobyte : ∀ j < 128, obj.bytes.getD j MemByte.poison = MemByte.poison := by
        intro j hj
        simp [hspec.bytes_eq, Array.getD_eq_getD_getElem?, hj]; rfl
      have hev : ∀ inj, TraceEvent.IsRefinedBy inj
          (.externalCall (AST.RawId.name "accept_ptr").toString [RegisterValue.ptr 0 PoisonOr.poison]
            { objs := [], views := [some (argViewOf mem' (.ptr 0 (.value
              (Pointer.mk (.concrete obj.allocId) 64 (BitVec.ofNat 64 obj.baseAddr)))))] })
          (.externalCall (AST.RawId.name "accept_ptr").toString [RegisterValue.ptr 0 PoisonOr.poison]
            { objs := [], views := [some (argViewOf initMem (.ptr 0 (.value arg0)))] }) := by
        intro inj
        have hsz : obj.size = 128 := by have := hspec.size_eq; simpa using this
        have hk : mem'.objects.get? obj.allocId = some obj := by
          rw [hspec.mem'_eq]; simp [AssocMap.get?_insert]
        have haddr : (BitVec.ofNat 64 obj.baseAddr).toNat = obj.baseAddr := by
          rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt hlt
        rw [argViewOf_eq (by simp only [MemoryState.resolveObject?]; exact hk)
          (by simp only [haddr]; omega) (by simp only [haddr, hsz]; omega)]
        rw [argViewOf_eq hres hbase (by omega)]
        simp only [haddr, Nat.sub_self, List.range_zero, List.map_nil, hsz, Nat.sub_zero]
        refine ⟨rfl, by simp [RegisterValue.IsRefinedByList, RegisterValue.IsRefinedBy], trivial,
          ⟨⟨⟨Nat.zero_le _, fun i hi => absurd hi (Nat.not_lt_zero _)⟩, ?_⟩, trivial⟩⟩
        refine ⟨by simp only [List.length_map, List.length_range]; omega, fun i hi => ?_⟩
        simp only [List.length_map, List.length_range] at hi
        simp only [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hi,
          List.getElem?_range (show i < mo.size - (arg0.addr.toNat - mo.baseAddr) by omega),
          Option.map_some, Option.getD_some, Nat.zero_add]
        have : obj.bytes.getD i MemByte.poison = MemByte.uninitFor SemanticsConfig.alive2 := by
          simp [hspec.bytes_eq, Array.getD_eq_getD_getElem?, hi]; rfl
        rw [this]
        exact MemByte.isRefinedBy_uninitFor_left _ _ _
      apply Config.IsRefinedBy.of_extcall_both_refined (fid := .name "accept_ptr")
        (argValsX := [.ptr 0 (.value (MemoryState.derivePointer {} obj))])
        (argValsY := [.ptr 0 (.value arg0)])
      next => rfl
      next => rfl
      next => rfl
      next => rfl
      next =>
        apply (EvalCallArgs.leaf_iff ?_ _).mpr rfl
        simp [leafCallArgs?, applyValueAttrsPure, applySingleAttrPure,
          byvalDeferredAttrs, MemoryState.derivePointer, AST.DataLayout.getPointerLayout]
      next =>
        refine fun r hr => (EvalCallArgs.leaf_iff ?_ _).mp hr
        simp [leafCallArgs?, applyValueAttrsPure, applySingleAttrPure,
          byvalDeferredAttrs]
      next => intro m; exact EvalCallee.direct
      next => exact EvalCallee.global_eq
      next => rfl
      next => rfl
      next => intro _ _ _; rfl
      next => intro _ _ _; rfl
      next => rfl
      next => rfl
      next => intro _ _; rfl
      case neg.hevX =>
        simp only [externalCallEvent, tailHidden, MemoryState.hide_nil]
        llvm_defeq_norm
        llvm_norm_nocapture
        simp [withSiteAttrs, MemoryState.derivePointer, AST.DataLayout.getPointerLayout,
          maskNoCaptureArgs, argViews, isNoCaptureArg,
          MachineState.extSeen, RegisterValue.ptrIdsList, RegisterValue.ptrIds]
        rfl
      case neg.hevY =>
        simp only [externalCallEvent, tailHidden, MemoryState.hide_nil]
        llvm_defeq_norm
        llvm_norm_nocapture
        simp [withSiteAttrs, maskNoCaptureArgs, argViews, isNoCaptureArg,
          MachineState.extSeen, RegisterValue.ptrIdsList, RegisterValue.ptrIds]
        rfl
      case neg.he => intro inj _; exact hev inj
      case neg.h =>
        simp only [externalCallStep, tailHidden, MemoryState.hide_nil]
        llvm_defeq_norm
        llvm_norm_nocapture
        simp [MemoryState.derivePointer, AST.DataLayout.getPointerLayout,
          finishVoidInstr, CallFrame.advance, MachineState.withFramesAndMemory]
        have hpXa : (Pointer.mk (Provenance.concrete obj.allocId) 64 (BitVec.ofNat 64 obj.baseAddr)).addr.toNat = obj.baseAddr := by
          simp only [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt hlt
        have hW0 : Win initMem initMem obj.allocId mo.allocId (arg0.addr.toNat - mo.baseAddr) 128
            (Pointer.mk (Provenance.concrete obj.allocId) 64 (BitVec.ofNat 64 obj.baseAddr)) arg0 mem' initMem :=
          hosz ▸ Win.init hwfMem hspec hidsM hpXa hres hbase (by omega)
        generalize hHX : [(_, maskNoCaptureArgs _ _ _ [RegisterValue.ptr 0 (PoisonOr.value
          (Pointer.mk (Provenance.concrete obj.allocId) 64 (BitVec.ofNat 64 obj.baseAddr)))], _)] = HX
        generalize hHY : [(_, maskNoCaptureArgs _ _ _ [RegisterValue.ptr 0 (PoisonOr.value arg0)], _)] = HY
        have hh : ExtHistIsRefinedBy .id HX HY := by
          rw [← hHX, ← hHY]
          refine ⟨?_, trivial⟩
          simp only [ExtCall.IsRefinedBy]
          simp [maskNoCaptureArgs, argViews, isNoCaptureArg, MachineState.extSeen, withSiteAttrs,
            RegisterValue.ptrIdsList, RegisterValue.ptrIds]
          exact hev .id
        have hx0 : ∀ c ∈ HX, (TraceEvent.externalCall c.1 c.2.1 c.2.2).ptrIds = [] := by
          rw [← hHX]
          simp [maskNoCaptureArgs, argViews, isNoCaptureArg, MachineState.extSeen, withSiteAttrs,
            RegisterValue.ptrIdsList, RegisterValue.ptrIds]
          rw [argViewOf_eq (by simp only [MemoryState.resolveObject?]; exact hok)
            (by simp only [hoaddr]; omega) (by simp only [hoaddr, hosz]; omega)]
          simp only [TraceEvent.ptrIds, Seen.ids, Seen.objIds, Seen.viewIds, RegisterValue.ptrIdsList,
            RegisterValue.ptrIds, List.flatMap_nil, List.flatMap_cons, List.nil_append, List.append_nil,
            List.flatMap_eq_nil_iff]
          intro b hb
          simp only [hoaddr, Nat.sub_self, List.range_zero, List.map_nil, List.nil_append, hosz,
            List.mem_map, List.mem_range, Nat.zero_add] at hb
          obtain ⟨j, hj, rfl⟩ := hb
          rw [hobyte j hj]; rfl
        rcases extCallWrites_win (asX := 0) (asY := 0)
          (cfg := { undefMode := UndefMode.nondet, maxMem := 268435456, extCalls := true, uninitPoison := true, deadOnReturn := true, capturesNone := true })
          (d := { name := AST.RawId.name "accept_ptr", type := AST.LlvmType.function AST.LlvmRetType.void [AST.LlvmType.ptr], argAttrs := [[]] })
          (sa := [[AST.ValueAttr.noCapture]]) rfl hmono hh hx0 rfl ⟨mo, hres, rfl⟩ hW0 with
          ⟨msg, hE⟩ | ⟨mX', mY', hEX, hEY, hW⟩
        · rw [hE]; exact Config.IsRefinedBy.of_ub_left
        rw [hEX, hEY]
        dsimp only
        rw [deadOnReturnWrites_eq_nil (by rfl), deadOnReturnWrites_eq_nil (by rfl)]
        simp only [List.foldl_nil]
        have hXids : (TraceEvent.externalCall (AST.RawId.name "accept_ptr").toString
            [RegisterValue.ptr 0 PoisonOr.poison]
            { objs := [], views := [some (argViewOf mem' (.ptr 0 (.value
              (Pointer.mk (.concrete obj.allocId) 64 (BitVec.ofNat 64 obj.baseAddr)))))] }).ptrIds = [] := by
          rw [argViewOf_eq (by simp only [MemoryState.resolveObject?]; exact hok)
            (by simp only [hoaddr]; omega) (by simp only [hoaddr, hosz]; omega)]
          simp only [TraceEvent.ptrIds, Seen.ids, Seen.objIds, Seen.viewIds, RegisterValue.ptrIdsList,
            RegisterValue.ptrIds, List.flatMap_nil, List.flatMap_cons, List.nil_append, List.append_nil,
            List.flatMap_eq_nil_iff]
          intro b hb
          simp only [hoaddr, Nat.sub_self, List.range_zero, List.map_nil, List.nil_append, hosz,
            List.mem_map, List.mem_range, Nat.zero_add] at hb
          obtain ⟨j, hj, rfl⟩ := hb
          rw [hobyte j hj]; rfl
        rw [hXids, List.append_nil]
        have hidsk : ∀ a ∈ initMem.allocIds, a ≠ obj.allocId := by
          intro a ha
          rw [hspec.id_eq]
          exact Nat.ne_of_lt (MemoryState.allocId_lt_nextAllocId_of_mem_allocIds hwfMem ha)
        rcases Win.memcpy hW hwfMem rfl hp ⟨mo, hres, rfl⟩ (by decide) (by decide) 0 0 hidsk with
          ⟨msg, hE⟩ | ⟨m, hEm, hRef⟩
        · apply Config.IsRefinedBy.of_intrinsic_ub_left (o := default) (msg := msg)
            (argVals := [.ptr 0 (.value arg0),
              .ptr 0 (.value (Pointer.mk (.concrete obj.allocId) 64 (BitVec.ofNat 64 obj.baseAddr))),
              .bv 64 (.value (BitVec.ofNat 64 128)), .bv 1 (.value 0#1)])
          next => rfl
          next => rfl
          next =>
            apply (EvalCallArgs.leaf_iff ?_ _).mpr rfl
            simp [leafCallArgs?, applyValueAttrsPure, applySingleAttrPure, liftUnaryPure,
              byvalDeferredAttrs, halign]
          next => exact EvalCallee.direct
          next => rfl
          next =>
            rw [evalNonAllocIntrinsicExec?_memcpy]
            simp only [tailHidden, MemoryState.hide_nil]
            rw [hE]; rfl
        · apply Config.IsRefinedBy.of_intrinsic_left (o := default) (o' := default)
            (argVals := [.ptr 0 (.value arg0),
              .ptr 0 (.value (Pointer.mk (.concrete obj.allocId) 64 (BitVec.ofNat 64 obj.baseAddr))),
              .bv 64 (.value (BitVec.ofNat 64 128)), .bv 1 (.value 0#1)])
            (m3 := m) (m4 := m) (rawRet := .void) (finalRet := .void)
          next => rfl
          next => rfl
          next =>
            apply (EvalCallArgs.leaf_iff ?_ _).mpr rfl
            simp [leafCallArgs?, applyValueAttrsPure, applySingleAttrPure, liftUnaryPure,
              byvalDeferredAttrs, halign]
          next => exact EvalCallee.direct
          next => rfl
          next =>
            rw [evalNonAllocIntrinsicExec?_memcpy]
            simp only [tailHidden, MemoryState.hide_nil]
            rw [hEm]; rfl
          next => exact EvalAssumeBundles.nil
          next => rfl
          next =>
            rw [finishBuiltinCall_eq rfl]
            simp only [finishCallResult, CallFrame.noteCall, CallFrame.advance,
              MachineState.withFramesAndMemory, tailHidden, MemoryState.unhide]
            apply Config.IsRefinedBy.of_det_step_both
              ((Step.retVoid_top_iff rfl rfl rfl rfl none _).mpr ⟨rfl, rfl⟩)
              (Step.retVoid_top_iff rfl rfl rfl rfl)
            simp only [freeAllocaList]
            exact Config.IsRefinedBy.of_halted trivial hRef
  · have h4 : (arg0.addr.toNat % 4 != 0) = true := by simpa using halign
    have hc : (decide (4 > 1) && (arg0.addr.toNat % 4 != 0)) = true := by simp [h4]
    simp only [hc, ↓reduceIte, except_bind_ok, except_bind_error]
    exact Config.IsRefinedBy.of_ub_left

/-!
# Alive2 issue #1086: False positive with nocapture

<https://github.com/AliveToolkit/alive2/issues/1086>: memcpy to a local then read-only nocapture call.
-/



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
  llvm_bv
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
          rw [evalNonAllocIntrinsicExec?_memcpy]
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
          rw [evalNonAllocIntrinsicExec?_memcpy]
          simp [execMemTransferPure, tailHidden, MemoryState.hide_nil, hsrc, hdst, hne]
          rfl
        next => exact EvalAssumeBundles.nil
        next => rfl
        next =>
          rw [finishBuiltinCall_eq rfl]
          simp only [finishCallResult, CallFrame.noteCall, CallFrame.advance,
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
            llvm_norm_nocapture
            simp [checkDeclArgAttrs, checkDeclArgAttrs.go, applyValueAttrsPure, applySingleAttrPure,
              liftUnaryPure, byvalDeferredAttrs, withSiteAttrs, applyValueAttrsSeq, orderValueAttrs,
              AST.ValueAttr.phase, MemoryState.derivePointer, AST.DataLayout.getPointerLayout,
              Nat.mod_eq_of_lt hlt, hal, maskNoCaptureArgs, argViews, isNoCaptureArg,
              MachineState.extSeen, except_bind_ok, RegisterValue.ptrIdsList, RegisterValue.ptrIds]
            rfl
          case hevY =>
            simp only [externalCallEvent, tailHidden, MemoryState.hide_nil]
            llvm_defeq_norm
            llvm_norm_nocapture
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
            llvm_norm_nocapture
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

/-!
# Alive2 issue #1183: Possible false positive when combining `initializes` with `memory(...)`

<https://github.com/AliveToolkit/alive2/issues/1183>: initializes + memory inferred by FunctionAttrs.
-/



set_option maxHeartbeats 1000000 in
/-- `@tgt` refines `@src`, as the issue says. -/
theorem alive2_1183 :
    ll_refines% "define void @src(ptr nocapture noundef %0) {
  %2 = getelementptr inbounds nuw i8, ptr %0, i64 8
  %3 = load ptr, ptr %2, align 8
  %4 = getelementptr inbounds nuw i8, ptr %3, i64 20
  %5 = load i32, ptr %4, align 4
  store i32 %5, ptr %0, align 8
  ret void
}

define void @tgt(ptr nocapture noundef initializes((0, 4)) %0) memory(read, argmem: readwrite, inaccessiblemem: none) {
  %2 = getelementptr inbounds nuw i8, ptr %0, i64 8
  %3 = load ptr, ptr %2, align 8
  %4 = getelementptr inbounds nuw i8, ptr %3, i64 20
  %5 = load i32, ptr %4, align 4
  store i32 %5, ptr %0, align 8
  ret void
}
" := by
  -- the targets' attributes have no semantics here (as in `llubi`): the functions are the same
  exact Definition.IsRefinedByIn.refl _ _

/-!
# Alive2 issue #1202: possible bug in `initializes` semantics

<https://github.com/AliveToolkit/alive2/issues/1202>: initializes may alias another argument.
-/



set_option maxHeartbeats 1000000 in
/-- `@tgt` refines `@src`, as the issue says. -/
theorem alive2_1202 :
    ll_refines% "define void @src(ptr %0, ptr %1) {
  %3 = load i64, ptr %1, align 4
  store i64 %3, ptr %0, align 4
  ret void
}
define void @tgt(ptr noread initializes((0, 8)) %0, ptr nowrite %1) {
  %3 = load i64, ptr %1, align 4
  store i64 %3, ptr %0, align 4
  ret void
}
" := by
  -- the targets' attributes have no semantics here (as in `llubi`): the functions are the same
  exact Definition.IsRefinedByIn.refl _ _

/-!
# Alive2 issue #1220: `initializes` causes severe Z3 error

<https://github.com/AliveToolkit/alive2/issues/1220>: src loads from null: UB.
-/



set_option maxHeartbeats 1000000 in
/-- `@tgt` refines `@src`, as the issue says. -/
theorem alive2_1220 :
    ll_refines% "declare void @llvm.memset.p0.i64(ptr writeonly captures(none), i8, i64, i1 immarg)

define void @src(ptr initializes((0, 24), (40, 48), (56, 64)) %pReadr) {
entry:
  %0 = load ptr, ptr null, align 8
  call void @llvm.memset.p0.i64(ptr align 8 null, i8 0, i64 80, i1 false)
  ret void
}

define void @tgt(ptr initializes((0, 24), (40, 48), (56, 64)) %pReadr) {
entry:
  call void @llvm.memset.p0.i64(ptr align 8 null, i8 0, i64 80, i1 false)
  ret void
}
" := by
  llvm_refine

end LeanNanoLlvm.Tests.Alive2Issues
