import LeanNanoLlvm.Tactic.Refine
import LeanNanoLlvm.Refinement.FreshObject
import LeanNanoLlvm.Refinement.Refutation.Lemmas
import LeanNanoLlvm.Refinement.LlText
import LeanNanoLlvm.Refinement.Refutation.Reloc
import LeanNanoLlvm.Refinement.Refutation.ExecStep

namespace LeanNanoLlvm.Tests.Alive2Issues

open LeanNanoLlvm Semantics Refinement
/-!
# Alive2 issue #556: A failure due to an issue related with escaped local block 

<https://github.com/AliveToolkit/alive2/issues/556>: unused alloca removed.
-/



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

/-!
# Alive2 issue #697: False-positive with function call & undef pointer input

<https://github.com/AliveToolkit/alive2/issues/697>: identity with an undef pointer argument.
-/



set_option maxHeartbeats 1000000 in
/-- `@tgt` refines `@src`, as the issue says. -/
theorem alive2_697 :
    ll_refines% "@glb = global ptr null, align 8

define void @src(ptr %p) {
  %tobool = icmp ne ptr %p, null
  br i1 %tobool, label %if.then, label %if.end

if.then:
  call void @g(ptr undef)
  br label %if.end

if.end:
  %q = load ptr, ptr @glb, align 8
  ret void
}

declare void @g(ptr)


define void @tgt(ptr %p) {
  %tobool = icmp ne ptr %p, null
  br i1 %tobool, label %if.then, label %if.end

if.then:
  call void @g(ptr undef)
  br label %if.end

if.end:
  %q = load ptr, ptr @glb, align 8
  ret void
}
" := by
  -- the targets' attributes have no semantics here (as in `llubi`): the functions are the same
  exact Definition.IsRefinedByIn.refl _ _

/-!
# Alive2 issue #810: False negative with compare of GEPs

<https://github.com/AliveToolkit/alive2/issues/810>: gep beyond the object compared with its end.
-/



/-- A memory with an object at the top of the address space (`[2^64 - 5, 2^64 - 1)`). -/
def topMem : MemoryState where
  nextAllocId := 2
  nextAddr := 2 ^ 64
  usedMem := 4
  objects := (∅ : AssocMap AllocId MemoryObject).insert 1
    { allocId := 1, baseAddr := 2 ^ 64 - 5, size := 4, align := 1, addrSpace := 0, name := "top",
      state := .alive, allocKind := .heap, bytes := Array.replicate 4 MemByte.poison }

theorem topMem_wf : topMem.WellFormed := by
  refine ⟨by decide, by decide, fun id mo h => ?_⟩
  simp only [topMem, AssocMap.get?_insert] at h
  split at h
  · rename_i hid; cases h; have hid' := beq_iff_eq.mp hid; subst hid'
    exact ⟨rfl, by decide, by decide, by decide⟩
  · simp at h

/-- `@tgt` does not refine `@src` in our relation, which quantifies over every initial memory: in
`topMem`, an object occupies the top of the address space, so `%arr` is placed where `%arr + 4`
does not wrap, `%c` is `true`, and `@tgt`'s `false` is none of `@src`'s results, as the issue says (a false
negative of Alive2, which places `%arr` at the top, where `%gep.2` wraps to 0). -/
theorem alive2_810 : ¬ ll_refines% "define i1 @src() {
entry:
  %arr = alloca [3 x i8]
  %upper = getelementptr inbounds [3 x i8], ptr %arr, i64 0, i64 3
  %gep.2 = getelementptr [3 x i8], ptr %arr, i64 1, i64 1
  %c = icmp ugt ptr %gep.2, %upper
  ret i1 %c
}

define i1 @tgt() {
entry:
  ret i1 false
}
" := by
  refine Definition.IsRefinedByIn.not_of_witness (initMem := topMem) (ext := {})
    topMem_wf [] (by llvm_wf) ExtEnv.default_monotone rfl (by decide +kernel) ?_
  apply Config.IsRefinedBy.not_of_avoids (trY := []) (vY := .bv 1 (.value 0#1))
  case hY =>
    exact (Terminates.of_runCfgO default 4
      (initCallConfig_wf topMem_wf _ _ _ _ _ _ _) rfl rfl).choose_spec
  simp only [initCallConfig, mkEntryFrameWithMem, mkEntryFrame, bindFrameArgs, bindFrameArgs.go,
    applyByValCopies, applyByValCopies.go, splitPhis, AST.Definition.atVScale_of_hasScalable_false,
    List.length_nil, ↓reduceIte, Bool.false_eq_true]
  apply Config.Avoids.of_alloca rfl rfl
  case hsize => rfl
  case hmem =>
    rintro (⟨_, h⟩ | h)
    · revert h; decide
    · exact h 8 ((MemoryState.placementOkB_iff _ _ _ _ _ _).mp (by decide))
  case h =>
    intro obj mem' hspec
    obtain ⟨hsz, hbud, hid, hsize, hal, has, hnm, hk, hc, hst, hby, hpos, haligned, hspace, hdisj, hmem'⟩ := hspec
    obtain ⟨id, b, sz, al, as, nm, stt, ak, ic, bs⟩ := obj
    simp only at hid hsize hal has hnm hk hc hst hby hpos haligned hspace hdisj
    subst hmem' hid has hnm hk hc hsize hal
    -- the top object leaves room above `%arr`: `b + 4 < 2^64`
    have htop := hdisj 1 _ (by simp [topMem, AssocMap.get?_insert]; rfl)
    simp only at htop hspace
    have hb4 : b + 4 < 2 ^ 64 := by
      simp only [reduceGetAddressSizeInBits, Nat.one_shiftLeft] at hspace
      simp (config := { decide := true }) at hspace htop
      omega
    simp only [finishRegInstr, CallFrame.advance, MachineState.withFramesAndMemory]
    refine Config.Avoids.of_gep (res := ?res) rfl rfl rfl
      (EvalExpList.cons_leaf_eq rfl (EvalExpList.cons_leaf_eq rfl EvalExpList.nil_eq)) ?hres ?cont
    case hres =>
      simp (config := { decide := true }) [evalGEPValuesPure, evalGEPValuesPure.stepIdxs,
        computeScaledPtrAdd, computePtrAddStep, canonicalizeGEPIndex,
        AST.DataLayout.getIndexSizeInBits, AST.DataLayout.getPointerLayout,
        AST.LlvmType.scalarType, MemoryState.resolveObject?, MemoryState.derivePointer,
        AssocMap.get?_insert, topMem]
      rfl
    case cont =>
      simp only [finishRegInstr, CallFrame.advance, MachineState.withFramesAndMemory]
      llvm_symexec
      have hb : b < 2 ^ 64 := by omega
      have hb3 : b + 3 < 2 ^ 64 := by omega
      have hb4' : b + 3 + 1 < 2 ^ 64 := by omega
      have hno : ¬ b + 3 < b := by omega
      split
      next v heq =>
        simp (config := { decide := true }) [liftBinaryPure, MemoryState.derivePointer,
          AST.DataLayout.getPointerLayout, MemoryObject.inBounds, Nat.mod_eq_of_lt hb,
          Nat.mod_eq_of_lt hb3, BitVec.lt_def, BitVec.toNat_add, BitVec.toNat_ofNat,
          Nat.shiftRight_eq_zero _ _ hb, Nat.shiftRight_eq_zero _ _ hb3, Nat.mod_eq_of_lt hb4', hno,
          Nat.zero_shiftLeft, Nat.zero_mod, Nat.zero_or, evalICmpScalarPure] at heq
        subst heq
        apply Config.Avoids.of_exec_det rfl (fun _ => rfl) rfl
        refine Config.Avoids.of_halted ?_
        have hlt : BitVec.ofNat 64 (b + 3) < BitVec.ofNat 64 (b + 3 + 1) := by
          rw [BitVec.lt_def, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hb3,
            Nat.mod_eq_of_lt hb4']
          omega
        simp [notRefinesB, icmp, evalICmpPred, hlt]
      next err heq =>
        simp (config := { decide := true }) [liftBinaryPure, MemoryState.derivePointer,
          AST.DataLayout.getPointerLayout, MemoryObject.inBounds, Nat.mod_eq_of_lt hb,
          Nat.mod_eq_of_lt hb3, BitVec.lt_def, BitVec.toNat_add, BitVec.toNat_ofNat,
          Nat.shiftRight_eq_zero _ _ hb, Nat.shiftRight_eq_zero _ _ hb3, Nat.mod_eq_of_lt hb4', hno,
          Nat.zero_shiftLeft, Nat.zero_mod, Nat.zero_or, evalICmpScalarPure] at heq

/-!
# Alive2 issue #832: Local blocks alignment

<https://github.com/AliveToolkit/alive2/issues/832>: branches swapped with the condition inverted.
-/



set_option maxHeartbeats 1000000 in
/-- `@tgt` refines `@src`, as the issue says. -/
theorem alive2_832 :
    ll_refines% "define ptr @src(i8 %arg) {
bb:
  %tmp = icmp ne i8 %arg, 0
  br i1 %tmp, label %bb1, label %bb3

bb1:
  %tmp2 = call noalias ptr @f()
  br label %bb5

bb3:
  %tmp4 = call noalias ptr @f()
  br label %bb5

bb5:
  %tmp6 = phi ptr [ null, %bb1 ], [ %tmp4, %bb3 ]
  %tmp7 = call ptr @h(ptr %tmp6)
  ret ptr %tmp7
}

define ptr @tgt(i8 %arg) {
bb:
  %tmp = icmp eq i8 %arg, 0
  br i1 %tmp, label %bb3, label %bb1

bb1:
  %tmp2 = call noalias ptr @f()
  br label %bb5

bb3:
  %tmp4 = call noalias ptr @f()
  br label %bb5

bb5:
  %tmp6 = phi ptr [ null, %bb1 ], [ %tmp4, %bb3 ]
  %tmp7 = call ptr @h(ptr %tmp6)
  ret ptr %tmp7
}

declare ptr @f()
declare ptr @h(ptr)
" := by
  llvm_refine

/-!
# Alive2 issue #1113: Comparison of escaped pointers too non-deterministic

<https://github.com/AliveToolkit/alive2/issues/1113>: allocas may be adjacent.
-/



/-- A memory whose only free space is `[8, 20)`: an 8-byte object fits at 8 only, and a 4-byte one
after it at 16 only. -/
def gapMem : MemoryState where
  nextAllocId := 3
  nextAddr := 2 ^ 64
  usedMem := 8
  objects := ((∅ : AssocMap AllocId MemoryObject).insert 1
    { allocId := 1, baseAddr := 1, size := 7, align := 1, addrSpace := 0, name := "lo",
      state := .alive, allocKind := .heap, bytes := Array.replicate 7 MemByte.poison }).insert 2
    { allocId := 2, baseAddr := 20, size := 2 ^ 64 - 21, align := 1, addrSpace := 0, name := "hi",
      state := .alive, allocKind := .heap, bytes := #[] }

theorem gapMem_wf : gapMem.WellFormed := by
  refine ⟨by decide, by decide, fun id mo h => ?_⟩
  simp only [gapMem, AssocMap.get?_insert] at h
  split at h
  · rename_i hid; cases h; have hid' := beq_iff_eq.mp hid; subst hid'
    exact ⟨rfl, by decide, by decide, by decide⟩
  · split at h
    · rename_i hid; cases h; have hid' := beq_iff_eq.mp hid; subst hid'
      exact ⟨rfl, by decide, by decide, by decide⟩
    · simp at h

/-- `@tgt` does not refine `@src`, as the issue says. In `gapMem`, the only free space is `[8, 20)`,
so `%a` is placed at 8 and `%a2` at 16, right after it: `%gep` equals `%a2`, the call to `@escape`
emits the same event in both functions, and `@src` returns `true` where `@tgt` returns `false`. -/
theorem alive2_1113 : ¬ ll_refines% "define i1 @src() {
    %a = alloca i64
    %a2 = alloca i32
    %gep = getelementptr i8, ptr %a, i64 8
    %cmp = icmp eq ptr %gep, %a2
    call void @escape(ptr %a, ptr %a2)
    ret i1 %cmp
}

define i1 @tgt() {
    %a = alloca i64
    %a2 = alloca i32
    %gep = getelementptr i8, ptr %a, i64 8
    %cmp = icmp eq ptr %gep, %a2
    call void @escape(ptr %a, ptr %a2)
    ret i1 false
}

declare void @escape(ptr, ptr)
" := by
  refine Definition.IsRefinedByIn.not_of_witness (initMem := gapMem) (ext := {})
    gapMem_wf [] (by llvm_wf) ExtEnv.default_monotone rfl (by decide +kernel) ?_
  refine Config.IsRefinedBy.not_of_avoids
    (Terminates.of_runCfgO_halted default 40 (initCallConfig_wf gapMem_wf _ _ _ _ _ _ _) rfl) ?_
  simp only [initCallConfig, mkEntryFrameWithMem, mkEntryFrame, bindFrameArgs, bindFrameArgs.go,
    applyByValCopies, applyByValCopies.go, splitPhis, AST.Definition.atVScale_of_hasScalable_false,
    List.length_nil, ↓reduceIte, Bool.false_eq_true]
  apply Config.Avoids.of_alloca rfl rfl
  case hsize => rfl
  case hmem =>
    rintro (⟨_, h⟩ | h)
    · revert h; decide
    · exact h 8 ((MemoryState.placementOkB_iff _ _ _ _ _ _).mp (by decide))
  case h =>
    intro obj mem' hspec
    obtain ⟨hsz, hbud, hid, hsize, hal, has, hnm, hk, hc, hst, hby, hpos, haligned, hspace, hdisj, hmem'⟩ := hspec
    obtain ⟨id, b, sz, al, as, nm, stt, ak, ic, bs⟩ := obj
    simp only at hid hsize hal has hnm hk hc hst hby hpos haligned hspace hdisj
    subst hmem' hid has hnm hk hc hsize hal
    have h1 := hdisj 1 _ (by simp [gapMem, AssocMap.get?_insert]; rfl)
    have h2 := hdisj 2 _ (by simp [gapMem, AssocMap.get?_insert]; rfl)
    simp only [reduceTypeAllocSize, reduceGetAddressSizeInBits,
      Option.getD_none, Nat.one_shiftLeft] at haligned h1 h2 hspace
    simp (config := { decide := true }) at haligned h1 h2 hspace
    have hb : b = 8 := by omega
    subst hb
    clear haligned h1 h2 hspace hdisj hpos
    clear hbud hsz
    simp only [finishRegInstr, CallFrame.advance, MachineState.withFramesAndMemory]
    apply Config.Avoids.of_alloca rfl rfl
    case hsize =>
      simp (config := { decide := true }) [MemoryState.exceedsMaxObjectSize, reduceTypeAllocSize]
    case hmem =>
      rintro (⟨_, h⟩ | h)
      · revert h; simp [gapMem]; decide
      · refine h 16 ⟨by decide, ?_, ?_, fun id mo hget => ?_⟩
        · simp (config := { decide := true })
        · simp (config := { decide := true }) [reduceTypeAllocSize]
        · simp only [gapMem, AssocMap.get?_insert] at hget
          simp only [reduceTypeAllocSize]
          split at hget
          · cases hget; simp
          · split at hget
            · cases hget; decide
            · split at hget
              · cases hget; decide
              · simp at hget
    case h =>
      intro obj mem' hspec
      obtain ⟨hsz, hbud, hid, hsize, hal, has, hnm, hk, hc, hst', hby', hpos, haligned, hspace, hdisj, hmem'⟩ := hspec
      obtain ⟨id, b, sz, al, as, nm, stt', ak, ic, bs'⟩ := obj
      simp only at hid hsize hal has hnm hk hc hst' hby' hpos haligned hspace hdisj
      subst hmem' hid has hnm hk hc hsize hal
      have h1 := hdisj 1 _ (by simp [gapMem, AssocMap.get?_insert]; rfl)
      have h2 := hdisj 2 _ (by simp [gapMem, AssocMap.get?_insert]; rfl)
      have h3 := hdisj 3 _ (by simp [gapMem, AssocMap.get?_insert]; rfl)
      simp only [reduceTypeAllocSize, reduceGetAddressSizeInBits,
        Option.getD_none, Nat.one_shiftLeft] at haligned h1 h2 h3 hspace
      simp (config := { decide := true }) at haligned h1 h2 h3 hspace
      have hb : b = 16 := by omega
      subst hb
      clear haligned h1 h2 h3 hspace hdisj hpos
      simp only [finishRegInstr, CallFrame.advance, MachineState.withFramesAndMemory]
      refine Config.Avoids.of_gep (res := ?res) rfl rfl rfl
        (EvalExpList.cons_leaf_eq rfl EvalExpList.nil_eq) ?hres ?cont
      case hres =>
        simp (config := { decide := true }) [evalGEPValuesPure, evalGEPValuesPure.stepIdxs,
          computeScaledPtrAdd, computePtrAddStep, canonicalizeGEPIndex,
          AST.DataLayout.getIndexSizeInBits, AST.DataLayout.getPointerLayout,
          AST.LlvmType.scalarType, MemoryState.derivePointer,
          gapMem]
        rfl
      case cont =>
        simp only [finishRegInstr, CallFrame.advance, MachineState.withFramesAndMemory]
        llvm_symexec
        simp only [MemoryState.derivePointer, gapMem]
        decide

end LeanNanoLlvm.Tests.Alive2Issues
