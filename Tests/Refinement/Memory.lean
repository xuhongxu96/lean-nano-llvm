import LeanNanoLlvm.Tactic.Refine
import LeanNanoLlvm.AST.Syntax
import Tests.Refinement.Helpers
import Tests.Refinement.Values

/-! Refinement tests: memory forwarding and caller-visible memory refinement. -/

namespace LeanNanoLlvm.Refinement

open LeanNanoLlvm
open Semantics

/-! ### Arbitrary Caller-Memory Store-to-Load Forwarding & Dead `alloca` Elimination -/

private theorem typeAllocSize_i8 :
    AST.DataLayout.default64LE.typeAllocSize (.int 8) = 1 := by decide

theorem typeStoreSize_i8 :
    AST.DataLayout.default64LE.typeStoreSize (.int 8) = 1 := by decide

private theorem alloc_i8_steps_ok {initMem : MemoryState} (hwf : MemoryState.WellFormed initMem)
    {name : String} {obj : MemoryObject} {mem1 : MemoryState}
    (halloc : initMem.allocate .default64LE .modern 1 1 name 0 .uninitialized .stack false = .ok (obj, mem1)) :
    let ptr := MemoryState.derivePointer .default64LE obj
    MemoryState.AllocSpec initMem .default64LE .modern 1 1 name 0 .uninitialized .stack false obj mem1 ∧
    obj.allocId = initMem.nextAllocId ∧
    mem1.verifyMemAccess ptr 1 1 true = .ok (obj, 0) ∧
    (∀ b : MemByte,
      let mem2 := mem1.writeObjectBytes obj.allocId 0 #[b]
      let obj' := { obj with bytes := #[b] }
      mem2.verifyMemAccess ptr 1 1 false = .ok (obj', 0) ∧
      MemoryState.readObjectBytes obj' 0 1 = #[b]) ∧
    (∀ id ∈ initMem.allocIds, mem1.objects.get? id = initMem.objects.get? id) := by
  have hspec := MemoryState.allocate_satisfies_AllocSpec hwf halloc
  have hidEq : obj.allocId = initMem.nextAllocId := hspec.id_eq
  have haddrLt : obj.baseAddr < 2 ^ 64 := by
    have hs := hspec.addr_in_space
    change obj.baseAddr + max 1 1 < 1 <<< 64 at hs
    omega
  have hptrAddr : (MemoryState.derivePointer .default64LE obj).addr.toNat = obj.baseAddr := by
    simp only [MemoryState.derivePointer, AST.DataLayout.default64LE,
               AST.DataLayout.getPointerSizeInBits, hspec.as_eq, BitVec.toNat_ofNat]
    exact Nat.mod_eq_of_lt haddrLt
  have hmem1Objs : mem1.objects = initMem.objects.insert obj.allocId obj := by
    rw [hspec.mem'_eq]
  have hget1 : mem1.objects.get? obj.allocId = some obj := by
    rw [hmem1Objs, AssocMap.get?_insert, beq_self_eq_true]; rfl
  have hresolve1 : mem1.resolveObject? (MemoryState.derivePointer .default64LE obj) = some obj := by
    simp only [MemoryState.resolveObject?, MemoryState.derivePointer, hget1]
  have hverStore : mem1.verifyMemAccess (MemoryState.derivePointer .default64LE obj) 1 1 true = .ok (obj, 0) := by
    unfold MemoryState.verifyMemAccess
    rw [hresolve1]; dsimp only
    rw [hspec.state_eq, hspec.const_eq, hspec.size_eq, hptrAddr]
    simp [Nat.mod_one, hspec.not_mem_inaccessible]
  have hcallerEq : ∀ id ∈ initMem.allocIds, mem1.objects.get? id = initMem.objects.get? id := by
    intro id hid
    have hlt := MemoryState.allocId_lt_nextAllocId_of_mem_allocIds hwf hid
    have hne : obj.allocId ≠ id := by rw [hidEq]; exact Nat.ne_of_gt hlt
    rw [hmem1Objs, AssocMap.get?_insert, beq_false_of_ne hne]; rfl
  refine ⟨hspec, hidEq, hverStore, ?_, hcallerEq⟩
  intro b
  have hwf1 : MemoryState.WellFormed mem1 := MemoryState.allocate_preserves_wf hwf halloc
  have hverLoad0 : mem1.verifyMemAccess (MemoryState.derivePointer .default64LE obj) 1 1 false = .ok (obj, 0) := by
    unfold MemoryState.verifyMemAccess
    rw [hresolve1]; dsimp only
    rw [hspec.state_eq, hspec.size_eq, hptrAddr]
    simp [Nat.mod_one, hspec.not_mem_inaccessible]
  have hverLoad1 := MemoryState.verifyMemAccess_writeObjectBytes_same hwf1 hverLoad0 0 #[b]
  have hgoEq : MemoryState.writeObjectBytes.go 0 #[b] 0 #[b].size obj.bytes = #[b] := by
    rw [hspec.bytes_eq]
    rfl
  rw [hgoEq] at hverLoad1
  have hread : MemoryState.readObjectBytes { obj with bytes := #[b] } 0 1 = #[b] := by
    unfold MemoryState.readObjectBytes
    dsimp only
    rw [hspec.state_eq]
    rfl
  exact ⟨hverLoad1, hread⟩

private theorem readScalarBits_loop_modern_eq
    (dl : AST.DataLayout) (bytes : Array MemByte) (offsetInBits numBits : Nat)
    (i rem valBits : Nat) (hasUndef isPoison provOk : Bool)
    (provAcc : Option Provenance) (padNonZero : Bool) (o o0 : OracleState) :
    readScalarBits.loop dl .modern bytes offsetInBits numBits i rem valBits
      hasUndef isPoison provOk provAcc padNonZero o =
    let r := readScalarBits.loop dl .modern bytes offsetInBits numBits i rem valBits
      hasUndef isPoison provOk provAcc padNonZero o0
    (r.1, r.2.1, r.2.2.1, r.2.2.2.1, r.2.2.2.2.1, r.2.2.2.2.2.1, o) := by
  induction rem generalizing i valBits hasUndef isPoison provOk provAcc padNonZero with
  | zero => rfl
  | succ r ih =>
    simp only [readScalarBits.loop, SemanticsConfig.modern]
    cases getLogicalBit dl bytes (offsetInBits + i) with
    | poison => exact ih ..
    | undef => exact ih ..
    | concrete b provBit =>
      dsimp only
      cases b with
      | false => exact ih ..
      | true => by_cases hi : i < numBits <;> simp only [hi, ↓reduceIte] <;> exact ih ..

private theorem byte_roundtrip_i8 (v : IntW 8) (o : OracleState) :
    bytesToValue .default64LE .modern
      (valueToBytes .default64LE .modern (.bv 8 v) (.int 8))
      (.int 8) o = (.bv 8 v, v == .poison, o) := by
  simp only [valueToBytes, bytesToValue, writeScalarBits, readScalarBits,
             AST.DataLayout.typeStoreSize, AST.DataLayout.typeSizeInBits,
             AST.DataLayout.typeLayout, AST.DataLayout.alignTo]
  cases v using PoisonOr.casesOn' with
  | poison => rfl
  | value bv =>
    rw [readScalarBits_loop_modern_eq (o0 := { oracle := fun _ => 0 })]
    have hcheck : ∀ hi lo : Fin 16,
        let n := hi.val * 16 + lo.val
        let bs := writeBitLoop AST.DataLayout.default64LE 0
          (fun i => if i < 8 then MemBit.concrete ((BitVec.ofNat 8 n).getLsbD i) none else MemBit.concrete false none)
          0 8 (Array.replicate 1 MemByte.zero)
        let r := readScalarBits.loop AST.DataLayout.default64LE .modern bs 0 8 0 8 0 false false true none false { oracle := fun _ => 0 }
        r.1 = n ∧ r.2.1 = false ∧ r.2.2.1 = false ∧ r.2.2.2.2.2.1 = false := by
      decide +kernel
    have hhi : bv.toNat / 16 < 16 := by have := bv.isLt; omega
    have hlo : bv.toNat % 16 < 16 := by omega
    have hk := hcheck ⟨bv.toNat / 16, hhi⟩ ⟨bv.toNat % 16, hlo⟩
    have hn : bv.toNat / 16 * 16 + bv.toNat % 16 = bv.toNat := by omega
    have hbv : BitVec.ofNat 8 (bv.toNat / 16 * 16 + bv.toNat % 16) = bv := by
      rw [hn]; simp
    dsimp only at hk
    rw [hbv, hn] at hk
    rcases hk with ⟨h1, h2, h3, h4⟩
    have hstep2 : (8 + 7) / 8 = 1 := rfl
    have hstep1 : ((if True then if 8 ≤ 1 then 0 + 8 else 1 * 8 else 0 + 8) - 0) = 8 := rfl
    change (if _ then _ else _) = _
    simp only [hstep2, hstep1]
    rw [h3, h4, h1, h2]
    have hof : BitVec.ofNat 8 bv.toNat = bv := by simp
    simp [hof]
    refine ⟨fun hc => (by cases hc), ?_⟩
    rw [if_neg (by decide)]

theorem valueToBytes_i8_singleton (v : IntW 8) :
    ∃ b : MemByte, valueToBytes .default64LE .modern (.bv 8 v) (.int 8) = #[b] := by
  have hloop : ∀ (fn : Nat → MemBit) (i rem : Nat) (b : MemByte),
      ∃ b', writeBitLoop .default64LE 0 fn i rem #[b] = #[b'] := by
    intro fn i rem
    induction rem generalizing i with
    | zero => intro b; exact ⟨b, rfl⟩
    | succ r ih =>
      intro b
      simp only [writeBitLoop, setLogicalBit, AST.DataLayout.default64LE,
                 AST.DataLayout.isLittleEndian, beq_self_eq_true, ↓reduceIte, Nat.zero_add]
      cases i / 8 with
      | zero =>
        simp only [setLogicalBit.updateList]
        exact ih (i + 1) (b.setBit (i % 8) (fn i))
      | succ k =>
        simp only [setLogicalBit.updateList]
        exact ih (i + 1) b
  simp only [valueToBytes, writeScalarBits, AST.DataLayout.typeStoreSize,
             AST.DataLayout.typeSizeInBits, AST.DataLayout.typeLayout,
             AST.DataLayout.default64LE]
  cases v using PoisonOr.casesOn' with
  | poison => exact hloop _ 0 _ MemByte.zero
  | value bv => exact hloop _ 0 _ MemByte.zero

open scoped LeanNanoLlvm.AST.Syntax in
def allocaStoreLoadI8Def : AST.Definition := [llvm-definition|
  define i8 @f(i8 %x) {
  entry:
    %p = alloca i8, align 1
    store i8 %x, ptr %p, align 1
    %v = load i8, ptr %p, align 1
    ret i8 %v
  }
]

/--
Store-to-load forwarding verified for ALL well-formed caller memories `initMem`!
If `initMem` is out of memory, source `alloca` aborts (`CanAbort`); otherwise source
allocates a fresh stack slot, stores `%x`, loads `%x` back, frees the slot on return,
and leaves every pre-existing caller object in `initMem.allocIds` untouched.
-/
theorem ret_x_refines_alloca_store_load_i8 :
    allocaStoreLoadI8Def ⊒ retXDef 8 := by
  refine ⟨rfl, ?_⟩
  intro initMem args ext hwfMem hargs _hmono _hptrw _hids
  rcases args with _ | ⟨arg, _ | _⟩
  · llvm_wf [allocaStoreLoadI8Def] at hargs
  · cases arg <;>
      llvm_wf [allocaStoreLoadI8Def] at hargs
    subst hargs
    rename_i v
    rw [initCallConfig_1 .modern .default64LE initMem (retXDef 8) rfl (Or.inl rfl) rfl rfl rfl rfl]
    rw [initCallConfig_1 .modern .default64LE initMem allocaStoreLoadI8Def rfl (Or.inl rfl) rfl rfl rfl rfl]
    cases halloc : initMem.allocate .default64LE .modern 1 1 "p" 0 .uninitialized .stack false with
    | error err =>
      apply Config.IsRefinedBy.of_canAbort
      rcases MemoryState.allocate_error_cases halloc with ⟨rfl, hoom⟩ | ⟨msg, rfl, hsz⟩
      · right
        refine ⟨.outOfMemory, StarStep.step (ev := none) ?_ (StarStep.refl _)⟩
        exact Step.instr rfl rfl
          (StepInstr.alloca_oom (count := 1) ⟨rfl, rfl⟩ (by simpa [typeAllocSize_i8] using hoom))
      · exact absurd hsz (by decide +kernel)
    | ok pair =>
      obtain ⟨obj, mem1⟩ := pair
      obtain ⟨hspec, hidEq, hverStore, hreadAfterWrite, hcallerEq⟩ := alloc_i8_steps_ok hwfMem halloc
      obtain ⟨b, hb⟩ := valueToBytes_i8_singleton v
      obtain ⟨hverLoad, hreadBytes⟩ := hreadAfterWrite b
      have hpx : (AST.Identifier.local_id (.name "p") == AST.Identifier.local_id (.name "x")) = false := rfl
      have hbtv : BytesToValueRel .default64LE .modern
          (MemoryState.readObjectBytes { obj with bytes := #[b] } 0 1) (.int 8) (.bv 8 v) (v == .poison) := by
        rw [hreadBytes]
        have hrt := byte_roundtrip_i8 v default
        rw [hb] at hrt
        exact bytesToValue_satisfies_rel hrt
      let mem2 := mem1.writeObjectBytes obj.allocId 0 (valueToBytes .default64LE .modern (.bv 8 v) (.int 8))
      let memFinal := mem2.freeObject obj.allocId
      have hmemRef : MemoryState.IsRefinedBy .id initMem.allocIds memFinal initMem := by
        intro id hid
        have hlt := MemoryState.allocId_lt_nextAllocId_of_mem_allocIds hwfMem hid
        have hne : obj.allocId ≠ id := by rw [hidEq]; exact Nat.ne_of_gt hlt
        have heq : memFinal.objects.get? id = initMem.objects.get? id := by
          dsimp only [memFinal, mem2]
          rw [MemoryState.objects_get?_freeObject_ne _ _ hne,
              MemoryState.objects_get?_writeObjectBytes_ne _ _ _ _ hne,
              hcallerEq id hid]
        rw [heq]
        cases initMem.objects.get? id with
        | none => trivial
        | some mo => exact ⟨rfl, rfl, fun _ i _ => MemByte.IsRefinedBy.refl _⟩
      have hbw1 : mem1.bindWildcard (MemoryState.derivePointer .default64LE obj).prov obj.allocId = mem1 :=
        MemoryState.bindWildcard_concrete _ _ _
      have hbw2 : mem2.bindWildcard (MemoryState.derivePointer .default64LE obj).prov obj.allocId = mem2 :=
        MemoryState.bindWildcard_concrete _ _ _
      refine Config.IsRefinedBy.of_det_halted
        (det_step_to_halted fun ev c' => by
          rw [Step.ret_top_leaf_iff rfl rfl rfl rfl (v := .bv 8 v)
                (by llvm_step)]
          simp only [freeAllocaList, applyRetFMFAndAttrsPure, applyValueAttrsPure, retXDef]
          rfl)
        (StarStep.step (ev := none)
          (Step.instr rfl rfl
            (StepInstr.alloca_ok (count := 1) ⟨rfl, rfl⟩
              (by simpa [typeAllocSize_i8, AST.RawId.toString, allocaInitKind, allocaStoreLoadI8Def] using hspec)))
          (StarStep.step (ev := none)
            (Step.instr rfl rfl
              (StepInstr.store_ok
                (EvalExp.leaf_ok (by llvm_step [hpx]; rfl))
                (EvalExp.leaf_ok (by llvm_step; exact ⟨rfl, rfl⟩))
                (by simpa [typeStoreSize_i8] using hverStore)))
            (StarStep.step (ev := none)
              (Step.instr rfl rfl
                (StepInstr.load_ok
                  (EvalExp.leaf_ok (by llvm_step; exact ⟨rfl, rfl⟩))
                  (by simpa [typeStoreSize_i8, hb, hbw1] using hverLoad)
                  (by simpa [typeStoreSize_i8] using hbtv)
                  rfl))
              (StarStep.step (ev := none)
                (Step.term rfl rfl rfl
                  (StepTerm.ret_ok rfl
                    (EvalExp.leaf_ok (by llvm_step; rfl))
                    (StepRet.top_ok rfl (by llvm_step [allocaStoreLoadI8Def]) rfl)))
                (StarStep.refl _)))))
        (RegisterValue.IsRefinedBy.refl _)
        (by simpa [hbw1, mem2, hbw2, memFinal] using hmemRef)
  · llvm_wf [allocaStoreLoadI8Def] at hargs

open scoped LeanNanoLlvm.AST.Syntax in
def deadAllocaStoreI8Def : AST.Definition := [llvm-definition|
  define i8 @f(i8 %x) {
  entry:
    %p = alloca i8, align 1
    store i8 42, ptr %p, align 1
    ret i8 %x
  }
]

/-- Dead `alloca` + dead `store` elimination verified for ALL well-formed caller memories `initMem`. -/
theorem dead_alloca_store_elim_i8 :
    deadAllocaStoreI8Def ⊒ retXDef 8 := by
  refine ⟨rfl, ?_⟩
  intro initMem args ext hwfMem hargs _hmono _hptrw _hids
  rcases args with _ | ⟨arg, _ | _⟩
  · llvm_wf [deadAllocaStoreI8Def] at hargs
  · cases arg <;>
      llvm_wf [deadAllocaStoreI8Def] at hargs
    subst hargs
    rename_i v
    rw [initCallConfig_1 .modern .default64LE initMem (retXDef 8) rfl (Or.inl rfl) rfl rfl rfl rfl]
    rw [initCallConfig_1 .modern .default64LE initMem deadAllocaStoreI8Def rfl (Or.inl rfl) rfl rfl rfl rfl]
    cases halloc : initMem.allocate .default64LE .modern 1 1 "p" 0 .uninitialized .stack false with
    | error err =>
      apply Config.IsRefinedBy.of_canAbort
      rcases MemoryState.allocate_error_cases halloc with ⟨rfl, hoom⟩ | ⟨msg, rfl, hsz⟩
      · right
        refine ⟨.outOfMemory, StarStep.step (ev := none) ?_ (StarStep.refl _)⟩
        exact Step.instr rfl rfl
          (StepInstr.alloca_oom (count := 1) ⟨rfl, rfl⟩ (by simpa [typeAllocSize_i8] using hoom))
      · exact absurd hsz (by decide +kernel)
    | ok pair =>
      obtain ⟨obj, mem1⟩ := pair
      obtain ⟨hspec, hidEq, hverStore, _, hcallerEq⟩ := alloc_i8_steps_ok hwfMem halloc
      have hpx : (AST.Identifier.local_id (.name "p") == AST.Identifier.local_id (.name "x")) = false := rfl
      let mem2 := mem1.writeObjectBytes obj.allocId 0
        (valueToBytes .default64LE .modern (.bv 8 (.value (BitVec.ofInt 8 42))) (.int 8))
      let memFinal := mem2.freeObject obj.allocId
      have hmemRef : MemoryState.IsRefinedBy .id initMem.allocIds memFinal initMem := by
        intro id hid
        have hlt := MemoryState.allocId_lt_nextAllocId_of_mem_allocIds hwfMem hid
        have hne : obj.allocId ≠ id := by rw [hidEq]; exact Nat.ne_of_gt hlt
        have heq : memFinal.objects.get? id = initMem.objects.get? id := by
          dsimp only [memFinal, mem2]
          rw [MemoryState.objects_get?_freeObject_ne _ _ hne,
              MemoryState.objects_get?_writeObjectBytes_ne _ _ _ _ hne,
              hcallerEq id hid]
        rw [heq]
        cases initMem.objects.get? id with
        | none => trivial
        | some mo => exact ⟨rfl, rfl, fun _ i _ => MemByte.IsRefinedBy.refl _⟩
      refine Config.IsRefinedBy.of_det_halted
        (det_step_to_halted fun ev c' => by
          rw [Step.ret_top_leaf_iff rfl rfl rfl rfl (v := .bv 8 v)
                (by llvm_step)]
          simp only [freeAllocaList, applyRetFMFAndAttrsPure, applyValueAttrsPure, retXDef]
          rfl)
        (StarStep.step (ev := none)
          (Step.instr rfl rfl
            (StepInstr.alloca_ok (count := 1) ⟨rfl, rfl⟩
              (by simpa [typeAllocSize_i8, AST.RawId.toString, allocaInitKind, deadAllocaStoreI8Def] using hspec)))
          (StarStep.step (ev := none)
            (Step.instr rfl rfl
              (StepInstr.store_ok
                (EvalExp.leaf_ok (by simp [evalPureLeafExp?]; rfl))
                (EvalExp.leaf_ok (by llvm_step; exact ⟨rfl, rfl⟩))
                (by simpa [typeStoreSize_i8] using hverStore)))
            (StarStep.step (ev := none)
              (Step.term rfl rfl rfl
                (StepTerm.ret_ok rfl
                  (EvalExp.leaf_ok (by llvm_step [hpx]; rfl))
                  (StepRet.top_ok rfl (by llvm_step [deadAllocaStoreI8Def]) rfl)))
              (StarStep.refl _))))
        (RegisterValue.IsRefinedBy.refl _)
        (by simpa [MemoryState.derivePointer] using hmemRef)
  · llvm_wf [deadAllocaStoreI8Def] at hargs

/-! ### Caller-Visible Memory Refinement (Positive & Negative Tests) -/

open scoped LeanNanoLlvm.AST.Syntax in
def singleStoreCallerDef : AST.Definition := [llvm-definition|
  define void @f(ptr %p, i8 %v) {
  entry:
    store i8 %v, ptr %p, align 1
    ret void
  }
]

open scoped LeanNanoLlvm.AST.Syntax in
def doubleStoreCallerDef : AST.Definition := [llvm-definition|
  define void @f(ptr %p, i8 %v) {
  entry:
    store i8 1, ptr %p, align 1
    store i8 %v, ptr %p, align 1
    ret void
  }
]

/--
Dead-store elimination on a caller-passed pointer `ptr %p` (arbitrary well-formed `initMem`):
eliminating the overwritten `store i8 1, ptr %p` preserves caller-visible memory identically,
and whenever `%p` is invalid/poison/readonly/OOB, source immediately triggers UB (`CanAbort`).
-/
theorem dead_store_elim_caller_mem_i8 :
    doubleStoreCallerDef ⊒ singleStoreCallerDef := by
  refine ⟨rfl, ?_⟩
  intro initMem args ext hwfMem hargs _hmono _hptrw _hids
  rcases args with _ | ⟨pArg, _ | ⟨vArg, _ | _⟩⟩
  · llvm_wf [doubleStoreCallerDef] at hargs
  · llvm_wf [doubleStoreCallerDef] at hargs
  · cases pArg <;> cases vArg <;>
      llvm_wf [doubleStoreCallerDef] at hargs
    rcases hargs with ⟨rfl, rfl⟩
    rename_i pv vv
    have hvp : (AST.Identifier.local_id (.name "v") == AST.Identifier.local_id (.name "p")) = false := rfl
    rw [initCallConfig_2 .modern .default64LE initMem singleStoreCallerDef
          rfl (Or.inl rfl) rfl rfl rfl rfl rfl]
    rw [initCallConfig_2 .modern .default64LE initMem doubleStoreCallerDef
          rfl (Or.inl rfl) rfl rfl rfl rfl rfl]
    cases pv using PoisonOr.casesOn' with
    | poison =>
      apply Config.IsRefinedBy.of_canAbort; left
      refine ⟨"Invalid memory access with a poison pointer.", StarStep.step (ev := none) ?_ (StarStep.refl _)⟩
      apply Step.instr rfl rfl
      exact StepInstr.store_ptr_poison
        (EvalExp.leaf_ok (by simp [evalPureLeafExp?]; rfl))
        (EvalExp.leaf_ok (by llvm_step [hvp]; rfl))
    | value ptr =>
      cases hver : initMem.verifyMemAccess ptr 1 1 true with
      | error err =>
        obtain ⟨msg, rfl⟩ := MemoryState.verifyMemAccess_error_is_ub hver
        apply Config.IsRefinedBy.of_canAbort; left
        refine ⟨msg, StarStep.step (ev := none) ?_ (StarStep.refl _)⟩
        refine Step.instr rfl rfl ?_
        exact StepInstr.store_mem_err (err := .immediateUB msg)
          (EvalExp.leaf_ok (by simp [evalPureLeafExp?]; rfl))
          (EvalExp.leaf_ok (by llvm_step [hvp]; exact ⟨rfl, rfl⟩))
          (by simpa [typeStoreSize_i8] using hver)
      | ok pair =>
        obtain ⟨mo, offset⟩ := pair
        obtain ⟨b1, hb1⟩ := valueToBytes_i8_singleton (.value (1#8))
        obtain ⟨b2, hb2⟩ := valueToBytes_i8_singleton vv
        have hver1 := MemoryState.verifyMemAccess_bindWildcard_same hwfMem hver
        have hwfB := MemoryState.bindWildcard_preserves_wf hwfMem ptr.prov mo.allocId
        have hver2 := MemoryState.verifyMemAccess_writeObjectBytes_same hwfB hver1 offset #[b1]
        have hmemEq :
            ((((initMem.bindWildcard ptr.prov mo.allocId).writeObjectBytes mo.allocId offset
                (valueToBytes .default64LE .modern (.bv 8 (.value (1#8))) (.int 8))).bindWildcard
              ptr.prov mo.allocId).writeObjectBytes
              mo.allocId offset (valueToBytes .default64LE .modern (.bv 8 vv) (.int 8))) =
            (initMem.bindWildcard ptr.prov mo.allocId).writeObjectBytes mo.allocId offset
              (valueToBytes .default64LE .modern (.bv 8 vv) (.int 8)) := by
          rw [MemoryState.bindWildcard_writeObjectBytes_comm, MemoryState.bindWildcard_idemp, hb1, hb2]
          exact MemoryState.writeObjectBytes_overwrite_singleton (initMem.bindWildcard ptr.prov mo.allocId) mo.allocId offset b1 b2
        refine Config.IsRefinedBy.of_det_halted
          (det_step_chain
            (fun ev c' => by
              rw [Step.store_leaf_iff rfl rfl
                    (val := .bv 8 vv) (as := 0) (p := ptr)
                    (by llvm_step)
                    (by llvm_step [hvp])]
              simp only [typeStoreSize_i8, Option.getD, hver, ↓reduceIte, Bool.false_eq_true]
              rfl)
            (det_step_to_halted fun ev c' => by
              rw [Step.retVoid_top_iff rfl rfl rfl rfl]))
          (StarStep.step (ev := none)
            (Step.instr rfl rfl
              (StepInstr.store_ok
                (EvalExp.leaf_ok (by simp [evalPureLeafExp?]; rfl))
                (EvalExp.leaf_ok (by llvm_step [hvp]; exact ⟨rfl, rfl⟩))
                (by simpa [typeStoreSize_i8] using hver)))
            (StarStep.step (ev := none)
              (Step.instr rfl rfl
                (StepInstr.store_ok
                  (EvalExp.leaf_ok (by llvm_step; rfl))
                  (EvalExp.leaf_ok (by llvm_step [hvp]; exact ⟨rfl, rfl⟩))
                  (by simpa [typeStoreSize_i8, hb1] using hver2)))
              (StarStep.step (ev := none)
                (Step.term rfl rfl rfl (StepTerm.retVoid_ok rfl (StepRet.top_ok rfl rfl rfl)))
                (StarStep.refl _))))
          (RegisterValue.IsRefinedBy.refl _)
          (by dsimp only [MachineState.withFramesAndMemory, CallFrame.advance, freeAllocaList]; rw [hmemEq]; exact MemoryState.IsRefinedBy.refl _ _)
  · llvm_wf [doubleStoreCallerDef] at hargs

private def callerObj1 : MemoryObject :=
  { allocId := 1, baseAddr := 8, size := 1, align := 1, addrSpace := 0, name := "caller",
    state := .alive, allocKind := .stack, isConstant := false, bytes := #[MemByte.zero] }

private def callerMem1 : MemoryState :=
  { nextAllocId := 2, nextAddr := 10, usedMem := 1,
    objects := (∅ : AssocMap AllocId MemoryObject).insert 1 callerObj1 }

private theorem callerMem1_wf : MemoryState.WellFormed callerMem1 := by
  refine ⟨by decide, by decide, ?_⟩
  intro id mo hget
  simp only [callerMem1, AssocMap.get?_insert, AssocMap.get?_empty] at hget
  by_cases h1 : (1 == id) = true
  · rw [if_pos h1] at hget
    cases hget
    have hid : id = 1 := (eq_of_beq h1).symm
    subst hid
    exact ⟨rfl, by decide, by decide, by decide⟩
  · rw [if_neg h1] at hget; cases hget

open scoped LeanNanoLlvm.AST.Syntax in
def bogusStoreCallerDef : AST.Definition := [llvm-definition|
  define void @f(ptr %p) {
  entry:
    store i8 42, ptr %p, align 1
    ret void
  }
]

open scoped LeanNanoLlvm.AST.Syntax in
def nopCallerDef : AST.Definition := [llvm-definition|
  define void @f(ptr %p) {
  entry:
    ret void
  }
]

/--
Negative test for caller-visible memory refinement:
a target that performs a spurious `store i8 42, ptr %p` does NOT refine a no-op `ret void`,
because `MemoryState.IsRefinedBy` rejects the corrupted caller byte (`42 ≠ 0`).
-/
theorem bogus_store_to_caller_mem_not_refines_nop :
    ¬ (nopCallerDef ⊒ bogusStoreCallerDef) := by
  rintro ⟨_, hbeh⟩
  let ptr1 : Pointer := { prov := .concrete 1, addrWidth := 64, addr := 8#64 }
  have hinst := hbeh callerMem1 [.ptr 0 (.value ptr1)] {} callerMem1_wf
    (by simp [Semantics.Definition.ArgValuesWellFormed, AST.LlvmType.atVScale, AST.LlvmType.atVScaleList, AST.LlvmRetType.atVScale, Semantics.RegisterValue.WellFormedForList,
              Semantics.RegisterValue.WellFormedFor, nopCallerDef]) ExtEnv.default_monotone rfl (by decide +kernel)
  rw [initCallConfig_1 .modern .default64LE callerMem1 nopCallerDef rfl (Or.inl rfl) rfl rfl rfl rfl] at hinst
  rw [initCallConfig_1 .modern .default64LE callerMem1 bogusStoreCallerDef rfl (Or.inl rfl) rfl rfl rfl rfl] at hinst
  have hXstep : ∀ ev c',
      Step (.running {
        frames := [{ defn := nopCallerDef, curBlock := .name "entry", remainingCode := [],
                     terminator := entryTerm nopCallerDef,
                     registers := (∅ : AssocMap AST.Identifier RegisterValue).insert
                       (.local_id (.name "p")) (.ptr 0 (.value ptr1)) }]
        memory := callerMem1, config := .modern, dataLayout := .default64LE }) ev c' ↔
      ev = none ∧ c' = .halted .void callerMem1 := by
    intro ev c'
    rw [Step.retVoid_top_iff rfl rfl rfl rfl]
    simp only [freeAllocaList]
  have hX := det_step_to_halted hXstep
  have hterm := fun trY vY mY (hT : Terminates _ trY vY mY) =>
    Config.IsRefinedBy.term_of_noAbort hX.1 hinst hT
  have hver : callerMem1.verifyMemAccess ptr1 1 1 true = .ok (callerObj1, 0) := by
    unfold MemoryState.verifyMemAccess
    simp [callerMem1, callerObj1, ptr1, MemoryState.resolveObject?, AssocMap.get?_insert]
  let memY := callerMem1.writeObjectBytes 1 0
    (valueToBytes .default64LE .modern (.bv 8 (.value (BitVec.ofInt 8 42))) (.int 8))
  obtain ⟨trX, retX, memX, inj, _, hTermX, _, _, hmemRef⟩ :=
    hterm [] .void memY
      (StarStep.step (ev := none)
        (Step.instr rfl rfl
          (StepInstr.store_ok
            (EvalExp.leaf_ok (by simp [evalPureLeafExp?]; rfl))
            (EvalExp.leaf_ok (by llvm_step; exact ⟨rfl, rfl⟩))
            (by simpa [typeStoreSize_i8] using hver)))
        (StarStep.step (ev := none)
          (Step.term rfl rfl rfl (StepTerm.retVoid_ok rfl (StepRet.top_ok rfl rfl rfl)))
          (StarStep.refl _)))
  obtain ⟨rfl, rfl, hmemEq⟩ := hX.2.2 _ _ _ hTermX
  rw [hmemEq] at hmemRef
  have hid1 : (1 : AllocId) ∈ callerMem1.allocIds := by decide +kernel
  have hobj := hmemRef 1 hid1
  let obj42 : MemoryObject :=
    { callerObj1 with bytes := valueToBytes .default64LE .modern (.bv 8 (.value (BitVec.ofInt 8 42))) (.int 8) }
  have hgetY : memY.objects.get? 1 = some obj42 := by decide +kernel
  have hgetX : callerMem1.objects.get? 1 = some callerObj1 := rfl
  rw [hgetY, hgetX] at hobj
  obtain ⟨_, _, hbytes⟩ := hobj
  have hbyte0 := hbytes (by decide) 0 (by decide)
  have hbit1 := hbyte0 1 (by decide)
  have hbitY : (obj42.bytes.getD 0 MemByte.poison).getBit 1 = MemBit.concrete true none := by
    decide +kernel
  have hbitX : (callerObj1.bytes.getD 0 MemByte.poison).getBit 1 = MemBit.concrete false none := by
    decide +kernel
  rw [hbitY, hbitX] at hbit1
  exact Bool.noConfusion hbit1.1

end LeanNanoLlvm.Refinement
