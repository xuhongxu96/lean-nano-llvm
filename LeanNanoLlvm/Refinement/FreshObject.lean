import LeanNanoLlvm.Refinement.ExecStep

/-!
# A fresh object nothing names

Facts for refinements where the source allocates an object the rest of its run never names
(Alive2 issue #556: an unused `alloca`): values read from memory and an environment's answers
name only allocation ids that were already named, so the fresh object stays out of every event.
-/

namespace LeanNanoLlvm.Refinement
open LeanNanoLlvm AST Semantics

/-! ### Reading values names no new allocation -/

theorem MemByte.idsBelowB_poison (n : Nat) : MemByte.poison.idsBelowB n = true := by
  simp [MemByte.idsBelowB, MemByte.poison, MemBit.idsBelowB]

theorem MemByte.getBit_idsBelowB {n : Nat} {b : MemByte} (hb : b.idsBelowB n = true) (i : Nat) :
    (b.getBit i).idsBelowB n = true := by
  simp only [MemByte.idsBelowB, Bool.and_eq_true] at hb
  obtain ⟨⟨⟨⟨⟨⟨⟨h0, h1⟩, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩ := hb
  unfold MemByte.getBit
  split <;> assumption

theorem getLogicalBit_idsBelowB {n : Nat} {dl : DataLayout} {bytes : Array MemByte}
    (h : ∀ b ∈ bytes, b.idsBelowB n = true) (j : Nat) :
    (getLogicalBit dl bytes j).idsBelowB n = true := by
  unfold getLogicalBit getLogicalByte
  apply MemByte.getBit_idsBelowB
  generalize (if dl.isLittleEndian = true then j / 8 else bytes.size - 1 - j / 8) = idx
  simp only [Array.getD_eq_getD_getElem?]
  cases hx : bytes[idx]? with
  | none => exact MemByte.idsBelowB_poison n
  | some b => exact h b (Array.mem_of_getElem? hx)

set_option maxHeartbeats 1000000 in
/-- The provenance the bit loop of `readScalarBits` accumulates is one a bit carries. -/
theorem readScalarBits.loop_prov {n : Nat} (dl : DataLayout) (cfg : SemanticsConfig)
    (bytes : Array MemByte) (off numBits : Nat)
    (hbits : ∀ j, (getLogicalBit dl bytes j).idsBelowB n = true)
    (i rem valBits : Nat) (hasU isP provOk : Bool) (provAcc : Option Provenance) (pad : Bool)
    (o : OracleState) (hacc : ∀ p, provAcc = some p → p.idsBelowB n = true) :
    ∀ p, (readScalarBits.loop dl cfg bytes off numBits i rem valBits hasU isP provOk provAcc pad
        o).2.2.2.2.1 = some p → p.idsBelowB n = true := by
  fun_induction readScalarBits.loop dl cfg bytes off numBits i rem valBits hasU isP provOk provAcc pad o
  · exact hacc
  all_goals expose_names
  all_goals apply ih1
  all_goals first
    | (intro q hq; cases hq)
    | skip
  all_goals
    clear ih1
    have hmb := hbits (off + i)
    rw [show getLogicalBit dl bytes (off + i) = mb from rfl, ‹mb = _›] at hmb
    simp only [nextProv] at h
    repeat' (split at h)
    all_goals simp_all [MemBit.idsBelowB]

/-- A pointer read from bytes names only allocations the bytes name. -/
theorem bytesToValue_ptr_idsBelowB {n : Nat} (dl : DataLayout) (cfg : SemanticsConfig)
    (bytes : Array MemByte) (as : Nat) (o : OracleState)
    (h : ∀ b ∈ bytes, b.idsBelowB n = true) :
    (bytesToValue dl cfg bytes (.ptr as) o).1.idsBelowB n = true := by
  have hbits := getLogicalBit_idsBelowB (dl := dl) h
  unfold bytesToValue readScalarBits
  dsimp only
  generalize hL : readScalarBits.loop dl cfg bytes 0 (dl.typeSizeInBits (LlvmType.ptr as)) 0 _ 0
    false false true none false _ = L
  have hprov : ∀ p, L.2.2.2.2.1 = some p → p.idsBelowB n = true := by
    rw [← hL]
    exact readScalarBits.loop_prov _ _ _ _ _ hbits _ _ _ _ _ _ _ _ _ (by intro p hp; cases hp)
  split
  · simp [RegisterValue.poisonOf]
  · simp only [RegisterValue.idsBelowB]
    split
    · cases hp : L.2.2.2.2.1 with
      | none => rfl
      | some q => exact hprov q hp
    · rfl

/-! ### An environment answers with what it was given -/

/-- The injection keeping the allocations below `k`, forgetting the others. -/
def MemoryInjection.below (k : Nat) : MemoryInjection where
  map a := if a < k then some a else none
  injective := by
    intro a1 a2 b h1 h2
    split at h1 <;> split at h2 <;> simp_all

theorem MemoryInjection.below_idOn {k : Nat} {ids : List AllocId} (h : ∀ a ∈ ids, a < k) :
    (MemoryInjection.below k).IdOn ids := fun a ha => by
  simp [MemoryInjection.below, h a ha]

theorem Provenance.ids_lt_of_refined_self {k : Nat} {p : Provenance}
    (h : Provenance.IsRefinedBy (MemoryInjection.below k) p p) : ∀ a ∈ p.ids, a < k := by
  intro a ha
  cases p with
  | nullary => simp [Provenance.ids] at ha
  | concrete b =>
    simp only [Provenance.ids, List.mem_singleton] at ha; subst ha
    simp only [Provenance.IsRefinedBy, MemoryInjection.below] at h
    split at h
    · assumption
    · cases h
  | wildcard g k? w =>
    cases k? with
    | none => simp [Provenance.ids] at ha
    | some b =>
      simp only [Provenance.ids, Option.toList_some, List.mem_singleton] at ha; subst ha
      simp only [Provenance.IsRefinedBy, MemoryInjection.below] at h
      split at h
      · assumption
      · cases h

/-- A pointer refined by itself under `below k` names only allocations below `k`. -/
theorem RegisterValue.ptrIds_lt_of_refined_self_ptr {k as : Nat} {pv : PoisonOr Pointer}
    (h : RegisterValue.IsRefinedBy (MemoryInjection.below k) (.ptr as pv) (.ptr as pv)) :
    ∀ a ∈ (RegisterValue.ptr as pv).ptrIds, a < k := by
  cases pv with
  | poison => simp [RegisterValue.ptrIds]
  | value p =>
    simp only [RegisterValue.IsRefinedBy] at h
    exact Provenance.ids_lt_of_refined_self h.2.2

/-- A history naming only allocations below `k` is refined by itself under `below k`. -/
theorem ExtHistIsRefinedBy.below_self {k : Nat} :
    ∀ (hist : List ExtCall),
      (∀ c ∈ hist, ∀ a ∈ (TraceEvent.externalCall c.1 c.2.1 c.2.2).ptrIds, a < k) →
      ExtHistIsRefinedBy (MemoryInjection.below k) hist hist
  | [], _ => trivial
  | c :: hist, h =>
    ⟨TraceEvent.isRefinedBy_self_of_idOn
        (MemoryInjection.below_idOn (h c (List.mem_cons_self ..))),
      ExtHistIsRefinedBy.below_self hist fun c' hc' => h c' (List.mem_cons_of_mem _ hc')⟩

/-- **A monotone environment answers with what it was given**: given a history naming only
allocations below `k`, a pointer it returns names only allocations below `k`. -/
theorem ExtEnv.Monotone.result_ptrIds_lt {ext : ExtEnv} {k : Nat} {hist : List ExtCall}
    (hm : ext.Monotone)
    (hh : ∀ c ∈ hist, ∀ a ∈ (TraceEvent.externalCall c.1 c.2.1 c.2.2).ptrIds, a < k)
    {as : Nat} {pv : PoisonOr Pointer} (hr : ext.result hist = .ptr as pv) :
    ∀ a ∈ (ext.result hist).ptrIds, a < k := by
  have := hm.result (MemoryInjection.below k) hist hist (ExtHistIsRefinedBy.below_self hist hh)
  rw [hr] at this ⊢
  exact RegisterValue.ptrIds_lt_of_refined_self_ptr this

/-! ### An `alloca` of the source alone -/

/-- **An `alloca` of the source alone**: the source may take any allocation the specification
allows (and fails, aborting, only when none exists or the size is too large). So it suffices
that every allocation's successor is refined by the target. -/
theorem Config.IsRefinedBy.of_alloca_left {callerIds : List AllocId} {stX : MachineState}
    {cY : Config} {frame : CallFrame} {callers : List CallFrame} {iid : InstructionId}
    {rest : Code} {allocTy : LlvmType} {align? : Option Nat} {addrSpace : Nat}
    (hwf : stX.memory.WellFormed)
    (hf : stX.frames = frame :: callers)
    (hc : frame.remainingCode = (iid, .alloca allocTy none align? addrSpace) :: rest)
    (h : ∀ obj mem', MemoryState.AllocSpec stX.memory stX.dataLayout stX.config
        (stX.dataLayout.typeAllocSize allocTy * 1) (align?.getD (stX.dataLayout.typePrefAlign allocTy))
        (allocaObjName iid) addrSpace (allocaInitKind frame.defn iid) .stack false obj mem' →
      Config.IsRefinedBy callerIds
        (finishRegInstr stX frame callers rest iid
          (.ptr addrSpace (.value (MemoryState.derivePointer stX.dataLayout obj))) mem'
          (obj.allocId :: frame.frameAllocas)) cY) :
    Config.IsRefinedBy callerIds (.running stX) cY := by
  have step : ∀ {c}, StepInstr stX frame callers iid rest (.alloca allocTy none align? addrSpace) none c →
      Step (.running stX) none c := fun hX => (Step.instr_iff hf hc).mpr hX
  cases ha : MemoryState.allocate stX.memory stX.dataLayout stX.config
      (stX.dataLayout.typeAllocSize allocTy * 1) (align?.getD (stX.dataLayout.typePrefAlign allocTy))
      (allocaObjName iid) addrSpace (allocaInitKind frame.defn iid) .stack false with
  | ok r =>
    obtain ⟨obj, mem'⟩ := r
    have hspec := MemoryState.allocate_satisfies_AllocSpec hwf ha
    exact Config.IsRefinedBy.of_step_left
      (step (StepInstr.alloca_ok (count := 1) (m1 := stX.memory) ⟨rfl, rfl⟩ hspec)) (h _ _ hspec)
  | error e =>
    rcases MemoryState.allocate_error_cases ha with ⟨-, hoom⟩ | ⟨msg, -, hbig⟩
    · exact Config.IsRefinedBy.of_step_left
        (step (StepInstr.alloca_oom (count := 1) (m1 := stX.memory) ⟨rfl, rfl⟩ hoom))
        (Config.IsRefinedBy.of_canAbort (AbortsAfter.resourceError _))
    · exact Config.IsRefinedBy.of_step_left (cX' := .ub "")
        (step (StepInstr.alloca_bad_size (count := 1) (m1 := stX.memory) ⟨rfl, rfl⟩ hbig))
        Config.IsRefinedBy.of_ub_left

/-! ### A memory with one more object, which nothing names -/

/-- `mX` is `mY` with one more object, `k`, that nothing in `mY` names (its exposed objects,
resolved wildcards, objects' ids), the rest the same. -/
structure ExtraObj (k : AllocId) (mX mY : MemoryState) : Prop where
  get_ne : ∀ id, id ≠ k → mX.objects.get? id = mY.objects.get? id
  get_k : mY.objects.get? k = none
  allocId_ne : ∀ id mo, mY.objects.get? id = some mo → mo.allocId ≠ k
  exposed : mX.exposedProvenances = mY.exposedProvenances
  exposed_ne : ∀ e ∈ mY.exposedProvenances, e.1 ≠ k
  wres : mX.wildcardResolved = mY.wildcardResolved
  wres_ne : ∀ w a, mY.wildcardResolved.get? w = some a → a ≠ k
  globals : mX.globalAddrs = mY.globalAddrs
  funcs : mX.funcAddrs = mY.funcAddrs
  inacc : ∀ id, id ≠ k → (id ∈ mX.inaccessible ↔ id ∈ mY.inaccessible)

theorem ExtraObj.findExposed_eq {k : AllocId} {mX mY : MemoryState} (h : ExtraObj k mX mY)
    (gen : Nat) (known? : Option AllocId) (addr : Nat) :
    ∀ l : List (AllocId × Nat), (∀ e ∈ l, e.1 ≠ k) →
      MemoryState.resolveObject?.findExposed mX gen known? addr l =
        MemoryState.resolveObject?.findExposed mY gen known? addr l
  | [], _ => rfl
  | (id, g) :: l, hl => by
    have hid : id ≠ k := hl (id, g) (List.mem_cons_self ..)
    have ih := ExtraObj.findExposed_eq h gen known? addr l
      (fun e he => hl e (List.mem_cons_of_mem _ he))
    simp only [MemoryState.resolveObject?.findExposed, h.get_ne id hid, ih]

theorem ExtraObj.findExposed_spec {k : AllocId} {mY : MemoryState} (gen : Nat)
    (known? : Option AllocId) (addr : Nat) :
    ∀ l : List (AllocId × Nat), (∀ e ∈ l, e.1 ≠ k) → ∀ mo,
      MemoryState.resolveObject?.findExposed mY gen known? addr l = some mo →
      ∃ id, id ≠ k ∧ mY.objects.get? id = some mo
  | [], _, _, h => by cases h
  | (id, g) :: l, hl, mo, h => by
    have hid : id ≠ k := hl (id, g) (List.mem_cons_self ..)
    have ih := ExtraObj.findExposed_spec (mY := mY) gen known? addr l
      (fun e he => hl e (List.mem_cons_of_mem _ he)) mo
    simp only [MemoryState.resolveObject?.findExposed] at h
    split at h
    · split at h
      · split at h
        · cases h; exact ⟨id, hid, ‹_›⟩
        · exact ih h
      · exact ih h
    · exact ih h

/-- Resolving a pointer that does not name `k` finds the same object in both memories. -/
theorem ExtraObj.resolve_eq {k : AllocId} {mX mY : MemoryState} (h : ExtraObj k mX mY)
    {p : Pointer} (hp : ∀ a ∈ p.prov.ids, a ≠ k) :
    mX.resolveObject? p = mY.resolveObject? p := by
  unfold MemoryState.resolveObject?
  cases hpr : p.prov with
  | nullary => rfl
  | concrete c =>
    rw [hpr] at hp
    exact h.get_ne c (hp c (by simp [Provenance.ids]))
  | wildcard gen known? wid =>
    dsimp only
    rw [h.wres]
    split
    · rename_i fixedId hfix
      have : fixedId ≠ k := by
        split at hfix
        · cases hfix
        · exact h.wres_ne _ _ hfix
      rw [h.get_ne fixedId this]
    · rw [h.exposed]
      exact h.findExposed_eq gen known? _ _ h.exposed_ne

theorem ExtraObj.resolve_spec {k : AllocId} {mX mY : MemoryState} (h : ExtraObj k mX mY)
    {p : Pointer} (hp : ∀ a ∈ p.prov.ids, a ≠ k) {mo : MemoryObject}
    (hr : mY.resolveObject? p = some mo) : ∃ id, id ≠ k ∧ mY.objects.get? id = some mo := by
  unfold MemoryState.resolveObject? at hr
  cases hpr : p.prov with
  | nullary => rw [hpr] at hr; cases hr
  | concrete c =>
    rw [hpr] at hr hp
    exact ⟨c, hp c (by simp [Provenance.ids]), hr⟩
  | wildcard gen known? wid =>
    rw [hpr] at hr
    dsimp only at hr
    split at hr
    · rename_i fixedId hfix
      have hne : fixedId ≠ k := by
        split at hfix
        · cases hfix
        · exact h.wres_ne _ _ hfix
      split at hr
      · split at hr
        · rename_i mo' hg
          split at hr
          · cases hr; exact ⟨fixedId, hne, hg⟩
          · cases hr
        · cases hr
      · cases hr
    · exact ExtraObj.findExposed_spec gen known? _ _ h.exposed_ne mo hr

theorem ExtraObj.ptrString_eq {k : AllocId} {mX mY : MemoryState} (h : ExtraObj k mX mY)
    {p : Pointer} (hp : ∀ a ∈ p.prov.ids, a ≠ k) : mX.ptrString p = mY.ptrString p := by
  have hi : ∀ obj : MemoryObject, obj.allocId ≠ k →
      mX.isInaccessible obj.allocId = mY.isInaccessible obj.allocId := fun obj hne => by
    simp only [MemoryState.isInaccessible, List.contains_eq_mem, h.inacc _ hne]
  have hd : ∀ obj : MemoryObject, mX.objectDisplayName obj = mY.objectDisplayName obj := fun obj => by
    simp only [MemoryState.objectDisplayName, MemoryState.isIRGlobalObject, h.globals, h.funcs]
  have key : ∀ c, c ≠ k → mX.objects.get? c = mY.objects.get? c ∧
      ∀ obj, mY.objects.get? c = some obj → obj.allocId ≠ k :=
    fun c hc => ⟨h.get_ne c hc, fun obj hg => h.allocId_ne c obj hg⟩
  unfold MemoryState.ptrString
  cases hpr : p.prov with
  | concrete c =>
    rw [hpr] at hp
    obtain ⟨hg1, hg2⟩ := key c (hp c (by simp [Provenance.ids]))
    dsimp only
    rw [hg1]
    cases hg : mY.objects.get? c with
    | none => rfl
    | some obj => dsimp only; rw [hi obj (hg2 obj hg), hd obj]
  | wildcard g k? w =>
    cases k? with
    | none => rfl
    | some c =>
      rw [hpr] at hp
      obtain ⟨hg1, hg2⟩ := key c (hp c (by simp [Provenance.ids]))
      dsimp only
      rw [hg1]
      cases hg : mY.objects.get? c with
      | none => rfl
      | some obj => dsimp only; rw [hi obj (hg2 obj hg), hd obj]
  | nullary => rfl

/-- An access through a pointer that does not name `k` goes the same way in both memories. -/
theorem ExtraObj.verify_eq {k : AllocId} {mX mY : MemoryState} (h : ExtraObj k mX mY)
    {p : Pointer} (hp : ∀ a ∈ p.prov.ids, a ≠ k) (acc al : Nat) (isStore : Bool) :
    mX.verifyMemAccess p acc al isStore = mY.verifyMemAccess p acc al isStore := by
  unfold MemoryState.verifyMemAccess
  rw [h.resolve_eq hp, h.ptrString_eq hp]
  cases hr : mY.resolveObject? p with
  | none => rfl
  | some mo =>
    obtain ⟨id, -, hg⟩ := h.resolve_spec hp hr
    have hne := h.allocId_ne id mo hg
    have : mX.isInaccessible mo.allocId = mY.isInaccessible mo.allocId := by
      simp only [MemoryState.isInaccessible, List.contains_eq_mem, h.inacc _ hne]
    simp only [this]

/-- A write changes only an object's bytes. -/
theorem writeObjectBytes_fields (mem : MemoryState) (a o : Nat) (bs : Array MemByte) :
    (mem.writeObjectBytes a o bs).exposedProvenances = mem.exposedProvenances ∧
    (mem.writeObjectBytes a o bs).wildcardResolved = mem.wildcardResolved ∧
    (mem.writeObjectBytes a o bs).globalAddrs = mem.globalAddrs ∧
    (mem.writeObjectBytes a o bs).funcAddrs = mem.funcAddrs ∧
    (mem.writeObjectBytes a o bs).inaccessible = mem.inaccessible := by
  cases mem
  simp only [MemoryState.writeObjectBytes]
  split <;> exact ⟨rfl, rfl, rfl, rfl, rfl⟩

theorem ExtraObj.write {k : AllocId} {mX mY : MemoryState} (h : ExtraObj k mX mY)
    (a o : Nat) (bs : Array MemByte) :
    ExtraObj k (mX.writeObjectBytes a o bs) (mY.writeObjectBytes a o bs) := by
  obtain ⟨hx1, hx2, hx3, hx4, hx5⟩ := writeObjectBytes_fields mX a o bs
  obtain ⟨hy1, hy2, hy3, hy4, hy5⟩ := writeObjectBytes_fields mY a o bs
  have hgetY : ∀ id, (mY.writeObjectBytes a o bs).objects.get? id =
      if a = id then (mY.objects.get? id).map fun mo =>
        { mo with bytes := MemoryState.writeObjectBytes.go o bs 0 bs.size mo.bytes }
      else mY.objects.get? id := by
    intro id
    split
    · subst_vars; exact objects_get?_writeObjectBytes_self _ _ _ _
    · exact MemoryState.objects_get?_writeObjectBytes_ne _ _ _ _ ‹_›
  have hgetX : ∀ id, (mX.writeObjectBytes a o bs).objects.get? id =
      if a = id then (mX.objects.get? id).map fun mo =>
        { mo with bytes := MemoryState.writeObjectBytes.go o bs 0 bs.size mo.bytes }
      else mX.objects.get? id := by
    intro id
    split
    · subst_vars; exact objects_get?_writeObjectBytes_self _ _ _ _
    · exact MemoryState.objects_get?_writeObjectBytes_ne _ _ _ _ ‹_›
  refine ⟨fun id hid => ?_, ?_, fun id mo hg => ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hgetX, hgetY, h.get_ne id hid]
  · rw [hgetY]; split <;> simp [h.get_k]
  · rw [hgetY] at hg
    split at hg
    · cases hg' : mY.objects.get? id with
      | none => rw [hg'] at hg; cases hg
      | some mo' => rw [hg'] at hg; cases hg; exact h.allocId_ne id mo' hg'
    · exact h.allocId_ne id mo hg
  · rw [hx1, hy1]; exact h.exposed
  · rw [hy1]; exact h.exposed_ne
  · rw [hx2, hy2]; exact h.wres
  · rw [hy2]; exact h.wres_ne
  · rw [hx3, hy3]; exact h.globals
  · rw [hx4, hy4]; exact h.funcs
  · rw [hx5, hy5]; exact h.inacc

theorem ExtraObj.foldl {k : AllocId} :
    ∀ (ws : List (AllocId × Nat × Array MemByte)) {mX mY : MemoryState}, ExtraObj k mX mY →
      ExtraObj k (ws.foldl (fun m w => m.writeObjectBytes w.1 w.2.1 w.2.2) mX)
        (ws.foldl (fun m w => m.writeObjectBytes w.1 w.2.1 w.2.2) mY)
  | [], _, _, h => h
  | w :: ws, _, _, h => ExtraObj.foldl ws (h.write w.1 w.2.1 w.2.2)

/-- What `bindWildcard` does to the resolved wildcards. -/
def bindWildcardRes (prov : Provenance) (aid : AllocId) (wr : AssocMap Nat AllocId) :
    AssocMap Nat AllocId :=
  match prov with
  | .wildcard _ _ wid =>
    if wid == 0 then wr else
      match wr.get? wid with
      | some _ => wr
      | none => wr.insert wid aid
  | _ => wr

theorem bindWildcard_eq (mem : MemoryState) (prov : Provenance) (aid : AllocId) :
    mem.bindWildcard prov aid =
      { mem with wildcardResolved := bindWildcardRes prov aid mem.wildcardResolved } := by
  cases mem
  cases prov <;> simp only [MemoryState.bindWildcard, bindWildcardRes]
  split
  · rfl
  · split <;> rename_i hg <;> simp only [hg]

theorem bindWildcardRes_get? {prov : Provenance} {aid : AllocId} {wr : AssocMap Nat AllocId}
    {w a : Nat} (h : (bindWildcardRes prov aid wr).get? w = some a) :
    wr.get? w = some a ∨ a = aid := by
  unfold bindWildcardRes at h
  split at h
  · split at h
    · exact .inl h
    · split at h
      · exact .inl h
      · rw [AssocMap.get?_insert] at h
        split at h
        · cases h; exact .inr rfl
        · exact .inl h
  · exact .inl h

theorem ExtraObj.bindWildcard {k : AllocId} {mX mY : MemoryState} (h : ExtraObj k mX mY)
    (prov : Provenance) {aid : AllocId} (haid : aid ≠ k) :
    ExtraObj k (mX.bindWildcard prov aid) (mY.bindWildcard prov aid) := by
  rw [bindWildcard_eq, bindWildcard_eq]
  exact ⟨h.get_ne, h.get_k, h.allocId_ne, h.exposed, h.exposed_ne, by simp only [h.wres],
    fun w a hw => by
      rcases bindWildcardRes_get? hw with hw | rfl
      · exact h.wres_ne w a hw
      · exact haid,
    h.globals, h.funcs, h.inacc⟩

theorem freeObject_get?_ne (mem : MemoryState) {a id : AllocId} (h : id ≠ a) :
    (mem.freeObject a).objects.get? id = mem.objects.get? id := by
  cases mem
  simp only [MemoryState.freeObject]
  split
  · rfl
  · split
    · rfl
    · dsimp only
      rw [AssocMap.get?_insert]
      have : (a == id) = false := by simpa using Ne.symm h
      simp [this]

theorem filterMap_congr_mem {α β : Type} {f g : α → Option β} :
    ∀ l : List α, (∀ x ∈ l, f x = g x) → l.filterMap f = l.filterMap g
  | [], _ => rfl
  | x :: l, h => by
    simp only [List.filterMap_cons, h x (List.mem_cons_self ..),
      filterMap_congr_mem l (fun y hy => h y (List.mem_cons_of_mem _ hy))]

theorem eraseDupsBy_loop_mem {α : Type} (r : α → α → Bool) :
    ∀ (l acc : List α) (a : α), a ∈ List.eraseDupsBy.loop r l acc → a ∈ l ∨ a ∈ acc
  | [], acc, a, h => by
    simp only [List.eraseDupsBy.loop, List.mem_reverse] at h; exact .inr h
  | x :: l, acc, a, h => by
    simp only [List.eraseDupsBy.loop] at h
    split at h
    · rcases eraseDupsBy_loop_mem r l acc a h with h | h
      · exact .inl (List.mem_cons_of_mem _ h)
      · exact .inr h
    · rcases eraseDupsBy_loop_mem r l (x :: acc) a h with h | h
      · exact .inl (List.mem_cons_of_mem _ h)
      · rcases List.mem_cons.mp h with rfl | h
        · exact .inl (List.mem_cons_self ..)
        · exact .inr h

theorem mem_of_mem_eraseDups {α : Type} [BEq α] {l : List α} {a : α} (h : a ∈ l.eraseDups) :
    a ∈ l := by
  rcases eraseDupsBy_loop_mem _ l [] a h with h | h
  · exact h
  · cases h

/-- An external call sees the same objects in both memories when what it can reach avoids `k`. -/
theorem ExtraObj.extSeen_eq {k : AllocId} {mX mY : MemoryState} (h : ExtraObj k mX mY)
    {stX stY : MachineState} (hh : stX.extHistory = stY.extHistory) {argVals : List RegisterValue}
    (hk : ∀ a ∈ (stY.extHistory.flatMap fun c => RegisterValue.ptrIdsList c.2.1) ++
      RegisterValue.ptrIdsList argVals, a ≠ k) :
    stX.extSeen mX argVals = stY.extSeen mY argVals := by
  unfold MachineState.extSeen
  rw [hh]
  dsimp only
  congr 1
  apply filterMap_congr_mem
  intro a ha
  rw [h.get_ne a (hk a (mem_of_mem_eraseDups ha))]

/-- **The final memories**: the source's, with `k` freed, is refined by the target's on any ids
that avoid `k`. -/
theorem ExtraObj.isRefinedBy_free {k : AllocId} {mX mY : MemoryState} (h : ExtraObj k mX mY)
    {ids : List AllocId} (hids : ∀ a ∈ ids, a ≠ k) :
    MemoryState.IsRefinedBy .id ids (mX.freeObject k) mY := by
  intro id hid
  rw [freeObject_get?_ne _ (hids id hid), h.get_ne id (hids id hid)]
  cases mY.objects.get? id with
  | none => trivial
  | some mo => exact ⟨rfl, rfl, fun _ i _ => MemByte.IsRefinedBy.refl _⟩

/-! ### Lock-step steps over memories with an extra object -/

/-- **The same `load` on both sides, the source's memory having the extra object `k`**: the
pointer (a leaf, the same on both sides) does not name `k`, so the access goes the same way. -/
theorem Config.IsRefinedBy.of_load_both_extra {callerIds : List AllocId} {stX stY : MachineState}
    {frameX frameY : CallFrame} {callersX callersY : List CallFrame} {iidX iidY : InstructionId}
    {restX restY : Code} {ty ptrTy : LlvmType} {ptrExpX ptrExpY : Exp} {align? : Option Nat}
    {noundef : Bool} {md : List ValueAttr} {k : AllocId} {as : Nat} {p : Pointer}
    (hfX : stX.frames = frameX :: callersX)
    (hcX : frameX.remainingCode = (iidX, .load ty ptrTy ptrExpX align? false noundef md) :: restX)
    (hfY : stY.frames = frameY :: callersY)
    (hcY : frameY.remainingCode = (iidY, .load ty ptrTy ptrExpY align? false noundef md) :: restY)
    (hdl : stX.dataLayout = stY.dataLayout) (hcfg : stX.config = stY.config)
    (hrel : ExtraObj k stX.memory stY.memory)
    (hptrX : evalPureLeafExp? stX.dataLayout stX.config frameX.registers stX.memory ptrTy ptrExpX =
      some (.ok (.ptr as (.value p))))
    (hptrY : evalPureLeafExp? stY.dataLayout stY.config frameY.registers stY.memory ptrTy ptrExpY =
      some (.ok (.ptr as (.value p))))
    (hp : ∀ a ∈ p.prov.ids, a ≠ k)
    (hchk : ∀ m m' rawVal hasUndef, loadValueChecks stY.dataLayout m ty rawVal hasUndef noundef md =
      loadValueChecks stY.dataLayout m' ty rawVal hasUndef noundef md)
    (h : ∀ mo offset rawVal hasUndef val, stY.memory.verifyMemAccess p (stY.dataLayout.typeStoreSize ty)
        (align?.getD (stY.dataLayout.typeABIAlign ty)) false = .ok (mo, offset) →
      BytesToValueRel stY.dataLayout stY.config
        (MemoryState.readObjectBytes mo offset (stY.dataLayout.typeStoreSize ty)) ty rawVal hasUndef →
      loadValueChecks stY.dataLayout stY.memory ty rawVal hasUndef noundef md = .ok val →
      Config.IsRefinedBy callerIds
        (finishRegInstr stX frameX callersX restX iidX val (stX.memory.bindWildcard p.prov mo.allocId))
        (finishRegInstr stY frameY callersY restY iidY val (stY.memory.bindWildcard p.prov mo.allocId))) :
    Config.IsRefinedBy callerIds (.running stX) (.running stY) := by
  apply Config.IsRefinedBy.of_step_right_forall
  intro ev cY' hs
  rw [Step.instr_iff hfY hcY] at hs
  have stepX : ∀ {e c}, StepInstr stX frameX callersX iidX restX
      (.load ty ptrTy ptrExpX align? false noundef md) e c → Step (.running stX) e c :=
    fun hX => (Step.instr_iff hfX hcX).mpr hX
  have heX : EvalExp stX.dataLayout stX.config frameX.registers stX.memory ptrTy ptrExpX
      (.ok (.ptr as (.value p), stX.memory)) := (EvalExp.leaf_iff hptrX _).mpr rfl
  have hEY := fun r hr => (EvalExp.leaf_iff hptrY r).mp hr
  have hver := hrel.verify_eq hp
  cases hs with
  | load_ok he hv hb hc =>
    cases hEY _ he
    refine ⟨rfl, Config.IsRefinedBy.of_step_left (stepX (e := none) ?_) (h _ _ _ _ _ hv hb hc)⟩
    refine StepInstr.load_ok heX (by rw [hver, hdl]; exact hv) (by rw [hdl, hcfg]; exact hb) ?_
    rw [hdl, hchk _ stY.memory]; exact hc
  | load_md_err he hv hb hc =>
    cases hEY _ he
    exact ⟨rfl, Config.IsRefinedBy.of_step_left
      (stepX (StepInstr.load_md_err heX (by rw [hver, hdl]; exact hv) (by rw [hdl, hcfg]; exact hb)
        (by rw [hdl, hchk _ stY.memory]; exact hc)))
      (Config.IsRefinedBy.refl _ _)⟩
  | load_ptr_err he => cases hEY _ he
  | load_ptr_poison he => cases hEY _ he
  | load_ptr_nonptr he hne => cases hEY _ he; exact absurd rfl (hne _ _)
  | load_mem_err he hv =>
    cases hEY _ he
    exact ⟨rfl, Config.IsRefinedBy.of_step_left
      (stepX (StepInstr.load_mem_err heX (by rw [hver, hdl]; exact hv)))
      (Config.IsRefinedBy.refl _ _)⟩

/-- **The same external call on both sides, in states that may differ**: the arguments are leaves
(`hargsX`, `hargsY`, the same values), the callee the same declared function, and the events
are equal (`hev`). It suffices that the successors are related, with the objects the event
exposes joining the caller's. -/
theorem Config.IsRefinedBy.of_extcall_both_gen {callerIds : List AllocId} {stX stY : MachineState}
    {frameX frameY : CallFrame} {callersX callersY : List CallFrame} {iid : InstructionId}
    {restX restY : Code} {retTy : LlvmRetType} {fmf : FastMathFlags} {calleeExp : Exp}
    {args : List (LlvmType × Exp × List ValueAttr)} {retAttrs : List ValueAttr}
    {bundles : List (String × List (LlvmType × Exp))} {isNoRet : Bool} {site : CallSiteInfo}
    {fid : FunctionId} {argVals : List RegisterValue}
    (hfX : stX.frames = frameX :: callersX)
    (hcX : frameX.remainingCode =
      (iid, .call retTy fmf calleeExp args retAttrs bundles isNoRet site) :: restX)
    (hfY : stY.frames = frameY :: callersY)
    (hcY : frameY.remainingCode =
      (iid, .call retTy fmf calleeExp args retAttrs bundles isNoRet site) :: restY)
    (hargsX : EvalCallArgs stX.dataLayout stX.config frameX.registers
      (stX.memory.hide (tailHidden site frameX)) args
      (.ok (argVals, stX.memory.hide (tailHidden site frameX))))
    (hargsY : ∀ r, EvalCallArgs stY.dataLayout stY.config frameY.registers
      (stY.memory.hide (tailHidden site frameY)) args r →
      r = .ok (argVals, stY.memory.hide (tailHidden site frameY)))
    (hcalleeX : ∀ m, EvalCallee stX.dataLayout stX.config frameX.registers m calleeExp (.ok (fid, m)))
    (hcalleeY : ∀ m r, EvalCallee stY.dataLayout stY.config frameY.registers m calleeExp r →
      r = .ok (fid, m))
    (hlibX : (stX.allowLibcallsFor fid && isAllocLibcall fid.toString) = false)
    (hlibY : (stY.allowLibcallsFor fid && isAllocLibcall fid.toString) = false)
    (hintrX : ∀ m argVals o, evalNonAllocIntrinsicExec? stX.dataLayout (frameDenormalCfg stX frameX)
      m fid.toString retTy fmf argVals o (stX.allowLibcallsFor fid) (callCtx frameX args) = none)
    (hintrY : ∀ m argVals o, evalNonAllocIntrinsicExec? stY.dataLayout (frameDenormalCfg stY frameY)
      m fid.toString retTy fmf argVals o (stY.allowLibcallsFor fid) (callCtx frameY args) = none)
    (hfunX : stX.functions.get? fid = none) (hfunY : stY.functions.get? fid = none)
    (hspecY : ∀ m argVals, specLoadOracleCall? stY m fid.toString argVals = none)
    (hev : externalCallEvent stX fid retTy
          (noundefArgVals stX.config (declArgAttrs stX fid) args argVals) site.fnTy?
        (stX.memory.hide (tailHidden site frameX)) (args.map (fun a => a.2.2)) =
      externalCallEvent stY fid retTy
          (noundefArgVals stY.config (declArgAttrs stY fid) args argVals) site.fnTy?
        (stY.memory.hide (tailHidden site frameY)) (args.map (fun a => a.2.2)))
    (h : Config.IsRefinedBy (callerIds ++ ((externalCallEvent stY fid retTy
          (noundefArgVals stY.config (declArgAttrs stY fid) args argVals) site.fnTy?
          (stY.memory.hide (tailHidden site frameY)) (args.map (fun a => a.2.2))).map
            TraceEvent.ptrIds).getD [])
        (externalCallStep stX frameX callersX iid restX fid retTy
          (noundefArgVals stX.config (declArgAttrs stX fid) args argVals) site.fnTy?
          (stX.memory.hide (tailHidden site frameX)) (args.map (fun a => a.2.2)) fmf retAttrs site.noWrites isNoRet).2
        (externalCallStep stY frameY callersY iid restY fid retTy
          (noundefArgVals stY.config (declArgAttrs stY fid) args argVals) site.fnTy?
          (stY.memory.hide (tailHidden site frameY)) (args.map (fun a => a.2.2)) fmf retAttrs site.noWrites isNoRet).2) :
    Config.IsRefinedBy callerIds (.running stX) (.running stY) := by
  apply Config.IsRefinedBy.of_step_right_forall_ev
  intro ev cY' hs
  rw [Step.instr_iff hfY hcY] at hs
  have stepX : ∀ {e c}, StepInstr stX frameX callersX iid restX
      (.call retTy fmf calleeExp args retAttrs bundles isNoRet site) e c → Step (.running stX) e c :=
    fun hX => (Step.instr_iff hfX hcX).mpr hX
  cases hs with
  | call_args_err ha => cases hargsY _ ha
  | call_callee_err ha hc => cases hargsY _ ha; cases hcalleeY _ _ hc
  | call_alloc_ok ha hc hl => cases hargsY _ ha; cases hcalleeY _ _ hc; rw [hlibY] at hl; cases hl
  | call_alloc_retattr_err ha hc hl =>
    cases hargsY _ ha; cases hcalleeY _ _ hc; rw [hlibY] at hl; cases hl
  | call_alloc_err ha hc hl => cases hargsY _ ha; cases hcalleeY _ _ hc; rw [hlibY] at hl; cases hl
  | call_intrinsic_ok ha hc _ hi =>
    cases hargsY _ ha; cases hcalleeY _ _ hc; obtain ⟨o, _, hi⟩ := hi; rw [hintrY] at hi; cases hi
  | call_intrinsic_bundle_err ha hc _ hi =>
    cases hargsY _ ha; cases hcalleeY _ _ hc; obtain ⟨o, _, hi⟩ := hi; rw [hintrY] at hi; cases hi
  | call_intrinsic_retattr_err ha hc _ hi =>
    cases hargsY _ ha; cases hcalleeY _ _ hc; obtain ⟨o, _, hi⟩ := hi; rw [hintrY] at hi; cases hi
  | call_intrinsic_err ha hc _ hi =>
    cases hargsY _ ha; cases hcalleeY _ _ hc; obtain ⟨o, hi⟩ := hi; rw [hintrY] at hi; cases hi
  | call_user_ok ha hc _ _ hu => cases hargsY _ ha; cases hcalleeY _ _ hc; rw [hfunY] at hu; cases hu
  | call_user_entry_err ha hc _ _ hu =>
    cases hargsY _ ha; cases hcalleeY _ _ hc; rw [hfunY] at hu; cases hu
  | call_user_overflow ha hc _ _ hu =>
    cases hargsY _ ha; cases hcalleeY _ _ hc; rw [hfunY] at hu; cases hu
  | call_spec_oracle_ok ha hc _ hsp =>
    cases hargsY _ ha; cases hcalleeY _ _ hc; rw [hspecY] at hsp; cases hsp
  | call_spec_oracle_entry_err ha hc _ hsp =>
    cases hargsY _ ha; cases hcalleeY _ _ hc; rw [hspecY] at hsp; cases hsp
  | call_spec_oracle_overflow ha hc _ hsp =>
    cases hargsY _ ha; cases hcalleeY _ _ hc; rw [hspecY] at hsp; cases hsp
  | call_external_err ha hc _ _ _ =>
    cases hargsY _ ha
    cases hcalleeY _ _ hc
    have hX := stepX (StepInstr.call_external_err hargsX (hcalleeX _) hlibX (fun o => hintrX _ _ o)
      hfunX)
    rw [externalCallStep_fst, hev] at hX
    rw [externalCallStep_fst]
    revert hX h
    cases externalCallEvent stY fid retTy
          (noundefArgVals stY.config (declArgAttrs stY fid) args argVals) site.fnTy? (stY.memory.hide (tailHidden site frameY))
      (args.map (fun a => a.2.2)) with
    | none =>
      intro h hX
      exact .inl ⟨rfl, Config.IsRefinedBy.of_step_left hX (by simpa using h)⟩
    | some e =>
      intro h hX
      exact .inr ⟨e, e, _, _, rfl, hX, fun a ha => List.mem_append_left _ ha,
        fun inj hid => TraceEvent.isRefinedBy_self_of_idOn fun a ha =>
          hid a (List.mem_append_right _ ha), h⟩

/-- A source `load` through a `poison` pointer (a leaf) is UB: refined by anything. -/
theorem Config.IsRefinedBy.of_load_poison_left {callerIds : List AllocId} {stX : MachineState}
    {cY : Config} {frame : CallFrame} {callers : List CallFrame} {iid : InstructionId}
    {rest : Code} {ty ptrTy : LlvmType} {ptrExp : Exp} {align? : Option Nat} {isVol noundef : Bool}
    {md : List ValueAttr} {as : Nat}
    (hf : stX.frames = frame :: callers)
    (hc : frame.remainingCode = (iid, .load ty ptrTy ptrExp align? isVol noundef md) :: rest)
    (hptr : evalPureLeafExp? stX.dataLayout stX.config frame.registers stX.memory ptrTy ptrExp =
      some (.ok (.ptr as .poison))) :
    Config.IsRefinedBy callerIds (.running stX) cY :=
  Config.IsRefinedBy.of_step_left (cX' := .ub "") ((Step.instr_iff hf hc).mpr
    (StepInstr.load_ptr_poison ((EvalExp.leaf_iff hptr _).mpr rfl))) Config.IsRefinedBy.of_ub_left

/-! ### The fresh object of an allocation in a caller's memory -/

theorem Provenance.idsBelowB_ids {n : Nat} {p : Provenance} (h : p.idsBelowB n = true) :
    ∀ a ∈ p.ids, a < n := by
  intro a ha
  cases p with
  | nullary => simp [Provenance.ids] at ha
  | concrete b =>
    simp only [Provenance.ids, List.mem_singleton] at ha; subst ha
    simpa [Provenance.idsBelowB] using h
  | wildcard g k? w =>
    cases k? with
    | none => simp [Provenance.ids] at ha
    | some b =>
      simp only [Provenance.ids, Option.toList_some, List.mem_singleton] at ha; subst ha
      simpa [Provenance.idsBelowB] using h

theorem noFutureIdsB_objects {mem : MemoryState} {args : List RegisterValue}
    (h : mem.noFutureIdsB args = true) {id : AllocId} {mo : MemoryObject}
    (hg : mem.objects.get? id = some mo) : ∀ b ∈ mo.bytes, b.idsBelowB mem.nextAllocId = true := by
  simp only [MemoryState.noFutureIdsB, Bool.and_eq_true, List.all_eq_true, Array.all_eq_true'] at h
  have := h.1.1.1.1.1 (id, mo) (AssocMap.mem_entries_of_get? _ hg)
  intro b hb
  exact this b hb

theorem noFutureIdsB_args {mem : MemoryState} {args : List RegisterValue}
    (h : mem.noFutureIdsB args = true) : RegisterValue.idsBelowListB mem.nextAllocId args = true := by
  simp only [MemoryState.noFutureIdsB, Bool.and_eq_true] at h
  exact h.2

/-- **An allocation in a caller's memory**: the new object is one nothing in the memory names. -/
theorem ExtraObj.of_allocSpec {mem : MemoryState} {dl : DataLayout} {cfg : SemanticsConfig}
    {size align : Nat} {name : String} {as : Nat} {initK : MemInitKind} {kind : MemAllocKind}
    {isC : Bool} {obj : MemoryObject} {mem' : MemoryState} {args : List RegisterValue}
    (hwf : mem.WellFormed)
    (hs : MemoryState.AllocSpec mem dl cfg size align name as initK kind isC obj mem')
    (hids : mem.noFutureIdsB args = true) : ExtraObj obj.allocId mem' mem := by
  have hk : obj.allocId = mem.nextAllocId := hs.id_eq
  simp only [MemoryState.noFutureIdsB, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hids
  obtain ⟨⟨⟨⟨⟨-, hexp⟩, -⟩, -⟩, hwr⟩, -⟩ := hids
  rw [hs.mem'_eq]
  refine ⟨fun id hid => ?_, ?_, fun id mo hg => ?_, rfl, fun e he => ?_, rfl, fun w a hw => ?_, rfl, rfl,
    fun id hid => ?_⟩
  · simp only [AssocMap.get?_insert]
    have : (obj.allocId == id) = false := by simpa using Ne.symm hid
    simp [this]
  · cases hg : mem.objects.get? obj.allocId with
    | none => rfl
    | some mo =>
      have := (hwf.objects_wf _ _ hg).2.1
      rw [hk] at this
      exact absurd this (Nat.lt_irrefl _)
  · have h1 := hwf.objects_wf _ _ hg
    rw [h1.1, hk]; exact Nat.ne_of_lt h1.2.1
  · rw [hk]; exact Nat.ne_of_lt (hexp e he)
  · rw [hk]; exact Nat.ne_of_lt (hwr (w, a) (AssocMap.mem_entries_of_get? _ hw))
  · simp only [List.mem_filter, bne_iff_ne, ne_eq]
    exact ⟨fun h => h.1, fun h => ⟨h, hid⟩⟩

/-! ### A loaded pointer names what the memory names -/

theorem resolve_of_verify_ok {m : MemoryState} {p : Pointer} {size A : Nat} {isStore : Bool}
    {mo : MemoryObject} {off : Nat} (h : m.verifyMemAccess p size A isStore = .ok (mo, off)) :
    m.resolveObject? p = some mo := by
  unfold MemoryState.verifyMemAccess at h
  cases hr : m.resolveObject? p with
  | none => rw [hr] at h; cases h
  | some mo0 =>
    rw [hr] at h
    simp only at h
    by_cases c1 : m.isInaccessible mo0.allocId = true
    · simp only [c1, if_true] at h; cases h
    by_cases c2 : (if isStore = true then mo0.state != MemoryObjectState.alive
        else mo0.state == MemoryObjectState.freed) = true
    · simp only [c1, c2, if_true, Bool.false_eq_true, if_false] at h; cases h
    by_cases c3 : (isStore && mo0.isConstant) = true
    · simp only [c1, c2, c3, if_true, Bool.false_eq_true, if_false] at h; cases h
    by_cases c4 : (p.addr.toNat % max 1 A != 0) = true
    · simp only [c1, c2, c3, c4, if_true, Bool.false_eq_true, if_false] at h; cases h
    by_cases c5 : (decide (size > mo0.size) || decide (p.addr.toNat < mo0.baseAddr)) = true
    · simp only [c1, c2, c3, c4, c5, if_true, Bool.false_eq_true, if_false] at h; cases h
    by_cases c6 : p.addr.toNat - mo0.baseAddr > mo0.size - size
    · simp only [c1, c2, c3, c4, c5, c6, if_true, Bool.false_eq_true, if_false] at h; cases h
    simp only [c1, c2, c3, c4, c5, c6, Bool.false_eq_true, if_false, Except.ok.injEq,
      Prod.mk.injEq] at h
    rw [h.1]

theorem readObjectBytes_mem {mo : MemoryObject} {off len : Nat} {b : MemByte}
    (h : b ∈ MemoryState.readObjectBytes mo off len) : b ∈ mo.bytes ∨ b = MemByte.poison := by
  unfold MemoryState.readObjectBytes at h
  split at h
  · exact .inr (Array.mem_replicate.mp h).2
  · obtain ⟨i, rfl⟩ := Array.mem_ofFn.mp h
    simp only [Array.getD_eq_getD_getElem?]
    cases hx : mo.bytes[off + i.val]? with
    | none => exact .inr rfl
    | some x => exact .inl (Array.mem_of_getElem? hx)

/-- A pointer loaded from an object whose bytes name only allocations below `n` names only those. -/
theorem loaded_ptr_idsBelowB {n : Nat} {dl : DataLayout} {cfg : SemanticsConfig} {mo : MemoryObject}
    {off len as : Nat} {rawVal : RegisterValue} {hasU : Bool}
    (hbytes : ∀ b ∈ mo.bytes, b.idsBelowB n = true)
    (hb : BytesToValueRel dl cfg (MemoryState.readObjectBytes mo off len) (.ptr as) rawVal hasU) :
    rawVal.idsBelowB n = true := by
  obtain ⟨o, o', h⟩ := hb
  have := bytesToValue_ptr_idsBelowB dl cfg (MemoryState.readObjectBytes mo off len) as o (n := n) fun b hb => by
    rcases readObjectBytes_mem hb with hb | rfl
    · exact hbytes b hb
    · exact MemByte.idsBelowB_poison n
  rw [h] at this
  exact this

theorem RegisterValue.ptrIds_of_idsBelowB_ptr {n as : Nat} {pv : PoisonOr Pointer}
    (h : (RegisterValue.ptr as pv).idsBelowB n = true) : ∀ a ∈ (RegisterValue.ptr as pv).ptrIds, a < n := by
  cases pv with
  | poison => simp [RegisterValue.ptrIds]
  | value p =>
    simp only [RegisterValue.idsBelowB] at h
    simpa [RegisterValue.ptrIds] using Provenance.idsBelowB_ids h

theorem MemBit.ids_of_idsBelowB {n : Nat} {b : MemBit} (h : b.idsBelowB n = true) :
    ∀ a ∈ b.ids, a < n := by
  intro a ha
  unfold MemBit.idsBelowB at h
  unfold MemBit.ids at ha
  split at ha
  · simp only at h; exact Provenance.idsBelowB_ids h a ha
  · cases ha

mutual
theorem RegisterValue.ptrIds_of_idsBelowB {n : Nat} :
    ∀ {v : RegisterValue}, v.idsBelowB n = true → ∀ a ∈ v.ptrIds, a < n
  | .ptr as pv, h => RegisterValue.ptrIds_of_idsBelowB_ptr h
  | .byte w bits, h => by
    intro a ha
    simp only [RegisterValue.idsBelowB, List.all_eq_true] at h
    simp only [RegisterValue.ptrIds, List.mem_flatMap] at ha
    obtain ⟨b, hb, ha⟩ := ha
    exact MemBit.ids_of_idsBelowB (h b hb) a ha
  | .vector _ es, h => by
    simp only [RegisterValue.idsBelowB] at h; simp only [RegisterValue.ptrIds]
    exact RegisterValue.ptrIdsList_of_idsBelowListB h
  | .array _ es, h => by
    simp only [RegisterValue.idsBelowB] at h; simp only [RegisterValue.ptrIds]
    exact RegisterValue.ptrIdsList_of_idsBelowListB h
  | .struct _ _ es, h => by
    simp only [RegisterValue.idsBelowB] at h; simp only [RegisterValue.ptrIds]
    exact RegisterValue.ptrIdsList_of_idsBelowListB h
  | .bv _ _, _ => by simp [RegisterValue.ptrIds]
  | .float _ _, _ => by simp [RegisterValue.ptrIds]
  | .void, _ => by simp [RegisterValue.ptrIds]

theorem RegisterValue.ptrIdsList_of_idsBelowListB {n : Nat} :
    ∀ {vs : List RegisterValue}, RegisterValue.idsBelowListB n vs = true →
      ∀ a ∈ RegisterValue.ptrIdsList vs, a < n
  | [], _ => by simp [RegisterValue.ptrIdsList]
  | v :: vs, h => by
    simp only [RegisterValue.idsBelowListB, Bool.and_eq_true] at h
    intro a ha
    simp only [RegisterValue.ptrIdsList, List.mem_append] at ha
    rcases ha with ha | ha
    · exact RegisterValue.ptrIds_of_idsBelowB h.1 a ha
    · exact RegisterValue.ptrIdsList_of_idsBelowListB h.2 a ha
end

/-- What an external call sees, given only the history (`MachineState.extSeen` reads no more). -/
def seenOf (hist : List ExtCall) (mem : MemoryState) (argVals : List RegisterValue) : Seen :=
  let ids := ((hist.flatMap fun c => RegisterValue.ptrIdsList c.2.1) ++
    RegisterValue.ptrIdsList argVals).eraseDups
  { objs := ids.filterMap fun id => (mem.objects.get? id).map fun mo => (id, mo.bytes) }

theorem extSeen_eq_seenOf (st : MachineState) (mem : MemoryState) (argVals : List RegisterValue) :
    st.extSeen mem argVals = seenOf st.extHistory mem argVals := rfl

@[simp] theorem seenOf_mk_objs (hist : List ExtCall) (mem : MemoryState)
    (argVals : List RegisterValue) :
    ({ objs := (seenOf hist mem argVals).objs } : Seen) = seenOf hist mem argVals := rfl

theorem ExtraObj.seenOf_eq {k : AllocId} {mX mY : MemoryState} (h : ExtraObj k mX mY)
    {hist : List ExtCall} {argVals : List RegisterValue}
    (hk : ∀ a ∈ (hist.flatMap fun c => RegisterValue.ptrIdsList c.2.1) ++
      RegisterValue.ptrIdsList argVals, a ≠ k) :
    seenOf hist mX argVals = seenOf hist mY argVals := by
  unfold seenOf
  dsimp only
  congr 1
  apply filterMap_congr_mem
  intro a ha
  rw [h.get_ne a (hk a (mem_of_mem_eraseDups ha))]

theorem MemByte.ids_of_idsBelowB {n : Nat} {b : MemByte} (h : b.idsBelowB n = true) :
    ∀ a ∈ b.ids, a < n := by
  intro a ha
  simp only [MemByte.ids, List.mem_flatMap] at ha
  obtain ⟨i, -, ha⟩ := ha
  exact MemBit.ids_of_idsBelowB (MemByte.getBit_idsBelowB h i) a ha

/-- What a call sees names only allocations below `n`, when the history, the arguments and the
memory's bytes do. -/
theorem seenOf_ids_lt {n : Nat} {hist : List ExtCall} {mem : MemoryState}
    {argVals : List RegisterValue}
    (hids : ∀ a ∈ (hist.flatMap fun c => RegisterValue.ptrIdsList c.2.1) ++
      RegisterValue.ptrIdsList argVals, a < n)
    (hbytes : ∀ id mo, mem.objects.get? id = some mo → ∀ b ∈ mo.bytes, b.idsBelowB n = true) :
    ∀ a ∈ Seen.ids (seenOf hist mem argVals), a < n := by
  intro a ha
  simp only [Seen.ids, seenOf, Seen.viewIds, List.flatMap_nil, List.append_nil, Seen.objIds,
    List.mem_flatMap] at ha
  obtain ⟨⟨id, bs⟩, hm, ha⟩ := ha
  simp only [List.mem_filterMap] at hm
  obtain ⟨id', hid', hm⟩ := hm
  cases hg : mem.objects.get? id' with
  | none => rw [hg] at hm; cases hm
  | some mo =>
    rw [hg] at hm
    simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at hm
    obtain ⟨rfl, rfl⟩ := hm
    rcases List.mem_cons.mp ha with rfl | ha
    · exact hids _ (mem_of_mem_eraseDups hid')
    · simp only [List.mem_flatMap] at ha
      obtain ⟨b, hb, ha⟩ := ha
      exact MemByte.ids_of_idsBelowB (hbytes _ _ hg b (Array.mem_toList_iff.mp hb)) a ha

/-- The value a pointer-returning external call gives (the environment's, or null if that is
not a pointer) names only allocations below `k`, when the history does. -/
theorem ExtEnv.Monotone.retPtr_ptrIds_lt {ext : ExtEnv} {k : Nat} {hist : List ExtCall}
    (hm : ext.Monotone)
    (hh : ∀ c ∈ hist, ∀ a ∈ (TraceEvent.externalCall c.1 c.2.1 c.2.2).ptrIds, a < k)
    (dl : DataLayout) (as : Nat) :
    ∀ a ∈ (if RegisterValue.matchesType (.ptr as) (ext.result hist) = true then ext.result hist
      else RegisterValue.nullOf dl (.ptr as)).ptrIds, a < k := by
  split
  · rename_i hmt
    cases hr : ext.result hist with
    | ptr as' pv => rw [← hr]; exact ExtEnv.Monotone.result_ptrIds_lt hm hh hr
    | _ => rw [hr] at hmt; simp [RegisterValue.matchesType] at hmt
  · simp [RegisterValue.nullOf, RegisterValue.ptrIds, Pointer.null, Provenance.ids]

/-! ### An environment writes what it was given -/

theorem Provenance.idsBelowB_of_ids {n : Nat} {p : Provenance} (h : ∀ a ∈ p.ids, a < n) :
    p.idsBelowB n = true := by
  cases p with
  | nullary => rfl
  | concrete b => simpa [Provenance.idsBelowB, Provenance.ids] using h
  | wildcard g k? w =>
    cases k? with
    | none => rfl
    | some b => simpa [Provenance.idsBelowB, Provenance.ids] using h

theorem MemBit.idsBelowB_of_refined_self {k : Nat} {b : MemBit}
    (h : MemBit.IsRefinedBy (MemoryInjection.below k) b b) : b.idsBelowB k = true := by
  cases b with
  | poison => rfl
  | undef => rfl
  | concrete bit pb =>
    cases pb with
    | none => rfl
    | some q =>
      obtain ⟨p, i⟩ := q
      exact Provenance.idsBelowB_of_ids (Provenance.ids_lt_of_refined_self h.2.2)

theorem MemByte.idsBelowB_of_refined_self {k : Nat} {b : MemByte}
    (h : MemByte.IsRefinedBy (MemoryInjection.below k) b b) : b.idsBelowB k = true := by
  have hb := fun i (hi : i < 8) => MemBit.idsBelowB_of_refined_self (h i hi)
  simp only [MemByte.idsBelowB, Bool.and_eq_true]
  exact ⟨⟨⟨⟨⟨⟨⟨hb 0 (by decide), hb 1 (by decide)⟩, hb 2 (by decide)⟩, hb 3 (by decide)⟩,
    hb 4 (by decide)⟩, hb 5 (by decide)⟩, hb 6 (by decide)⟩, hb 7 (by decide)⟩

theorem ExtWritesIsRefinedBy.below_self_bytes {k : Nat} :
    ∀ {W : List (AllocId × Nat × Array MemByte)},
      ExtWritesIsRefinedBy (MemoryInjection.below k) W W →
      ∀ w ∈ W, ∀ b ∈ w.2.2, b.idsBelowB k = true
  | [], _, _, hw, _, _ => by cases hw
  | (a, o, bs) :: W, h, w, hw, b, hb => by
    obtain ⟨-, -, hbs, hrest⟩ := h
    rcases List.mem_cons.mp hw with rfl | hw
    · obtain ⟨i, hi, rfl⟩ := Array.mem_iff_getElem.mp hb
      have := hbs.2 i hi
      simp only [Array.getD, dif_pos hi] at this
      exact MemByte.idsBelowB_of_refined_self this
    · exact ExtWritesIsRefinedBy.below_self_bytes hrest w hw b hb

/-- Every object's bytes name only allocations below `n`. -/
def BytesBelow (n : Nat) (mem : MemoryState) : Prop :=
  ∀ id mo, mem.objects.get? id = some mo → ∀ b ∈ mo.bytes, b.idsBelowB n = true

theorem writeObjectBytes.go_mem (off : Nat) (bs : Array MemByte) :
    ∀ (i rem : Nat) (arr : Array MemByte) (x : MemByte),
      x ∈ MemoryState.writeObjectBytes.go off bs i rem arr → x ∈ arr ∨ x ∈ bs ∨ x = MemByte.poison
  | _, 0, _, _, h => .inl h
  | i, rem + 1, arr, x, h => by
    simp only [MemoryState.writeObjectBytes.go] at h
    rcases writeObjectBytes.go_mem off bs (i + 1) rem _ x h with h | h | h
    · simp only [Array.mem_def] at h ⊢
      rcases List.mem_or_eq_of_mem_set h with h | rfl
      · exact .inl h
      · simp only [Array.getD_eq_getD_getElem?]
        cases hx : bs[i]? with
        | none => exact .inr (.inr rfl)
        | some y => exact .inr (.inl (Array.mem_def.mp (Array.mem_of_getElem? hx)))
    · exact .inr (.inl h)
    · exact .inr (.inr h)

theorem BytesBelow.write {n : Nat} {mem : MemoryState} (h : BytesBelow n mem) (a o : Nat)
    (bs : Array MemByte) (hbs : ∀ b ∈ bs, b.idsBelowB n = true) :
    BytesBelow n (mem.writeObjectBytes a o bs) := by
  intro id mo hg b hb
  by_cases hid : a = id
  · subst hid
    rw [objects_get?_writeObjectBytes_self] at hg
    cases hg' : mem.objects.get? a with
    | none => rw [hg'] at hg; cases hg
    | some mo0 =>
      rw [hg'] at hg
      simp only [Option.map_some, Option.some.injEq] at hg
      subst hg
      rcases writeObjectBytes.go_mem o bs 0 bs.size mo0.bytes b hb with hb | hb | rfl
      · exact h _ _ hg' b hb
      · exact hbs b hb
      · exact MemByte.idsBelowB_poison n
  · rw [MemoryState.objects_get?_writeObjectBytes_ne _ _ _ _ hid] at hg
    exact h _ _ hg b hb

theorem BytesBelow.foldl {n : Nat} :
    ∀ (W : List (AllocId × Nat × Array MemByte)) {mem : MemoryState}, BytesBelow n mem →
      (∀ w ∈ W, ∀ b ∈ w.2.2, b.idsBelowB n = true) →
      BytesBelow n (W.foldl (fun m w => m.writeObjectBytes w.1 w.2.1 w.2.2) mem)
  | [], _, h, _ => h
  | w :: W, _, h, hW => BytesBelow.foldl W (h.write _ _ _ (hW w (List.mem_cons_self ..)))
      fun w' hw' => hW w' (List.mem_cons_of_mem _ hw')

/-- **A monotone environment writes bytes naming only allocations of its history**. -/
theorem ExtEnv.Monotone.writes_bytes_below {ext : ExtEnv} {k : Nat} {hist : List ExtCall}
    (hm : ext.Monotone)
    (hh : ∀ c ∈ hist, ∀ a ∈ (TraceEvent.externalCall c.1 c.2.1 c.2.2).ptrIds, a < k) :
    ∀ w ∈ ext.writes hist, ∀ b ∈ w.2.2, b.idsBelowB k = true :=
  ExtWritesIsRefinedBy.below_self_bytes
    (hm.writes (MemoryInjection.below k) hist hist (ExtHistIsRefinedBy.below_self hist hh))

/-- Without metadata or `noundef`, a load's checks keep the value read. -/
theorem loadValueChecks_nil (dl : DataLayout) (m : MemoryState) (ty : LlvmType)
    (rawVal : RegisterValue) (hasUndef : Bool) :
    loadValueChecks dl m ty rawVal hasUndef false [] = .ok rawVal := by
  simp [loadValueChecks, applyValueAttrsSeq, applyValueAttrsPure]

/-! ### Intrinsic calls of the source alone; external calls with refined events -/

/-- **An intrinsic call of the source alone**, with a given outcome. -/
theorem Config.IsRefinedBy.of_intrinsic_left {callerIds : List AllocId} {stX : MachineState}
    {cY : Config} {frame : CallFrame} {callers : List CallFrame} {iid : InstructionId}
    {rest : Code} {retTy : LlvmRetType} {fmf : FastMathFlags} {calleeExp : Exp}
    {args : List (LlvmType × Exp × List ValueAttr)} {retAttrs : List ValueAttr}
    {bundles : List (String × List (LlvmType × Exp))} {isNoRet : Bool} {site : CallSiteInfo}
    {argVals : List RegisterValue} {m1 m2 m3 m4 : MemoryState} {fid : FunctionId}
    {o o' : OracleState} {rawRet finalRet : RegisterValue}
    (hf : stX.frames = frame :: callers)
    (hc : frame.remainingCode =
      (iid, .call retTy fmf calleeExp args retAttrs bundles isNoRet site) :: rest)
    (hargs : EvalCallArgs stX.dataLayout stX.config frame.registers
      (stX.memory.hide (tailHidden site frame)) args (.ok (argVals, m1)))
    (hcallee : EvalCallee stX.dataLayout stX.config frame.registers m1 calleeExp (.ok (fid, m2)))
    (hlib : (stX.allowLibcallsFor fid && isAllocLibcall fid.toString) = false)
    (hintr : evalNonAllocIntrinsicExec? stX.dataLayout (frameDenormalCfg stX frame) m2 fid.toString
      retTy fmf argVals o (stX.allowLibcallsFor fid) (callCtx frame args) =
        some (.ok (rawRet, m3, o')))
    (hbund : EvalAssumeBundles stX.dataLayout stX.config frame.registers m3
      (if strEq fid.toString "llvm.assume" then bundles else []) (.ok m4))
    (hret : applyRetFMFAndAttrsPure stX.dataLayout m4 retTy fmf retAttrs rawRet = .ok finalRet)
    (h : Config.IsRefinedBy callerIds
      (finishBuiltinCall stX frame callers rest iid retTy fid argVals isNoRet finalRet (m4.unhide (tailHidden site frame)))
      cY) :
    Config.IsRefinedBy callerIds (.running stX) cY :=
  Config.IsRefinedBy.of_step_left ((Step.instr_iff hf hc).mpr
    (StepInstr.call_intrinsic_ok hargs hcallee hlib ⟨o, o', hintr⟩ hbund hret)) h

/-- **An intrinsic call of the source alone that is UB**: refined by anything. -/
theorem Config.IsRefinedBy.of_intrinsic_ub_left {callerIds : List AllocId} {stX : MachineState}
    {cY : Config} {frame : CallFrame} {callers : List CallFrame} {iid : InstructionId}
    {rest : Code} {retTy : LlvmRetType} {fmf : FastMathFlags} {calleeExp : Exp}
    {args : List (LlvmType × Exp × List ValueAttr)} {retAttrs : List ValueAttr}
    {bundles : List (String × List (LlvmType × Exp))} {isNoRet : Bool} {site : CallSiteInfo}
    {argVals : List RegisterValue} {m1 m2 : MemoryState} {fid : FunctionId}
    {o : OracleState} {msg : String}
    (hf : stX.frames = frame :: callers)
    (hc : frame.remainingCode =
      (iid, .call retTy fmf calleeExp args retAttrs bundles isNoRet site) :: rest)
    (hargs : EvalCallArgs stX.dataLayout stX.config frame.registers
      (stX.memory.hide (tailHidden site frame)) args (.ok (argVals, m1)))
    (hcallee : EvalCallee stX.dataLayout stX.config frame.registers m1 calleeExp (.ok (fid, m2)))
    (hlib : (stX.allowLibcallsFor fid && isAllocLibcall fid.toString) = false)
    (hintr : evalNonAllocIntrinsicExec? stX.dataLayout (frameDenormalCfg stX frame) m2 fid.toString
      retTy fmf argVals o (stX.allowLibcallsFor fid) (callCtx frame args) =
        some (.error (.immediateUB msg))) :
    Config.IsRefinedBy callerIds (.running stX) cY :=
  Config.IsRefinedBy.of_step_left (cX' := .ub msg) ((Step.instr_iff hf hc).mpr
    (StepInstr.call_intrinsic_err hargs hcallee hlib ⟨o, hintr⟩)) Config.IsRefinedBy.of_ub_left

/-- **The same external call on both sides, the events refined** (not necessarily equal: e.g. a
`nocapture` argument's view on the source a part of the target's). Otherwise as
`of_extcall_both_gen`; the successors are related with the objects the source's event exposes
joining the caller's. -/
theorem Config.IsRefinedBy.of_extcall_both_refined {callerIds : List AllocId}
    {stX stY : MachineState}
    {frameX frameY : CallFrame} {callersX callersY : List CallFrame} {iidX iidY : InstructionId}
    {restX restY : Code} {retTy : LlvmRetType} {fmf : FastMathFlags} {calleeExp : Exp}
    {argsX argsY : List (LlvmType × Exp × List ValueAttr)} {retAttrs : List ValueAttr}
    {bundles : List (String × List (LlvmType × Exp))} {isNoRet : Bool} {site : CallSiteInfo}
    {fid : FunctionId} {argValsX argValsY : List RegisterValue} {eX eY : TraceEvent}
    (hfX : stX.frames = frameX :: callersX)
    (hcX : frameX.remainingCode =
      (iidX, .call retTy fmf calleeExp argsX retAttrs bundles isNoRet site) :: restX)
    (hfY : stY.frames = frameY :: callersY)
    (hcY : frameY.remainingCode =
      (iidY, .call retTy fmf calleeExp argsY retAttrs bundles isNoRet site) :: restY)
    (hargsX : EvalCallArgs stX.dataLayout stX.config frameX.registers
      (stX.memory.hide (tailHidden site frameX)) argsX
      (.ok (argValsX, stX.memory.hide (tailHidden site frameX))))
    (hargsY : ∀ r, EvalCallArgs stY.dataLayout stY.config frameY.registers
      (stY.memory.hide (tailHidden site frameY)) argsY r →
      r = .ok (argValsY, stY.memory.hide (tailHidden site frameY)))
    (hcalleeX : ∀ m, EvalCallee stX.dataLayout stX.config frameX.registers m calleeExp (.ok (fid, m)))
    (hcalleeY : ∀ m r, EvalCallee stY.dataLayout stY.config frameY.registers m calleeExp r →
      r = .ok (fid, m))
    (hlibX : (stX.allowLibcallsFor fid && isAllocLibcall fid.toString) = false)
    (hlibY : (stY.allowLibcallsFor fid && isAllocLibcall fid.toString) = false)
    (hintrX : ∀ m argVals o, evalNonAllocIntrinsicExec? stX.dataLayout (frameDenormalCfg stX frameX)
      m fid.toString retTy fmf argVals o (stX.allowLibcallsFor fid) (callCtx frameX argsX) = none)
    (hintrY : ∀ m argVals o, evalNonAllocIntrinsicExec? stY.dataLayout (frameDenormalCfg stY frameY)
      m fid.toString retTy fmf argVals o (stY.allowLibcallsFor fid) (callCtx frameY argsY) = none)
    (hfunX : stX.functions.get? fid = none) (hfunY : stY.functions.get? fid = none)
    (hspecY : ∀ m argVals, specLoadOracleCall? stY m fid.toString argVals = none)
    (hevX : externalCallEvent stX fid retTy
          (noundefArgVals stX.config (declArgAttrs stX fid) argsX argValsX) site.fnTy?
        (stX.memory.hide (tailHidden site frameX)) (argsX.map (fun a => a.2.2)) = some eX)
    (hevY : externalCallEvent stY fid retTy
          (noundefArgVals stY.config (declArgAttrs stY fid) argsY argValsY) site.fnTy?
        (stY.memory.hide (tailHidden site frameY)) (argsY.map (fun a => a.2.2)) = some eY)
    (he : ∀ inj, MemoryInjection.IdOn inj (callerIds ++ eX.ptrIds) → TraceEvent.IsRefinedBy inj eX eY)
    (h : Config.IsRefinedBy (callerIds ++ eX.ptrIds)
        (externalCallStep stX frameX callersX iidX restX fid retTy
          (noundefArgVals stX.config (declArgAttrs stX fid) argsX argValsX) site.fnTy?
          (stX.memory.hide (tailHidden site frameX)) (argsX.map (fun a => a.2.2)) fmf retAttrs
          site.noWrites isNoRet).2
        (externalCallStep stY frameY callersY iidY restY fid retTy
          (noundefArgVals stY.config (declArgAttrs stY fid) argsY argValsY) site.fnTy?
          (stY.memory.hide (tailHidden site frameY)) (argsY.map (fun a => a.2.2)) fmf retAttrs
          site.noWrites isNoRet).2) :
    Config.IsRefinedBy callerIds (.running stX) (.running stY) := by
  apply Config.IsRefinedBy.of_step_right_forall_ev
  intro ev cY' hs
  rw [Step.instr_iff hfY hcY] at hs
  have stepX : ∀ {e c}, StepInstr stX frameX callersX iidX restX
      (.call retTy fmf calleeExp argsX retAttrs bundles isNoRet site) e c → Step (.running stX) e c :=
    fun hX => (Step.instr_iff hfX hcX).mpr hX
  cases hs with
  | call_args_err ha => cases hargsY _ ha
  | call_callee_err ha hc => cases hargsY _ ha; cases hcalleeY _ _ hc
  | call_alloc_ok ha hc hl => cases hargsY _ ha; cases hcalleeY _ _ hc; rw [hlibY] at hl; cases hl
  | call_alloc_retattr_err ha hc hl =>
    cases hargsY _ ha; cases hcalleeY _ _ hc; rw [hlibY] at hl; cases hl
  | call_alloc_err ha hc hl => cases hargsY _ ha; cases hcalleeY _ _ hc; rw [hlibY] at hl; cases hl
  | call_intrinsic_ok ha hc _ hi =>
    cases hargsY _ ha; cases hcalleeY _ _ hc; obtain ⟨o, _, hi⟩ := hi; rw [hintrY] at hi; cases hi
  | call_intrinsic_bundle_err ha hc _ hi =>
    cases hargsY _ ha; cases hcalleeY _ _ hc; obtain ⟨o, _, hi⟩ := hi; rw [hintrY] at hi; cases hi
  | call_intrinsic_retattr_err ha hc _ hi =>
    cases hargsY _ ha; cases hcalleeY _ _ hc; obtain ⟨o, _, hi⟩ := hi; rw [hintrY] at hi; cases hi
  | call_intrinsic_err ha hc _ hi =>
    cases hargsY _ ha; cases hcalleeY _ _ hc; obtain ⟨o, hi⟩ := hi; rw [hintrY] at hi; cases hi
  | call_user_ok ha hc _ _ hu => cases hargsY _ ha; cases hcalleeY _ _ hc; rw [hfunY] at hu; cases hu
  | call_user_entry_err ha hc _ _ hu =>
    cases hargsY _ ha; cases hcalleeY _ _ hc; rw [hfunY] at hu; cases hu
  | call_user_overflow ha hc _ _ hu =>
    cases hargsY _ ha; cases hcalleeY _ _ hc; rw [hfunY] at hu; cases hu
  | call_spec_oracle_ok ha hc _ hsp =>
    cases hargsY _ ha; cases hcalleeY _ _ hc; rw [hspecY] at hsp; cases hsp
  | call_spec_oracle_entry_err ha hc _ hsp =>
    cases hargsY _ ha; cases hcalleeY _ _ hc; rw [hspecY] at hsp; cases hsp
  | call_spec_oracle_overflow ha hc _ hsp =>
    cases hargsY _ ha; cases hcalleeY _ _ hc; rw [hspecY] at hsp; cases hsp
  | call_external_err ha hc _ _ _ =>
    cases hargsY _ ha
    cases hcalleeY _ _ hc
    have hX := stepX (StepInstr.call_external_err hargsX (hcalleeX _) hlibX (fun o => hintrX _ _ o)
      hfunX)
    rw [externalCallStep_fst, hevX] at hX
    rw [externalCallStep_fst, hevY]
    exact .inr ⟨eX, eY, _, _, rfl, hX, fun a ha => List.mem_append_left _ ha, he, h⟩

/-! ### Views of `nocapture` arguments -/

theorem verify_ok_bounds {m : MemoryState} {p : Pointer} {size A : Nat} {isStore : Bool}
    {mo : MemoryObject} {off : Nat} (h : m.verifyMemAccess p size A isStore = .ok (mo, off)) :
    m.resolveObject? p = some mo ∧ mo.baseAddr ≤ p.addr.toNat ∧ size ≤ mo.size ∧
      off = p.addr.toNat - mo.baseAddr ∧ off ≤ mo.size - size := by
  unfold MemoryState.verifyMemAccess at h
  cases hr : m.resolveObject? p with
  | none => rw [hr] at h; cases h
  | some mo0 =>
    rw [hr] at h
    simp only at h
    by_cases c1 : m.isInaccessible mo0.allocId = true
    · simp only [c1, if_true] at h; cases h
    by_cases c2 : (if isStore = true then mo0.state != MemoryObjectState.alive
        else mo0.state == MemoryObjectState.freed) = true
    · simp only [c1, c2, if_true, Bool.false_eq_true, if_false] at h; cases h
    by_cases c3 : (isStore && mo0.isConstant) = true
    · simp only [c1, c2, c3, if_true, Bool.false_eq_true, if_false] at h; cases h
    by_cases c4 : (p.addr.toNat % max 1 A != 0) = true
    · simp only [c1, c2, c3, c4, if_true, Bool.false_eq_true, if_false] at h; cases h
    by_cases c5 : (decide (size > mo0.size) || decide (p.addr.toNat < mo0.baseAddr)) = true
    · simp only [c1, c2, c3, c4, c5, if_true, Bool.false_eq_true, if_false] at h; cases h
    by_cases c6 : p.addr.toNat - mo0.baseAddr > mo0.size - size
    · simp only [c1, c2, c3, c4, c5, c6, if_true, Bool.false_eq_true, if_false] at h; cases h
    simp only [c1, c2, c3, c4, c5, c6, Bool.false_eq_true, if_false, Except.ok.injEq,
      Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    simp only [Bool.or_eq_true, decide_eq_true_eq, not_or, Nat.not_lt] at c5
    simp only [gt_iff_lt, Nat.not_lt] at c6
    exact ⟨rfl, c5.2, c5.1, rfl, c6⟩

/-- The view of a pointer into an object at offset `off`. -/
theorem argViewOf_eq {mem : MemoryState} {as : Nat} {p : Pointer} {mo : MemoryObject}
    (hr : mem.resolveObject? p = some mo) (hb : mo.baseAddr ≤ p.addr.toNat)
    (hle : p.addr.toNat ≤ mo.baseAddr + mo.size) :
    argViewOf mem (.ptr as (.value p)) =
      { before := (List.range (p.addr.toNat - mo.baseAddr)).map fun j =>
          mo.bytes.getD (p.addr.toNat - mo.baseAddr - 1 - j) MemByte.poison
        after := (List.range (mo.size - (p.addr.toNat - mo.baseAddr))).map fun j =>
          mo.bytes.getD (p.addr.toNat - mo.baseAddr + j) MemByte.poison } := by
  simp only [argViewOf, hr, hb, hle, and_self, ↓reduceIte]

theorem MemByte.isRefinedBy_poison_left (inj : MemoryInjection) (b : MemByte) :
    MemByte.IsRefinedBy inj MemByte.poison b := by
  intro i _
  have : MemByte.poison.getBit i = .poison := by
    unfold MemByte.getBit MemByte.poison; split <;> rfl
  rw [this]; trivial

/-- What the overwriting loop leaves at each index. -/
theorem writeObjectBytes.go_getD (off : Nat) (bs : Array MemByte) :
    ∀ (rem i : Nat) (arr : Array MemByte) (k : Nat), k < arr.size →
      (MemoryState.writeObjectBytes.go off bs i rem arr).getD k MemByte.poison =
        if off + i ≤ k ∧ k < off + i + rem then bs.getD (k - off) MemByte.poison
        else arr.getD k MemByte.poison
  | 0, i, arr, k, _ => by
    simp only [MemoryState.writeObjectBytes.go, Nat.add_zero]
    rw [if_neg (by omega)]
  | rem + 1, i, arr, k, hk => by
    simp only [MemoryState.writeObjectBytes.go]
    have hsz : ({ toList := arr.toList.set (off + i) (bs.getD i MemByte.poison) } : Array MemByte).size =
        arr.size := by simp
    rw [writeObjectBytes.go_getD off bs rem (i + 1) _ k (by rw [hsz]; exact hk)]
    by_cases hki : k = off + i
    · subst hki
      rw [if_neg (by omega), if_pos (by omega)]
      simp [Array.getD_eq_getD_getElem?, ← Array.getElem?_toList, List.getElem?_set_self hk]
    · by_cases hin : off + (i + 1) ≤ k ∧ k < off + (i + 1) + rem
      · rw [if_pos hin, if_pos (by omega)]
      · rw [if_neg hin, if_neg (by omega)]
        have hne : off + i ≠ k := fun h => hki h.symm
        simp only [Array.getD_eq_getD_getElem?, ← Array.getElem?_toList, List.getElem?_set_ne hne]

theorem findExposed_get {mem : MemoryState} (gen : Nat) (known? : Option AllocId) (addr : Nat) :
    ∀ (l : List (AllocId × Nat)) (mo : MemoryObject),
      MemoryState.resolveObject?.findExposed mem gen known? addr l = some mo →
      ∃ id, mem.objects.get? id = some mo
  | [], _, h => by cases h
  | (id, g) :: l, mo, h => by
    simp only [MemoryState.resolveObject?.findExposed] at h
    split at h
    · split at h
      · split at h
        · cases h; exact ⟨id, ‹_›⟩
        · exact findExposed_get gen known? addr l mo h
      · exact findExposed_get gen known? addr l mo h
    · exact findExposed_get gen known? addr l mo h

/-- A resolved object is one of the memory's. -/
theorem resolveObject?_get {mem : MemoryState} {p : Pointer} {mo : MemoryObject}
    (hr : mem.resolveObject? p = some mo) : ∃ id, mem.objects.get? id = some mo := by
  unfold MemoryState.resolveObject? at hr
  cases hpr : p.prov with
  | nullary => rw [hpr] at hr; cases hr
  | concrete c => rw [hpr] at hr; exact ⟨c, hr⟩
  | wildcard gen known? wid =>
    rw [hpr] at hr
    dsimp only at hr
    split at hr
    · rename_i fixedId _
      split at hr
      · split at hr
        · rename_i mo' hg
          split at hr
          · cases hr; exact ⟨fixedId, hg⟩
          · cases hr
        · cases hr
      · cases hr
    · exact findExposed_get gen known? _ _ mo hr

/-- The bytes of a view come from the memory's objects (or are `poison`). -/
theorem argViewOf_bytes_below {n : Nat} {mem : MemoryState} (h : BytesBelow n mem)
    (v : RegisterValue) :
    ∀ b ∈ (argViewOf mem v).before ++ (argViewOf mem v).after, b.idsBelowB n = true := by
  have hget : ∀ (mo : MemoryObject) (p : Pointer), mem.resolveObject? p = some mo →
      ∀ k, (mo.bytes.getD k MemByte.poison).idsBelowB n = true := by
    intro mo p hr k
    have hmo := resolveObject?_get hr
    obtain ⟨id, hg⟩ := hmo
    simp only [Array.getD_eq_getD_getElem?]
    cases hx : mo.bytes[k]? with
    | none => exact MemByte.idsBelowB_poison n
    | some b => exact h id mo hg b (Array.mem_of_getElem? hx)
  intro b hb
  unfold argViewOf at hb
  split at hb
  · split at hb
    · rename_i mo hr
      split at hb
      · simp only [List.mem_append, List.mem_map, List.mem_range] at hb
        rcases hb with ⟨j, -, rfl⟩ | ⟨j, -, rfl⟩ <;> exact hget mo _ hr _
      · simp at hb
    · simp at hb
  · simp at hb

theorem seenViewIds_lt {n : Nat} {mem : MemoryState} (h : BytesBelow n mem) (v : RegisterValue) :
    ∀ a ∈ Seen.viewIds [some (argViewOf mem v)], a < n := by
  intro a ha
  simp only [Seen.viewIds, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.mem_flatMap] at ha
  obtain ⟨b, hb, ha⟩ := ha
  exact MemByte.ids_of_idsBelowB (argViewOf_bytes_below h v b hb) a ha

theorem BytesBelow.of_noFutureIdsB {mem : MemoryState} {args : List RegisterValue}
    (h : mem.noFutureIdsB args = true) : BytesBelow mem.nextAllocId mem :=
  fun _ _ hg => noFutureIdsB_objects h hg

/-- An allocation's memory: the new object's bytes name nothing (uninitialized, zero or
`poison`). -/
theorem BytesBelow.of_allocSpec {n : Nat} {mem : MemoryState} {dl : DataLayout}
    {cfg : SemanticsConfig} {size align : Nat} {name : String} {as : Nat} {initK : MemInitKind}
    {kind : MemAllocKind} {isC : Bool} {obj : MemoryObject} {mem' : MemoryState}
    (h : BytesBelow n mem)
    (hs : MemoryState.AllocSpec mem dl cfg size align name as initK kind isC obj mem') :
    BytesBelow n mem' := by
  intro id mo hg b hb
  rw [hs.mem'_eq] at hg
  simp only [AssocMap.get?_insert] at hg
  split at hg
  · cases hg
    rw [hs.bytes_eq] at hb
    obtain ⟨-, rfl⟩ := Array.mem_replicate.mp hb
    have hz : MemByte.zero.idsBelowB n = true := rfl
    have hp : MemByte.poison.idsBelowB n = true := rfl
    have hu : (MemByte.uninitFor cfg).idsBelowB n = true := by
      unfold MemByte.uninitFor; split <;> rfl
    cases initK <;> assumption
  · exact h id mo hg b hb

/-- A write into the extra object of the source alone keeps the relation. -/
theorem ExtraObj.write_k {k : AllocId} {mX mY : MemoryState} (h : ExtraObj k mX mY)
    (o : Nat) (bs : Array MemByte) : ExtraObj k (mX.writeObjectBytes k o bs) mY := by
  obtain ⟨hx1, hx2, hx3, hx4, hx5⟩ := writeObjectBytes_fields mX k o bs
  refine ⟨fun id hid => ?_, h.get_k, h.allocId_ne, ?_, h.exposed_ne, ?_, h.wres_ne, ?_, ?_, ?_⟩
  · rw [MemoryState.objects_get?_writeObjectBytes_ne _ _ _ _ (Ne.symm hid), h.get_ne id hid]
  · rw [hx1]; exact h.exposed
  · rw [hx2]; exact h.wres
  · rw [hx3]; exact h.globals
  · rw [hx4]; exact h.funcs
  · rw [hx5]; exact h.inacc

/-! ### Memories with the same objects up to bytes -/

/-- An object without its bytes. -/
def MemoryObject.strip (mo : MemoryObject) : MemoryObject := { mo with bytes := #[] }

/-- Two memories with the same objects up to their bytes (and the same resolution state). -/
structure SameShape (m1 m2 : MemoryState) : Prop where
  get : ∀ id, (m1.objects.get? id).map MemoryObject.strip = (m2.objects.get? id).map MemoryObject.strip
  exposed : m1.exposedProvenances = m2.exposedProvenances
  wres : m1.wildcardResolved = m2.wildcardResolved

theorem SameShape.refl (m : MemoryState) : SameShape m m := ⟨fun _ => rfl, rfl, rfl⟩

theorem SameShape.trans {m1 m2 m3 : MemoryState} (h12 : SameShape m1 m2) (h23 : SameShape m2 m3) :
    SameShape m1 m3 := ⟨fun id => (h12.get id).trans (h23.get id), h12.exposed.trans h23.exposed,
  h12.wres.trans h23.wres⟩

theorem SameShape.write (m : MemoryState) (a o : Nat) (bs : Array MemByte) :
    SameShape m (m.writeObjectBytes a o bs) := by
  obtain ⟨h1, h2, -, -, -⟩ := writeObjectBytes_fields m a o bs
  refine ⟨fun id => ?_, h1.symm, h2.symm⟩
  by_cases hid : a = id
  · subst hid
    rw [objects_get?_writeObjectBytes_self]
    cases m.objects.get? a <;> rfl
  · rw [MemoryState.objects_get?_writeObjectBytes_ne _ _ _ _ hid]

theorem strip_eq {mo mo' : MemoryObject} (h : MemoryObject.strip mo = MemoryObject.strip mo') :
    mo.allocId = mo'.allocId ∧ mo.baseAddr = mo'.baseAddr ∧ mo.size = mo'.size ∧
      mo.state = mo'.state ∧ mo.isConstant = mo'.isConstant ∧ mo.addrSpace = mo'.addrSpace := by
  cases mo; cases mo'
  simp only [MemoryObject.strip, MemoryObject.mk.injEq] at h
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, -⟩ := h
  exact ⟨h1, h2, h3, h7, h9, h5⟩

theorem inBounds_strip {mo mo' : MemoryObject} (h : MemoryObject.strip mo = MemoryObject.strip mo')
    (a : Nat) : mo.inBounds a = mo'.inBounds a := by
  obtain ⟨-, hb, hs, -⟩ := strip_eq h
  unfold MemoryObject.inBounds; rw [hb, hs]

theorem SameShape.findExposed {m1 m2 : MemoryState} (h : SameShape m1 m2) (gen : Nat)
    (known? : Option AllocId) (addr : Nat) :
    ∀ l, (MemoryState.resolveObject?.findExposed m1 gen known? addr l).map MemoryObject.strip =
      (MemoryState.resolveObject?.findExposed m2 gen known? addr l).map MemoryObject.strip
  | [] => rfl
  | (id, g) :: l => by
    have ih := SameShape.findExposed h gen known? addr l
    have hg := h.get id
    simp only [MemoryState.resolveObject?.findExposed]
    split
    · cases h1 : m1.objects.get? id <;> cases h2 : m2.objects.get? id <;>
        rw [h1, h2] at hg <;> simp only [Option.map_none, Option.map_some, reduceCtorEq,
          Option.some.injEq] at hg
      · exact ih
      · rename_i mo1 mo2
        obtain ⟨-, -, -, hst, -⟩ := strip_eq hg
        simp only [hst, inBounds_strip hg]
        split
        · simp [hg]
        · exact ih
    · exact ih

theorem SameShape.resolve {m1 m2 : MemoryState} (h : SameShape m1 m2) (p : Pointer) :
    (m1.resolveObject? p).map MemoryObject.strip = (m2.resolveObject? p).map MemoryObject.strip := by
  unfold MemoryState.resolveObject?
  cases p.prov with
  | nullary => rfl
  | concrete c => exact h.get c
  | wildcard gen known? wid =>
    dsimp only
    rw [h.wres]
    split
    · rename_i fixedId _
      split
      · have hg := h.get fixedId
        cases h1 : m1.objects.get? fixedId <;> cases h2 : m2.objects.get? fixedId <;>
          rw [h1, h2] at hg <;> simp only [Option.map_none, Option.map_some, reduceCtorEq,
            Option.some.injEq] at hg
        all_goals first
          | rfl
          | (rename_i mo1 mo2
             obtain ⟨-, -, -, hst, -⟩ := strip_eq hg
             simp only [hst, inBounds_strip hg]
             split <;> simp [hg])
      · rfl
    · rw [h.exposed]; exact h.findExposed gen known? _ _

/-! ### An environment whose history names no allocation writes into none -/

theorem ExtWritesIsRefinedBy.below_zero_nil :
    ∀ {W W' : List (AllocId × Nat × Array MemByte)},
      ExtWritesIsRefinedBy (MemoryInjection.below 0) W W' → W = []
  | [], _, _ => rfl
  | (a, _, _) :: _, (_, _, _) :: _, h => by
    simp [ExtWritesIsRefinedBy, MemoryInjection.below] at h
  | _ :: _, [], h => False.elim h

theorem ExtWritesIsRefinedBy.nil_left {inj : MemoryInjection} :
    ∀ {W : List (AllocId × Nat × Array MemByte)}, ExtWritesIsRefinedBy inj [] W → W = []
  | [], _ => rfl
  | _ :: _, h => False.elim h

/-- **A monotone environment given a history that names no allocation writes into no object.** -/
theorem ExtEnv.Monotone.writes_nil {ext : ExtEnv} {hist : List ExtCall} (hm : ext.Monotone)
    (hh : ∀ c ∈ hist, (TraceEvent.externalCall c.1 c.2.1 c.2.2).ptrIds = []) :
    ext.writes hist = [] :=
  ExtWritesIsRefinedBy.below_zero_nil (hm.writes (MemoryInjection.below 0) hist hist
    (ExtHistIsRefinedBy.below_self hist fun c hc a ha => by rw [hh c hc] at ha; cases ha))

/-! ### Writes through a `nocapture` argument: a buffer against a window -/

/-- The source's buffer `k` (at `pX`, `len` bytes) and the target's object `dId` (`pY` at offset
`dOff` in it): the buffer refined by the target's window; everything else as in `mX0` / `mY0`. -/
def Win (_mX0 mY0 : MemoryState) (k dId dOff len : Nat) (pX pY : Pointer)
    (mX mY : MemoryState) : Prop :=
  mY.WellFormed ∧ SameShape mY0 mY ∧
  ExtraObj k mX mY0 ∧
  (∀ id, id ≠ dId → mY.objects.get? id = mY0.objects.get? id) ∧
  ∃ ok od od0, mX.objects.get? k = some ok ∧ ok.allocId = k ∧ ok.baseAddr = pX.addr.toNat ∧
    ok.size = len ∧
    ok.bytes.size = len ∧ mY.objects.get? dId = some od ∧ mY0.objects.get? dId = some od0 ∧
    od.allocId = dId ∧ od.baseAddr = od0.baseAddr ∧ od.size = od0.size ∧
    od.bytes.size = od0.bytes.size ∧
    pY.addr.toNat = od.baseAddr + dOff ∧ dOff + len ≤ od.size ∧
    (∀ i, (i < dOff ∨ dOff + len ≤ i) →
      od.bytes.getD i MemByte.poison = od0.bytes.getD i MemByte.poison) ∧
    (∀ j < len, dOff + j < od.bytes.size →
      MemByte.IsRefinedBy .id (ok.bytes.getD j MemByte.poison) (od.bytes.getD (dOff + j) MemByte.poison))

theorem byteArray_size_of_refined {inj : MemoryInjection} {b1 b2 : Array MemByte}
    (h : ByteArrayIsRefinedBy inj b1 b2) : b1.size = b2.size := h.1

/-- **Refined writes through a `nocapture` argument** (argument 0 of a one-argument call): the
source's into its buffer `k`, the target's into its window. Each pair either makes the source UB
(a write outside its buffer) or keeps `Win`. -/
theorem applyArgWrites_win {cfg : SemanticsConfig} {d : Declaration}
    {sa : List (List ValueAttr)} (hnc : isNoCaptureArg cfg d sa 0 = true)
    {mX0 mY0 : MemoryState} {k dId dOff len asX asY : Nat} {pX pY : Pointer}
    (hpX : pX.prov = .concrete k) (hres0 : ∃ od0, mY0.resolveObject? pY = some od0 ∧ od0.allocId = dId) :
    ∀ (AX AY : List (Nat × Int × Array MemByte)) (mX mY : MemoryState),
      ArgWritesIsRefinedBy .id AX AY → Win mX0 mY0 k dId dOff len pX pY mX mY →
      (∃ msg, applyArgWrites cfg d sa [.ptr asX (.value pX)] mX AX = .error (.immediateUB msg)) ∨
      (∃ mX' mY', applyArgWrites cfg d sa [.ptr asX (.value pX)] mX AX = .ok mX' ∧
        applyArgWrites cfg d sa [.ptr asY (.value pY)] mY AY = .ok mY' ∧
        Win mX0 mY0 k dId dOff len pX pY mX' mY')
  | [], [], mX, mY, _, hw => .inr ⟨mX, mY, rfl, rfl, hw⟩
  | [], _ :: _, _, _, h, _ => False.elim h
  | _ :: _, [], _, _, h, _ => False.elim h
  | (i, rel, bX) :: AX, (i', rel', bY) :: AY, mX, mY, h, hw => by
    obtain ⟨rfl, rfl, hb, hrest⟩ := h
    have ih := applyArgWrites_win (mX0 := mX0) (dOff := dOff) (len := len) (asX := asX) (asY := asY) hnc hpX hres0 AX AY
    obtain ⟨hwfY, hshY, hgX, hgY, ok, od, od0, hok, hokid, hokb, hoks, hokbs, hod, hod0, hodid, hodb,
      hods, hodbs, hpY, hwin, hout, hin⟩ := hw
    simp only [applyArgWrites]
    by_cases hi : isNoCaptureArg cfg d sa i = true
    · rw [if_pos hi, if_pos hi]
      cases i with
      | succ i =>
        left
        simp
      | zero =>
        simp only [List.getD_cons_zero]
        -- the source's buffer
        have hrX : mX.resolveObject? pX = some ok := by
          simp only [MemoryState.resolveObject?, hpX]; exact hok
        -- the target's object, as in `mY0`
        obtain ⟨od0', hr0, hid0⟩ := hres0
        have hsr := hshY.resolve pY
        rw [hr0, Option.map_some] at hsr
        obtain ⟨od', hr', hstrip⟩ : ∃ od', mY.resolveObject? pY = some od' ∧
            MemoryObject.strip od0' = MemoryObject.strip od' := by
          cases h' : mY.resolveObject? pY with
          | none => rw [h'] at hsr; cases hsr
          | some od' => rw [h'] at hsr; exact ⟨od', rfl, Option.some.inj hsr⟩
        obtain ⟨hidd, -⟩ := strip_eq hstrip
        obtain ⟨key, hkey⟩ := resolveObject?_get hr'
        have hkeq : key = dId := by
          have := (hwfY.objects_wf key od' hkey).1; rw [← this, ← hidd, hid0]
        subst hkeq
        rw [hod] at hkey
        cases hkey
        rw [hrX, hr']
        simp only []
        have habsX : ((pX.addr.toNat : Int) - (ok.baseAddr : Int) + rel) = rel := by rw [hokb]; omega
        rw [habsX]
        by_cases hbad : rel < 0 ∨ rel + bX.size > ok.size
        · left; rw [if_pos hbad]; exact ⟨_, rfl⟩
        · rw [if_neg hbad]
          have hszb : bX.size = bY.size := hb.1
          have habsY : ((pY.addr.toNat : Int) - (od.baseAddr : Int) + rel) = (dOff : Int) + rel := by
            rw [hpY]; omega
          rw [habsY, if_neg (by omega)]
          obtain ⟨r, rfl⟩ : ∃ r : Nat, rel = (r : Int) := ⟨rel.toNat, by omega⟩
          have hr : r + bX.size ≤ len := by rw [← hoks]; omega
          have hX1 : ((r : Int)).toNat = r := by omega
          have hY1 : ((dOff : Int) + (r : Int)).toNat = dOff + r := by omega
          rw [hX1, hY1, hokid, hodid]
          apply ih _ _ hrest
          refine ⟨MemoryState.writeObjectBytes_preserves_wf hwfY _ _ _,
            hshY.trans (SameShape.write mY _ _ _), hgX.write_k _ _, fun id hid => ?_,
            { ok with bytes := MemoryState.writeObjectBytes.go r bX 0 bX.size ok.bytes },
            { od with bytes := MemoryState.writeObjectBytes.go (dOff + r) bY 0 bY.size od.bytes }, od0,
            ?_, hokid, hokb, hoks, ?_, ?_, hod0, hodid, hodb, hods, ?_, hpY, hwin, ?_, ?_⟩
          · rw [MemoryState.objects_get?_writeObjectBytes_ne _ _ _ _ (Ne.symm hid), hgY id hid]
          · rw [objects_get?_writeObjectBytes_self, hok]; rfl
          · simp only [writeObjectBytes.go_size]; exact hokbs
          · rw [objects_get?_writeObjectBytes_self, hod]; rfl
          · simp only [writeObjectBytes.go_size]; exact hodbs
          · intro i hi
            simp only []
            by_cases hlt : i < od.bytes.size
            · rw [writeObjectBytes.go_getD _ _ _ _ _ _ hlt, if_neg (by omega)]
              exact hout i hi
            · have h1 : ¬ i < (MemoryState.writeObjectBytes.go (dOff + r) bY 0 bY.size od.bytes).size := by
                rw [writeObjectBytes.go_size]; exact hlt
              simp only [Array.getD_eq_getD_getElem?, Array.getElem?_eq_none (Nat.le_of_not_lt h1)] at hout ⊢
              have := hout i hi
              simp only [Array.getElem?_eq_none (Nat.le_of_not_lt hlt)] at this
              exact this
          · intro j hj hjy
            simp only [writeObjectBytes.go_size] at hjy
            simp only []
            rw [writeObjectBytes.go_getD _ _ _ _ _ _ (by rw [hokbs]; exact hj),
              writeObjectBytes.go_getD _ _ _ _ _ _ hjy]
            by_cases hj2 : r ≤ j ∧ j < r + bX.size
            · rw [if_pos (by omega), if_pos (by omega)]
              have := hb.2 (j - r) (by omega)
              rw [show dOff + j - (dOff + r) = j - r by omega]
              simpa using this
            · rw [if_neg (by omega), if_neg (by omega)]
              exact hin j hj hjy
    · rw [if_neg hi, if_neg hi]
      exact ih mX mY hrest ⟨hwfY, hshY, hgX, hgY, ok, od, od0, hok, hokid, hokb, hoks, hokbs, hod,
        hod0, hodid, hodb, hods, hodbs, hpY, hwin, hout, hin⟩

/-- Uninitialized bytes (`undef` or `poison`) are refined by any byte. -/
theorem MemByte.isRefinedBy_uninitFor_left (cfg : SemanticsConfig) (inj : MemoryInjection)
    (b : MemByte) : MemByte.IsRefinedBy inj (MemByte.uninitFor cfg) b := by
  intro i _
  unfold MemByte.uninitFor
  split
  · unfold MemByte.undef MemByte.getBit; split <;> trivial
  · unfold MemByte.poison MemByte.getBit; split <;> trivial

/-- **The window at the start**: the source's fresh, uninitialized buffer (just allocated) and the
target's argument, pointing `obj.size` accessible bytes into `mo`. -/
theorem Win.init {initMem : MemoryState} {dl : DataLayout} {cfg : SemanticsConfig}
    {len align : Nat} {name : String} {as : Nat} {kind : MemAllocKind}
    {isC : Bool} {obj : MemoryObject} {mem' : MemoryState} {args : List RegisterValue}
    (hwf : initMem.WellFormed)
    (hs : MemoryState.AllocSpec initMem dl cfg len align name as .uninitialized kind isC obj mem')
    (hids : initMem.noFutureIdsB args = true)
    {pX pY : Pointer} (hpX : pX.addr.toNat = obj.baseAddr)
    {mo : MemoryObject} (hres : initMem.resolveObject? pY = some mo)
    (hb : mo.baseAddr ≤ pY.addr.toNat) (hle : pY.addr.toNat - mo.baseAddr + obj.size ≤ mo.size) :
    Win initMem initMem obj.allocId mo.allocId (pY.addr.toNat - mo.baseAddr) obj.size pX pY mem'
      initMem := by
  have hsz := hs.size_eq
  obtain ⟨key, hkey⟩ := resolveObject?_get hres
  have hkid : mo.allocId = key := (hwf.objects_wf key mo hkey).1
  rw [← hkid] at hkey
  have hk : mem'.objects.get? obj.allocId = some obj := by
    rw [hs.mem'_eq]; simp [AssocMap.get?_insert]
  have hbsz : obj.bytes.size = obj.size := by rw [hs.bytes_eq, hsz]; simp
  refine ⟨hwf, SameShape.refl _, ExtraObj.of_allocSpec hwf hs hids, fun _ _ => rfl, obj, mo, mo,
    hk, rfl, hpX.symm, rfl, hbsz, hkey, hkey, rfl, rfl, rfl, rfl, by omega, by omega,
    fun _ _ => rfl, fun j hj _ => ?_⟩
  have : obj.bytes.getD j MemByte.poison = MemByte.uninitFor cfg := by
    simp [hs.bytes_eq, Array.getD_eq_getD_getElem?, ← hsz, hj]
  rw [this]
  exact MemByte.isRefinedBy_uninitFor_left _ _ _

/-- **Copying the buffer into the window** (the source's `memcpy(pY, pX, len)`): UB, or the
source's memory, with the buffer freed, refined by the target's. -/
theorem Win.memcpy {mX0 mY0 : MemoryState} {k dId dOff len : Nat} {pX pY : Pointer}
    {mX mY : MemoryState} (hw : Win mX0 mY0 k dId dOff len pX pY mX mY)
    (hwf0 : mY0.WellFormed) (hpX : pX.prov = .concrete k) (hpY : ∀ a ∈ pY.prov.ids, a ≠ k)
    (hres0 : ∃ od0, mY0.resolveObject? pY = some od0 ∧ od0.allocId = dId)
    (hlen : 0 < len) (hlen2 : len < 2 ^ 64) (a b : Nat) {ids : List AllocId}
    (hids : ∀ a ∈ ids, a ≠ k) :
    (∃ msg, execMemTransferPure mX (.ptr a (.value pY)) (.ptr b (.value pX))
      (.bv 64 (.value (BitVec.ofNat 64 len))) false false = .error (.immediateUB msg)) ∨
    (∃ m, execMemTransferPure mX (.ptr a (.value pY)) (.ptr b (.value pX))
      (.bv 64 (.value (BitVec.ofNat 64 len))) false false = .ok m ∧
      MemoryState.IsRefinedBy .id ids (m.freeObject k) mY) := by
  obtain ⟨hwfY, hshY, hgX, hgY, ok, od, od0, hok, hokid, hokb, hoks, hokbs, hod, hod0, hodid, hodb,
    hods, hodbs, hpYa, hwin, hout, hin⟩ := hw
  have hdk : dId ≠ k := by
    intro h; rw [h, hgX.get_k] at hod0; cases hod0
  have hlenN : (BitVec.ofNat 64 len).toNat = len := by rw [BitVec.toNat_ofNat]; omega
  unfold execMemTransferPure
  simp only [hlenN, show ¬ len ≥ 2 ^ 64 by omega, ↓reduceIte, show (len == 0) = false by
    rw [beq_eq_false_iff_ne]; omega, Bool.false_eq_true]
  cases hvs : mX.verifyMemAccess pX len 1 false with
  | error e =>
    obtain ⟨msg, rfl⟩ := MemoryState.verifyMemAccess_error_is_ub hvs
    exact .inl ⟨msg, rfl⟩
  | ok r =>
    obtain ⟨smo, soff⟩ := r
    obtain ⟨hrs, -, -, hsoff, -⟩ := verify_ok_bounds hvs
    have hrX : mX.resolveObject? pX = some ok := by
      simp only [MemoryState.resolveObject?, hpX]; exact hok
    rw [hrX] at hrs; cases hrs
    cases hvd : mX.verifyMemAccess pY len 1 true with
    | error e =>
      obtain ⟨msg, rfl⟩ := MemoryState.verifyMemAccess_error_is_ub hvd
      exact .inl ⟨msg, rfl⟩
    | ok r =>
      obtain ⟨dmo, doff⟩ := r
      obtain ⟨hrd, -, -, hdoff, -⟩ := verify_ok_bounds hvd
      rw [hgX.resolve_eq hpY] at hrd
      obtain ⟨o0, hr0, hid0⟩ := hres0
      rw [hr0] at hrd
      obtain rfl := Option.some.inj hrd
      obtain ⟨key, hkey⟩ := resolveObject?_get hr0
      have hkid : o0.allocId = key := (hwf0.objects_wf key o0 hkey).1
      have hkd : key = dId := by rw [← hkid, hid0]
      rw [hkd, hod0] at hkey
      obtain rfl := Option.some.inj hkey
      have hdo : doff = dOff := by rw [hdoff, hpYa, hodb]; omega
      subst hdo
      have hsoff0 : soff = 0 := by rw [hsoff, hokb]; omega
      subst hsoff0
      dsimp only
      rw [if_neg (by simp [hokid, hid0, Ne.symm hdk])]
      refine .inr ⟨_, rfl, ?_⟩
      rw [hid0]
      intro id hid
      rw [freeObject_get?_ne _ (hids id hid)]
      by_cases hiD : id = dId
      · subst hiD
        rw [objects_get?_writeObjectBytes_self, hgX.get_ne _ hdk, hod0, hod, Option.map_some]
        have hst := hshY.get id
        rw [hod0, hod] at hst
        obtain ⟨-, hsz, hstate⟩ : od0.allocId = od.allocId ∧ od0.size = od.size ∧ od0.state = od.state := by
          have h := Option.some.inj hst
          simp only [MemoryObject.strip, MemoryObject.mk.injEq] at h
          exact ⟨h.1, h.2.2.1, h.2.2.2.2.2.2.1⟩
        refine ⟨hsz, hstate, fun _ i hi => ?_⟩
        dsimp only
        have hBs : (MemoryState.readObjectBytes ok 0 len).size = len := by
          unfold MemoryState.readObjectBytes; split <;> simp
        by_cases hlt : i < od0.bytes.size
        · rw [writeObjectBytes.go_getD _ _ _ _ _ _ hlt, hBs]
          by_cases hw : doff + 0 ≤ i ∧ i < doff + 0 + len
          · rw [if_pos hw]
            unfold MemoryState.readObjectBytes
            split
            · simp only [Array.getD_eq_getD_getElem?, Array.getElem?_replicate,
                show i - doff < len by omega, ↓reduceIte, Option.getD_some]
              exact MemByte.isRefinedBy_poison_left _ _
            · have hb : (Array.ofFn fun j : Fin len => ok.bytes.getD (0 + ↑j) MemByte.poison).getD
                  (i - doff) MemByte.poison = ok.bytes.getD (i - doff) MemByte.poison := by
                simp [Array.getD_eq_getD_getElem?, show i - doff < len by omega]
              rw [hb]
              have := hin (i - doff) (by omega) (by omega)
              rwa [show doff + (i - doff) = i by omega] at this
          · rw [if_neg hw, ← hout i (by omega)]
            exact MemByte.IsRefinedBy.refl _
        · have h1 : ¬ i < (MemoryState.writeObjectBytes.go doff (MemoryState.readObjectBytes ok 0 len) 0
              (MemoryState.readObjectBytes ok 0 len).size od0.bytes).size := by
            rw [writeObjectBytes.go_size]; exact hlt
          simp only [Array.getD_eq_getD_getElem?, Array.getElem?_eq_none (Nat.le_of_not_lt h1),
            Option.getD_none]
          exact MemByte.isRefinedBy_poison_left _ _
      · rw [MemoryState.objects_get?_writeObjectBytes_ne _ _ _ _ (Ne.symm hiD), hgX.get_ne _ (hids id hid), ← hgY id hiD]
        cases mY.objects.get? id with
        | none => trivial
        | some mo => exact ⟨rfl, rfl, fun _ i _ => MemByte.IsRefinedBy.refl _⟩


/-- **An external call's writes, a `nocapture` buffer against a window**: the source's history
names no allocation (so the environment writes nothing by id on either side), and its writes
through the argument are the target's, refined. -/
theorem extCallWrites_win {cfg : SemanticsConfig} {d : Declaration}
    {sa : List (List ValueAttr)} (hnc : isNoCaptureArg cfg d sa 0 = true)
    {ext : ExtEnv} (hm : ext.Monotone) {hX hY : List ExtCall}
    (hh : ExtHistIsRefinedBy .id hX hY)
    (hx0 : ∀ c ∈ hX, (TraceEvent.externalCall c.1 c.2.1 c.2.2).ptrIds = [])
    {mX0 mY0 : MemoryState} {k dId dOff len asX asY : Nat} {pX pY : Pointer}
    (hpX : pX.prov = .concrete k) (hres0 : ∃ od0, mY0.resolveObject? pY = some od0 ∧ od0.allocId = dId)
    {mX mY : MemoryState} (hw : Win mX0 mY0 k dId dOff len pX pY mX mY) :
    (∃ msg, extCallWrites cfg d sa [.ptr asX (.value pX)] false ext hX mX = .error (.immediateUB msg)) ∨
    (∃ mX' mY', extCallWrites cfg d sa [.ptr asX (.value pX)] false ext hX mX = .ok mX' ∧
      extCallWrites cfg d sa [.ptr asY (.value pY)] false ext hY mY = .ok mY' ∧
      Win mX0 mY0 k dId dOff len pX pY mX' mY') := by
  have hwX : ext.writes hX = [] := Refinement.ExtEnv.Monotone.writes_nil hm hx0
  have hwY : ext.writes hY = [] := by
    have := hm.writes .id hX hY hh
    rw [hwX] at this
    exact ExtWritesIsRefinedBy.nil_left this
  have hany : ∀ (v : RegisterValue), ((List.range [v].length).any (isNoCaptureArg cfg d sa)) = true := by
    intro v; simp [hnc]
  simp only [extCallWrites, Bool.false_eq_true, ↓reduceIte, hwX, hwY, List.foldl_nil, hany]
  exact applyArgWrites_win hnc hpX hres0 _ _ mX mY (hm.argWrites .id hX hY hh) hw

/-- `llvm.memcpy.p0.p0.i64` runs `execMemTransferPure` (not a memmove, not a libcall). -/
theorem evalNonAllocIntrinsicExec?_memcpy (dl : DataLayout) (cfg : SemanticsConfig)
    (mem : MemoryState) (retTy : LlvmRetType) (fmf : FastMathFlags) (d s l v : RegisterValue)
    (o : OracleState) (allow : Bool) (ctx : CallCtx) :
    evalNonAllocIntrinsicExec? dl cfg mem (RawId.name "llvm.memcpy.p0.p0.i64").toString retTy fmf
      [d, s, l, v] o allow ctx =
      some ((execMemTransferPure mem d s l false false).map (fun m' => (.void, m', o))) := rfl

end LeanNanoLlvm.Refinement
