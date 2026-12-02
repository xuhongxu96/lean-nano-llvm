import LeanNanoLlvm.Refinement.Refutation.Reloc.Core

/-! # Relocation: Allocation and Unallocated Pointers -/

namespace LeanNanoLlvm.Refinement

open LeanNanoLlvm AST Semantics

/-! ## Section 4: Allocation

A relocated `alloca` may be placed anywhere valid; the successor is the interpreter's successor
with the new object moved there. It cannot fail for lack of space while the objects' total size
leaves room, wherever they were placed (`MemoryState.placement_exists`). -/

theorem alignTo_le_add (n a : Nat) (ha : 1 ≤ a) : DataLayout.alignTo n a + 1 ≤ n + a := by
  unfold DataLayout.alignTo
  split
  · omega
  · have := Nat.div_mul_le_self (n + a - 1) a
    omega

private theorem sum_map_of_mem {α : Type} [BEq α] [LawfulBEq α] (f : α → Nat) {l : List α} {p : α}
    (hp : p ∈ l) : (l.map f).sum = f p + ((l.erase p).map f).sum := by
  induction l with
  | nil => simp at hp
  | cons q t ih =>
    by_cases hqp : q = p
    · subst hqp; simp
    · have hpt : p ∈ t := by
        rcases List.mem_cons.mp hp with h | h
        · exact absurd h.symm hqp
        · exact h
      rw [List.erase_cons_tail (by intro h; exact hqp (eq_of_beq h))]
      simp only [List.map_cons, List.sum_cons]
      rw [ih hpt]; omega

/-- What one existing object `(base, len)` can cost the first-fit sweep. -/
def placementCost (s a : Nat) (p : Nat × Nat) : Nat := p.2 + s + a

/-- First-fit sweep: below the budget, some aligned address avoids every interval `[b, b+len)`. -/
theorem placement_sweep (s a L : Nat) (ha : 1 ≤ a) :
    ∀ (k : Nat) (l : List (Nat × Nat)) (x : Nat), l.length ≤ k →
      1 ≤ x → x % a = 0 → x + s + (l.map (placementCost s a)).sum < L →
      ∃ y, x ≤ y ∧ y % a = 0 ∧ y + s < L ∧ ∀ p ∈ l, y + s ≤ p.1 ∨ p.1 + p.2 ≤ y
  | k, l, x, hk, h1, h2, h3 => by
    by_cases hov : ∃ p ∈ l, p.1 < x + s ∧ x < p.1 + p.2
    · obtain ⟨p, hp, hlo, hhi⟩ := hov
      cases k with
      | zero =>
        cases l with
        | nil => simp at hp
        | cons _ _ => simp at hk
      | succ k =>
        have hsum := sum_map_of_mem (placementCost s a) hp
        simp only [placementCost] at hsum
        have hx1 : p.1 + p.2 ≤ DataLayout.alignTo (p.1 + p.2) a := MemoryState.alignTo_ge _ _
        have hx2 : DataLayout.alignTo (p.1 + p.2) a + 1 ≤ p.1 + p.2 + a := alignTo_le_add _ _ ha
        have hlen : (l.erase p).length ≤ k := by rw [List.length_erase_of_mem hp]; omega
        rw [hsum] at h3
        obtain ⟨y, hy1, hy2, hy3, hy4⟩ := placement_sweep s a L ha k (l.erase p)
          (DataLayout.alignTo (p.1 + p.2) a) hlen (by omega) (MemoryState.alignTo_mod _ _ ha)
          (by omega)
        refine ⟨y, by omega, hy2, hy3, fun q hq => ?_⟩
        by_cases hqp : q = p
        · subst hqp; exact Or.inr (by omega)
        · exact hy4 q ((List.mem_erase_of_ne hqp).mpr hq)
    · refine ⟨x, Nat.le_refl _, h2, by omega, fun p hp => ?_⟩
      have : ¬ (p.1 < x + s ∧ x < p.1 + p.2) := fun h => hov ⟨p, hp, h⟩
      omega

/-- The placement budget: room for the new object after every existing one. Only sizes and
alignments enter, so it holds for every relocation of a table if it holds for one. -/
def placementNeed (objs : AssocMap AllocId MemoryObject) (size align : Nat) : Nat :=
  DataLayout.alignTo 1 (max 1 align) + max 1 size +
    (objs.entries.map fun e => max 1 e.2.size + max 1 size + max 1 align).sum

theorem MemoryState.placement_exists {m : MemoryState} {dl : DataLayout} {size align as : Nat}
    (h : placementNeed m.objects size align < 1 <<< dl.getAddressSizeInBits as) :
    ∃ b, m.PlacementOk dl size align as b := by
  have hx : 1 ≤ DataLayout.alignTo 1 (max 1 align) := MemoryState.alignTo_ge 1 _
  have hl : ((m.objects.entries.map fun e => (e.2.baseAddr, max 1 e.2.size)).map
      (placementCost (max 1 size) (max 1 align))).sum =
      (m.objects.entries.map fun e => max 1 e.2.size + max 1 size + max 1 align).sum := by
    simp only [List.map_map, Function.comp_def, placementCost]
  obtain ⟨y, hy1, hy2, hy3, hy4⟩ := placement_sweep (max 1 size) (max 1 align) _
    (Nat.le_max_left _ _) _ (m.objects.entries.map fun e => (e.2.baseAddr, max 1 e.2.size)) _
    (Nat.le_refl _) hx (MemoryState.alignTo_mod _ _ (Nat.le_max_left _ _))
    (by rw [hl]; exact h)
  refine ⟨y, by omega, hy2, hy3, fun id mo hget => ?_⟩
  exact hy4 _ (List.mem_map.mpr ⟨(id, mo), AssocMap.mem_entries_of_get? _ hget, rfl⟩)

theorem placementNeed_relocObjs (k0 : AllocId) (β : AllocId → Nat)
    (objs : AssocMap AllocId MemoryObject) (size align : Nat) :
    placementNeed (relocObjs k0 β objs) size align = placementNeed objs size align := by
  simp only [placementNeed, relocObjs, AssocMap.mapVals, List.map_map, Function.comp_def]
  congr 2
  apply List.map_congr_left
  intro e _
  split <;> rfl

/-- The initial bytes and state of a new object. -/
def allocFill (cfg : SemanticsConfig) : MemInitKind → MemByte
  | .zeroed => MemByte.zero
  | .uninitialized => MemByte.uninitFor cfg
  | .poisoned => MemByte.poison

def allocState : MemInitKind → MemoryObjectState
  | .poisoned => .dead
  | _ => .alive

/-- What `allocate` fixes regardless of the placement (the fields of `AllocSpec` but the address
facts). -/
structure AllocShape (mem : MemoryState) (dl : DataLayout) (cfg : SemanticsConfig)
    (size align : Nat) (name : String) (addrSpace : Nat)
    (initKind : MemInitKind) (allocKind : MemAllocKind) (isConstant : Bool)
    (obj : MemoryObject) (mem' : MemoryState) : Prop where
  size_ok : MemoryState.exceedsMaxObjectSize dl size addrSpace = false
  mem_budget : cfg.maxMem = 0 ∨ mem.usedMem + max 1 size < cfg.maxMem
  id_eq : obj.allocId = mem.nextAllocId
  size_eq : obj.size = size
  align_eq : obj.align = max 1 align
  as_eq : obj.addrSpace = addrSpace
  name_eq : obj.name = name
  kind_eq : obj.allocKind = allocKind
  const_eq : obj.isConstant = isConstant
  state_eq : obj.state = allocState initKind
  bytes_eq : obj.bytes = Array.replicate size (allocFill cfg initKind)
  mem'_eq : mem' =
    ⟨mem.nextAllocId + 1, max mem.nextAddr (obj.baseAddr + max 1 size + 1),
     mem.usedMem + max 1 size, mem.objects.insert obj.allocId obj,
     mem.exposedGeneration, mem.exposedProvenances,
     mem.globalAddrs, mem.funcAddrs, mem.addrToFunc, mem.wildcardResolved,
     mem.inaccessible.filter (· != obj.allocId)⟩

theorem MemoryState.AllocSpec.shape {mem dl cfg size align name as initK allocK isC obj mem'}
    (h : MemoryState.AllocSpec mem dl cfg size align name as initK allocK isC obj mem') :
    AllocShape mem dl cfg size align name as initK allocK isC obj mem' :=
  ⟨h.size_ok, h.mem_budget, h.id_eq, h.size_eq, h.align_eq, h.as_eq, h.name_eq, h.kind_eq,
   h.const_eq, by have := h.state_eq; cases initK <;> exact this,
   by have := h.bytes_eq; cases initK <;> exact this, h.mem'_eq⟩

theorem MemoryState.allocate_shape {mem dl cfg size align name as initK allocK isC obj mem'}
    (h : mem.allocate dl cfg size align name as initK allocK isC = .ok (obj, mem')) :
    AllocShape mem dl cfg size align name as initK allocK isC obj mem' := by
  cases mem with
  | mk nextAllocId nextAddr usedMem objects exposedGeneration exposedProvenances globalAddrs funcAddrs addrToFunc wildcardResolved inaccessible =>
    simp only [MemoryState.allocate] at h
    split at h
    · simp at h
    · rename_i hSizeOk
      simp only [Bool.not_eq_true] at hSizeOk
      split at h
      · simp at h
      · rename_i hMemOk
        have hBudget : cfg.maxMem = 0 ∨ usedMem + max 1 size < cfg.maxMem := by
          simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, decide_eq_true_eq, not_and] at hMemOk
          by_cases h0 : cfg.maxMem = 0
          · exact Or.inl h0
          · have := hMemOk h0
            exact Or.inr (by omega)
        split at h
        · simp at h
        · simp only [Except.ok.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl⟩ := h
          exact ⟨hSizeOk, hBudget, rfl, rfl, rfl, rfl, rfl, rfl, rfl, by cases initK <;> rfl,
            by cases initK <;> rfl, rfl⟩

/-- Two allocations with the same parameters differ only in the base address. -/
theorem AllocShape.obj_eq {mem mem2 dl cfg size align name as initK allocK isC obj obj' m1 m2}
    (h : AllocShape mem dl cfg size align name as initK allocK isC obj m1)
    (h' : AllocShape mem2 dl cfg size align name as initK allocK isC obj' m2)
    (hid : mem2.nextAllocId = mem.nextAllocId) :
    obj' = { obj with baseAddr := obj'.baseAddr } := by
  obtain ⟨_, _, i1, s1, a1, as1, n1, k1, c1, st1, b1, _⟩ := h
  obtain ⟨_, _, i2, s2, a2, as2, n2, k2, c2, st2, b2, _⟩ := h'
  cases obj; cases obj'
  simp only [MemoryObject.mk.injEq]
  exact ⟨i2.trans (hid.trans i1.symm), trivial, s2.trans s1.symm, a2.trans a1.symm,
    as2.trans as1.symm, n2.trans n1.symm, st2.trans st1.symm, k2.trans k1.symm,
    c2.trans c1.symm, b2.trans b1.symm⟩

/-! ### Pointers into objects that do not exist yet -/

mutual
/-- Every concrete provenance in the value is below `bound`. -/
def ptrIdsBelow (bound : AllocId) : RegisterValue → Bool
  | .ptr _ (.value p) =>
    match p.prov with
    | .concrete id => decide (id < bound)
    | _ => true
  | .vector _ es => ptrIdsBelowL bound es
  | .array _ es => ptrIdsBelowL bound es
  | .struct _ _ es => ptrIdsBelowL bound es
  | _ => true
def ptrIdsBelowL (bound : AllocId) : List RegisterValue → Bool
  | [] => true
  | v :: vs => ptrIdsBelow bound v && ptrIdsBelowL bound vs
end

/-- Every register of every frame holds only pointers into objects below `bound`. -/
def framesPtrIdsBelow (bound : AllocId) (frames : List CallFrame) : Bool :=
  frames.all fun f => f.registers.entries.all fun e => ptrIdsBelow bound e.2

theorem relocPtr_congr {objs1 objs2 : AssocMap AllocId MemoryObject} {k0 : AllocId}
    {β1 β2 : AllocId → Nat} {bound : AllocId}
    (hag : ∀ i, i < bound → objs1.get? i = objs2.get? i ∧ β1 i = β2 i) (p : Pointer)
    (hp : (match p.prov with | .concrete id => decide (id < bound) | _ => true) = true) :
    relocPtr objs1 k0 β1 p = relocPtr objs2 k0 β2 p := by
  unfold relocPtr
  split
  · rename_i id hprov
    rw [hprov] at hp
    simp only [decide_eq_true_eq] at hp
    obtain ⟨h1, h2⟩ := hag id hp
    rw [h1, h2]
  · rfl

mutual
theorem relocV_congr {objs1 objs2 : AssocMap AllocId MemoryObject} {k0 : AllocId}
    {β1 β2 : AllocId → Nat} {bound : AllocId}
    (hag : ∀ i, i < bound → objs1.get? i = objs2.get? i ∧ β1 i = β2 i) :
    ∀ v, ptrIdsBelow bound v = true → relocV objs1 k0 β1 v = relocV objs2 k0 β2 v
  | .ptr as (.value p), h => by
    simp only [relocV]
    rw [relocPtr_congr hag p (by simpa only [ptrIdsBelow] using h)]
  | .ptr _ .poison, _ => rfl
  | .bv _ _, _ => rfl
  | .byte _ _, _ => rfl
  | .float _ _, _ => rfl
  | .void, _ => rfl
  | .vector t es, h => by
    simp only [relocV]; rw [relocVs_congr hag es (by simpa only [ptrIdsBelow] using h)]
  | .array t es, h => by
    simp only [relocV]; rw [relocVs_congr hag es (by simpa only [ptrIdsBelow] using h)]
  | .struct pk ts es, h => by
    simp only [relocV]; rw [relocVs_congr hag es (by simpa only [ptrIdsBelow] using h)]
theorem relocVs_congr {objs1 objs2 : AssocMap AllocId MemoryObject} {k0 : AllocId}
    {β1 β2 : AllocId → Nat} {bound : AllocId}
    (hag : ∀ i, i < bound → objs1.get? i = objs2.get? i ∧ β1 i = β2 i) :
    ∀ vs, ptrIdsBelowL bound vs = true → relocVs objs1 k0 β1 vs = relocVs objs2 k0 β2 vs
  | [], _ => rfl
  | v :: vs, h => by
    simp only [ptrIdsBelowL, Bool.and_eq_true] at h
    simp only [relocVs]
    rw [relocV_congr hag v h.1, relocVs_congr hag vs h.2]
end

theorem relocFrame_congr {objs1 objs2 : AssocMap AllocId MemoryObject} {k0 : AllocId}
    {β1 β2 : AllocId → Nat} {bound : AllocId}
    (hag : ∀ i, i < bound → objs1.get? i = objs2.get? i ∧ β1 i = β2 i) (f : CallFrame)
    (hf : (f.registers.entries.all fun e => ptrIdsBelow bound e.2) = true) :
    relocFrame objs1 k0 β1 f = relocFrame objs2 k0 β2 f := by
  simp only [relocFrame]
  rw [AssocMap.mapVals_congr _ (fun _ v => relocV objs1 k0 β1 v) (fun _ v => relocV objs2 k0 β2 v)
    (fun e he => relocV_congr (k0 := k0) hag e.2 (List.all_eq_true.mp hf e he))]

/-- Every pointer argument of the external calls made so far points into an object below `bound`. -/
def histPtrIdsBelow (bound : AllocId) (h : List ExtCall) : Bool :=
  h.all fun c => ptrIdsBelowL bound c.2.1

theorem relocHist_congr {objs1 objs2 : AssocMap AllocId MemoryObject} {k0 : AllocId}
    {β1 β2 : AllocId → Nat} {bound : AllocId}
    (hag : ∀ i, i < bound → objs1.get? i = objs2.get? i ∧ β1 i = β2 i) (h : List ExtCall)
    (hh : histPtrIdsBelow bound h = true) :
    relocHist objs1 k0 β1 h = relocHist objs2 k0 β2 h := by
  rw [relocHist_eq_map, relocHist_eq_map]
  apply List.map_congr_left
  intro c hc
  rw [relocVs_congr hag c.2.1 (List.all_eq_true.mp hh c hc)]

/-- A placement extended with the base `b` of a new object `id`. -/
def placeAt (β : AllocId → Nat) (id b : Nat) : AllocId → Nat := fun i => if i = id then b else β i

theorem relocObjs_insert_fresh {k0 : AllocId} {β : AllocId → Nat} {objs : AssocMap AllocId MemoryObject}
    {id : AllocId} {obj : MemoryObject} {b : Nat} (hk : k0 ≤ id)
    (hids : (objs.entries.all fun e => decide (e.1 < id)) = true) :
    relocObjs k0 (placeAt β id b) (objs.insert id obj) =
      (relocObjs k0 β objs).insert id { obj with baseAddr := b } := by
  unfold relocObjs
  rw [AssocMap.insert_mapVals]
  have hc : objs.mapVals (fun i mo => if k0 ≤ i then { mo with baseAddr := placeAt β id b i } else mo) =
      objs.mapVals (fun i mo => if k0 ≤ i then { mo with baseAddr := β i } else mo) := by
    apply AssocMap.mapVals_congr
    intro e he
    have := List.all_eq_true.mp hids e he
    simp only [decide_eq_true_eq] at this
    simp only [placeAt, if_neg (Nat.ne_of_lt this)]
  rw [hc]
  simp only [placeAt, if_pos hk, if_true]

/-- The count premise of the `alloca` rules is the interpreter's count when every evaluation of the
count expression gives it (and leaves memory unchanged). -/
theorem allocaCnt_fix {st' : MachineState} {regs : AssocMap Identifier RegisterValue}
    {numEl? : Option (LlvmType × Exp)} {count cnt : Nat} {m1 : MemoryState}
    (h : match numEl?, m1 with
      | none, m1 => count = 1 ∧ m1 = st'.memory
      | some (nTy, nExp), m1 => ∃ (w : Nat) (bv : BitVec w),
          EvalExp st'.dataLayout st'.config regs st'.memory nTy nExp (.ok (.bv w (.value bv), m1)) ∧
          count = bv.toNat)
    (hnone : numEl? = none → cnt = 1)
    (hEval : ∀ nTy nExp, numEl? = some (nTy, nExp) → ∃ (w : Nat) (bv : BitVec w), cnt = bv.toNat ∧
      ∀ r, EvalExp st'.dataLayout st'.config regs st'.memory nTy nExp r →
        r = .ok (.bv w (.value bv), st'.memory)) :
    count = cnt ∧ m1 = st'.memory := by
  cases numEl? with
  | none => exact ⟨h.1.trans (hnone rfl).symm, h.2⟩
  | some p =>
    obtain ⟨nTy, nExp⟩ := p
    obtain ⟨w, bv, hev, rfl⟩ := h
    obtain ⟨w', bv', hcnt', hall⟩ := hEval nTy nExp rfl
    have := hall _ hev
    simp only [Except.ok.injEq, Prod.mk.injEq, RegisterValue.bv.injEq] at this
    obtain ⟨⟨rfl, hb⟩, rfl⟩ := this
    refine ⟨?_, rfl⟩
    rw [hcnt']
    have hb' := congrArg PoisonOr.toOption (eq_of_heq hb)
    simp only [PoisonOr.value, Option.some.injEq] at hb'
    rw [hb']

/-- `allocaCnt_fix` for the form of the premise in `alloca_ok`. The count premise is the interpreter's count when every evaluation of the
count expression gives it (and leaves memory unchanged). -/
theorem allocaCnt_fix1 {st' : MachineState} {regs : AssocMap Identifier RegisterValue}
    {numEl? : Option (LlvmType × Exp)} {count cnt : Nat} {m1 : MemoryState}
    (h : match numEl? with
      | none => count = 1 ∧ m1 = st'.memory
      | some (nTy, nExp) => ∃ (w : Nat) (bv : BitVec w),
          EvalExp st'.dataLayout st'.config regs st'.memory nTy nExp (.ok (.bv w (.value bv), m1)) ∧
          count = bv.toNat)
    (hnone : numEl? = none → cnt = 1)
    (hEval : ∀ nTy nExp, numEl? = some (nTy, nExp) → ∃ (w : Nat) (bv : BitVec w), cnt = bv.toNat ∧
      ∀ r, EvalExp st'.dataLayout st'.config regs st'.memory nTy nExp r →
        r = .ok (.bv w (.value bv), st'.memory)) :
    count = cnt ∧ m1 = st'.memory := by
  cases numEl? with
  | none => exact ⟨h.1.trans (hnone rfl).symm, h.2⟩
  | some p =>
    obtain ⟨nTy, nExp⟩ := p
    obtain ⟨w, bv, hev, rfl⟩ := h
    obtain ⟨w', bv', hcnt', hall⟩ := hEval nTy nExp rfl
    have := hall _ hev
    simp only [Except.ok.injEq, Prod.mk.injEq, RegisterValue.bv.injEq] at this
    obtain ⟨⟨rfl, hb⟩, rfl⟩ := this
    refine ⟨?_, rfl⟩
    rw [hcnt']
    have hb' := congrArg PoisonOr.toOption (eq_of_heq hb)
    simp only [PoisonOr.value, Option.some.injEq] at hb'
    rw [hb']

/-- **An `alloca` with a constant count of one.** Every relocation of the source may place the new
object at any valid address; its successor is the interpreter's successor with the object moved
there (`placeAt`). It cannot fail: the size is fine and the budget holds (the interpreter's
allocation succeeded), and the space suffices wherever the other objects are (`placementNeed`). -/
theorem RelocStep.alloca {k0 : AllocId} {st : MachineState} {frame : CallFrame}
    {callers : List CallFrame} {rid : RawId} {rest : Code} {allocTy : LlvmType}
    {numEl? : Option (LlvmType × Exp)} {cnt : Nat}
    {align? : Option Nat} {as : Nat} {obj : MemoryObject} {mem' : MemoryState}
    (hfr : st.frames = frame :: callers)
    (hcode : frame.remainingCode = (.id rid, .alloca allocTy numEl? align? as) :: rest)
    (halloc : st.memory.allocate st.dataLayout st.config (st.dataLayout.typeAllocSize allocTy * cnt)
      (align?.getD (st.dataLayout.typePrefAlign allocTy)) rid.toString as
      (allocaInitKind frame.defn (.id rid)) .stack false = .ok (obj, mem'))
    (hsucc : succCfg (.running st) = finishRegInstr st frame callers rest (.id rid)
      (.ptr as (.value (MemoryState.derivePointer st.dataLayout obj))) mem'
      (obj.allocId :: frame.frameAllocas))
    (hnone : numEl? = none → cnt = 1)
    (hEval : ∀ nTy nExp, numEl? = some (nTy, nExp) → ∃ (w : Nat) (bv : BitVec w), cnt = bv.toNat ∧
      ∀ β n r, EvalExp st.dataLayout st.config (relocFrame st.memory.objects k0 β frame).registers
        (relocMem k0 β n st.memory) nTy nExp r → r = .ok (.bv w (.value bv), relocMem k0 β n st.memory))
    (hk0 : k0 ≤ st.memory.nextAllocId)
    (hids : (st.memory.objects.entries.all fun e => decide (e.1 < st.memory.nextAllocId)) = true)
    (hfresh : framesPtrIdsBelow st.memory.nextAllocId st.frames = true)
    (hhist : histPtrIdsBelow st.memory.nextAllocId st.extHistory = true)
    (hneed : placementNeed st.memory.objects (st.dataLayout.typeAllocSize allocTy * cnt)
      (align?.getD (st.dataLayout.typePrefAlign allocTy)) <
        1 <<< st.dataLayout.getAddressSizeInBits as) :
    RelocStep k0 (.running st) (succCfg (.running st)) := by
  have hsh := MemoryState.allocate_shape halloc
  rw [hsucc]
  intro β n hv ev c' hs
  obtain ⟨frames, mem, cfg, dl, fns, decls, ext, hist⟩ := st
  simp only at hfr hcode halloc hk0 hids hfresh hhist hneed hsh hv hEval
  subst hfr
  simp only [relocCfg, List.map_cons] at hs
  cases hs with
  | empty_stack h => simp at h
  | term h1 h2 _ _ =>
    simp only [List.cons.injEq] at h1
    obtain ⟨rfl, rfl⟩ := h1
    have h2' : frame.remainingCode = [] := h2
    rw [hcode] at h2'; cases h2'
  | instr h1 h2 h3 =>
    simp only [List.cons.injEq] at h1
    obtain ⟨rfl, rfl⟩ := h1
    have h2' : frame.remainingCode = _ := h2
    rw [hcode] at h2'
    simp only [List.cons.injEq, Prod.mk.injEq] at h2'
    obtain ⟨⟨rfl, rfl⟩, rfl⟩ := h2'
    -- the count of every rule is the interpreter's
    have hE : ∀ nTy nExp, numEl? = some (nTy, nExp) → ∃ (w : Nat) (bv : BitVec w), cnt = bv.toNat ∧
        ∀ r, EvalExp dl cfg (relocFrame mem.objects k0 β frame).registers (relocMem k0 β n mem) nTy nExp r →
          r = .ok (.bv w (.value bv), relocMem k0 β n mem) := fun nTy nExp hn => by
      obtain ⟨w, bv, h1, h2⟩ := hEval nTy nExp hn
      exact ⟨w, bv, h1, h2 β n⟩
    cases h3 with
    | alloca_count_err hev =>
      obtain ⟨w', bv', _, hall⟩ := hEval _ _ rfl
      cases hall β n _ hev
    | alloca_count_poison hev =>
      obtain ⟨w', bv', _, hall⟩ := hEval _ _ rfl
      have := hall β n _ hev
      simp only [Except.ok.injEq, Prod.mk.injEq, RegisterValue.bv.injEq] at this
      obtain ⟨⟨rfl, hb⟩, _⟩ := this
      cases eq_of_heq hb
    | alloca_count_nonint hev hni =>
      obtain ⟨w', bv', _, hall⟩ := hEval _ _ rfl
      have := hall β n _ hev
      simp only [Except.ok.injEq, Prod.mk.injEq] at this
      exact absurd this.1 (hni _ _)
    | alloca_bad_size hcnt hbad =>
      obtain ⟨rfl, rfl⟩ := allocaCnt_fix hcnt hnone hE
      rw [hsh.size_ok] at hbad; cases hbad
    | alloca_oom hcnt hoom =>
      obtain ⟨rfl, rfl⟩ := allocaCnt_fix hcnt hnone hE
      rcases hoom with ⟨h0, hge⟩ | hno
      · rcases hsh.mem_budget with h | h
        · exact absurd h h0
        · simp only [relocMem] at hge; omega
      · obtain ⟨b, hb⟩ := MemoryState.placement_exists (m := relocMem k0 β n mem) (dl := dl)
          (as := as) (by simp only [relocMem]; rw [placementNeed_relocObjs]; exact hneed)
        exact absurd hb (hno b)
    | alloca_ok hcnt hspec =>
      rename_i count m1 obj' mem''
      obtain ⟨rfl, rfl⟩ := allocaCnt_fix1 hcnt hnone hE
      have hsh' := MemoryState.AllocSpec.shape hspec
      have hid' : obj'.allocId = obj.allocId := by rw [hsh'.id_eq, hsh.id_eq]; rfl
      have hobj' := AllocShape.obj_eq hsh hsh' rfl
      have hk : k0 ≤ obj.allocId := by rw [hsh.id_eq]; exact hk0
      have hidsO : (mem.objects.entries.all fun e => decide (e.1 < obj.allocId)) = true := by
        rw [hsh.id_eq]; exact hids
      refine ⟨rfl, placeAt β obj.allocId obj'.baseAddr, mem''.nextAddr, ?_, ?_⟩
      · -- the extended placement is valid
        rw [hsh.mem'_eq]
        refine ⟨?_, ?_⟩
        · intro e he hke
          rcases AssocMap.mem_insert_entries _ _ _ e he with rfl | ⟨hne, hold⟩
          · have h1 := hspec.addr_aligned
            have h2 := hspec.addr_in_space
            have h3 := hspec.addr_pos
            simp only [placeAt, if_true, hsh.align_eq, hsh.size_eq, hsh.as_eq]
            exact ⟨by rw [Nat.max_eq_right (Nat.le_max_left 1 _)]; exact h1, h2, h3⟩
          · have := hv.1 e hold hke
            simp only [placeAt, if_neg hne]
            exact this
        · -- the new object is disjoint from every object (`AllocSpec.disjoint`), the others are
          have hnb : ∀ j mj, j ≠ obj.allocId →
              newBase k0 (placeAt β obj.allocId obj'.baseAddr) j mj = newBase k0 β j mj := by
            intro j mj hj; simp [newBase, placeAt, hj]
          have hnew : newBase k0 (placeAt β obj.allocId obj'.baseAddr) obj.allocId obj = obj'.baseAddr := by
            simp [newBase, placeAt, hk]
          have hdis : ∀ j mj, mem.objects.get? j = some mj →
              obj'.baseAddr + max 1 obj.size ≤ newBase k0 β j mj ∨
              newBase k0 β j mj + max 1 mj.size ≤ obj'.baseAddr := by
            intro j mj hj
            have := hspec.disjoint j { mj with baseAddr := newBase k0 β j mj } (by
              simp only [relocMem, relocObjs, AssocMap.get?_mapVals, hj, Option.map_some]
              simp only [newBase]; split <;> rfl)
            simp only at this
            simpa [hsh.size_eq] using this
          intro i j mi mj hi hj hne
          simp only [MachineState.withFramesAndMemory, AssocMap.get?_insert] at hi hj
          by_cases hio : obj.allocId = i
          · subst hio
            simp only [beq_self_eq_true, if_true, Option.some.injEq] at hi
            subst hi
            have hjo : (obj.allocId == j) = false := beq_false_of_ne hne
            simp only [hjo, Bool.false_eq_true, if_false] at hj
            rw [hnew, hnb j mj (Ne.symm hne)]
            exact hdis j mj hj
          · have hio' : (obj.allocId == i) = false := beq_false_of_ne hio
            simp only [hio', Bool.false_eq_true, if_false] at hi
            by_cases hjo : obj.allocId = j
            · subst hjo
              simp only [beq_self_eq_true, if_true, Option.some.injEq] at hj
              subst hj
              rw [hnew, hnb i mi (Ne.symm hio)]
              exact (hdis i mi hi).symm
            · have hjo' : (obj.allocId == j) = false := beq_false_of_ne hjo
              simp only [hjo', Bool.false_eq_true, if_false] at hj
              rw [hnb i mi (Ne.symm hio), hnb j mj (Ne.symm hjo)]
              exact hv.2 i j mi mj hi hj hne
      · -- the successor is the relocated interpreter successor
        simp only [finishRegInstr, relocCfg, MachineState.withFramesAndMemory, Config.erase,
          List.map_cons, Config.running.injEq, MachineState.mk.injEq]
        have hagree : ∀ i, i < mem.nextAllocId →
            mem'.objects.get? i = mem.objects.get? i ∧ placeAt β obj.allocId obj'.baseAddr i = β i := by
          intro i hi
          have hi : i < obj.allocId := hsh.id_eq ▸ hi
          rw [hsh.mem'_eq]
          simp only [AssocMap.get?_insert, placeAt, if_neg (Nat.ne_of_lt hi)]
          have : (obj.allocId == i) = false := beq_false_of_ne (Nat.ne_of_gt hi)
          simp [this]
        have hfr' := hfresh
        simp only [framesPtrIdsBelow, List.all_cons, Bool.and_eq_true] at hfr'
        refine ⟨List.cons_eq_cons.mpr ⟨?_, ?_⟩, ?_, trivial, trivial, trivial, trivial, trivial,
          relocHist_congr (fun i hi => ⟨(hagree i hi).1.symm, (hagree i hi).2.symm⟩) hist hhist⟩
        · -- the current frame
          cases frame
          simp only [relocFrame, CallFrame.advance, CallFrame.mk.injEq, true_and]
          refine ⟨?_, by simp [hid']⟩
          rw [AssocMap.insert_mapVals]
          rw [AssocMap.mapVals_congr _ (fun _ v => relocV mem'.objects k0 (placeAt β obj.allocId obj'.baseAddr) v)
            (fun _ v => relocV mem.objects k0 β v)
            (fun e he => relocV_congr (k0 := k0) hagree e.2 (List.all_eq_true.mp hfr'.1 e he))]
          congr 1
          -- the new pointer
          have hget : mem'.objects.get? obj.allocId = some obj := by
            rw [hsh.mem'_eq]; simp
          simp only [relocV, relocPtr, MemoryState.derivePointer, if_pos hk, hget, placeAt, if_true,
            BitVec.sub_self, BitVec.zero_add, hid']
          rw [hsh'.as_eq, hsh.as_eq]
        · -- the callers
          apply List.map_congr_left
          intro f hf
          exact (relocFrame_congr hagree f (List.all_eq_true.mp hfr'.2 f hf)).symm
        · -- the memory
          rw [hsh'.mem'_eq, hsh.mem'_eq]
          simp only [relocMem, MemoryState.mk.injEq, true_and]
          rw [relocObjs_insert_fresh hk hidsO, ← hobj', hid']
          exact ⟨rfl, rfl⟩
end LeanNanoLlvm.Refinement
