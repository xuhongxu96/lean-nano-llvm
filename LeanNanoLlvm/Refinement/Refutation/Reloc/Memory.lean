import LeanNanoLlvm.Refinement.Refutation.Reloc.Alloca

/-! # Relocation: Memory Accesses, GEP, and Pointer Comparisons -/

namespace LeanNanoLlvm.Refinement

open LeanNanoLlvm AST Semantics

/-! ## Section 5: Memory Accesses Through Moved Pointers

An access through a pointer into a moved object succeeds at the same offset as on the
interpreter's layout, if the access alignment divides the object's alignment (so the shift keeps
the address's alignment) and the object fits the 64-bit address space before and after the move
(so the offset does not wrap). -/

theorem relocPtr_prov (objs : AssocMap AllocId MemoryObject) (k0 : AllocId) (β : AllocId → Nat)
    (p : Pointer) : (relocPtr objs k0 β p).prov = p.prov := by
  unfold relocPtr; split
  · split
    · split <;> rfl
    · rfl
  · rfl

theorem relocObjs_get? {k0 : AllocId} {β : AllocId → Nat} {objs : AssocMap AllocId MemoryObject}
    {id : AllocId} {mo : MemoryObject} (hk : k0 ≤ id) (h : objs.get? id = some mo) :
    (relocObjs k0 β objs).get? id = some { mo with baseAddr := β id } := by
  simp [relocObjs, h, hk]

private theorem mod_of_dvd_pow {x E : Nat} (hE : 2 ^ 64 % E = 0) : x % 2 ^ 64 % E = x % E := by
  have hd : E ∣ 2 ^ 64 := Nat.dvd_of_mod_eq_zero hE
  exact Nat.mod_mod_of_dvd x hd

theorem verifyMemAccess_reloc_ok {k0 : AllocId} {β : AllocId → Nat} {n : Nat} {m : MemoryState}
    {p : Pointer} {size A : Nat} {isStore : Bool} {id : AllocId} {mo : MemoryObject} {off : Nat}
    (hprov : p.prov = .concrete id) (hk : k0 ≤ id) (hw : p.addrWidth = 64)
    (hok : m.verifyMemAccess p size A isStore = .ok (mo, off))
    (hβa : β id % max 1 A = 0) (hβs : β id + mo.size < 2 ^ 64)
    (hba : mo.baseAddr % max 1 A = 0) (_hA : 2 ^ 64 % max 1 A = 0) :
    (relocMem k0 β n m).verifyMemAccess (relocPtr m.objects k0 β p) size A isStore =
      .ok ({ mo with baseAddr := β id }, off) := by
  obtain ⟨prov, w, addr⟩ := p
  simp only at hprov hw
  subst hprov hw
  cases hget : m.objects.get? id with
  | none =>
    simp [MemoryState.verifyMemAccess, MemoryState.resolveObject?, hget] at hok
  | some mo0 =>
    have hres : m.resolveObject? ⟨.concrete id, 64, addr⟩ = some mo0 := by
      simp [MemoryState.resolveObject?, hget]
    have hres' : (relocMem k0 β n m).resolveObject?
        (relocPtr m.objects k0 β ⟨.concrete id, 64, addr⟩) = some { mo0 with baseAddr := β id } := by
      simp only [relocPtr, if_pos hk, hget, MemoryState.resolveObject?, relocMem]
      exact relocObjs_get? hk hget
    have hp' : relocPtr m.objects k0 β ⟨.concrete id, 64, addr⟩ =
        ⟨.concrete id, 64, addr - BitVec.ofNat 64 mo0.baseAddr + BitVec.ofNat 64 (β id)⟩ := by
      simp [relocPtr, hk, hget]
    rw [hp'] at hres' ⊢
    unfold MemoryState.verifyMemAccess at hok ⊢
    rw [hres] at hok
    rw [hres']
    simp only at hok ⊢
    have hinacc : (relocMem k0 β n m).isInaccessible mo0.allocId = m.isInaccessible mo0.allocId := rfl
    rw [hinacc]
    by_cases c1 : m.isInaccessible mo0.allocId = true
    · simp only [c1, if_true] at hok; cases hok
    by_cases c2 : (if isStore = true then mo0.state != MemoryObjectState.alive
        else mo0.state == MemoryObjectState.freed) = true
    · simp only [c1, c2, if_true, Bool.false_eq_true, if_false] at hok; cases hok
    by_cases c3 : (isStore && mo0.isConstant) = true
    · simp only [c1, c2, c3, if_true, Bool.false_eq_true, if_false] at hok; cases hok
    by_cases c4 : (addr.toNat % max 1 A != 0) = true
    · simp only [c1, c2, c3, c4, if_true, Bool.false_eq_true, if_false] at hok; cases hok
    by_cases c5 : (decide (size > mo0.size) || decide (addr.toNat < mo0.baseAddr)) = true
    · simp only [c1, c2, c3, c4, c5, if_true, Bool.false_eq_true, if_false] at hok; cases hok
    by_cases c6 : addr.toNat - mo0.baseAddr > mo0.size - size
    · simp only [c1, c2, c3, c4, c5, c6, if_true, Bool.false_eq_true, if_false] at hok; cases hok
    simp only [c1, c2, c3, c4, c5, c6, Bool.false_eq_true, if_false, Except.ok.injEq,
      Prod.mk.injEq] at hok
    obtain ⟨rfl, rfl⟩ := hok
    simp only [bne_iff_ne, ne_eq, Decidable.not_not] at c4
    simp only [Bool.or_eq_true, decide_eq_true_eq, not_or, Nat.not_lt, gt_iff_lt] at c5
    simp only [gt_iff_lt, Nat.not_lt] at c6
    have hlt := addr.isLt
    -- the moved address is `β id + offset`
    have hb : mo0.baseAddr < 2 ^ 64 := by omega
    have hβ : β id < 2 ^ 64 := by omega
    have hnew : (addr - BitVec.ofNat 64 mo0.baseAddr + BitVec.ofNat 64 (β id)).toNat =
        β id + (addr.toNat - mo0.baseAddr) := by
      simp only [BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hb,
        Nat.mod_eq_of_lt hβ]
      omega
    have hal' : (β id + (addr.toNat - mo0.baseAddr)) % max 1 A = 0 := by
      have h2 : (addr.toNat - mo0.baseAddr) % max 1 A = 0 :=
        Nat.sub_mod_eq_zero_of_mod_eq (by rw [c4, hba])
      rw [Nat.add_mod, hβa, h2]; simp
    have d4 : ((β id + (addr.toNat - mo0.baseAddr)) % max 1 A != 0) = false := by
      simp [hal']
    have d5 : (decide (size > mo0.size) || decide (β id + (addr.toNat - mo0.baseAddr) < β id)) = false := by
      simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not, gt_iff_lt, Nat.not_lt]
      exact ⟨c5.1, by omega⟩
    have d6 : ¬ (β id + (addr.toNat - mo0.baseAddr) - β id > mo0.size - size) := by omega
    simp only [hnew, c1, c2, c3, d4, d5, Bool.false_eq_true, if_false,
      Nat.add_sub_cancel_left]
    rw [if_neg (by omega)]

/-- A successful access is to the pointer's object. -/
theorem verifyMemAccess_ok_resolve {m : MemoryState} {p : Pointer} {size A : Nat} {isStore : Bool}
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

/-- The relocated machine state (the payload of `relocCfg` on a running configuration). -/
def relocSt (k0 : AllocId) (β : AllocId → Nat) (n : Nat) (st : MachineState) : MachineState :=
  { st with frames := st.frames.map (relocFrame st.memory.objects k0 β),
            memory := relocMem k0 β n st.memory,
            extHistory := relocHist st.memory.objects k0 β st.extHistory }

theorem relocCfg_running (k0 : AllocId) (β : AllocId → Nat) (n : Nat) (st : MachineState) :
    relocCfg k0 β n (.running st) = .running (relocSt k0 β n st) := rfl

/-- What a `load` does once its access is checked (the rest of `execInstr`'s `load` case). -/
def loadK (st : MachineState) (frame : CallFrame) (callers : List CallFrame) (iid : InstructionId)
    (rest : Code) (ty : LlvmType) (p : Pointer) (isVol noundef : Bool) (md : List ValueAttr)
    (m1 : MemoryState) (o1 : OracleState) :
    Except ExecError (MemoryObject × Nat) → Option TraceEvent × Config × OracleState
  | .error err => (none, Config.ofError err, o1)
  | .ok (mo, offset) =>
    let rawBytes := MemoryState.readObjectBytes mo offset (st.dataLayout.typeStoreSize ty)
    let ev := if isVol then some (.volatileLoad mo.addrSpace p.addr.toNat rawBytes) else none
    match bytesToValue st.dataLayout st.config rawBytes ty o1 with
    | (rawVal, hasUndef, o2) =>
      match loadValueChecks st.dataLayout m1 ty rawVal hasUndef noundef md with
      | .error err => (ev, Config.ofError err, o2)
      | .ok val =>
        (ev, finishRegInstr st frame callers rest iid val (m1.bindWildcard p.prov mo.allocId), o2)

theorem execStep_load_eq {o : OracleState} {st : MachineState} {frame : CallFrame}
    {callers : List CallFrame} {iid : InstructionId} {rest : Code} {ty ptrTy : LlvmType}
    {ptrExp : Exp} {align? : Option Nat} {isVol noundef : Bool} {md : List ValueAttr} {as : Nat}
    {p : Pointer} {m1 : MemoryState} {o1 : OracleState}
    (hfr : st.frames = frame :: callers)
    (hcode : frame.remainingCode = (iid, .load ty ptrTy ptrExp align? isVol noundef md) :: rest)
    (hptr : execExp st.dataLayout st.config frame.registers st.memory ptrTy ptrExp o =
      .ok (.ptr as (.value p), m1, o1)) :
    execStep o (.running st) = loadK st frame callers iid rest ty p isVol noundef md m1 o1
      (m1.verifyMemAccess p (st.dataLayout.typeStoreSize ty) (align?.getD (st.dataLayout.typeABIAlign ty))
        false) := by
  simp only [execStep, hfr, hcode]
  unfold execInstr
  simp only [hptr]
  cases m1.verifyMemAccess p (st.dataLayout.typeStoreSize ty)
    (align?.getD (st.dataLayout.typeABIAlign ty)) false <;> rfl

/-- What a `store` does once its access is checked. -/
def storeK (st : MachineState) (frame : CallFrame) (callers : List CallFrame) (rest : Code)
    (valTy : LlvmType) (val : RegisterValue) (p : Pointer) (isVol : Bool) (m2 : MemoryState)
    (o2 : OracleState) : Except ExecError (MemoryObject × Nat) → Option TraceEvent × Config × OracleState
  | .error err => (none, Config.ofError err, o2)
  | .ok (mo, offset) =>
    let rawBytes := valueToBytes st.dataLayout st.config val valTy
    let ev := if isVol then some (.volatileStore mo.addrSpace p.addr.toNat rawBytes) else none
    (ev, finishVoidInstr st frame callers rest
      ((m2.bindWildcard p.prov mo.allocId).writeObjectBytes mo.allocId offset rawBytes), drawPtrTags val o2)

theorem execStep_store_eq {o : OracleState} {st : MachineState} {frame : CallFrame}
    {callers : List CallFrame} {iid : InstructionId} {rest : Code} {valTy ptrTy : LlvmType}
    {valExp ptrExp : Exp} {align? : Option Nat} {isVol : Bool} {as : Nat} {val : RegisterValue}
    {p : Pointer} {m1 m2 : MemoryState} {o1 o2 : OracleState}
    (hfr : st.frames = frame :: callers)
    (hcode : frame.remainingCode = (iid, .store valTy valExp ptrTy ptrExp align? isVol) :: rest)
    (hval : execExp st.dataLayout st.config frame.registers st.memory valTy valExp o = .ok (val, m1, o1))
    (hptr : execExp st.dataLayout st.config frame.registers m1 ptrTy ptrExp o1 =
      .ok (.ptr as (.value p), m2, o2)) :
    execStep o (.running st) = storeK st frame callers rest valTy val p isVol m2 o2
      (m2.verifyMemAccess p (st.dataLayout.typeStoreSize valTy)
        (align?.getD (st.dataLayout.typeABIAlign valTy)) true) := by
  simp only [execStep, hfr, hcode]
  unfold execInstr
  simp only [hval, hptr]
  cases m2.verifyMemAccess p (st.dataLayout.typeStoreSize valTy)
    (align?.getD (st.dataLayout.typeABIAlign valTy)) true <;> rfl

/-- **A step whose only inspection of a moved address is one memory access.** `hunf` exposes the
access of the relocated step (the interpreter's code with the access abstracted, `loadK`/`storeK`),
`verifyMemAccess_reloc_ok` moves the interpreter's successful access, and `hK` (kernel evaluation,
oracle, `β`, `n` free) finishes the step. -/
theorem RelocStep.of_access {k0 : AllocId} {st : MachineState}
    (K : (AllocId → Nat) → Nat → OracleState → Except ExecError (MemoryObject × Nat) →
      Option TraceEvent × Config × OracleState)
    {p : Pointer} {size A : Nat} {isStore : Bool} {id : AllocId} {mo : MemoryObject} {off : Nat}
    (hunf : ∀ o β n, execStep o (relocCfg k0 β n (.running st)) =
      K β n o ((relocMem k0 β n st.memory).verifyMemAccess (relocPtr st.memory.objects k0 β p)
        size A isStore))
    (hok : st.memory.verifyMemAccess p size A isStore = .ok (mo, off))
    (hprov : p.prov = .concrete id) (hk : k0 ≤ id) (hw : p.addrWidth = 64)
    (hdiv : max 1 mo.align % max 1 A = 0) (hba : mo.baseAddr % max 1 A = 0)
    (hA : 2 ^ 64 % max 1 A = 0)
    (hbits : 1 <<< st.dataLayout.getAddressSizeInBits mo.addrSpace ≤ 2 ^ 64)
    (hcf : ∀ β n, (relocCfg k0 β n (.running st)).nextChoiceFree = true)
    (hK : ∀ o β n, (K β n o (.ok ({ mo with baseAddr := β id }, off))).1 = none ∧
      (K β n o (.ok ({ mo with baseAddr := β id }, off))).2.1.erase =
        (relocCfg k0 β n (succCfg (.running st))).erase)
    (hgeo : geometryKept (.running st) (succCfg (.running st)) = true) :
    RelocStep k0 (.running st) (succCfg (.running st)) := by
  -- the object accessed is the table entry of `id`
  have hget : st.memory.objects.get? id = some mo := by
    have := verifyMemAccess_ok_resolve hok
    obtain ⟨prov, w, addr⟩ := p
    simp only at hprov; subst hprov
    simpa [MemoryState.resolveObject?] using this
  have hex : ∀ o β n, st.memory.objects.entries ≠ [] → RelocValid k0 β st.dataLayout st.memory.objects →
      (execStep o (relocCfg k0 β n (.running st))).1 = none ∧
      (execStep o (relocCfg k0 β n (.running st))).2.1.erase =
        (relocCfg k0 β n (succCfg (.running st))).erase := by
    intro o β n _ hv
    obtain ⟨hv1, hv2, _⟩ := hv (id, mo) (AssocMap.mem_entries_of_get? _ hget) hk
    have hβa : β id % max 1 A = 0 := by
      have := Nat.mod_mod_of_dvd (β id) (Nat.dvd_of_mod_eq_zero hdiv)
      rw [← this, hv1]; rfl
    have hβs : β id + mo.size < 2 ^ 64 := by
      have := Nat.le_max_right 1 mo.size
      simp only at hv1 hv2
      omega
    rw [hunf o β n, verifyMemAccess_reloc_ok hprov hk hw hok hβa hβs hba hA]
    exact hK o β n
  intro β n hv ev c' hs
  have hne : st.memory.objects.entries ≠ [] := by
    intro h; rw [AssocMap.get?, h] at hget; cases hget
  rw [relocCfg_running] at hs
  have hind : ∀ o, (execStep o (.running (relocSt k0 β n st))).1 =
        (execStep default (.running (relocSt k0 β n st))).1 ∧
      (execStep o (.running (relocSt k0 β n st))).2.1.erase =
        (execStep default (.running (relocSt k0 β n st))).2.1.erase := by
    intro o
    obtain ⟨a1, a2⟩ := hex o β n hne hv.1
    obtain ⟨b1, b2⟩ := hex default β n hne hv.1
    rw [relocCfg_running] at a1 a2 b1 b2
    exact ⟨a1.trans b1.symm, a2.trans b2.symm⟩
  have hcf' := hcf β n
  rw [relocCfg_running] at hcf'
  obtain ⟨h1, h2⟩ := Step.det_of_exec hcf' hind hs
  obtain ⟨b1, b2⟩ := hex default β n hne hv.1
  rw [relocCfg_running] at b1 b2
  exact ⟨h1.trans b1, β, n, Config.relocValid_of_geometryKept hgeo hv, h2.trans b2⟩

/-! ## Section 5b: `getelementptr` on Moved Pointers

Address arithmetic commutes with the move as long as no overflow check sees the absolute address:
with `inbounds`, a non-poison result keeps every intermediate pointer inside its object (where the
checks agree on every placement); without `nuw`/`nusw` nothing is checked. -/

def relocStepRes {α : Type} (objs : AssocMap AllocId MemoryObject) (k0 : AllocId) (β : AllocId → Nat) :
    PoisonOr Pointer × α → PoisonOr Pointer × α
  | (.value q, a) => (.value (relocPtr objs k0 β q), a)
  | (.poison, a) => (.poison, a)

set_option maxHeartbeats 2000000 in
theorem computePtrAddStep_reloc {k0 : AllocId} {β : AllocId → Nat} {n : Nat} {mem : MemoryState}
    {flags : GEPFlags} {id : AllocId} {mo : MemoryObject} {addr : BitVec 64} {idxW : Nat}
    (hidx : idxW = 64) {off : BitVec idxW} {acc : PoisonOr (BitVec idxW)}
    {nz : Bool} (hk : k0 ≤ id) (hget : mem.objects.get? id = some mo)
    (hβs : β id + mo.size < 2 ^ 64) (hbs : mo.baseAddr + mo.size < 2 ^ 64)
    (hfl : flags.inbounds = true ∨ (flags.nuw = false ∧ flags.nusw = false)) :
    computePtrAddStep (relocMem k0 β n mem) flags (relocPtr mem.objects k0 β ⟨.concrete id, 64, addr⟩) off acc nz =
      relocStepRes mem.objects k0 β (computePtrAddStep mem flags ⟨.concrete id, 64, addr⟩ off acc nz) := by
  subst hidx
  have hp' : ∀ a : BitVec 64, relocPtr mem.objects k0 β ⟨.concrete id, 64, a⟩ =
      ⟨.concrete id, 64, a - BitVec.ofNat 64 mo.baseAddr + BitVec.ofNat 64 (β id)⟩ := by
    intro a; simp [relocPtr, hk, hget]
  have hres : mem.resolveObject? ⟨.concrete id, 64, addr⟩ = some mo := by
    simp [MemoryState.resolveObject?, hget]
  have hres' : (relocMem k0 β n mem).resolveObject?
      ⟨.concrete id, 64, addr - BitVec.ofNat 64 mo.baseAddr + BitVec.ofNat 64 (β id)⟩ =
        some { mo with baseAddr := β id } := by
    simp only [MemoryState.resolveObject?, relocMem]; exact relocObjs_get? hk hget
  rw [hp']
  unfold computePtrAddStep
  simp only [Pointer.inObjectBounds, hres, hres', BitVec.truncate_eq_setWidth, BitVec.setWidth_eq]
  by_cases h0 : (off == 0) = true
  · have hin : ({ mo with baseAddr := β id }.inBounds
        (addr - BitVec.ofNat 64 mo.baseAddr + BitVec.ofNat 64 (β id)).toNat) =
        mo.inBounds addr.toNat := by
      have ha := addr.isLt
      simp only [MemoryObject.inBounds, BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_ofNat]
      apply Bool.eq_iff_iff.mpr
      simp only [Bool.and_eq_true, decide_eq_true_eq]
      omega
    rw [hin]
    simp only [h0, if_true]
    cases nz && flags.inbounds && !mo.inBounds addr.toNat <;> simp [relocStepRes, hp']
  simp only [h0, Bool.false_eq_true, if_false]
  -- arithmetic view
  have hb : mo.baseAddr < 2 ^ 64 := by omega
  have hB : β id < 2 ^ 64 := by omega
  have ha := addr.isLt
  have hf := off.isLt
  have hA : (addr - BitVec.ofNat 64 mo.baseAddr + BitVec.ofNat 64 (β id)).toNat =
      (addr.toNat + (2 ^ 64 - mo.baseAddr) + β id) % 2 ^ 64 := by
    simp only [BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hb,
      Nat.mod_eq_of_lt hB]
    omega
  have hhi : ∀ x : BitVec 64, BitVec.ofNat 64 ((x.toNat >>> 64 <<< 64) ||| x.toNat) = x := by
    intro x
    have := x.isLt
    simp [Nat.shiftRight_eq_div_pow, Nat.div_eq_of_lt this]
  have hhi2 : ∀ x y : BitVec 64, BitVec.ofNat 64 ((x.toNat >>> 64 <<< 64) ||| y.toNat) = y := by
    intro x y
    have := x.isLt
    simp [Nat.shiftRight_eq_div_pow, Nat.div_eq_of_lt this]
  simp only [hhi2]
  have hsum : (addr + off - BitVec.ofNat 64 mo.baseAddr + BitVec.ofNat 64 (β id)) =
      addr - BitVec.ofNat 64 mo.baseAddr + BitVec.ofNat 64 (β id) + off := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hb,
      Nat.mod_eq_of_lt hB]
    omega
  generalize hX : addr - BitVec.ofNat 64 mo.baseAddr + BitVec.ofNat 64 (β id) = X at hA hsum
  -- the original in-bounds test and its relocated counterpart agree
  have hIeq : ({ mo with baseAddr := β id }.inBounds X.toNat &&
      { mo with baseAddr := β id }.inBounds (X + off).toNat) =
      (mo.inBounds addr.toNat && mo.inBounds (addr + off).toNat) := by
    simp only [MemoryObject.inBounds, BitVec.toNat_add, hA]
    apply Bool.eq_iff_iff.mpr
    simp only [Bool.and_eq_true, decide_eq_true_eq]
    omega
  by_cases hI : (mo.inBounds addr.toNat && mo.inBounds (addr + off).toNat) = true
  · have hI' := hI
    simp only [MemoryObject.inBounds, Bool.and_eq_true, decide_eq_true_eq, BitVec.toNat_add] at hI'
    have hN : X.uaddOverflow off = addr.uaddOverflow off := by
      simp only [BitVec.uaddOverflow, hA]; apply Bool.eq_iff_iff.mpr; simp only [decide_eq_true_eq]
      omega
    have hS1 : decide (X + off < X) = decide (addr + off < addr) := by
      simp only [BitVec.lt_def, BitVec.toNat_add, hA]; apply Bool.eq_iff_iff.mpr
      simp only [decide_eq_true_eq]; omega
    have hS2 : decide (X < X + off) = decide (addr < addr + off) := by
      simp only [BitVec.lt_def, BitVec.toNat_add, hA]; apply Bool.eq_iff_iff.mpr
      simp only [decide_eq_true_eq]; omega
    rw [hN, hS1, hS2, hIeq, hI]
    obtain ⟨ib, nusw, nuw⟩ := flags
    simp only [apply_ite (relocStepRes mem.objects k0 β), GEPFlags.hasNUSW]
    rcases acc with ⟨_ | a⟩
    · cases ib <;> simp [relocStepRes]
    · cases hs : a.saddOverflow off <;> cases hu : a.uaddOverflow off <;> cases ib <;>
        cases nuw <;> cases nusw <;> simp [hs, hu, relocStepRes, hp', hsum]
  · -- out of bounds: with `inbounds` both are poison, without overflow flags nothing is checked
    have hI2 : (mo.inBounds addr.toNat && mo.inBounds (addr + off).toNat) = false := by simpa using hI
    rw [hIeq, hI2]
    obtain ⟨ib, nusw, nuw⟩ := flags
    simp only [apply_ite (relocStepRes mem.objects k0 β), GEPFlags.hasNUSW]
    cases ib
    · have ⟨h1, h2⟩ : nuw = false ∧ nusw = false := by simpa using hfl
      subst h1; subst h2
      rcases acc with ⟨_ | a⟩
      · simp [relocStepRes]
      · cases hs : a.saddOverflow off <;> simp [hs, relocStepRes, hp', hsum]
    · rcases acc with ⟨_ | a⟩ <;> simp [relocStepRes]


/-- A pointer option into object `id` (or poison). -/
def PtrInto (id : AllocId) : PoisonOr Pointer → Prop
  | .poison => True
  | .value p => ∃ a, p = ⟨.concrete id, 64, a⟩

def relocPO (objs : AssocMap AllocId MemoryObject) (k0 : AllocId) (β : AllocId → Nat) :
    PoisonOr Pointer → PoisonOr Pointer
  | .value p => .value (relocPtr objs k0 β p)
  | .poison => .poison

theorem computePtrAddStep_into {mem flags id a idxW} {off : BitVec idxW} {acc : PoisonOr (BitVec idxW)}
    {nz : Bool} : PtrInto id (computePtrAddStep mem flags ⟨.concrete id, 64, a⟩ off acc nz).1 := by
  unfold computePtrAddStep
  dsimp only
  cases hib : flags.inbounds
  · simp only [Bool.not_false, if_true]
    repeat' split
    all_goals first | trivial | exact ⟨_, rfl⟩
  · simp only [Bool.not_true, Bool.false_eq_true, if_false]
    cases hr : mem.resolveObject? ⟨.concrete id, 64, a⟩
    · simp only
      repeat' split
      all_goals first | trivial | exact ⟨_, rfl⟩
    · rename_i mo
      simp only
      by_cases hb : (mo.inBounds a.toNat && mo.inBounds
          (BitVec.ofNat 64 (a.toNat >>> idxW <<< idxW ||| (BitVec.truncate idxW a + off).toNat)).toNat) = true
      · simp only [hb, if_true]
        repeat' split
        all_goals first | trivial | exact ⟨_, rfl⟩
      · simp only [hb, Bool.false_eq_true, if_false]
        repeat' split
        all_goals first | trivial | exact ⟨_, rfl⟩

theorem computeScaledPtrAdd_reloc {k0 : AllocId} {β : AllocId → Nat} {n : Nat} {mem : MemoryState}
    {flags : GEPFlags} {id : AllocId} {mo : MemoryObject} {idxW : Nat} (hidx : idxW = 64)
    {po : PoisonOr Pointer} {io : PoisonOr (BitVec idxW)} {scale : Nat} {acc : PoisonOr (BitVec idxW)}
    {nz : Bool} (hpo : PtrInto id po) (hk : k0 ≤ id) (hget : mem.objects.get? id = some mo)
    (hβs : β id + mo.size < 2 ^ 64) (hbs : mo.baseAddr + mo.size < 2 ^ 64)
    (hfl : flags.inbounds = true ∨ (flags.nuw = false ∧ flags.nusw = false)) :
    computeScaledPtrAdd (relocMem k0 β n mem) flags (relocPO mem.objects k0 β po) io scale acc nz =
      relocStepRes mem.objects k0 β (computeScaledPtrAdd mem flags po io scale acc nz) ∧
    PtrInto id (computeScaledPtrAdd mem flags po io scale acc nz).1 := by
  rcases po with ⟨_ | p⟩
  · cases io <;> simp [computeScaledPtrAdd, relocPO, relocStepRes, PtrInto]
  · obtain ⟨a, rfl⟩ := hpo
    rcases io with ⟨_ | i⟩
    · simp [computeScaledPtrAdd, relocPO, relocStepRes, PtrInto]
    · simp only [relocPO, computeScaledPtrAdd]
      split
      · exact ⟨computePtrAddStep_reloc hidx hk hget hβs hbs hfl, computePtrAddStep_into⟩
      · split
        · exact ⟨computePtrAddStep_reloc hidx hk hget hβs hbs hfl, computePtrAddStep_into⟩
        · split
          · simp [relocStepRes, PtrInto]
          · split
            · simp [relocStepRes, PtrInto]
            · exact ⟨computePtrAddStep_reloc hidx hk hget hβs hbs hfl, computePtrAddStep_into⟩

def isScalarIdx : RegisterValue → Bool
  | .vector _ _ => false
  | _ => true

theorem stepIdxs_map {dl : DataLayout} {baseTy : LlvmType} {idxW : Nat}
    {AS1 AS2 : RegisterValue → Nat → RegisterValue → List (PoisonOr (BitVec idxW)) → Bool →
      Except ExecError (RegisterValue × List (PoisonOr (BitVec idxW)))}
    (R : RegisterValue → RegisterValue) (G : RegisterValue → Prop)
    (hAS : ∀ idx scale r acc nz, isScalarIdx idx = true → G r →
      AS2 idx scale (R r) acc nz = (AS1 idx scale r acc nz).map (fun p => (R p.1, p.2)) ∧
      ∀ r' acc', AS1 idx scale r acc nz = .ok (r', acc') → G r') :
    ∀ (idxs : List RegisterValue) isFirst cur acc curTy, G cur → (idxs.all isScalarIdx) = true →
      evalGEPValuesPure.stepIdxs dl baseTy idxW AS2 isFirst (R cur) acc curTy idxs =
        (evalGEPValuesPure.stepIdxs dl baseTy idxW AS1 isFirst cur acc curTy idxs).map R := by
  intro idxs
  induction idxs with
  | nil => intro _ _ _ _ _ _; simp [evalGEPValuesPure.stepIdxs, Except.map]
  | cons i rest ih =>
    intro isFirst cur acc curTy hG hall
    simp only [List.all_cons, Bool.and_eq_true] at hall
    -- one step through `AS`, then the rest
    have step : ∀ scale (idx : RegisterValue) nz curTy',
        isScalarIdx idx = true →
        (do let (r', a') ← AS2 idx scale (R cur) acc nz
            evalGEPValuesPure.stepIdxs dl baseTy idxW AS2 false r' a' curTy' rest) =
        (do let (r', a') ← AS1 idx scale cur acc nz
            evalGEPValuesPure.stepIdxs dl baseTy idxW AS1 false r' a' curTy' rest).map R := by
      intro scale idx nz curTy' hs
      obtain ⟨h1, h2⟩ := hAS idx scale cur acc nz hs hG
      rw [h1]
      cases h : AS1 idx scale cur acc nz with
      | error e => rfl
      | ok p =>
        obtain ⟨r', a'⟩ := p
        exact ih false r' a' curTy' (h2 r' a' h) hall.2
    unfold evalGEPValuesPure.stepIdxs
    cases isFirst
    · simp only [Bool.false_eq_true, if_false]
      split
      · rename_i packed fieldTys
        split
        · rfl
        · rename_i fi _
          split
          · rename_i byteOff fTy _ _
            apply step
            cases i <;> simp_all [isScalarIdx]
          · rfl
      · exact step _ _ _ _ hall.1
      · exact step _ _ _ _ hall.1
      · rfl
      · rfl
    · simp only [if_true]
      exact step _ _ _ _ hall.1

theorem relocV_ptr (objs : AssocMap AllocId MemoryObject) (k0 : AllocId) (β : AllocId → Nat)
    (as : Nat) (po : PoisonOr Pointer) :
    relocV objs k0 β (.ptr as po) = .ptr as (relocPO objs k0 β po) := by
  rcases po with ⟨_ | p⟩ <;> rfl

theorem relocStepRes_eq {α : Type} (objs : AssocMap AllocId MemoryObject) (k0 : AllocId)
    (β : AllocId → Nat) (x : PoisonOr Pointer × α) :
    relocStepRes objs k0 β x = (relocPO objs k0 β x.1, x.2) := by
  obtain ⟨⟨_ | p⟩, a⟩ := x <;> rfl

theorem evalGEPValuesPure_reloc {k0 : AllocId} {β : AllocId → Nat} {n : Nat} {mem : MemoryState}
    {dl : DataLayout} {flags : GEPFlags} {baseTy ptrTy : LlvmType} {as : Nat} {id : AllocId}
    {mo : MemoryObject} {addr : BitVec 64} {idxVals : List RegisterValue}
    (hidx : dl.getIndexSizeInBits (match ptrTy.scalarType with | .ptr a => a | _ => 0) = 64)
    (hk : k0 ≤ id) (hget : mem.objects.get? id = some mo)
    (hβs : β id + mo.size < 2 ^ 64) (hbs : mo.baseAddr + mo.size < 2 ^ 64)
    (hfl : flags.inbounds = true ∨ (flags.nuw = false ∧ flags.nusw = false))
    (hall : (idxVals.all isScalarIdx) = true) :
    evalGEPValuesPure dl (relocMem k0 β n mem) flags baseTy ptrTy
        (.ptr as (.value (relocPtr mem.objects k0 β ⟨.concrete id, 64, addr⟩))) idxVals =
      (evalGEPValuesPure dl mem flags baseTy ptrTy (.ptr as (.value ⟨.concrete id, 64, addr⟩)) idxVals).map
        (relocV mem.objects k0 β) := by
  unfold evalGEPValuesPure
  dsimp only
  have hb : (RegisterValue.ptr as (.value (relocPtr mem.objects k0 β ⟨.concrete id, 64, addr⟩))) =
      relocV mem.objects k0 β (.ptr as (.value ⟨.concrete id, 64, addr⟩)) := rfl
  rw [hb]
  apply stepIdxs_map (relocV mem.objects k0 β)
    (fun r => ∃ as' po, r = .ptr as' po ∧ PtrInto id po) _ idxVals true _ _ none
    ⟨as, _, rfl, (show PtrInto id (.value ⟨.concrete id, 64, addr⟩) from ⟨addr, rfl⟩)⟩ hall
  intro idx scale r acc nz hs hG
  obtain ⟨as', po, rfl, hpo⟩ := hG
  rw [relocV_ptr]
  cases idx with
  | vector _ _ => simp [isScalarIdx] at hs
  | _ =>
    simp only
    rw [(computeScaledPtrAdd_reloc hidx hpo hk hget hβs hbs hfl).1]
    simp only [relocStepRes_eq, Except.map, relocV_ptr]
    refine ⟨trivial, fun r' acc' h => ?_⟩
    simp only [Except.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨_, _, rfl, (computeScaledPtrAdd_reloc (n := n) hidx hpo hk hget hβs hbs hfl).2⟩


/-! ## Section 5c: Pointer Comparisons

Unsigned comparisons (and `eq`/`ne`) of two pointers into the same moved object, or of a moved
pointer with null, do not depend on the placement: the object keeps its size and never wraps, and
it is never at address 0. -/

def icmpPredUnsigned : ICmpPred → Bool
  | .eq | .ne | .ugt | .uge | .ult | .ule => true
  | _ => false

def cmpNat : ICmpPred → Nat → Nat → Bool
  | .eq, a, b => a == b
  | .ne, a, b => a != b
  | .ugt, a, b => decide (b < a)
  | .uge, a, b => decide (b ≤ a)
  | .ult, a, b => decide (a < b)
  | .ule, a, b => decide (a ≤ b)
  | _, _, _ => false

theorem evalICmpPred_unsigned {w : Nat} {pred : ICmpPred} (hp : icmpPredUnsigned pred = true)
    (x y : BitVec w) : evalICmpPred pred x y = cmpNat pred x.toNat y.toNat := by
  have hbeq : (x == y) = (x.toNat == y.toNat) := by
    apply Bool.eq_iff_iff.mpr; simp [BitVec.toNat_eq]
  cases pred <;> simp_all [icmpPredUnsigned, evalICmpPred, cmpNat, BitVec.lt_def, BitVec.le_def, bne]

/-- A pointer into a moved object, within its bounds. -/
def inMovedObj (k0 : AllocId) (objs : AssocMap AllocId MemoryObject) : Provenance → BitVec 64 → Bool
  | .concrete id, a =>
    decide (k0 ≤ id) &&
    match objs.get? id with
    | some mo => decide (1 ≤ mo.baseAddr ∧ mo.baseAddr ≤ a.toNat ∧ a.toNat ≤ mo.baseAddr + mo.size ∧
        mo.baseAddr + mo.size < 2 ^ 64)
    | none => false
  | _, _ => false

/-- The null address of an unmoved provenance. -/
def fixedNull (k0 : AllocId) : Provenance → BitVec 64 → Bool
  | .concrete id, a => decide (id < k0) && decide (a = 0)
  | _, a => decide (a = 0)

def sameProv : Provenance → Provenance → Bool
  | .concrete i, .concrete j => decide (i = j)
  | _, _ => false

/-- An `icmp` of two pointers that no placement can change. -/
def icmpSafe (k0 : AllocId) (dl : DataLayout) (objs : AssocMap AllocId MemoryObject)
    (pred : ICmpPred) (v1 v2 : RegisterValue) : Bool :=
  icmpPredUnsigned pred &&
  match v1, v2 with
  | .ptr as1 (.value ⟨p1, 64, a⟩), .ptr _ (.value ⟨p2, 64, b⟩) =>
    decide (dl.getIndexSizeInBits as1 = 64) &&
    ((inMovedObj k0 objs p1 a && inMovedObj k0 objs p2 b && sameProv p1 p2) ||
     (inMovedObj k0 objs p1 a && fixedNull k0 p2 b) ||
     (fixedNull k0 p1 a && inMovedObj k0 objs p2 b))
  | _, _ => false

theorem relocPtr_moved {k0 : AllocId} {objs : AssocMap AllocId MemoryObject} {β : AllocId → Nat}
    {p : Provenance} {a : BitVec 64} (h : inMovedObj k0 objs p a = true) :
    ∃ id mo, p = .concrete id ∧ k0 ≤ id ∧ objs.get? id = some mo ∧ 1 ≤ mo.baseAddr ∧
      mo.baseAddr ≤ a.toNat ∧ a.toNat ≤ mo.baseAddr + mo.size ∧ mo.baseAddr + mo.size < 2 ^ 64 ∧
      relocPtr objs k0 β ⟨p, 64, a⟩ = ⟨p, 64, a - BitVec.ofNat 64 mo.baseAddr + BitVec.ofNat 64 (β id)⟩ := by
  cases p with
  | concrete id =>
    simp only [inMovedObj, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨hk, h2⟩ := h
    cases hg : objs.get? id with
    | none => simp [hg] at h2
    | some mo =>
      simp only [hg, decide_eq_true_eq] at h2
      exact ⟨id, mo, rfl, hk, hg, h2.1, h2.2.1, h2.2.2.1, h2.2.2.2, by simp [relocPtr, hk, hg]⟩
  | _ => simp [inMovedObj] at h

theorem relocPtr_fixed {k0 : AllocId} {objs : AssocMap AllocId MemoryObject} {β : AllocId → Nat}
    {p : Provenance} {a : BitVec 64} (h : fixedNull k0 p a = true) :
    a = 0 ∧ relocPtr objs k0 β ⟨p, 64, a⟩ = ⟨p, 64, a⟩ := by
  cases p with
  | concrete id =>
    simp only [fixedNull, Bool.and_eq_true, decide_eq_true_eq] at h
    exact ⟨h.2, by simp [relocPtr, Nat.not_le.mpr h.1]⟩
  | _ =>
    simp only [fixedNull, decide_eq_true_eq] at h
    exact ⟨h, rfl⟩

theorem cmpNat_shift {pred : ICmpPred} (hp : icmpPredUnsigned pred = true) {a b a' b' : Nat}
    (h : (a = b ↔ a' = b') ∧ (a < b ↔ a' < b') ∧ (b < a ↔ b' < a')) :
    cmpNat pred a' b' = cmpNat pred a b := by
  obtain ⟨h1, h2, h3⟩ := h
  cases pred <;> simp only [icmpPredUnsigned, Bool.false_eq_true] at hp <;>
    simp only [cmpNat] <;> apply Bool.eq_iff_iff.mpr <;>
    simp only [beq_iff_eq, bne_iff_ne, ne_eq, decide_eq_true_eq] <;> omega

theorem evalICmp_ptr_toNat {dl : DataLayout} {pred : ICmpPred} (hp : icmpPredUnsigned pred = true)
    {as1 as2 : Nat} {p1 p2 : Provenance} {a b : BitVec 64}
    (hidx : dl.getIndexSizeInBits as1 = 64) :
    evalICmpScalarPure dl false pred (.ptr as1 (.value ⟨p1, 64, a⟩)) (.ptr as2 (.value ⟨p2, 64, b⟩)) =
      .ok (.bv 1 (.value (BitVec.ofBool (cmpNat pred a.toNat b.toNat)))) := by
  have : evalICmpScalarPure dl false pred (.ptr as1 (.value ⟨p1, 64, a⟩)) (.ptr as2 (.value ⟨p2, 64, b⟩)) =
      .ok (.bv 1 (.value (BitVec.ofBool (evalICmpPred pred (a.truncate (dl.getIndexSizeInBits as1))
        (b.truncate (dl.getIndexSizeInBits as1)))))) := rfl
  rw [this, evalICmpPred_unsigned hp]
  simp only [BitVec.truncate_eq_setWidth, BitVec.toNat_setWidth, hidx, Nat.mod_eq_of_lt a.isLt,
    Nat.mod_eq_of_lt b.isLt]

theorem evalICmp_reloc {k0 : AllocId} {β : AllocId → Nat} {dl : DataLayout}
    {objs : AssocMap AllocId MemoryObject} {pred : ICmpPred} {v1 v2 : RegisterValue}
    (h : icmpSafe k0 dl objs pred v1 v2 = true)
    (hv : ∀ id mo, objs.get? id = some mo → k0 ≤ id → 1 ≤ β id ∧ β id + mo.size < 2 ^ 64) :
    evalICmpScalarPure dl false pred (relocV objs k0 β v1) (relocV objs k0 β v2) =
      evalICmpScalarPure dl false pred v1 v2 := by
  unfold icmpSafe at h
  simp only [Bool.and_eq_true] at h
  obtain ⟨hp, h⟩ := h
  split at h
  · rename_i as1 p1 a as2 p2 b
    simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.or_eq_true] at h
    obtain ⟨hidx, h⟩ := h
    simp only [relocV]
    -- the toNat of a moved address
    have mv : ∀ {p a}, inMovedObj k0 objs p a = true → ∃ (A : Nat),
        relocPtr objs k0 β ⟨p, 64, a⟩ = ⟨p, 64, BitVec.ofNat 64 A⟩ ∧ 1 ≤ A ∧ A < 2 ^ 64 ∧
        ∃ id mo, p = .concrete id ∧ objs.get? id = some mo ∧ 1 ≤ mo.baseAddr ∧ mo.baseAddr ≤ a.toNat ∧
          A = β id + (a.toNat - mo.baseAddr) ∧ β id + mo.size < 2 ^ 64 ∧
          a.toNat ≤ mo.baseAddr + mo.size := by
      intro p a hm
      obtain ⟨id, mo, rfl, hk, hg, h0, h1, h2, h3, hr⟩ := relocPtr_moved (β := β) hm
      obtain ⟨hβ1, hβ2⟩ := hv id mo hg hk
      refine ⟨β id + (a.toNat - mo.baseAddr), ?_, by omega, by omega, id, mo, rfl, hg, h0, h1, rfl, hβ2, h2⟩
      rw [hr]
      congr 1
      apply BitVec.eq_of_toNat_eq
      have hb : mo.baseAddr < 2 ^ 64 := by omega
      have hB : β id < 2 ^ 64 := by omega
      simp only [BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hb,
        Nat.mod_eq_of_lt hB]
      omega
    have z : (0#64).toNat = 0 := rfl
    rcases h with (⟨⟨h1, h2⟩, h3⟩ | ⟨h1, h2⟩) | ⟨h1, h2⟩
    · obtain ⟨A, hA, -, hAl, id, mo, rfl, hg, -, ha0, rfl, hβ, ha1⟩ := mv h1
      obtain ⟨B, hB, -, hBl, id', mo', rfl, hg', -, hb0, rfl, -, hb1⟩ := mv h2
      simp only [sameProv, decide_eq_true_eq] at h3
      subst h3
      rw [hg] at hg'; cases hg'
      rw [hA, hB, evalICmp_ptr_toNat hp hidx]; erw [evalICmp_ptr_toNat hp hidx]
      congr 3
      rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hAl, Nat.mod_eq_of_lt hBl]
      congr 1; exact cmpNat_shift hp ⟨by omega, by omega, by omega⟩
    · obtain ⟨A, hA, hA1, hAl, id, mo, rfl, hg, hb1, ha0, rfl, hβ, ha1⟩ := mv h1
      obtain ⟨hb0, hB⟩ := relocPtr_fixed (objs := objs) (β := β) h2
      rw [hA, hB, evalICmp_ptr_toNat hp hidx]; erw [evalICmp_ptr_toNat hp hidx]
      congr 3
      subst hb0
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hAl, show (0 : BitVec 64).toNat = 0 from rfl]
      congr 1; exact cmpNat_shift hp ⟨by omega, by omega, by omega⟩
    · obtain ⟨hb0, hB⟩ := relocPtr_fixed (objs := objs) (β := β) h1
      obtain ⟨A, hA, hA1, hAl, id, mo, rfl, hg, hb1, ha0, rfl, hβ, ha1⟩ := mv h2
      rw [hA, hB, evalICmp_ptr_toNat hp hidx]; erw [evalICmp_ptr_toNat hp hidx]
      congr 3
      subst hb0
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hAl, show (0 : BitVec 64).toNat = 0 from rfl]
      congr 1; exact cmpNat_shift hp ⟨by omega, by omega, by omega⟩
  · cases h


/-- `eq`/`ne` of pointers into two different objects (moved or not): never equal on any placement
if both are strictly inside their objects or both one past their ends (disjoint objects can share
neither an inner address nor an end). -/
def icmpCross (dl : DataLayout) (objs : AssocMap AllocId MemoryObject) (pred : ICmpPred)
    (v1 v2 : RegisterValue) : Bool :=
  (pred == .eq || pred == .ne) &&
  match v1, v2 with
  | .ptr as1 (.value ⟨.concrete i, 64, a⟩), .ptr _ (.value ⟨.concrete j, 64, b⟩) =>
    decide (dl.getIndexSizeInBits as1 = 64) && decide (i ≠ j) &&
    match objs.get? i, objs.get? j with
    | some mi, some mj =>
      decide (mi.baseAddr ≤ a.toNat ∧ a.toNat ≤ mi.baseAddr + mi.size ∧ mi.baseAddr + mi.size < 2 ^ 64 ∧
        mj.baseAddr ≤ b.toNat ∧ b.toNat ≤ mj.baseAddr + mj.size ∧ mj.baseAddr + mj.size < 2 ^ 64 ∧
        (mi.baseAddr + max 1 mi.size ≤ mj.baseAddr ∨ mj.baseAddr + max 1 mj.size ≤ mi.baseAddr) ∧
        ((a.toNat - mi.baseAddr < max 1 mi.size ∧ b.toNat - mj.baseAddr < max 1 mj.size) ∨
         (a.toNat - mi.baseAddr = mi.size ∧ b.toNat - mj.baseAddr = mj.size ∧ 1 ≤ mi.size ∧ 1 ≤ mj.size)))
    | _, _ => false
  | _, _ => false

/-- A pointer into an object of the table, moved or not, is at the object's new base plus its
offset. -/
theorem relocPtr_newBase {k0 : AllocId} {β : AllocId → Nat} {objs : AssocMap AllocId MemoryObject}
    {i : AllocId} {mi : MemoryObject} {a : BitVec 64} (hg : objs.get? i = some mi)
    (h1 : mi.baseAddr ≤ a.toNat) (h2 : newBase k0 β i mi + (a.toNat - mi.baseAddr) < 2 ^ 64)
    (h3 : mi.baseAddr < 2 ^ 64) (h4 : newBase k0 β i mi < 2 ^ 64) :
    relocPtr objs k0 β ⟨.concrete i, 64, a⟩ =
      ⟨.concrete i, 64, BitVec.ofNat 64 (newBase k0 β i mi + (a.toNat - mi.baseAddr))⟩ := by
  simp only [relocPtr]
  by_cases hk : k0 ≤ i
  · simp only [hk, if_true, hg]
    congr 1
    apply BitVec.eq_of_toNat_eq
    simp only [newBase, if_pos hk] at h2 h4 ⊢
    simp only [BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_ofNat, Nat.mod_eq_of_lt h3,
      Nat.mod_eq_of_lt h4, Nat.mod_eq_of_lt h2]
    omega
  · simp only [hk, if_false]
    congr 1
    apply BitVec.eq_of_toNat_eq
    simp only [newBase, if_neg hk] at h2 ⊢
    simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt h2]
    omega

theorem evalICmp_reloc_cross {k0 : AllocId} {β : AllocId → Nat} {dl : DataLayout}
    {objs : AssocMap AllocId MemoryObject} {pred : ICmpPred} {v1 v2 : RegisterValue}
    (h : icmpCross dl objs pred v1 v2 = true) (hd : RelocDisj k0 β objs)
    (hv : ∀ id mo, objs.get? id = some mo → k0 ≤ id → 1 ≤ β id ∧ β id + mo.size < 2 ^ 64) :
    evalICmpScalarPure dl false pred (relocV objs k0 β v1) (relocV objs k0 β v2) =
      evalICmpScalarPure dl false pred v1 v2 := by
  unfold icmpCross at h
  simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at h
  obtain ⟨hp, h⟩ := h
  have hpu : icmpPredUnsigned pred = true := by rcases hp with rfl | rfl <;> rfl
  split at h
  · rename_i as1 i a as2 j b
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨hidx, hij⟩, h⟩ := h
    split at h
    · rename_i mi mj hgi hgj
      simp only [decide_eq_true_eq] at h
      obtain ⟨ha1, ha2, ha3, hb1, hb2, hb3, hdis, hpos⟩ := h
      -- the new bases fit
      have nb : ∀ id mo, objs.get? id = some mo → mo.baseAddr + mo.size < 2 ^ 64 →
          newBase k0 β id mo + mo.size < 2 ^ 64 := by
        intro id mo hg hs
        simp only [newBase]; split
        · exact (hv id mo hg (by assumption)).2
        · exact hs
      have ni := nb i mi hgi ha3
      have nj := nb j mj hgj hb3
      simp only [relocV]
      rw [relocPtr_newBase hgi ha1 (by omega) (by omega) (by omega),
        relocPtr_newBase hgj hb1 (by omega) (by omega) (by omega),
        evalICmp_ptr_toNat hpu hidx]
      erw [evalICmp_ptr_toNat hpu hidx]
      have hlt1 : newBase k0 β i mi + (a.toNat - mi.baseAddr) < 2 ^ 64 := by omega
      have hlt2 : newBase k0 β j mj + (b.toNat - mj.baseAddr) < 2 ^ 64 := by omega
      rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt1, Nat.mod_eq_of_lt hlt2]
      have hdn := hd i j mi mj hgi hgj hij
      -- neither the original nor the relocated addresses coincide
      have hne' : newBase k0 β i mi + (a.toNat - mi.baseAddr) ≠ newBase k0 β j mj + (b.toNat - mj.baseAddr) := by
        omega
      have hne : a.toNat ≠ b.toNat := by omega
      have e1 : (newBase k0 β i mi + (a.toNat - mi.baseAddr) == newBase k0 β j mj + (b.toNat - mj.baseAddr)) = false :=
        beq_false_of_ne hne'
      have e2 : (a.toNat == b.toNat) = false := beq_false_of_ne hne
      rcases hp with rfl | rfl <;> simp only [cmpNat, bne, e1, e2]
    · cases h
  · cases h

/-- The offset of `a` from `base`, modulo `2^64`. -/
def offMod (a : BitVec 64) (base : Nat) : Nat := (a.toNat + (2 ^ 64 - base)) % 2 ^ 64

/-- `eq`/`ne` of pointers into two different objects at any offsets: their relocated addresses
`Ni + Da` and `Nj + Db` (mod `2^64`) coincide only if `Nj - Ni ≡ Da - Db`, which no disjoint
placement inside the address space allows unless one of the two candidate differences is feasible. -/
def icmpFar (dl : DataLayout) (objs : AssocMap AllocId MemoryObject) (pred : ICmpPred)
    (v1 v2 : RegisterValue) : Bool :=
  (pred == .eq || pred == .ne) &&
  match v1, v2 with
  | .ptr as1 (.value ⟨.concrete i, 64, a⟩), .ptr _ (.value ⟨.concrete j, 64, b⟩) =>
    decide (dl.getIndexSizeInBits as1 = 64) && decide (i ≠ j) && decide (a ≠ b) &&
    match objs.get? i, objs.get? j with
    | some mi, some mj =>
      let r := (offMod a mi.baseAddr + (2 ^ 64 - offMod b mj.baseAddr)) % 2 ^ 64
      decide (1 ≤ mi.baseAddr ∧ mi.baseAddr + max 1 mi.size < 2 ^ 64 ∧
        1 ≤ mj.baseAddr ∧ mj.baseAddr + max 1 mj.size < 2 ^ 64 ∧
        ¬ (max 1 mi.size ≤ r ∧ 1 + r + max 1 mj.size < 2 ^ 64) ∧
        ¬ (max 1 mj.size + r ≤ 2 ^ 64 ∧ 1 + (2 ^ 64 - r) + max 1 mi.size < 2 ^ 64))
    | _, _ => false
  | _, _ => false

theorem relocPtr_offMod {k0 : AllocId} {β : AllocId → Nat} {objs : AssocMap AllocId MemoryObject}
    {i : AllocId} {mi : MemoryObject} {a : BitVec 64} (hg : objs.get? i = some mi)
    (h3 : mi.baseAddr < 2 ^ 64) (h4 : newBase k0 β i mi < 2 ^ 64) :
    (relocPtr objs k0 β ⟨.concrete i, 64, a⟩).addr.toNat =
      (newBase k0 β i mi + offMod a mi.baseAddr) % 2 ^ 64 ∧
    (relocPtr objs k0 β ⟨.concrete i, 64, a⟩).prov = .concrete i ∧
    (relocPtr objs k0 β ⟨.concrete i, 64, a⟩).addrWidth = 64 := by
  have ha := a.isLt
  by_cases hk : k0 ≤ i
  · have hp : relocPtr objs k0 β ⟨.concrete i, 64, a⟩ =
        ⟨.concrete i, 64, a - BitVec.ofNat 64 mi.baseAddr + BitVec.ofNat 64 (β i)⟩ := by
      simp [relocPtr, hk, hg]
    rw [hp]
    simp only [newBase, if_pos hk] at h4 ⊢
    refine ⟨?_, by simp, by simp⟩
    simp only [BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_ofNat, Nat.mod_eq_of_lt h3,
      Nat.mod_eq_of_lt h4, offMod]
    omega
  · have hp : relocPtr objs k0 β ⟨.concrete i, 64, a⟩ = ⟨.concrete i, 64, a⟩ := by
      simp [relocPtr, hk]
    rw [hp]
    simp only [newBase, if_neg hk]
    refine ⟨?_, by simp, by simp⟩
    simp only [offMod]
    omega

theorem evalICmp_reloc_far {k0 : AllocId} {β : AllocId → Nat} {dl : DataLayout}
    {objs : AssocMap AllocId MemoryObject} {pred : ICmpPred} {v1 v2 : RegisterValue}
    (h : icmpFar dl objs pred v1 v2 = true) (hd : RelocDisj k0 β objs)
    (hv : ∀ id mo, objs.get? id = some mo → k0 ≤ id → 1 ≤ β id ∧ β id + max 1 mo.size < 2 ^ 64) :
    evalICmpScalarPure dl false pred (relocV objs k0 β v1) (relocV objs k0 β v2) =
      evalICmpScalarPure dl false pred v1 v2 := by
  unfold icmpFar at h
  simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at h
  obtain ⟨hp, h⟩ := h
  have hpu : icmpPredUnsigned pred = true := by rcases hp with rfl | rfl <;> rfl
  split at h
  · rename_i as1 i a as2 j b
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨⟨hidx, hij⟩, hab⟩, h⟩ := h
    split at h
    · rename_i mi mj hgi hgj
      simp only [decide_eq_true_eq] at h
      obtain ⟨hi1, hi2, hj1, hj2, hn1, hn2⟩ := h
      -- the new bases are valid placements
      have nb : ∀ id mo, objs.get? id = some mo → 1 ≤ mo.baseAddr → mo.baseAddr + max 1 mo.size < 2 ^ 64 →
          1 ≤ newBase k0 β id mo ∧ newBase k0 β id mo + max 1 mo.size < 2 ^ 64 := by
        intro id mo hg h1 h2
        simp only [newBase]; split
        · exact hv id mo hg (by assumption)
        · exact ⟨h1, h2⟩
      obtain ⟨ni1, ni2⟩ := nb i mi hgi hi1 hi2
      obtain ⟨nj1, nj2⟩ := nb j mj hgj hj1 hj2
      have hdn := hd i j mi mj hgi hgj hij
      have mi1 : mi.baseAddr < 2 ^ 64 := Nat.lt_of_le_of_lt (Nat.le_add_right _ _) hi2
      have mj1 : mj.baseAddr < 2 ^ 64 := Nat.lt_of_le_of_lt (Nat.le_add_right _ _) hj2
      have ni3 : newBase k0 β i mi < 2 ^ 64 := Nat.lt_of_le_of_lt (Nat.le_add_right _ _) ni2
      have nj3 : newBase k0 β j mj < 2 ^ 64 := Nat.lt_of_le_of_lt (Nat.le_add_right _ _) nj2
      obtain ⟨ra, rpa, rwa⟩ := relocPtr_offMod (β := β) (a := a) hgi mi1 ni3
      obtain ⟨rb, rpb, rwb⟩ := relocPtr_offMod (β := β) (a := b) hgj mj1 nj3
      simp only [relocV]
      have eta : ∀ (q : Pointer) (x : Nat) (i : AllocId), q.addr.toNat = x → q.prov = .concrete i →
          q.addrWidth = 64 → x < 2 ^ 64 → q = ⟨.concrete i, 64, BitVec.ofNat 64 x⟩ := by
        intro q x i h1 h2 h3 h4
        obtain ⟨qp, qw, qa⟩ := q
        simp only at h1 h2 h3
        subst h2 h3
        congr 1
        apply BitVec.eq_of_toNat_eq
        rw [h1, BitVec.toNat_ofNat, Nat.mod_eq_of_lt h4]
      rw [eta _ _ _ ra rpa rwa (Nat.mod_lt _ (by decide)), eta _ _ _ rb rpb rwb (Nat.mod_lt _ (by decide)),
        evalICmp_ptr_toNat hpu hidx]
      erw [evalICmp_ptr_toNat hpu hidx]
      rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_mod, Nat.mod_mod]
      have hda : offMod a mi.baseAddr < 2 ^ 64 := Nat.mod_lt _ (by decide)
      have hdb : offMod b mj.baseAddr < 2 ^ 64 := Nat.mod_lt _ (by decide)
      have hne' : (newBase k0 β i mi + offMod a mi.baseAddr) % 2 ^ 64 ≠
          (newBase k0 β j mj + offMod b mj.baseAddr) % 2 ^ 64 := by
        intro heq
        have hsi : 1 ≤ max 1 mi.size := Nat.le_max_left _ _
        have hsj : 1 ≤ max 1 mj.size := Nat.le_max_left _ _
        generalize offMod a mi.baseAddr = Da at heq hda hn1 hn2
        generalize offMod b mj.baseAddr = Db at heq hdb hn1 hn2
        generalize newBase k0 β i mi = Ni at heq ni1 ni2 hdn
        generalize newBase k0 β j mj = Nj at heq nj1 nj2 hdn
        generalize max 1 mi.size = Si at ni2 hdn hn1 hn2 hsi
        generalize max 1 mj.size = Sj at nj2 hdn hn1 hn2 hsj
        omega
      have hne : a.toNat ≠ b.toNat := fun h => hab (BitVec.eq_of_toNat_eq h)
      have e1 := beq_false_of_ne hne'
      have e2 : (a.toNat == b.toNat) = false := beq_false_of_ne hne
      rcases hp with rfl | rfl <;> simp only [cmpNat, bne, e1, e2]
    · cases h
  · cases h
end LeanNanoLlvm.Refinement
