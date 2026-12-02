import LeanNanoLlvm.Refinement.Refutation.Reloc.Memory

/-! # Relocation: Certificates by Reflection -/

namespace LeanNanoLlvm.Refinement

open LeanNanoLlvm AST Semantics

/-! ## Section 6: Certificates by Reflection

Each step kind has a checker, evaluated by the kernel on the interpreter's (concrete)
configuration, and a lemma turning a successful check into a `RelocStep`. A certificate is then a
chain of these lemmas applied to `Eq.refl` proofs. -/

/-- The `alloca` step is certifiable by `RelocStep.alloca`. -/
def allocaCheck (k0 : AllocId) (c : Config) : Bool :=
  match c with
  | .running st =>
    match st.frames with
    | frame :: _ =>
      match frame.remainingCode with
      | (.id rid, .alloca allocTy none align? as) :: _ =>
        match st.memory.allocate st.dataLayout st.config (st.dataLayout.typeAllocSize allocTy * 1)
            (align?.getD (st.dataLayout.typePrefAlign allocTy)) rid.toString as
            (allocaInitKind frame.defn (.id rid)) .stack false with
        | .ok _ =>
          decide (k0 ≤ st.memory.nextAllocId) &&
          (st.memory.objects.entries.all fun e => decide (e.1 < st.memory.nextAllocId)) &&
          framesPtrIdsBelow st.memory.nextAllocId st.frames &&
          histPtrIdsBelow st.memory.nextAllocId st.extHistory &&
          decide (placementNeed st.memory.objects (st.dataLayout.typeAllocSize allocTy * 1)
            (align?.getD (st.dataLayout.typePrefAlign allocTy)) <
              1 <<< st.dataLayout.getAddressSizeInBits as)
        | .error _ => false
      | _ => false
    | [] => false
  | _ => false

theorem RelocStep.alloca_of_check {k0 : AllocId} {c : Config} (h : allocaCheck k0 c = true) :
    RelocStep k0 c (succCfg c) := by
  unfold allocaCheck at h
  split at h
  · rename_i st
    split at h
    · rename_i frame callers hfr
      split at h
      · rename_i rid allocTy align? as rest hcode
        split at h
        · rename_i r halloc
          obtain ⟨obj, mem'⟩ := r
          simp only [Bool.and_eq_true, decide_eq_true_eq] at h
          have hsucc : succCfg (.running st) = finishRegInstr st frame callers rest (.id rid)
              (.ptr as (.value (MemoryState.derivePointer st.dataLayout obj))) mem'
              (obj.allocId :: frame.frameAllocas) := by
            simp only [succCfg, execStep, hfr, hcode]
            unfold execInstr
            simp only [halloc]
          exact RelocStep.alloca hfr hcode halloc hsucc (fun _ => rfl) (fun _ _ h => by cases h)
            h.1.1.1.1 h.1.1.1.2 h.1.1.2 h.1.2 h.2
        · cases h
      · cases h
    · cases h
  · cases h

/-- A choice-free expression evaluates (relationally) to what the interpreter computes. -/
theorem EvalExp.eq_of_exec {dl cfg regs mem ty e r} {v : RegisterValue} {m : MemoryState}
    {o : OracleState} (hev : EvalExp dl cfg regs mem ty e r) (hcf : e.choiceFree = true)
    (hx : execExp dl cfg regs mem ty e o = .ok (v, m, o)) : r = .ok (v, m) := by
  have := hev.exec_agrees hcf o
  rcases r with err | ⟨v', m'⟩
  · obtain ⟨e', h1, _⟩ := this; rw [hx] at h1; cases h1
  · simp only [ResAgrees] at this
    rw [hx] at this
    simp only [Except.ok.injEq, Prod.mk.injEq] at this
    rw [this.1, this.2.1]

/-- The `alloca` step with a count operand (a choice-free expression, typically a register or a
constant, that leaves memory unchanged: `allocaCnt0`, `allocaCntR`). -/
def allocaNCheck (k0 : AllocId) (c : Config) : Bool :=
  match c with
  | .running st =>
    match st.frames with
    | frame :: _ =>
      match frame.remainingCode with
      | (.id rid, .alloca allocTy (some (nTy, nExp)) align? as) :: _ =>
        match execExp st.dataLayout st.config frame.registers st.memory nTy nExp default with
        | .ok (.bv _ (.value bv), _, _) =>
          match st.memory.allocate st.dataLayout st.config (st.dataLayout.typeAllocSize allocTy * bv.toNat)
              (align?.getD (st.dataLayout.typePrefAlign allocTy)) rid.toString as
              (allocaInitKind frame.defn (.id rid)) .stack false with
          | .ok _ =>
            nExp.choiceFree &&
            decide (k0 ≤ st.memory.nextAllocId) &&
            (st.memory.objects.entries.all fun e => decide (e.1 < st.memory.nextAllocId)) &&
            framesPtrIdsBelow st.memory.nextAllocId st.frames &&
            histPtrIdsBelow st.memory.nextAllocId st.extHistory &&
            decide (placementNeed st.memory.objects (st.dataLayout.typeAllocSize allocTy * bv.toNat)
              (align?.getD (st.dataLayout.typePrefAlign allocTy)) <
                1 <<< st.dataLayout.getAddressSizeInBits as)
          | .error _ => false
        | _ => false
      | _ => false
    | [] => false
  | _ => false

/-- The interpreter's count evaluation, and the same with the memory it should leave. -/
def allocaCnt0 (c : Config) : Except ExecError (RegisterValue × MemoryState × OracleState) :=
  match c with
  | .running st =>
    match st.frames with
    | frame :: _ =>
      match frame.remainingCode with
      | (_, .alloca _ (some (nTy, nExp)) _ _) :: _ =>
        execExp st.dataLayout st.config frame.registers st.memory nTy nExp default
      | _ => .error (.staticError "")
    | [] => .error (.staticError "")
  | _ => .error (.staticError "")

def allocaCnt0E (c : Config) : Except ExecError (RegisterValue × MemoryState × OracleState) :=
  match c with
  | .running st =>
    match allocaCnt0 c with
    | .ok (v, _, _) => .ok (v, st.memory, default)
    | .error e => .error e
  | _ => .error (.staticError "")

/-- The count evaluation on a relocation, and what it should be. -/
def allocaCntR (k0 : AllocId) (β : AllocId → Nat) (n : Nat) (o : OracleState) (c : Config) :
    Except ExecError (RegisterValue × MemoryState × OracleState) :=
  match c with
  | .running st =>
    match st.frames with
    | frame :: _ =>
      match frame.remainingCode with
      | (_, .alloca _ (some (nTy, nExp)) _ _) :: _ =>
        execExp st.dataLayout st.config (relocFrame st.memory.objects k0 β frame).registers
          (relocMem k0 β n st.memory) nTy nExp o
      | _ => .error (.staticError "")
    | [] => .error (.staticError "")
  | _ => .error (.staticError "")

def allocaCntRE (k0 : AllocId) (β : AllocId → Nat) (n : Nat) (o : OracleState) (c : Config) :
    Except ExecError (RegisterValue × MemoryState × OracleState) :=
  match c with
  | .running st =>
    match allocaCnt0 c with
    | .ok (v, _, _) => .ok (v, relocMem k0 β n st.memory, o)
    | .error e => .error e
  | _ => .error (.staticError "")

theorem RelocStep.allocaN_of_check {k0 : AllocId} {c : Config} (h : allocaNCheck k0 c = true)
    (h0 : allocaCnt0 c = allocaCnt0E c)
    (hR : ∀ o β n, allocaCntR k0 β n o c = allocaCntRE k0 β n o c) :
    RelocStep k0 c (succCfg c) := by
  unfold allocaNCheck at h
  split at h
  · rename_i st
    split at h
    · rename_i frame callers hfr
      split at h
      · rename_i rid allocTy nTy nExp align? as rest hcode
        split at h
        · rename_i w bv m1v o1v hcnt
          split at h
          · rename_i r halloc
            obtain ⟨obj, mem'⟩ := r
            simp only [Bool.and_eq_true, decide_eq_true_eq] at h
            obtain ⟨⟨⟨⟨⟨hcf, hk0⟩, hids⟩, hfresh⟩, hhist⟩, hneed⟩ := h
            have hc0 : execExp st.dataLayout st.config frame.registers st.memory nTy nExp default =
                .ok (.bv w (.value bv), st.memory, default) := by
              have := h0
              simp only [allocaCnt0E, allocaCnt0, hfr, hcode, hcnt] at this
              rw [hcnt]; exact this
            have hsucc : succCfg (.running st) = finishRegInstr st frame callers rest (.id rid)
                (.ptr as (.value (MemoryState.derivePointer st.dataLayout obj))) mem'
                (obj.allocId :: frame.frameAllocas) := by
              simp only [succCfg, execStep, hfr, hcode]
              unfold execInstr
              simp only [hc0, halloc]
            refine RelocStep.alloca hfr hcode halloc hsucc (fun h => by cases h) ?_ hk0 hids hfresh hhist
              hneed
            intro nTy' nExp' heq
            simp only [Option.some.injEq, Prod.mk.injEq] at heq
            obtain ⟨rfl, rfl⟩ := heq
            refine ⟨w, bv, rfl, fun β n r hev => ?_⟩
            have hx := hR default β n
            simp only [allocaCntR, allocaCntRE, allocaCnt0, hfr, hcode, hcnt] at hx
            exact EvalExp.eq_of_exec hev hcf hx
          · cases h
        · cases h
      · cases h
    · cases h
  · cases h

/-- The `load` step through a local pointer into a moved object (`RelocStep.of_access`). -/
def loadCheck (k0 : AllocId) (c : Config) : Bool :=
  match c with
  | .running st =>
    match st.frames with
    | frame :: _ =>
      match frame.remainingCode with
      | (_, .load ty _ (.identifier (.local_id x)) align? _ _ _) :: _ =>
        match frame.registers.get? (.local_id x) with
        | some (.ptr _ (.value p)) =>
          match p.prov with
          | .concrete id =>
            match st.memory.verifyMemAccess p (st.dataLayout.typeStoreSize ty)
                (align?.getD (st.dataLayout.typeABIAlign ty)) false with
            | .ok (mo, _) =>
              let A := align?.getD (st.dataLayout.typeABIAlign ty)
              decide (k0 ≤ id) && decide (p.addrWidth = 64) &&
              decide (max 1 mo.align % max 1 A = 0) && decide (mo.baseAddr % max 1 A = 0) &&
              decide (2 ^ 64 % max 1 A = 0) &&
              decide (1 <<< st.dataLayout.getAddressSizeInBits mo.addrSpace ≤ 2 ^ 64)
            | .error _ => false
          | _ => false
        | _ => false
      | _ => false
    | [] => false
  | _ => false

/-- The relocated `load` after its access (moved to `β id`), for the kernel check `hK`. -/
def loadKR (k0 : AllocId) (β : AllocId → Nat) (n : Nat) (o : OracleState) (c : Config) :
    Option TraceEvent × Config × OracleState :=
  match c with
  | .running st =>
    match st.frames with
    | frame :: callers =>
      match frame.remainingCode with
      | (iid, .load ty _ (.identifier (.local_id x)) align? isVol noundef md) :: rest =>
        match frame.registers.get? (.local_id x) with
        | some (.ptr _ (.value p)) =>
          match p.prov with
          | .concrete id =>
            match st.memory.verifyMemAccess p (st.dataLayout.typeStoreSize ty)
                (align?.getD (st.dataLayout.typeABIAlign ty)) false with
            | .ok (mo, off) =>
              loadK (relocSt k0 β n st) (relocFrame st.memory.objects k0 β frame)
                (callers.map (relocFrame st.memory.objects k0 β)) iid rest ty
                (relocPtr st.memory.objects k0 β p) isVol noundef md (relocMem k0 β n st.memory) o
                (.ok ({ mo with baseAddr := β id }, off))
            | .error _ => (none, .staticError "", o)
          | _ => (none, .staticError "", o)
        | _ => (none, .staticError "", o)
      | _ => (none, .staticError "", o)
    | [] => (none, .staticError "", o)
  | _ => (none, .staticError "", o)

theorem relocFrame_get? (objs : AssocMap AllocId MemoryObject) (k0 : AllocId) (β : AllocId → Nat)
    (f : CallFrame) (x : Identifier) :
    (relocFrame objs k0 β f).registers.get? x = (f.registers.get? x).map (relocV objs k0 β) := by
  simp [relocFrame]

theorem RelocStep.load_of_check {k0 : AllocId} {c : Config} (h : loadCheck k0 c = true)
    (hK : ∀ o β n, (loadKR k0 β n o c).1 = none ∧
      (loadKR k0 β n o c).2.1.erase = (relocCfg k0 β n (succCfg c)).erase)
    (hcf : ∀ β n, (relocCfg k0 β n c).nextChoiceFree = true)
    (hgeo : geometryKept c (succCfg c) = true) :
    RelocStep k0 c (succCfg c) := by
  unfold loadCheck at h
  split at h
  · rename_i st
    split at h
    · rename_i frame callers hfr
      split at h
      · rename_i iid ty ptrTy x align? isVol noundef md rest hcode
        split at h
        · rename_i as p hreg
          split at h
          · rename_i id hprov
            split at h
            · rename_i mo off hok
              simp only [Bool.and_eq_true, decide_eq_true_eq] at h
              obtain ⟨⟨⟨⟨⟨hk, hw⟩, hdiv⟩, hba⟩, hA⟩, hbits⟩ := h
              simp only [loadKR, hfr, hcode, hreg, hprov, hok] at hK
              refine RelocStep.of_access
                (fun β n o r => loadK (relocSt k0 β n st) (relocFrame st.memory.objects k0 β frame)
                  (callers.map (relocFrame st.memory.objects k0 β)) iid rest ty
                  (relocPtr st.memory.objects k0 β p) isVol noundef md (relocMem k0 β n st.memory) o r)
                (fun o β n => ?_) hok hprov hk hw hdiv hba hA hbits hcf hK hgeo
              rw [relocCfg_running]
              apply execStep_load_eq (st := relocSt k0 β n st)
              · simp [relocSt, hfr]
              · simpa [relocFrame] using hcode
              · simp only [execExp, relocFrame_get?, hreg, Option.map_some, relocV]; rfl
            · cases h
          · cases h
        · cases h
      · cases h
    · cases h
  · cases h

private theorem bindWildcard_concrete (m : MemoryState) (id aid : AllocId) :
    m.bindWildcard (.concrete id) aid = m := by
  cases m; rfl

private theorem relocPtr_congr_baseAddr {objs1 objs2 : AssocMap AllocId MemoryObject} {k0 : AllocId}
    {β : AllocId → Nat}
    (hag : ∀ i, (objs1.get? i).map (·.baseAddr) = (objs2.get? i).map (·.baseAddr))
    (p : Pointer) : relocPtr objs1 k0 β p = relocPtr objs2 k0 β p := by
  unfold relocPtr
  cases p.prov with
  | concrete id =>
    dsimp only
    split
    · have h := hag id
      cases h1 : objs1.get? id <;> cases h2 : objs2.get? id <;> simp_all
    · rfl
  | _ => rfl

mutual
private theorem relocV_congr_baseAddr {objs1 objs2 : AssocMap AllocId MemoryObject} {k0 : AllocId}
    {β : AllocId → Nat}
    (hag : ∀ i, (objs1.get? i).map (·.baseAddr) = (objs2.get? i).map (·.baseAddr)) :
    ∀ v, relocV objs1 k0 β v = relocV objs2 k0 β v
  | .ptr as (.value p) => by simp only [relocV, relocPtr_congr_baseAddr hag]
  | .ptr _ .poison => rfl
  | .bv _ _ => rfl
  | .byte _ _ => rfl
  | .float _ _ => rfl
  | .void => rfl
  | .vector t es => by simp only [relocV, relocVs_congr_baseAddr hag]
  | .array t es => by simp only [relocV, relocVs_congr_baseAddr hag]
  | .struct pk ts es => by simp only [relocV, relocVs_congr_baseAddr hag]
private theorem relocVs_congr_baseAddr {objs1 objs2 : AssocMap AllocId MemoryObject} {k0 : AllocId}
    {β : AllocId → Nat}
    (hag : ∀ i, (objs1.get? i).map (·.baseAddr) = (objs2.get? i).map (·.baseAddr)) :
    ∀ vs, relocVs objs1 k0 β vs = relocVs objs2 k0 β vs
  | [] => rfl
  | v :: vs => by simp only [relocVs, relocV_congr_baseAddr hag, relocVs_congr_baseAddr hag]
end

private theorem relocFrame_congr_baseAddr {objs1 objs2 : AssocMap AllocId MemoryObject} {k0 : AllocId}
    {β : AllocId → Nat}
    (hag : ∀ i, (objs1.get? i).map (·.baseAddr) = (objs2.get? i).map (·.baseAddr)) (f : CallFrame) :
    relocFrame objs1 k0 β f = relocFrame objs2 k0 β f := by
  simp only [relocFrame]
  rw [AssocMap.mapVals_congr _ (fun _ v => relocV objs1 k0 β v) (fun _ v => relocV objs2 k0 β v)
    (fun e _ => relocV_congr_baseAddr hag e.2)]

private theorem relocHist_congr_baseAddr {objs1 objs2 : AssocMap AllocId MemoryObject} {k0 : AllocId}
    {β : AllocId → Nat}
    (hag : ∀ i, (objs1.get? i).map (·.baseAddr) = (objs2.get? i).map (·.baseAddr)) (h : List ExtCall) :
    relocHist objs1 k0 β h = relocHist objs2 k0 β h := by
  rw [relocHist_eq_map, relocHist_eq_map]
  exact List.map_congr_left fun c _ => by rw [relocVs_congr_baseAddr hag c.2.1]

private theorem writeObjectBytes_get?_baseAddr (m : MemoryState) (id off : Nat) (bs : Array MemByte)
    (i : AllocId) :
    ((m.writeObjectBytes id off bs).objects.get? i).map (·.baseAddr) =
      (m.objects.get? i).map (·.baseAddr) := by
  cases m with
  | mk nextAllocId nextAddr usedMem objects exposedGeneration exposedProvenances globalAddrs funcAddrs addrToFunc wildcardResolved inaccessible =>
    simp only [MemoryState.writeObjectBytes]
    cases hget : objects.get? id with
    | none => rfl
    | some mo =>
      dsimp only
      rw [AssocMap.get?_insert]
      by_cases hi : id = i
      · subst hi; simp only [beq_self_eq_true, ↓reduceIte, hget]; cases mo; rfl
      · simp only [beq_eq_false_iff_ne.mpr hi, Bool.false_eq_true, ↓reduceIte]

private theorem relocMem_writeObjectBytes (k0 : AllocId) (β : AllocId → Nat) (n : Nat)
    (m : MemoryState) (id off : Nat) (bs : Array MemByte) :
    relocMem k0 β n (m.writeObjectBytes id off bs) =
      (relocMem k0 β n m).writeObjectBytes id off bs := by
  cases m with
  | mk nextAllocId nextAddr usedMem objects exposedGeneration exposedProvenances globalAddrs funcAddrs addrToFunc wildcardResolved inaccessible =>
    simp only [relocMem, MemoryState.writeObjectBytes]
    cases hget : objects.get? id with
    | none =>
      dsimp only [relocObjs]
      rw [AssocMap.get?_mapVals, hget]
      rfl
    | some mo =>
      dsimp only [relocObjs]
      rw [AssocMap.get?_mapVals, hget]
      dsimp only [Option.map]
      congr 1
      rw [AssocMap.insert_mapVals]
      congr 1
      split <;> cases mo <;> rfl

/-- The `store` step through a local pointer into a moved object. The stored value must be the
same on every relocation (`hval`, kernel-checked), so no moved pointer is written to memory. -/
def storeCheck (k0 : AllocId) (c : Config) : Bool :=
  match c with
  | .running st =>
    match st.frames with
    | frame :: _ =>
      match frame.remainingCode with
      | (_, .store valTy valExp _ (.identifier (.local_id x)) align? isVol) :: _ =>
        match frame.registers.get? (.local_id x) with
        | some (.ptr _ (.value p)) =>
          match p.prov with
          | .concrete id =>
            match st.memory.verifyMemAccess p (st.dataLayout.typeStoreSize valTy)
                (align?.getD (st.dataLayout.typeABIAlign valTy)) true with
            | .ok (mo, _) =>
              match execExp st.dataLayout st.config frame.registers st.memory valTy valExp default with
              | .ok _ =>
                let A := align?.getD (st.dataLayout.typeABIAlign valTy)
                !isVol &&
                decide (k0 ≤ id) && decide (p.addrWidth = 64) &&
                decide (max 1 mo.align % max 1 A = 0) && decide (mo.baseAddr % max 1 A = 0) &&
                decide (2 ^ 64 % max 1 A = 0) &&
                decide (1 <<< st.dataLayout.getAddressSizeInBits mo.addrSpace ≤ 2 ^ 64)
              | .error _ => false
            | .error _ => false
          | _ => false
        | _ => false
      | _ => false
    | [] => false
  | _ => false

/-- The memory returned by evaluating the stored value expression (for `store_of_check`). -/
def storeValMem (c : Config) : Option MemoryState :=
  match c with
  | .running st =>
    match st.frames with
    | frame :: _ =>
      match frame.remainingCode with
      | (_, .store valTy valExp _ _ _ _) :: _ =>
        match execExp st.dataLayout st.config frame.registers st.memory valTy valExp default with
        | .ok (_, m1, _) => some m1
        | .error _ => none
      | _ => none
    | [] => none
  | _ => none

/-- The memory of a running configuration (for `store_of_check`). -/
def cfgMem? : Config → Option MemoryState
  | .running st => some st.memory
  | _ => none

/-- The relocated evaluation of the stored value. -/
def storeValR (k0 : AllocId) (β : AllocId → Nat) (n : Nat) (o : OracleState) (c : Config) :
    Except ExecError (RegisterValue × MemoryState × OracleState) :=
  match c with
  | .running st =>
    match st.frames with
    | frame :: _ =>
      match frame.remainingCode with
      | (_, .store valTy valExp _ _ _ _) :: _ =>
        execExp st.dataLayout st.config (relocFrame st.memory.objects k0 β frame).registers
          (relocMem k0 β n st.memory) valTy valExp o
      | _ => .error (.staticError "")
    | [] => .error (.staticError "")
  | _ => .error (.staticError "")

/-- The interpreter's stored value (default oracle), the same on every relocation. -/
def storeValE (k0 : AllocId) (β : AllocId → Nat) (n : Nat) (o : OracleState) (c : Config) :
    Except ExecError (RegisterValue × MemoryState × OracleState) :=
  match c with
  | .running st =>
    match st.frames with
    | frame :: _ =>
      match frame.remainingCode with
      | (_, .store valTy valExp _ _ _ _) :: _ =>
        match execExp st.dataLayout st.config frame.registers st.memory valTy valExp default with
        | .ok (v, _, _) => .ok (v, relocMem k0 β n st.memory, o)
        | .error e => .error e
      | _ => .error (.staticError "")
    | [] => .error (.staticError "")
  | _ => .error (.staticError "")

/-- The relocated `store` after its access. -/
def storeKR (k0 : AllocId) (β : AllocId → Nat) (n : Nat) (o : OracleState) (c : Config) :
    Option TraceEvent × Config × OracleState :=
  match c with
  | .running st =>
    match st.frames with
    | frame :: callers =>
      match frame.remainingCode with
      | (_, .store valTy valExp _ (.identifier (.local_id x)) align? isVol) :: rest =>
        match frame.registers.get? (.local_id x) with
        | some (.ptr _ (.value p)) =>
          match p.prov with
          | .concrete id =>
            match st.memory.verifyMemAccess p (st.dataLayout.typeStoreSize valTy)
                (align?.getD (st.dataLayout.typeABIAlign valTy)) true with
            | .ok (mo, off) =>
              match execExp st.dataLayout st.config frame.registers st.memory valTy valExp default with
              | .ok (val, _, _) =>
                storeK (relocSt k0 β n st) (relocFrame st.memory.objects k0 β frame)
                  (callers.map (relocFrame st.memory.objects k0 β)) rest valTy val
                  (relocPtr st.memory.objects k0 β p) isVol (relocMem k0 β n st.memory) o
                  (.ok ({ mo with baseAddr := β id }, off))
              | .error _ => (none, .staticError "", o)
            | .error _ => (none, .staticError "", o)
          | _ => (none, .staticError "", o)
        | _ => (none, .staticError "", o)
      | _ => (none, .staticError "", o)
    | [] => (none, .staticError "", o)
  | _ => (none, .staticError "", o)

theorem RelocStep.store_of_check {k0 : AllocId} {c : Config} (h : storeCheck k0 c = true)
    (hm1 : storeValMem c = cfgMem? c)
    (hval : ∀ o β n, storeValR k0 β n o c = storeValE k0 β n o c)
    (hcf : ∀ β n, (relocCfg k0 β n c).nextChoiceFree = true)
    (hgeo : geometryKept c (succCfg c) = true) :
    RelocStep k0 c (succCfg c) := by
  unfold storeCheck at h
  split at h
  · rename_i st
    split at h
    · rename_i frame callers hfr
      split at h
      · rename_i iid valTy valExp ptrTy x align? isVol rest hcode
        split at h
        · rename_i as p hreg
          split at h
          · rename_i id hprov
            split at h
            · rename_i mo off hok
              split at h
              · rename_i r hv
                obtain ⟨val, m1v, o1v⟩ := r
                simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at h
                obtain ⟨⟨⟨⟨⟨⟨hvol, hk⟩, hw⟩, hdiv⟩, hba⟩, hA⟩, hbits⟩ := h
                simp only [storeValMem, cfgMem?, hfr, hcode, hv, Option.some.injEq] at hm1
                subst hm1
                simp only [storeValR, storeValE, hfr, hcode, hv] at hval
                have hK : ∀ o β n,
                    (storeK (relocSt k0 β n st) (relocFrame st.memory.objects k0 β frame)
                      (callers.map (relocFrame st.memory.objects k0 β)) rest valTy val
                      (relocPtr st.memory.objects k0 β p) isVol (relocMem k0 β n st.memory) o
                      (.ok ({ mo with baseAddr := β id }, off))).1 = none ∧
                    (storeK (relocSt k0 β n st) (relocFrame st.memory.objects k0 β frame)
                      (callers.map (relocFrame st.memory.objects k0 β)) rest valTy val
                      (relocPtr st.memory.objects k0 β p) isVol (relocMem k0 β n st.memory) o
                      (.ok ({ mo with baseAddr := β id }, off))).2.1.erase =
                      (relocCfg k0 β n (succCfg (.running st))).erase := by
                  intro o β n
                  have hsucc : succCfg (.running st) =
                      finishVoidInstr st frame callers rest
                        (st.memory.writeObjectBytes mo.allocId off
                          (valueToBytes st.dataLayout st.config val valTy)) := by
                    have hes := execStep_store_eq (o := default) hfr hcode hv
                      (by simp only [execExp, hreg]; rfl : execExp st.dataLayout st.config
                        frame.registers st.memory ptrTy (.identifier (.local_id x)) o1v =
                        .ok (.ptr as (.value p), st.memory, o1v))
                    simp only [succCfg, hes, hok, storeK, hprov, bindWildcard_concrete]
                  have hpprov : (relocPtr st.memory.objects k0 β p).prov = .concrete id := by
                    rw [relocPtr_prov, hprov]
                  simp only [storeK, hvol, Bool.false_eq_true, ↓reduceIte, hpprov,
                    bindWildcard_concrete, true_and]
                  rw [hsucc]
                  have hmem := relocMem_writeObjectBytes k0 β n st.memory mo.allocId off
                    (valueToBytes st.dataLayout st.config val valTy)
                  have hba' := writeObjectBytes_get?_baseAddr st.memory mo.allocId off
                    (valueToBytes st.dataLayout st.config val valTy)
                  have hfr' : relocFrame
                      (st.memory.writeObjectBytes mo.allocId off
                        (valueToBytes st.dataLayout st.config val valTy)).objects k0 β
                      (frame.advance rest frame.registers frame.frameAllocas) =
                      (relocFrame st.memory.objects k0 β frame).advance rest
                        (relocFrame st.memory.objects k0 β frame).registers
                        (relocFrame st.memory.objects k0 β frame).frameAllocas := by
                    rw [relocFrame_congr_baseAddr hba']
                    cases frame; rfl
                  have hcs' : callers.map (relocFrame
                      (st.memory.writeObjectBytes mo.allocId off
                        (valueToBytes st.dataLayout st.config val valTy)).objects k0 β) =
                      callers.map (relocFrame st.memory.objects k0 β) :=
                    List.map_congr_left fun f _ => relocFrame_congr_baseAddr hba' f
                  have hhi' : relocHist
                      (st.memory.writeObjectBytes mo.allocId off
                        (valueToBytes st.dataLayout st.config val valTy)).objects k0 β st.extHistory =
                      relocHist st.memory.objects k0 β st.extHistory :=
                    relocHist_congr_baseAddr hba' st.extHistory
                  simp only [finishVoidInstr, MachineState.withFramesAndMemory, relocCfg, relocSt,
                    List.map_cons]
                  rw [hmem, hfr', hcs', hhi']
                refine RelocStep.of_access
                  (fun β n o r => storeK (relocSt k0 β n st) (relocFrame st.memory.objects k0 β frame)
                    (callers.map (relocFrame st.memory.objects k0 β)) rest valTy val
                    (relocPtr st.memory.objects k0 β p) isVol (relocMem k0 β n st.memory) o r)
                  (fun o β n => ?_) hok hprov hk hw hdiv hba hA hbits hcf hK hgeo
                rw [relocCfg_running]
                apply execStep_store_eq (st := relocSt k0 β n st) (m1 := relocMem k0 β n st.memory)
                  (o1 := o)
                · simp [relocSt, hfr]
                · simpa [relocFrame] using hcode
                · exact hval o β n
                · simp only [execExp, relocFrame_get?, hreg, Option.map_some, relocV]; rfl
              · cases h
            · cases h
          · cases h
        · cases h
      · cases h
    · cases h
  · cases h

/-- **A step certified by an unfolding equation and kernel evaluation.** `hunf` (a lemma, it may
use the validity of the relocation) rewrites the relocated step into `E`, which the kernel evaluates
(`hK`, oracle, `β`, `n` free). -/
theorem RelocStep.of_eq {k0 : AllocId} {c : Config}
    (E : OracleState → (AllocId → Nat) → Nat → Option TraceEvent × Config × OracleState)
    (hrun : c.isRunningB = true)
    (hunf : ∀ o β n, c.relocValid k0 β → execStep o (relocCfg k0 β n c) = E o β n)
    (hK : ∀ o β n, (E o β n).1 = none ∧ (E o β n).2.1.erase = (relocCfg k0 β n (succCfg c)).erase)
    (hcf : ∀ β n, (relocCfg k0 β n c).nextChoiceFree = true)
    (hgeo : geometryKept c (succCfg c) = true) : RelocStep k0 c (succCfg c) := by
  intro β n hv ev c' hs
  obtain ⟨st, rfl⟩ : ∃ st, c = .running st := by
    cases c <;> simp_all [Config.isRunningB]
  rw [relocCfg_running] at hs
  have hex : ∀ o, (execStep o (.running (relocSt k0 β n st))).1 = none ∧
      (execStep o (.running (relocSt k0 β n st))).2.1.erase =
        (relocCfg k0 β n (succCfg (.running st))).erase := by
    intro o
    have := hunf o β n hv
    rw [relocCfg_running] at this
    rw [this]; exact hK o β n
  have hind : ∀ o, (execStep o (.running (relocSt k0 β n st))).1 =
        (execStep default (.running (relocSt k0 β n st))).1 ∧
      (execStep o (.running (relocSt k0 β n st))).2.1.erase =
        (execStep default (.running (relocSt k0 β n st))).2.1.erase := fun o =>
    ⟨(hex o).1.trans (hex default).1.symm, (hex o).2.trans (hex default).2.symm⟩
  have hcf' := hcf β n
  rw [relocCfg_running] at hcf'
  obtain ⟨h1, h2⟩ := Step.det_of_exec hcf' hind hs
  exact ⟨h1.trans (hex default).1, β, n, Config.relocValid_of_geometryKept hgeo hv,
    h2.trans (hex default).2⟩

/-- What a `getelementptr` does once its address is computed. -/
def gepK (st : MachineState) (frame : CallFrame) (callers : List CallFrame) (iid : InstructionId)
    (rest : Code) (m2 : MemoryState) (o2 : OracleState) :
    Except ExecError RegisterValue → Option TraceEvent × Config × OracleState
  | .ok res => (none, finishRegInstr st frame callers rest iid res m2, o2)
  | .error err => (none, Config.ofError err, o2)

theorem execStep_gep_eq {o : OracleState} {st : MachineState} {frame : CallFrame}
    {callers : List CallFrame} {iid : InstructionId} {rest : Code} {flags : GEPFlags}
    {baseTy ptrTy : LlvmType} {ptrExp : Exp} {idxs : List (LlvmType × Exp)}
    {baseVal : RegisterValue} {idxVals : List RegisterValue}
    {m1 m2 : MemoryState} {o1 o2 : OracleState}
    (hfr : st.frames = frame :: callers)
    (hcode : frame.remainingCode = (iid, .getelementptr flags baseTy ptrTy ptrExp idxs) :: rest)
    (hptr : execExp st.dataLayout st.config frame.registers st.memory ptrTy ptrExp o = .ok (baseVal, m1, o1))
    (hidx : execExpList st.dataLayout st.config frame.registers m1 idxs o1 = .ok (idxVals, m2, o2)) :
    execStep o (.running st) = gepK st frame callers iid rest m2 o2
      (evalGEPValuesPure st.dataLayout m2 flags baseTy ptrTy baseVal idxVals) := by
  simp only [execStep, hfr, hcode]
  unfold execInstr
  simp only [hptr, hidx]
  cases evalGEPValuesPure st.dataLayout m2 flags baseTy ptrTy baseVal idxVals <;> rfl

/-- A `getelementptr` on a local pointer into a moved object (`evalGEPValuesPure_reloc`). -/
def gepCheck (k0 : AllocId) (c : Config) : Bool :=
  match c with
  | .running st =>
    match st.frames with
    | frame :: _ =>
      match frame.remainingCode with
      | (_, .getelementptr flags _ ptrTy (.identifier (.local_id x)) idxs) :: _ =>
        match frame.registers.get? (.local_id x) with
        | some (.ptr _ (.value ⟨.concrete id, 64, _⟩)) =>
          match st.memory.objects.get? id with
          | some mo =>
            match execExpList st.dataLayout st.config frame.registers st.memory idxs default with
            | .ok (idxVals, _, _) =>
              decide (k0 ≤ id) && decide (mo.baseAddr + mo.size < 2 ^ 64) &&
              idxVals.all isScalarIdx &&
              decide (st.dataLayout.getIndexSizeInBits
                (match ptrTy.scalarType with | .ptr a => a | _ => 0) = 64) &&
              (flags.inbounds || (!flags.nuw && !flags.nusw)) &&
              decide (1 <<< st.dataLayout.getAddressSizeInBits mo.addrSpace ≤ 2 ^ 64)
            | .error _ => false
          | none => false
        | _ => false
      | _ => false
    | [] => false
  | _ => false

/-- The relocated evaluation of the indices. -/
def gepIdxR (k0 : AllocId) (β : AllocId → Nat) (n : Nat) (o : OracleState) (c : Config) :
    Except ExecError (List RegisterValue × MemoryState × OracleState) :=
  match c with
  | .running st =>
    match st.frames with
    | frame :: _ =>
      match frame.remainingCode with
      | (_, .getelementptr _ _ _ _ idxs) :: _ =>
        execExpList st.dataLayout st.config (relocFrame st.memory.objects k0 β frame).registers
          (relocMem k0 β n st.memory) idxs o
      | _ => .error (.staticError "")
    | [] => .error (.staticError "")
  | _ => .error (.staticError "")

/-- The interpreter's indices (default oracle), the same on every relocation. -/
def gepIdxE (k0 : AllocId) (β : AllocId → Nat) (n : Nat) (o : OracleState) (c : Config) :
    Except ExecError (List RegisterValue × MemoryState × OracleState) :=
  match c with
  | .running st =>
    match st.frames with
    | frame :: _ =>
      match frame.remainingCode with
      | (_, .getelementptr _ _ _ _ idxs) :: _ =>
        match execExpList st.dataLayout st.config frame.registers st.memory idxs default with
        | .ok (vs, _, _) => .ok (vs, relocMem k0 β n st.memory, o)
        | .error e => .error e
      | _ => .error (.staticError "")
    | [] => .error (.staticError "")
  | _ => .error (.staticError "")

/-- The relocated `getelementptr`: the interpreter's address, moved. -/
def gepKR (k0 : AllocId) (β : AllocId → Nat) (n : Nat) (o : OracleState) (c : Config) :
    Option TraceEvent × Config × OracleState :=
  match c with
  | .running st =>
    match st.frames with
    | frame :: callers =>
      match frame.remainingCode with
      | (iid, .getelementptr flags baseTy ptrTy (.identifier (.local_id x)) idxs) :: rest =>
        match frame.registers.get? (.local_id x) with
        | some baseVal =>
          match execExpList st.dataLayout st.config frame.registers st.memory idxs default with
          | .ok (idxVals, _, _) =>
            gepK (relocSt k0 β n st) (relocFrame st.memory.objects k0 β frame)
              (callers.map (relocFrame st.memory.objects k0 β)) iid rest (relocMem k0 β n st.memory) o
              ((evalGEPValuesPure st.dataLayout st.memory flags baseTy ptrTy baseVal idxVals).map
                (relocV st.memory.objects k0 β))
          | .error _ => (none, .staticError "", o)
        | none => (none, .staticError "", o)
      | _ => (none, .staticError "", o)
    | [] => (none, .staticError "", o)
  | _ => (none, .staticError "", o)

theorem RelocStep.gep_of_check {k0 : AllocId} {c : Config} (h : gepCheck k0 c = true)
    (hidxR : ∀ o β n, gepIdxR k0 β n o c = gepIdxE k0 β n o c)
    (hK : ∀ o β n, (gepKR k0 β n o c).1 = none ∧
      (gepKR k0 β n o c).2.1.erase = (relocCfg k0 β n (succCfg c)).erase)
    (hcf : ∀ β n, (relocCfg k0 β n c).nextChoiceFree = true)
    (hgeo : geometryKept c (succCfg c) = true) :
    RelocStep k0 c (succCfg c) := by
  unfold gepCheck at h
  split at h
  · rename_i st
    split at h
    · rename_i frame callers hfr
      split at h
      · rename_i iid flags baseTy ptrTy x idxs rest hcode
        split at h
        · rename_i as id addr hreg
          split at h
          · rename_i mo hget
            split at h
            · rename_i r hiv
              obtain ⟨idxVals, m1v, o1v⟩ := r
              simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.or_eq_true, Bool.not_eq_true',
                Bool.and_eq_true] at h
              obtain ⟨⟨⟨⟨⟨hk, hbs⟩, hall⟩, hidx⟩, hfl⟩, hbits⟩ := h
              simp only [gepKR, hfr, hcode, hreg, hiv] at hK
              simp only [gepIdxR, gepIdxE, hfr, hcode, hiv] at hidxR
              refine RelocStep.of_eq _ rfl (fun o β n hv => ?_) hK hcf hgeo
              obtain ⟨hv1, hv2, _⟩ := hv.1 (id, mo) (AssocMap.mem_entries_of_get? _ hget) hk
              have hβs : β id + mo.size < 2 ^ 64 := by
                have := Nat.le_max_right 1 mo.size
                simp only at hv1 hv2
                omega
              rw [relocCfg_running]
              rw [execStep_gep_eq (st := relocSt k0 β n st)
                (frame := relocFrame st.memory.objects k0 β frame)
                (callers := callers.map (relocFrame st.memory.objects k0 β)) (by simp [relocSt, hfr])
                (by simpa [relocFrame] using hcode)
                (by simp only [execExp, relocFrame_get?, hreg, Option.map_some, relocV]; rfl)
                (hidxR o β n)]
              congr 1
              exact evalGEPValuesPure_reloc hidx hk hget hβs hbs
                (by rcases hfl with h | ⟨h1, h2⟩
                    · exact Or.inl h
                    · exact Or.inr ⟨h1, h2⟩) hall
            · cases h
          · cases h
        · cases h
      · cases h
    · cases h
  · cases h

/-- Evaluate the two operands of a comparison. -/
def evalOps2 (dl : DataLayout) (cfg : SemanticsConfig) (regs : AssocMap Identifier RegisterValue)
    (mem : MemoryState) (ty : LlvmType) (e1 e2 : Exp) (o : OracleState) :
    Except ExecError (RegisterValue × RegisterValue × MemoryState × OracleState) :=
  match execExp dl cfg regs mem ty e1 o with
  | .ok (v1, m1, o1) =>
    match execExp dl cfg regs m1 ty e2 o1 with
    | .ok (v2, m2, o2) => .ok (v1, v2, m2, o2)
    | .error e => .error e
  | .error e => .error e

theorem execStep_icmp_eq {o : OracleState} {st : MachineState} {frame : CallFrame}
    {callers : List CallFrame} {iid : InstructionId} {rest : Code} {ss : Bool} {pred : ICmpPred}
    {ty : LlvmType} {e1 e2 : Exp} {v1 v2 : RegisterValue} {m2 : MemoryState} {o2 : OracleState}
    (hfr : st.frames = frame :: callers)
    (hcode : frame.remainingCode = (iid, .icmp ss pred ty e1 e2) :: rest)
    (hops : evalOps2 st.dataLayout st.config frame.registers st.memory ty e1 e2 o = .ok (v1, v2, m2, o2)) :
    execStep o (.running st) = gepK st frame callers iid rest m2 o2
      (liftBinaryPure .i1 v1 v2 (evalICmpScalarPure st.dataLayout ss pred)) := by
  unfold evalOps2 at hops
  split at hops
  · rename_i v1' m1 o1 h1
    split at hops
    · rename_i v2' m2' o2' h2
      simp only [Except.ok.injEq, Prod.mk.injEq] at hops
      obtain ⟨rfl, rfl, rfl, rfl⟩ := hops
      simp only [execStep, hfr, hcode]
      unfold execInstr
      simp only [h1, h2]
      cases liftBinaryPure .i1 v1' v2' (evalICmpScalarPure st.dataLayout ss pred) <;> rfl
    · cases hops
  · cases hops

/-- An `icmp` of pointers that no placement changes (`icmpSafe`, `evalICmp_reloc`). -/
def icmpCheck (k0 : AllocId) (c : Config) : Bool :=
  match c with
  | .running st =>
    match st.frames with
    | frame :: _ =>
      match frame.remainingCode with
      | (_, .icmp false pred ty e1 e2) :: _ =>
        match evalOps2 st.dataLayout st.config frame.registers st.memory ty e1 e2 default with
        | .ok (v1, v2, _, _) =>
          (icmpSafe k0 st.dataLayout st.memory.objects pred v1 v2 ||
            icmpCross st.dataLayout st.memory.objects pred v1 v2 ||
            icmpFar st.dataLayout st.memory.objects pred v1 v2) &&
          (st.memory.objects.entries.all fun e =>
            decide (1 <<< st.dataLayout.getAddressSizeInBits e.2.addrSpace ≤ 2 ^ 64))
        | .error _ => false
      | _ => false
    | [] => false
  | _ => false

def icmpOpsR (k0 : AllocId) (β : AllocId → Nat) (n : Nat) (o : OracleState) (c : Config) :
    Except ExecError (RegisterValue × RegisterValue × MemoryState × OracleState) :=
  match c with
  | .running st =>
    match st.frames with
    | frame :: _ =>
      match frame.remainingCode with
      | (_, .icmp _ _ ty e1 e2) :: _ =>
        evalOps2 st.dataLayout st.config (relocFrame st.memory.objects k0 β frame).registers
          (relocMem k0 β n st.memory) ty e1 e2 o
      | _ => .error (.staticError "")
    | [] => .error (.staticError "")
  | _ => .error (.staticError "")

def icmpOpsE (k0 : AllocId) (β : AllocId → Nat) (n : Nat) (o : OracleState) (c : Config) :
    Except ExecError (RegisterValue × RegisterValue × MemoryState × OracleState) :=
  match c with
  | .running st =>
    match st.frames with
    | frame :: _ =>
      match frame.remainingCode with
      | (_, .icmp _ _ ty e1 e2) :: _ =>
        match evalOps2 st.dataLayout st.config frame.registers st.memory ty e1 e2 default with
        | .ok (v1, v2, _, _) => .ok (relocV st.memory.objects k0 β v1, relocV st.memory.objects k0 β v2,
            relocMem k0 β n st.memory, o)
        | .error e => .error e
      | _ => .error (.staticError "")
    | [] => .error (.staticError "")
  | _ => .error (.staticError "")

def icmpKR (k0 : AllocId) (β : AllocId → Nat) (n : Nat) (o : OracleState) (c : Config) :
    Option TraceEvent × Config × OracleState :=
  match c with
  | .running st =>
    match st.frames with
    | frame :: callers =>
      match frame.remainingCode with
      | (iid, .icmp ss pred ty e1 e2) :: rest =>
        match evalOps2 st.dataLayout st.config frame.registers st.memory ty e1 e2 default with
        | .ok (v1, v2, _, _) =>
          gepK (relocSt k0 β n st) (relocFrame st.memory.objects k0 β frame)
            (callers.map (relocFrame st.memory.objects k0 β)) iid rest (relocMem k0 β n st.memory) o
            (liftBinaryPure .i1 v1 v2 (evalICmpScalarPure st.dataLayout ss pred))
        | .error _ => (none, .staticError "", o)
      | _ => (none, .staticError "", o)
    | [] => (none, .staticError "", o)
  | _ => (none, .staticError "", o)

theorem icmpSafe_ptrs {k0 dl objs pred v1 v2} (h : icmpSafe k0 dl objs pred v1 v2 = true) :
    (∃ as p, v1 = .ptr as p) ∧ (∃ as p, v2 = .ptr as p) := by
  unfold icmpSafe at h
  split at h
  · exact ⟨⟨_, _, rfl⟩, ⟨_, _, rfl⟩⟩
  · simp at h

theorem icmpCross_ptrs {dl objs pred v1 v2} (h : icmpCross dl objs pred v1 v2 = true) :
    (∃ as p, v1 = .ptr as p) ∧ (∃ as p, v2 = .ptr as p) := by
  unfold icmpCross at h
  split at h
  · exact ⟨⟨_, _, rfl⟩, ⟨_, _, rfl⟩⟩
  · simp at h

theorem icmpFar_ptrs {dl objs pred v1 v2} (h : icmpFar dl objs pred v1 v2 = true) :
    (∃ as p, v1 = .ptr as p) ∧ (∃ as p, v2 = .ptr as p) := by
  unfold icmpFar at h
  split at h
  · exact ⟨⟨_, _, rfl⟩, ⟨_, _, rfl⟩⟩
  · simp at h

theorem RelocStep.icmp_of_check {k0 : AllocId} {c : Config} (h : icmpCheck k0 c = true)
    (hops : ∀ o β n, icmpOpsR k0 β n o c = icmpOpsE k0 β n o c)
    (hK : ∀ o β n, (icmpKR k0 β n o c).1 = none ∧
      (icmpKR k0 β n o c).2.1.erase = (relocCfg k0 β n (succCfg c)).erase)
    (hcf : ∀ β n, (relocCfg k0 β n c).nextChoiceFree = true)
    (hgeo : geometryKept c (succCfg c) = true) :
    RelocStep k0 c (succCfg c) := by
  unfold icmpCheck at h
  split at h
  · rename_i st
    split at h
    · rename_i frame callers hfr
      split at h
      · rename_i iid pred ty e1 e2 rest hcode
        split at h
        · rename_i v1 v2 m2v o2v hev
          simp only [Bool.and_eq_true, Bool.or_eq_true, List.all_eq_true, decide_eq_true_eq] at h
          obtain ⟨hsafe, hbits⟩ := h
          simp only [icmpKR, hfr, hcode, hev] at hK
          simp only [icmpOpsR, icmpOpsE, hfr, hcode, hev] at hops
          refine RelocStep.of_eq _ rfl (fun o β n hv => ?_) hK hcf hgeo
          rw [relocCfg_running]
          rw [execStep_icmp_eq (st := relocSt k0 β n st)
            (frame := relocFrame st.memory.objects k0 β frame)
            (callers := callers.map (relocFrame st.memory.objects k0 β)) (by simp [relocSt, hfr])
            (by simpa [relocFrame] using hcode) (hops o β n)]
          congr 1
          have hptrs : (∃ as p, v1 = .ptr as p) ∧ (∃ as p, v2 = .ptr as p) := by
            rcases hsafe with (h | h) | h
            · exact icmpSafe_ptrs h
            · exact icmpCross_ptrs h
            · exact icmpFar_ptrs h
          obtain ⟨⟨as1, p1, rfl⟩, ⟨as2, p2, rfl⟩⟩ := hptrs
          simp only [relocV_ptr, liftBinaryPure]
          rw [← relocV_ptr, ← relocV_ptr]
          have hvb : ∀ id mo, st.memory.objects.get? id = some mo → k0 ≤ id →
              1 ≤ β id ∧ β id + mo.size < 2 ^ 64 := fun id mo hg hk => by
            obtain ⟨hv1, hv2, hv3⟩ := hv.1 (id, mo) (AssocMap.mem_entries_of_get? _ hg) hk
            have hb := hbits (id, mo) (AssocMap.mem_entries_of_get? _ hg)
            have hm := Nat.le_max_right 1 mo.size
            simp only at hv1 hv2 hv3 hb
            exact ⟨hv3, by omega⟩
          rcases hsafe with (h | h) | h
          · exact evalICmp_reloc h hvb
          · exact evalICmp_reloc_cross h hv.2 hvb
          · exact evalICmp_reloc_far h hv.2 (fun id mo hg hk => by
              obtain ⟨hv1, hv2, hv3⟩ := hv.1 (id, mo) (AssocMap.mem_entries_of_get? _ hg) hk
              have hb := hbits (id, mo) (AssocMap.mem_entries_of_get? _ hg)
              simp only at hv1 hv2 hv3 hb
              exact ⟨hv3, by omega⟩)
        · cases h
      · cases h
    · cases h
  · cases h

mutual
theorem relocV_id {objs : AssocMap AllocId MemoryObject} {k0 : AllocId} {β : AllocId → Nat} :
    ∀ v, ptrIdsBelow k0 v = true → relocV objs k0 β v = v
  | .ptr as (.value p), h => by
    simp only [ptrIdsBelow] at h
    simp only [relocV]
    congr 2
    unfold relocPtr
    split
    · rename_i id hp
      rw [hp] at h
      simp only [decide_eq_true_eq] at h
      rw [if_neg (Nat.not_le.mpr h)]
    · rfl
  | .ptr _ .poison, _ => rfl
  | .bv _ _, _ => rfl
  | .byte _ _, _ => rfl
  | .float _ _, _ => rfl
  | .void, _ => rfl
  | .vector t es, h => by
    simp only [relocV]; rw [relocVs_id es (by simpa only [ptrIdsBelow] using h)]
  | .array t es, h => by
    simp only [relocV]; rw [relocVs_id es (by simpa only [ptrIdsBelow] using h)]
  | .struct pk ts es, h => by
    simp only [relocV]; rw [relocVs_id es (by simpa only [ptrIdsBelow] using h)]
theorem relocVs_id {objs : AssocMap AllocId MemoryObject} {k0 : AllocId} {β : AllocId → Nat} :
    ∀ vs, ptrIdsBelowL k0 vs = true → relocVs objs k0 β vs = vs
  | [], _ => rfl
  | v :: vs, h => by
    simp only [ptrIdsBelowL, Bool.and_eq_true] at h
    simp only [relocVs]
    rw [relocV_id v h.1, relocVs_id vs h.2]
end

theorem mapVals_id {α β : Type} (m : AssocMap α β) : m.mapVals (fun _ v => v) = m := by
  simp [AssocMap.mapVals]

/-- A configuration without relocatable objects or pointers to them is its own relocation (with
its own bump pointer): the start of a certified run. -/
theorem relocCfg_self {k0 : AllocId} {β : AllocId → Nat} {st : MachineState}
    (hobj : (st.memory.objects.entries.all fun e => decide (e.1 < k0)) = true)
    (hptr : framesPtrIdsBelow k0 st.frames = true)
    (hhist : histPtrIdsBelow k0 st.extHistory = true) :
    relocCfg k0 β st.memory.nextAddr (.running st) = .running st := by
  simp only [relocCfg, Config.running.injEq]
  have ho : relocObjs k0 β st.memory.objects = st.memory.objects := by
    unfold relocObjs
    rw [AssocMap.mapVals_congr _ _ (fun _ v => v) (fun e he => by
      have := List.all_eq_true.mp hobj e he
      simp only [decide_eq_true_eq] at this
      simp only [if_neg (Nat.not_le.mpr this)])]
    exact mapVals_id _
  have hf : st.frames.map (relocFrame st.memory.objects k0 β) = st.frames := by
    conv => rhs; rw [← List.map_id st.frames]
    apply List.map_congr_left
    intro f hf
    have hregs := List.all_eq_true.mp hptr f hf
    simp only [relocFrame, id]
    rw [AssocMap.mapVals_congr f.registers (fun _ v => relocV st.memory.objects k0 β v) (fun _ v => v)
      (fun e he => relocV_id e.2 (List.all_eq_true.mp hregs e he)), mapVals_id]
  have hh : relocHist st.memory.objects k0 β st.extHistory = st.extHistory := by
    conv => rhs; rw [← List.map_id st.extHistory]
    rw [relocHist_eq_map]
    apply List.map_congr_left
    intro c hc
    rw [relocVs_id c.2.1 (List.all_eq_true.mp hhist c hc)]
    rfl
  rw [hf, hh]
  simp only [relocMem, ho]

/-- The final memory of a halted configuration (for stating a certificate's final configuration
without quoting the memory). -/
def _root_.LeanNanoLlvm.Semantics.Config.haltedMem! : Config → MemoryState
  | .halted _ m => m
  | _ => {}

/-- The bump pointer of a running configuration. -/
def _root_.LeanNanoLlvm.Semantics.Config.nextAddr! : Config → Nat
  | .running st => st.memory.nextAddr
  | _ => 0

/-- The first relocatable allocation id of a running configuration (its next allocation). -/
def _root_.LeanNanoLlvm.Semantics.Config.nextAllocId! : Config → AllocId
  | .running st => st.memory.nextAllocId
  | _ => 0

/-- Decidable form of the premises of `relocCfg_self`. -/
def startCheck (k0 : AllocId) : Config → Bool
  | .running st => (st.memory.objects.entries.all fun e => decide (e.1 < k0)) &&
      framesPtrIdsBelow k0 st.frames && histPtrIdsBelow k0 st.extHistory
  | _ => false

/-- Replace only the bump pointer `nextAddr` of a running configuration (leaving objects, frames,
and history untouched). -/
def _root_.LeanNanoLlvm.Semantics.Config.withNextAddr (n : Nat) : Config → Config
  | .running st => .running { st with memory := { st.memory with nextAddr := n } }
  | c => c

theorem relocCfg_withNextAddr {k0 : AllocId} {β : AllocId → Nat} {n : Nat} {st : MachineState}
    (hobj : (st.memory.objects.entries.all fun e => decide (e.1 < k0)) = true)
    (hptr : framesPtrIdsBelow k0 st.frames = true)
    (hhist : histPtrIdsBelow k0 st.extHistory = true) :
    relocCfg k0 β n (.running st) = (Config.running st).withNextAddr n := by
  simp only [relocCfg, Config.withNextAddr, Config.running.injEq]
  have ho : relocObjs k0 β st.memory.objects = st.memory.objects := by
    unfold relocObjs
    rw [AssocMap.mapVals_congr _ _ (fun _ v => v) (fun e he => by
      have := List.all_eq_true.mp hobj e he
      simp only [decide_eq_true_eq] at this
      simp only [if_neg (Nat.not_le.mpr this)])]
    exact mapVals_id _
  have hf : st.frames.map (relocFrame st.memory.objects k0 β) = st.frames := by
    conv => rhs; rw [← List.map_id st.frames]
    apply List.map_congr_left
    intro f hf
    have hregs := List.all_eq_true.mp hptr f hf
    simp only [relocFrame, id]
    rw [AssocMap.mapVals_congr f.registers (fun _ v => relocV st.memory.objects k0 β v) (fun _ v => v)
      (fun e he => relocV_id e.2 (List.all_eq_true.mp hregs e he)), mapVals_id]
  have hh : relocHist st.memory.objects k0 β st.extHistory = st.extHistory := by
    conv => rhs; rw [← List.map_id st.extHistory]
    rw [relocHist_eq_map]
    apply List.map_congr_left
    intro c hc
    rw [relocVs_id c.2.1 (List.all_eq_true.mp hhist c hc)]
    rfl
  rw [hf, hh]
  simp only [relocMem, ho]

theorem relocCfg_withNextAddr_of_check {k0 : AllocId} {β : AllocId → Nat} {n : Nat} {c : Config}
    (h : startCheck k0 c = true) : relocCfg k0 β n c = c.withNextAddr n := by
  cases c with
  | running st =>
    simp only [startCheck, Bool.and_eq_true] at h
    exact relocCfg_withNextAddr h.1.1 h.1.2 h.2
  | _ => simp [startCheck] at h

theorem relocCfg_self_of_check {k0 : AllocId} {β : AllocId → Nat} {c : Config}
    (h : startCheck k0 c = true) : relocCfg k0 β c.nextAddr! c = c := by
  cases c with
  | running st =>
    simp only [startCheck, Bool.and_eq_true] at h
    exact relocCfg_self h.1.1 h.1.2 h.2
  | _ => simp [startCheck] at h

/-- Fast path for `RelocStep.of_exec` when neither `c` nor `succCfg c` contains any relocatable
object (`startCheck k0`): avoids `relocObjs` / `relocFrames` in kernel `isDefEq` so `objects`
stays pointer-identical across both sides of the equation. -/
theorem RelocStep.of_exec_unmoved {k0 : AllocId} {c : Config}
    (hc : startCheck k0 c = true)
    (hs : startCheck k0 (succCfg c) = true)
    (hcf : ∀ n, (c.withNextAddr n).nextChoiceFree = true)
    (hex : ∀ o n, (execStep o (c.withNextAddr n)).1 = none ∧
      (execStep o (c.withNextAddr n)).2.1.erase = ((succCfg c).withNextAddr n).erase)
    (hgeo : geometryKept c (succCfg c) = true) : RelocStep k0 c (succCfg c) := by
  have hrun : c.isRunningB = true := by
    cases c <;> simp [startCheck, Config.isRunningB] at hc ⊢
  refine RelocStep.of_exec hrun (fun β n => ?_) (fun o β n => ?_) hgeo
  · rw [relocCfg_withNextAddr_of_check hc]; exact hcf n
  · rw [relocCfg_withNextAddr_of_check hc, relocCfg_withNextAddr_of_check hs]; exact hex o n
end LeanNanoLlvm.Refinement
