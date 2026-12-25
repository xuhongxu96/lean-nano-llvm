import LeanNanoLlvm.Semantics.Exec.Helpers

/-! # Executable Semantics: Instruction, Terminator, and Single-Step Evaluators -/

namespace LeanNanoLlvm.Semantics

open AST

/-! ### Executable Instruction, Terminator, and Single-Step Functions -/

/-- Kernel-reducible single-instruction step (mirroring `StepInstr`). -/
def execInstr (st : MachineState) (frame : CallFrame) (callers : List CallFrame)
    (iid : InstructionId) (rest : Code) (instr : Instruction) (o : OracleState) :
    Option TraceEvent × Config × OracleState :=
  let dl := st.dataLayout
  let cfg := st.config
  let regs := frame.registers
  match instr with
  | .intBinaryOp op ty e1 e2 =>
    match execExp dl cfg regs st.memory ty e1 o with
    | .error err => (none, Config.ofError err, o)
    | .ok (v1, m1, o1) =>
      match execExp dl cfg regs m1 ty e2 o1 with
      | .error err => (none, Config.ofError err, o1)
      | .ok (v2, m2, o2) =>
        match liftBinaryPure ty.scalarType v1 v2 (evalIntBinaryScalarPure op) with
        | .ok res => (none, finishRegInstr st frame callers rest iid res m2, o2)
        | .error err => (none, Config.ofError err, o2)
  | .floatUnaryOp op ty e =>
    match execExp dl cfg regs st.memory ty e o with
    | .error err => (none, Config.ofError err, o)
    | .ok (v, m1, o1) =>
      match evalFloatUnaryExec op ty v o1 with
      | .ok (res, o2) => (none, finishRegInstr st frame callers rest iid res m1, o2)
      | .error err => (none, Config.ofError err, o1)
  | .floatBinaryOp op ty e1 e2 =>
    match execExp dl cfg regs st.memory ty e1 o with
    | .error err => (none, Config.ofError err, o)
    | .ok (v1, m1, o1) =>
      match execExp dl cfg regs m1 ty e2 o1 with
      | .error err => (none, Config.ofError err, o1)
      | .ok (v2, m2, o2) =>
        match evalFloatBinaryExec (frameDenormalCfg st frame) op ty v1 v2 o2 with
        | .ok (res, o3) => (none, finishRegInstr st frame callers rest iid res m2, o3)
        | .error err => (none, Config.ofError err, o2)
  | .icmp ss pred ty e1 e2 =>
    match execExp dl cfg regs st.memory ty e1 o with
    | .error err => (none, Config.ofError err, o)
    | .ok (v1, m1, o1) =>
      match execExp dl cfg regs m1 ty e2 o1 with
      | .error err => (none, Config.ofError err, o1)
      | .ok (v2, m2, o2) =>
        match liftBinaryPure .i1 v1 v2 (evalICmpScalarPure dl ss pred) with
        | .ok res => (none, finishRegInstr st frame callers rest iid res m2, o2)
        | .error err => (none, Config.ofError err, o2)
  | .fcmp fmf pred ty e1 e2 =>
    match execExp dl cfg regs st.memory ty e1 o with
    | .error err => (none, Config.ofError err, o)
    | .ok (v1, m1, o1) =>
      match execExp dl cfg regs m1 ty e2 o1 with
      | .error err => (none, Config.ofError err, o1)
      | .ok (v2, m2, o2) =>
        match evalFCmpExec (frameDenormalCfg st frame) fmf pred v1 v2 o2 with
        | .ok (res, o3) => (none, finishRegInstr st frame callers rest iid res m2, o3)
        | .error err => (none, Config.ofError err, o2)
  | .conversionOp op fromTy e toTy =>
    match execExp dl cfg regs st.memory fromTy e o with
    | .error err => (none, Config.ofError err, o)
    | .ok (v, m1, o1) =>
      match evalConversionExec dl (frameDenormalCfg st frame) m1 op fromTy v toTy o1 with
      | .ok (res, m2, o2) => (none, finishRegInstr st frame callers rest iid res m2, o2)
      | .error err => (none, Config.ofError err, o1)
  | .select fmf condTy cond valTy tv fv =>
    match execExp dl cfg regs st.memory condTy cond o with
    | .error err => (none, Config.ofError err, o)
    | .ok (cV, m1, o1) =>
      match execExp dl cfg regs m1 valTy tv o1 with
      | .error err => (none, Config.ofError err, o1)
      | .ok (tV, m2, o2) =>
        match execExp dl cfg regs m2 valTy fv o2 with
        | .error err => (none, Config.ofError err, o2)
        | .ok (fV, m3, o3) =>
          match evalSelectPure cV tV fV with
          | .error err => (none, Config.ofError err, o3)
          | .ok rawRes =>
            match applyInputFMFExec fmf valTy rawRes o3 with
            | .ok (res, o4) => (none, finishRegInstr st frame callers rest iid res m3, o4)
            | .error err => (none, Config.ofError err, o3)
  | .phi _ _ _ _ =>
    (none, .staticError "Unexpected phi instruction outside block entry", o)
  | .alloca allocTy numEl? align? addrSpace =>
    let cntRes : Except ExecError (Nat × MemoryState × OracleState) :=
      match numEl? with
      | none => .ok (1, st.memory, o)
      | some (nTy, nExp) =>
        match execExp dl cfg regs st.memory nTy nExp o with
        | .error err => .error err
        | .ok (nVal, m1, o1) =>
          match nVal with
          | .bv _ .poison => .error (.immediateUB "Alloca with poison array size.")
          | .bv _ (.value bv) => .ok (bv.toNat, m1, o1)
          | _ => .error (.staticError "alloca array size must be an integer")
    match cntRes with
    | .error err => (none, Config.ofError err, o)
    | .ok (count, m1, o1) =>
      let totalSize := dl.typeAllocSize allocTy * count
      let effAlign := align?.getD (dl.typePrefAlign allocTy)
      let name := match iid with | .id rid => rid.toString | .void n => s!"alloca.{n}"
      match m1.allocate dl cfg totalSize effAlign name addrSpace (allocaInitKind frame.defn iid) .stack false with
      | .ok (obj, mem') =>
        (none, finishRegInstr st frame callers rest iid
          (.ptr addrSpace (.value (MemoryState.derivePointer dl obj)))
          mem' (obj.allocId :: frame.frameAllocas), o1)
      | .error err => (none, Config.ofError err, o1)
  | .load ty ptrTy ptrExp align? isVol noundef md =>
    match execExp dl cfg regs st.memory ptrTy ptrExp o with
    | .error err => (none, Config.ofError err, o)
    | .ok (ptrVal, m1, o1) =>
      match ptrVal with
      | .ptr _ .poison => (none, .ub "Invalid memory access with a poison pointer.", o1)
      | .ptr _ (.value p) =>
        let effAlign := align?.getD (dl.typeABIAlign ty)
        let storeSize := dl.typeStoreSize ty
        match m1.verifyMemAccess p storeSize effAlign false with
        | .error err => (none, Config.ofError err, o1)
        | .ok (mo, offset) =>
          let rawBytes := MemoryState.readObjectBytes mo offset storeSize
          let ev := if isVol then some (.volatileLoad mo.addrSpace p.addr.toNat rawBytes) else none
          match bytesToValue dl cfg rawBytes ty o1 with
          | (rawVal, hasUndef, o2) =>
            match loadValueChecks dl m1 ty rawVal hasUndef noundef md with
            | .error err => (ev, Config.ofError err, o2)
            | .ok val =>
                (ev, finishRegInstr st frame callers rest iid val (m1.bindWildcard p.prov mo.allocId), o2)
      | _ => (none, .staticError s!"Expected pointer in load, got {ptrVal}", o1)
  | .store valTy valExp ptrTy ptrExp align? isVol =>
    match execExp dl cfg regs st.memory valTy valExp o with
    | .error err => (none, Config.ofError err, o)
    | .ok (val, m1, o1) =>
      match execExp dl cfg regs m1 ptrTy ptrExp o1 with
      | .error err => (none, Config.ofError err, o1)
      | .ok (ptrVal, m2, o2) =>
        match ptrVal with
        | .ptr _ .poison => (none, .ub "Invalid memory access with a poison pointer.", o2)
        | .ptr _ (.value p) =>
          let effAlign := align?.getD (dl.typeABIAlign valTy)
          let storeSize := dl.typeStoreSize valTy
          match m2.verifyMemAccess p storeSize effAlign true with
          | .error err => (none, Config.ofError err, o2)
          | .ok (mo, offset) =>
            let rawBytes := valueToBytes dl cfg val valTy
            let ev := if isVol then some (.volatileStore mo.addrSpace p.addr.toNat rawBytes) else none
            (ev, finishVoidInstr st frame callers rest ((m2.bindWildcard p.prov mo.allocId).writeObjectBytes mo.allocId offset rawBytes), drawPtrTags val o2)
        | _ => (none, .staticError s!"Expected pointer in store, got {ptrVal}", o2)
  | .getelementptr flags baseTy ptrTy ptrExp idxs =>
    match execExp dl cfg regs st.memory ptrTy ptrExp o with
    | .error err => (none, Config.ofError err, o)
    | .ok (baseVal, m1, o1) =>
      match execExpList dl cfg regs m1 idxs o1 with
      | .error err => (none, Config.ofError err, o1)
      | .ok (idxVals, m2, o2) =>
        match evalGEPValuesPure dl m2 flags baseTy ptrTy baseVal idxVals with
        | .ok res => (none, finishRegInstr st frame callers rest iid res m2, o2)
        | .error err => (none, Config.ofError err, o2)
  | .extractvalue aggTy aggExp idxs =>
    match execExp dl cfg regs st.memory aggTy aggExp o with
    | .error err => (none, Config.ofError err, o)
    | .ok (aggV, m1, o1) =>
      match extractValueAux aggV idxs with
      | .ok res => (none, finishRegInstr st frame callers rest iid res m1, o1)
      | .error err => (none, Config.ofError err, o1)
  | .insertvalue aggTy aggExp valTy valExp idxs =>
    match execExp dl cfg regs st.memory aggTy aggExp o with
    | .error err => (none, Config.ofError err, o)
    | .ok (aggV, m1, o1) =>
      match execExp dl cfg regs m1 valTy valExp o1 with
      | .error err => (none, Config.ofError err, o1)
      | .ok (insV, m2, o2) =>
        match insertValueAux aggV insV idxs with
        | .ok res => (none, finishRegInstr st frame callers rest iid res m2, o2)
        | .error err => (none, Config.ofError err, o2)
  | .extractelement vecTy vecExp idxTy idxExp =>
    match execExp dl cfg regs st.memory vecTy vecExp o with
    | .error err => (none, Config.ofError err, o)
    | .ok (vecV, m1, o1) =>
      match execExp dl cfg regs m1 idxTy idxExp o1 with
      | .error err => (none, Config.ofError err, o1)
      | .ok (idxV, m2, o2) =>
        match evalExtractElementPure vecV idxV with
        | .ok res => (none, finishRegInstr st frame callers rest iid res m2, o2)
        | .error err => (none, Config.ofError err, o2)
  | .insertelement vecTy vecExp valTy valExp idxTy idxExp =>
    match execExp dl cfg regs st.memory vecTy vecExp o with
    | .error err => (none, Config.ofError err, o)
    | .ok (vecV, m1, o1) =>
      match execExp dl cfg regs m1 valTy valExp o1 with
      | .error err => (none, Config.ofError err, o1)
      | .ok (valV, m2, o2) =>
        match execExp dl cfg regs m2 idxTy idxExp o2 with
        | .error err => (none, Config.ofError err, o2)
        | .ok (idxV, m3, o3) =>
          match evalInsertElementPure vecV valV idxV with
          | .ok res => (none, finishRegInstr st frame callers rest iid res m3, o3)
          | .error err => (none, Config.ofError err, o3)
  | .shufflevector vecTy e1 e2 mask =>
    match execExp dl cfg regs st.memory vecTy e1 o with
    | .error err => (none, Config.ofError err, o)
    | .ok (v1, m1, o1) =>
      match execExp dl cfg regs m1 vecTy e2 o1 with
      | .error err => (none, Config.ofError err, o1)
      | .ok (v2, m2, o2) =>
        match evalShuffleVectorPure v1 v2 mask with
        | .ok res => (none, finishRegInstr st frame callers rest iid res m2, o2)
        | .error err => (none, Config.ofError err, o2)
  | .freeze (ty, e) =>
    match execExp dl cfg regs st.memory ty e o with
    | .error err => (none, Config.ofError err, o)
    | .ok (val, m1, o1) =>
      match freezeValue dl cfg val o1 with
      | (frozen, o2) => (none, finishRegInstr st frame callers rest iid frozen m1, o2)
  | .bitinsert baseTy base valTy val offTy off =>
    match execExp dl cfg regs st.memory baseTy base o with
    | .error err => (none, Config.ofError err, o)
    | .ok (vBase, m1, o1) =>
      match execExp dl cfg regs m1 valTy val o1 with
      | .error err => (none, Config.ofError err, o1)
      | .ok (vVal, m2, o2) =>
        match execExp dl cfg regs m2 offTy off o2 with
        | .error err => (none, Config.ofError err, o2)
        | .ok (vOff, m3, o3) =>
          match evalBitInsertPure dl baseTy valTy vBase vVal vOff with
          | .ok res => (none, finishRegInstr st frame callers rest iid res m3, drawPtrTags vVal o3)
          | .error err => (none, Config.ofError err, o3)
  | .bitextract retTy srcTy src offTy off =>
    match execExp dl cfg regs st.memory srcTy src o with
    | .error err => (none, Config.ofError err, o)
    | .ok (vSrc, m1, o1) =>
      match execExp dl cfg regs m1 offTy off o1 with
      | .error err => (none, Config.ofError err, o1)
      | .ok (vOff, m2, o2) =>
        match evalBitExtractPure dl retTy vSrc vOff with
        | .ok res => (none, finishRegInstr st frame callers rest iid res m2, o2)
        | .error err => (none, Config.ofError err, o2)
  | .call retTy fmf calleeExp args retAttrs bundles isNoRet site =>
    match execCallArgs dl cfg regs (st.memory.hide (tailHidden site frame)) args o with
    | .error err => (none, Config.ofError err, o)
    | .ok (argVals, m1, o1) =>
      match execCallee dl cfg regs m1 calleeExp o1 with
      | .error err => (none, Config.ofError err, o1)
      | .ok (fid, m2, o2) =>
        let fname := fid.toString
        let allowLib := st.allowLibcallsFor fid
        if allowLib && isAllocLibcall fname then
          match execAllocLibcall dl cfg m2 (heapObjName iid) fname retTy argVals with
          | some (.ok (rawRet, m3)) =>
            match applyRetFMFAndAttrsPure dl m3 retTy fmf retAttrs rawRet with
            | .ok finalRet => (none, finishBuiltinCall st frame callers rest iid retTy fid argVals isNoRet finalRet (m3.unhide (tailHidden site frame)), o2)
            | .error err => (none, Config.ofError err, o2)
          | some (.error err) => (none, Config.ofError err, o2)
          | none => (none, .staticError s!"Internal error: alloc libcall {fname}", o2)
        else
          match specLoadOracleCall? st m2 fname argVals with
          | some (oracleDef, ptrVal, revVal, oracleArgs) =>
            if cfg.maxStackDepth != 0 && st.frames.length ≥ cfg.maxStackDepth then
              (none, .resourceError .stackOverflow, o2)
            else
              match mkCallEntryFrameWithMem dl cfg m2 (oracleDef.retType?.getD (.ret (.int 64))) ((args.drop 3).map (fun a => a.2.2)) oracleDef oracleArgs oracleDef.prototype.callingConv (tailHidden site frame) with
              | .error err => (none, Config.ofError err, o2)
              | .ok (calleeFrame, m3) =>
                let caller' := (frame.advance rest frame.registers frame.frameAllocas).withReturnDest
                  (some { destId := iid, retTy := retTy, fmf := fmf, retAttrs := retAttrs, isNoReturn := isNoRet, specLoad? := some (ptrVal, revVal), hidden := tailHidden site frame })
                (none, .running (st.withFramesAndMemory (calleeFrame :: caller' :: callers) m3), o2)
          | none =>
          match evalNonAllocIntrinsicExec? dl (frameDenormalCfg st frame) m2 fname retTy fmf argVals o2 allowLib (callCtx frame args) with
          | some (.ok (rawRet, m3, o3)) =>
            let effBundles := if strEq fname "llvm.assume" then bundles else []
            match execAssumeBundles dl cfg regs m3 effBundles o3 with
            | .error err => (none, Config.ofError err, o3)
            | .ok (m4, o4) =>
              match applyRetFMFAndAttrsPure dl m4 retTy fmf retAttrs rawRet with
              | .ok finalRet => (none, finishBuiltinCall st frame callers rest iid retTy fid argVals isNoRet finalRet (m4.unhide (tailHidden site frame)), o4)
              | .error err => (none, Config.ofError err, o4)
          | some (.error err) => (none, Config.ofError err, o2)
          | none =>
            match st.functions.get? fid with
            | none =>
              let r := externalCallStep st frame callers iid rest fid retTy
                (noundefArgVals cfg (declArgAttrs st fid) args argVals) site.fnTy? m2
                (args.map (fun a => a.2.2)) fmf retAttrs site.noWrites isNoRet
              (r.1, r.2, o2)
            | some calleeDef =>
              if cfg.maxStackDepth != 0 && st.frames.length ≥ cfg.maxStackDepth then
                (none, .resourceError .stackOverflow, o2)
              else
                match mkCallEntryFrameWithMem dl cfg m2 retTy (args.map (fun a => a.2.2)) calleeDef (noundefArgVals cfg calleeDef.prototype.argAttrs args argVals) site.callingConv (tailHidden site frame) site.fnTy? with
                | .error err => (none, Config.ofError err, o2)
                | .ok (calleeFrame, m3) =>
                  let caller' := (frame.advance rest frame.registers frame.frameAllocas).withReturnDest
                    (some { destId := iid, retTy := retTy, fmf := fmf, retAttrs := retAttrs, isNoReturn := isNoRet, hidden := tailHidden site frame })
                  (none, .running (st.withFramesAndMemory (calleeFrame :: caller' :: callers) m3), o2)

/-- Kernel-reducible block-terminator step (mirroring `StepTerm`). -/
def execTerm (st : MachineState) (frame : CallFrame) (callers : List CallFrame)
    (_tid : InstructionId) (term : Terminator) (o : OracleState) : Config × OracleState :=
  let dl := st.dataLayout
  let cfg := st.config
  let regs := frame.registers
  match term with
  | .retVoid =>
    if frame.defn.retType? = some .void then
      (execRet st frame callers .void .void st.memory, o)
    else
      (.staticError s!"Expected return type mismatch for ret void in @{frame.defn.prototype.name}", o)
  | .ret (ty, e) =>
    if frame.defn.retType? = some (.ret ty) then
      match execExp dl cfg regs st.memory ty (noundefOperand cfg (retAttrsAtReturn frame callers) e) o with
      | .error err => (Config.ofError err, o)
      | .ok (retVal, m1, o1) => (execRet st frame callers (.ret ty) retVal m1, o1)
    else
      (.staticError s!"Expected return type mismatch for ret [{ty.print}] in @{frame.defn.prototype.name}", o)
  | .br dest =>
    execJump st frame callers st.memory dest o
  | .condBr condExp tDest fDest =>
    match execExp dl cfg regs st.memory .i1 (strictOperand cfg condExp) o with
    | .error err => (Config.ofError err, o)
    | .ok (condVal, m1, o1) =>
      match condVal with
      | .bv 1 .poison => (.ub "Branch on poison condition", o1)
      | .bv 1 (.value b) => execJump st frame callers m1 (if b != 0 then tDest else fDest) o1
      | other => (.staticError s!"Expected i1 condition in br, got {other}", o1)
  | .switch ty condExp defDest cases =>
    match execExp dl cfg regs st.memory ty (strictOperand cfg condExp) o with
    | .error err => (Config.ofError err, o)
    | .ok (condVal, m1, o1) =>
      match condVal with
      | .bv _ .poison => (.ub "Switch on poison condition", o1)
      | .bv w (.value bv) =>
        let dest := match cases.find? (fun (cv, _) => BitVec.ofInt w cv == bv) with
          | some (_, lbl) => lbl
          | none => defDest
        execJump st frame callers m1 dest o1
      | other => (.staticError s!"Expected integer condition in switch, got {other}", o1)
  | .indirectBr addrExp dests =>
    match execExp dl cfg regs st.memory (.ptr dl.programAddrSpace) addrExp o with
    | .error err => (Config.ofError err, o)
    | .ok (addrVal, m1, o1) =>
      match addrVal with
      | .ptr _ .poison => (.ub "Indirect branch on poison", o1)
      | .ptr _ (.value p) =>
        match dests.find? (fun d => m1.addrToFunc.get? p.addr.toNat == some (blockAddrKey frame.defn.prototype.name d)) with
        | some dest => execJump st frame callers m1 dest o1
        | none => (.ub (if (m1.addrToFunc.get? p.addr.toNat).isSome then "Indirect branch on unlisted target BB." else "Indirect branch on invalid target BB."), o1)
      | other => (.staticError s!"Expected pointer in indirectbr, got {other}", o1)
  | .unreachable =>
    (.ub "Unreachable code.", o)

/-- Kernel-reducible single small-step transition (mirroring `Step`). -/
def execStep (o : OracleState) (c : Config) : Option TraceEvent × Config × OracleState :=
  match c with
  | .running st =>
    match st.frames with
    | [] => (none, .staticError "Empty call stack", o)
    | frame :: callers =>
      match frame.remainingCode with
      | (iid, instr) :: rest => execInstr st frame callers iid rest instr o
      | [] =>
        match frame.terminator with
        | (tid, term) =>
          match execTerm st frame callers tid term o with
          | (c', o') => (none, c', o')
  | other => (none, other, o)

end LeanNanoLlvm.Semantics
