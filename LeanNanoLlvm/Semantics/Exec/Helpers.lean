import LeanNanoLlvm.Semantics.Exec.Expr

/-! # Executable Semantics: Call Args, Phis, Callee, Jump, Assume Bundles, and Return + Soundness -/

namespace LeanNanoLlvm.Semantics

open AST

/-! ### Executable Call-Arg, Phi, Callee, Jump, and Return Helpers -/

def execCallArgs (dl : DataLayout) (cfg : SemanticsConfig)
    (regs : AssocMap Identifier RegisterValue) (mem : MemoryState) :
    List (LlvmType × Exp × List ValueAttr) → OracleState →
    Except ExecError (List RegisterValue × MemoryState × OracleState)
  | [], o => .ok ([], mem, o)
  | (ty, e, attrs) :: rest, o =>
    match execExp dl cfg regs mem ty (noundefOperand cfg attrs e) o with
    | .error err => .error err
    | .ok (rawV, m1, o1) =>
      match applyValueAttrsPure dl m1 ty rawV (byvalDeferredAttrs attrs) with
      | .error err => .error err
      | .ok v =>
        match execCallArgs dl cfg regs m1 rest o1 with
        | .error err => .error err
        | .ok (vs, m2, o2) => .ok (v :: vs, m2, o2)

theorem execCallArgs_sound (dl : DataLayout) (cfg : SemanticsConfig)
    (regs : AssocMap Identifier RegisterValue) :
    ∀ (mem : MemoryState) (args : List (LlvmType × Exp × List ValueAttr)) (o : OracleState),
      EvalCallArgs dl cfg regs mem args (stripOracle (execCallArgs dl cfg regs mem args o))
  | mem, [], _ => EvalCallArgs.nil
  | mem, (ty, e, attrs) :: rest, o => by
    unfold execCallArgs
    have ih1 := execExp_sound dl cfg regs mem ty (noundefOperand cfg attrs e) o
    cases h1 : execExp dl cfg regs mem ty (noundefOperand cfg attrs e) o with
    | error err => rw [h1] at ih1; exact EvalCallArgs.cons_exp_err ih1
    | ok p1 =>
      rw [h1] at ih1; obtain ⟨rawV, m1, o1⟩ := p1; dsimp only at ih1 ⊢
      cases hattr : applyValueAttrsPure dl m1 ty rawV (byvalDeferredAttrs attrs) with
      | error err => exact EvalCallArgs.cons_attr_err ih1 hattr
      | ok v =>
        have ih2 := execCallArgs_sound dl cfg regs m1 rest o1
        cases h2 : execCallArgs dl cfg regs m1 rest o1 with
        | error err => rw [h2] at ih2; exact EvalCallArgs.cons_tail_err ih1 hattr ih2
        | ok p2 =>
          rw [h2] at ih2; obtain ⟨vs, m2, o2⟩ := p2; dsimp only at ih2 ⊢
          exact EvalCallArgs.cons_ok ih1 hattr ih2

def execPhis (dl : DataLayout) (cfg : SemanticsConfig)
    (regs : AssocMap Identifier RegisterValue) (predId : BlockId) (mem : MemoryState) :
    Code → OracleState → Except ExecError (List (RawId × RegisterValue) × MemoryState × OracleState)
  | [], o => .ok ([], mem, o)
  | (iid, instr) :: rest, o =>
    match instr with
    | .phi ty fmf incs md =>
      match iid with
      | .void _ => .error (.staticError "phi instruction must have a local register id")
      | .id rid =>
        match incs.find? (fun (_, b) => b == predId) with
        | none => .error (.staticError s!"phi node %{rid} has no incoming value for predecessor %{predId}")
        | some (incExp, _) =>
          match execExp dl cfg regs mem ty incExp o with
          | .error err => .error err
          | .ok (rawV, m1, o1) =>
            match applyInputFMFExec fmf ty rawV o1 with
            | .error err => .error err
            | .ok (v1, o2) =>
              match applyValueAttrsPure dl m1 ty v1 md with
              | .error err => .error err
              | .ok v =>
                match execPhis dl cfg regs predId m1 rest o2 with
                | .error err => .error err
                | .ok (ups, m2, o3) => .ok ((rid, v) :: ups, m2, o3)
    | _ => .error (.staticError "Non-phi instruction in phi prefix")

theorem execPhis_sound (dl : DataLayout) (cfg : SemanticsConfig)
    (regs : AssocMap Identifier RegisterValue) (predId : BlockId) :
    ∀ (mem : MemoryState) (phis : Code) (o : OracleState),
      EvalPhis dl cfg regs predId mem phis (stripOracle (execPhis dl cfg regs predId mem phis o))
  | mem, [], _ => EvalPhis.nil
  | mem, (iid, instr) :: rest, o => by
    unfold execPhis
    cases instr with
    | phi ty fmf incs md =>
      dsimp only
      cases iid with
      | void n => exact EvalPhis.cons_void_err
      | id rid =>
        dsimp only
        cases hfind : incs.find? (fun (_, b) => b == predId) with
        | none => exact EvalPhis.cons_missing_pred hfind
        | some pair =>
          obtain ⟨incExp, b⟩ := pair; dsimp only
          have ih1 := execExp_sound dl cfg regs mem ty incExp o
          cases h1 : execExp dl cfg regs mem ty incExp o with
          | error err => rw [h1] at ih1; exact EvalPhis.cons_exp_err hfind ih1
          | ok p1 =>
            rw [h1] at ih1; obtain ⟨rawV, m1, o1⟩ := p1; dsimp only at ih1 ⊢
            cases hfmf : applyInputFMFExec fmf ty rawV o1 with
            | error err => exact EvalPhis.cons_fmf_err hfind ih1 ⟨o1, hfmf⟩
            | ok p2 =>
              obtain ⟨v1, o2⟩ := p2; dsimp only
              cases hmd : applyValueAttrsPure dl m1 ty v1 md with
              | error err => exact EvalPhis.cons_md_err hfind ih1 ⟨o1, o2, hfmf⟩ hmd
              | ok v =>
                have ih2 := execPhis_sound dl cfg regs predId m1 rest o2
                cases h2 : execPhis dl cfg regs predId m1 rest o2 with
                | error err => rw [h2] at ih2; exact EvalPhis.cons_tail_err hfind ih1 ⟨o1, o2, hfmf⟩ hmd ih2
                | ok p3 =>
                  rw [h2] at ih2; obtain ⟨ups, m2, o3⟩ := p3; dsimp only at ih2 ⊢
                  exact EvalPhis.cons_ok hfind ih1 ⟨o1, o2, hfmf⟩ hmd ih2
    | _ => exact EvalPhis.cons_nonphi_err (by intro _ _ _ _ h; cases h)

def execCallee (dl : DataLayout) (cfg : SemanticsConfig)
    (regs : AssocMap Identifier RegisterValue) (mem : MemoryState)
    (e : Exp) (o : OracleState) :
    Except ExecError (FunctionId × MemoryState × OracleState) :=
  match e with
  | .identifier (.global_id fid) => .ok (fid, mem, o)
  | other =>
    match execExp dl cfg regs mem (.ptr dl.programAddrSpace) other o with
    | .error err => .error err
    | .ok (ptrVal, m1, o1) =>
      match ptrVal with
      | .ptr _ .poison => .error (.immediateUB "Indirect call through poison function pointer")
      | .ptr _ (.value p) =>
        match m1.addrToFunc.get? p.addr.toNat with
        | some fid => .ok (fid, m1, o1)
        | none => .error (.immediateUB "Indirect call through invalid function pointer.")
      | _ => .error (.staticError "Invalid callee expression in call")

theorem execCallee_sound (dl : DataLayout) (cfg : SemanticsConfig)
    (regs : AssocMap Identifier RegisterValue) (mem : MemoryState)
    (e : Exp) (o : OracleState) :
    EvalCallee dl cfg regs mem e (stripOracle (execCallee dl cfg regs mem e o)) := by
  have hIndir : ∀ (hnot : ∀ fid', e ≠ .identifier (.global_id fid')),
      EvalCallee dl cfg regs mem e
        (stripOracle (match execExp dl cfg regs mem (.ptr dl.programAddrSpace) e o with
          | .error err => .error err
          | .ok (ptrVal, m1, o1) =>
            match ptrVal with
            | .ptr _ .poison => .error (.immediateUB "Indirect call through poison function pointer")
            | .ptr _ (.value p) =>
              match m1.addrToFunc.get? p.addr.toNat with
              | some fid => .ok (fid, m1, o1)
              | none => .error (.immediateUB "Indirect call through invalid function pointer.")
            | _ => .error (.staticError "Invalid callee expression in call"))) := by
    intro hnot
    have ih := execExp_sound dl cfg regs mem (.ptr dl.programAddrSpace) e o
    cases h1 : execExp dl cfg regs mem (.ptr dl.programAddrSpace) e o with
    | error err => rw [h1] at ih; exact EvalCallee.indirect_exp_err hnot ih
    | ok p1 =>
      rw [h1] at ih; obtain ⟨ptrVal, m1, o1⟩ := p1; dsimp only at ih ⊢
      cases ptrVal with
      | ptr as pv =>
        cases pv using PoisonOr.casesOn' with
        | poison => exact EvalCallee.indirect_poison hnot ih
        | value p =>
          dsimp only
          cases hg : m1.addrToFunc.get? p.addr.toNat with
          | some fid => exact EvalCallee.indirect_ok hnot ih hg
          | none => exact EvalCallee.indirect_bad_addr hnot ih hg
      | _ => exact EvalCallee.indirect_nonptr hnot ih (by intro _ _ h; cases h)
  cases e with
  | identifier id =>
    cases id with
    | global_id fid => exact EvalCallee.direct
    | local_id lid => exact hIndir (by intro _ h; cases h)
  | _ => exact hIndir (by intro _ h; cases h)

def execJump (st : MachineState) (frame : CallFrame) (callers : List CallFrame)
    (mem : MemoryState) (dest : BlockId) (o : OracleState) : Config × OracleState :=
  match frame.defn.findBlock? dest with
  | none => (.staticError s!"Unknown branch target label %{dest}", o)
  | some nextBlk =>
    match splitPhis nextBlk.code with
    | (phis, body) =>
      match execPhis st.dataLayout st.config frame.registers frame.curBlock mem phis o with
      | .error err => (Config.ofError err, o)
      | .ok (ups, mem', o') =>
        (.running (st.withFramesAndMemory
          (frame.jumpTo nextBlk.id body nextBlk.terminator (commitPhiUpdates frame.registers ups) :: callers) mem'), o')

theorem execJump_sound {st frame callers mem dest o c' o'}
    (h : execJump st frame callers mem dest o = (c', o')) :
    StepJump st frame callers mem dest c' := by
  unfold execJump at h
  cases hblk : frame.defn.findBlock? dest with
  | none => rw [hblk] at h; cases h; exact StepJump.missing_block hblk
  | some nextBlk =>
    rw [hblk] at h; dsimp only at h
    cases hsp : splitPhis nextBlk.code with
    | mk phis body =>
      rw [hsp] at h; dsimp only at h
      have ih := execPhis_sound st.dataLayout st.config frame.registers frame.curBlock mem phis o
      cases hp : execPhis st.dataLayout st.config frame.registers frame.curBlock mem phis o with
      | error err => rw [hp] at ih h; cases h; exact StepJump.phi_err hblk hsp ih
      | ok p =>
        rw [hp] at ih h; obtain ⟨ups, mem', o1⟩ := p; cases h
        exact StepJump.ok hblk hsp ih

def execAssumeBundles (dl : DataLayout) (cfg : SemanticsConfig)
    (regs : AssocMap Identifier RegisterValue) (mem : MemoryState) :
    List (String × List (LlvmType × Exp)) → OracleState →
    Except ExecError (MemoryState × OracleState)
  | [], o => .ok (mem, o)
  | (tag, bargs) :: rest, o =>
    if assumeBundleShouldEval tag then
      match execExpList dl cfg regs mem bargs o with
      | .error err => .error err
      | .ok (vals, m1, o1) =>
        match evalAssumeBundlePure dl m1 tag vals with
        | .error err => .error err
        | .ok () => execAssumeBundles dl cfg regs m1 rest o1
    else
      execAssumeBundles dl cfg regs mem rest o

theorem execAssumeBundles_sound (dl : DataLayout) (cfg : SemanticsConfig)
    (regs : AssocMap Identifier RegisterValue) :
    ∀ (mem : MemoryState) (bundles : List (String × List (LlvmType × Exp))) (o : OracleState),
      EvalAssumeBundles dl cfg regs mem bundles
        ((execAssumeBundles dl cfg regs mem bundles o).map Prod.fst)
  | mem, [], _ => EvalAssumeBundles.nil
  | mem, (tag, bargs) :: rest, o => by
    unfold execAssumeBundles
    by_cases htag : assumeBundleShouldEval tag = true
    · rw [if_pos htag]
      have ih1 := execExpList_sound dl cfg regs mem bargs o
      cases h1 : execExpList dl cfg regs mem bargs o with
      | error err => rw [h1] at ih1; exact EvalAssumeBundles.cons_eval_err htag ih1
      | ok p1 =>
        rw [h1] at ih1; obtain ⟨vals, m1, o1⟩ := p1; dsimp only at ih1 ⊢
        cases hchk : evalAssumeBundlePure dl m1 tag vals with
        | error err => exact EvalAssumeBundles.cons_check_err htag ih1 hchk
        | ok u =>
          cases u
          have ih2 := execAssumeBundles_sound dl cfg regs m1 rest o1
          cases h2 : execAssumeBundles dl cfg regs m1 rest o1 with
          | error err => rw [h2] at ih2; exact EvalAssumeBundles.cons_tail_err htag ih1 hchk ih2
          | ok p2 => rw [h2] at ih2; obtain ⟨m2, o2⟩ := p2; dsimp only [Except.map] at ih2 ⊢; exact EvalAssumeBundles.cons_ok htag ih1 hchk ih2
    · have htagF : assumeBundleShouldEval tag = false := Bool.eq_false_iff.mpr htag
      rw [if_neg htag]
      exact EvalAssumeBundles.cons_skip htagF (execAssumeBundles_sound dl cfg regs mem rest o)

def execRet (st : MachineState) (frame : CallFrame) (callers : List CallFrame)
    (retTy : LlvmRetType) (retVal : RegisterValue) (m1 : MemoryState) : Config :=
  let m2 := freeAllocaList m1 frame.frameAllocas
  match applyRetFMFAndAttrsPure st.dataLayout m2 retTy {} (retAttrsAtReturn frame callers) retVal with
  | .error err => Config.ofError err
  | .ok retVal1 =>
    match callers with
    | [] =>
      if frame.defn.prototype.isNoReturn then .ub "Return from a noreturn function/callsite"
      else .halted retVal1 m2
    | caller :: restCallers =>
      match caller.returnDest? with
      | none => .staticError "Missing return continuation on call stack"
      | some rd =>
        if frame.defn.prototype.isNoReturn || rd.isNoReturn then
          .ub "Return from a noreturn function/callsite"
        else
          match finishCallerReturn st.dataLayout st.config m2 rd retVal1 with
          | .error err => Config.ofError err
          | .ok retVal2 =>
            let regs' := match rd.retTy, rd.destId with
              | .ret _, .id rid => caller.registers.insert (.local_id rid) retVal2
              | _, _ => caller.registers
            .running (st.withFramesAndMemory (((caller.withRegisters regs').withReturnDest none) :: restCallers) (m2.unhide rd.hidden))

theorem execRet_sound (st : MachineState) (frame : CallFrame) (callers : List CallFrame)
    (retTy : LlvmRetType) (retVal : RegisterValue) (m1 : MemoryState) :
    StepRet st frame callers retTy retVal m1 (execRet st frame callers retTy retVal m1) := by
  unfold execRet
  dsimp only
  cases h1 : applyRetFMFAndAttrsPure st.dataLayout (freeAllocaList m1 frame.frameAllocas)
      retTy {} (retAttrsAtReturn frame callers) retVal with
  | error err => exact StepRet.callee_attr_err h1
  | ok retVal1 =>
    cases callers with
    | nil =>
      dsimp only
      cases hnr : frame.defn.prototype.isNoReturn
      · rw [if_neg (by simp)]; exact StepRet.top_ok rfl h1 hnr
      · rw [if_pos rfl]; exact StepRet.top_noreturn_ub rfl h1 hnr
    | cons caller restCallers =>
      dsimp only
      cases hrd : caller.returnDest? with
      | none => exact StepRet.missing_dest rfl h1 hrd
      | some rd =>
        dsimp only
        by_cases hnr : (frame.defn.prototype.isNoReturn || rd.isNoReturn) = true
        · rw [if_pos hnr]; exact StepRet.noreturn_ub rfl h1 hrd hnr
        · have hnrF : (frame.defn.prototype.isNoReturn || rd.isNoReturn) = false := Bool.eq_false_iff.mpr hnr
          rw [if_neg hnr]
          cases h2 : finishCallerReturn st.dataLayout st.config (freeAllocaList m1 frame.frameAllocas)
              rd retVal1 with
          | error err => exact StepRet.caller_attr_err rfl h1 hrd hnrF h2
          | ok retVal2 => exact StepRet.call_ok rfl h1 hrd hnrF h2

end LeanNanoLlvm.Semantics
