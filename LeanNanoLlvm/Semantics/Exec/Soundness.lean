import LeanNanoLlvm.Semantics.Exec.Step

/-! # Executable Semantics: Step Soundness, Multi-Step Driver (`runSteps`), and Silent Steps -/

namespace LeanNanoLlvm.Semantics

open AST

/-! ### Full Soundness Theorems (`execInstr_sound`, `execTerm_sound`, `execStep_sound`, `runSteps_sound`) -/

private theorem execAllocLibcall_isSome_of_isAlloc {dl cfg mem objName name retTy argVals}
    (h : isAllocLibcall name = true) :
    ∃ res, execAllocLibcall dl cfg mem objName name retTy argVals = some res := by
  unfold isAllocLibcall at h
  simp only [Bool.or_eq_true] at h
  unfold execAllocLibcall
  rcases h with (hm | hc) | hn
  · rw [if_pos hm]; exact ⟨_, rfl⟩
  · by_cases hm : (strEq name "malloc") = true
    · rw [if_pos hm]; exact ⟨_, rfl⟩
    · rw [if_neg hm, if_pos hc]; exact ⟨_, rfl⟩
  · by_cases hm : (strEq name "malloc") = true
    · rw [if_pos hm]; exact ⟨_, rfl⟩
    · rw [if_neg hm]
      by_cases hc : (strEq name "calloc") = true
      · rw [if_pos hc]; exact ⟨_, rfl⟩
      · rw [if_neg hc, if_pos hn]; exact ⟨_, rfl⟩

/-- Soundness of executable `execInstr` with respect to relational `StepInstr`. -/
theorem execInstr_sound {st frame callers iid rest instr o ev c' o'}
    (hwf : MemoryState.WellFormed st.memory)
    (h : execInstr st frame callers iid rest instr o = (ev, c', o')) :
    StepInstr st frame callers iid rest instr ev c' := by
  unfold execInstr at h
  dsimp only at h
  cases instr with
  | intBinaryOp op ty e1 e2 =>
    dsimp only at h
    have ih1 := execExp_sound st.dataLayout st.config frame.registers st.memory ty e1 o
    cases h1 : execExp st.dataLayout st.config frame.registers st.memory ty e1 o with
    | error err => rw [h1] at ih1 h; cases h; exact StepInstr.intBinaryOp_e1_err ih1
    | ok p1 =>
      rw [h1] at ih1 h; obtain ⟨v1, m1, o1⟩ := p1; dsimp only at ih1 h
      have ih2 := execExp_sound st.dataLayout st.config frame.registers m1 ty e2 o1
      cases h2 : execExp st.dataLayout st.config frame.registers m1 ty e2 o1 with
      | error err => rw [h2] at ih2 h; cases h; exact StepInstr.intBinaryOp_e2_err ih1 ih2
      | ok p2 =>
        rw [h2] at ih2 h; obtain ⟨v2, m2, o2⟩ := p2; dsimp only at ih2 h
        cases hb : liftBinaryPure ty.scalarType v1 v2 (evalIntBinaryScalarPure op) with
        | ok res => rw [hb] at h; cases h; exact StepInstr.intBinaryOp_ok ih1 ih2 hb
        | error err => rw [hb] at h; cases h; exact StepInstr.intBinaryOp_eval_err ih1 ih2 hb
  | floatUnaryOp op ty e =>
    dsimp only at h
    have ih1 := execExp_sound st.dataLayout st.config frame.registers st.memory ty e o
    cases h1 : execExp st.dataLayout st.config frame.registers st.memory ty e o with
    | error err => rw [h1] at ih1 h; cases h; exact StepInstr.floatUnaryOp_e_err ih1
    | ok p1 =>
      rw [h1] at ih1 h; obtain ⟨v, m1, o1⟩ := p1; dsimp only at ih1 h
      cases hf : evalFloatUnaryExec op ty v o1 with
      | ok p2 => rw [hf] at h; obtain ⟨res, o2⟩ := p2; cases h; exact StepInstr.floatUnaryOp_ok ih1 ⟨_, _, hf⟩
      | error err => rw [hf] at h; cases h; exact StepInstr.floatUnaryOp_eval_err ih1 ⟨_, hf⟩
  | floatBinaryOp op ty e1 e2 =>
    dsimp only at h
    have ih1 := execExp_sound st.dataLayout st.config frame.registers st.memory ty e1 o
    cases h1 : execExp st.dataLayout st.config frame.registers st.memory ty e1 o with
    | error err => rw [h1] at ih1 h; cases h; exact StepInstr.floatBinaryOp_e1_err ih1
    | ok p1 =>
      rw [h1] at ih1 h; obtain ⟨v1, m1, o1⟩ := p1; dsimp only at ih1 h
      have ih2 := execExp_sound st.dataLayout st.config frame.registers m1 ty e2 o1
      cases h2 : execExp st.dataLayout st.config frame.registers m1 ty e2 o1 with
      | error err => rw [h2] at ih2 h; cases h; exact StepInstr.floatBinaryOp_e2_err ih1 ih2
      | ok p2 =>
        rw [h2] at ih2 h; obtain ⟨v2, m2, o2⟩ := p2; dsimp only at ih2 h
        cases hf : evalFloatBinaryExec (frameDenormalCfg st frame) op ty v1 v2 o2 with
        | ok p3 => rw [hf] at h; obtain ⟨res, o3⟩ := p3; cases h; exact StepInstr.floatBinaryOp_ok ih1 ih2 ⟨_, _, hf⟩
        | error err => rw [hf] at h; cases h; exact StepInstr.floatBinaryOp_eval_err ih1 ih2 ⟨_, hf⟩
  | icmp ss pred ty e1 e2 =>
    dsimp only at h
    have ih1 := execExp_sound st.dataLayout st.config frame.registers st.memory ty e1 o
    cases h1 : execExp st.dataLayout st.config frame.registers st.memory ty e1 o with
    | error err => rw [h1] at ih1 h; cases h; exact StepInstr.icmp_e1_err ih1
    | ok p1 =>
      rw [h1] at ih1 h; obtain ⟨v1, m1, o1⟩ := p1; dsimp only at ih1 h
      have ih2 := execExp_sound st.dataLayout st.config frame.registers m1 ty e2 o1
      cases h2 : execExp st.dataLayout st.config frame.registers m1 ty e2 o1 with
      | error err => rw [h2] at ih2 h; cases h; exact StepInstr.icmp_e2_err ih1 ih2
      | ok p2 =>
        rw [h2] at ih2 h; obtain ⟨v2, m2, o2⟩ := p2; dsimp only at ih2 h
        cases hc : liftBinaryPure .i1 v1 v2 (evalICmpScalarPure st.dataLayout ss pred) with
        | ok res => rw [hc] at h; cases h; exact StepInstr.icmp_ok ih1 ih2 hc
        | error err => rw [hc] at h; cases h; exact StepInstr.icmp_eval_err ih1 ih2 hc
  | fcmp fmf pred ty e1 e2 =>
    dsimp only at h
    have ih1 := execExp_sound st.dataLayout st.config frame.registers st.memory ty e1 o
    cases h1 : execExp st.dataLayout st.config frame.registers st.memory ty e1 o with
    | error err => rw [h1] at ih1 h; cases h; exact StepInstr.fcmp_e1_err ih1
    | ok p1 =>
      rw [h1] at ih1 h; obtain ⟨v1, m1, o1⟩ := p1; dsimp only at ih1 h
      have ih2 := execExp_sound st.dataLayout st.config frame.registers m1 ty e2 o1
      cases h2 : execExp st.dataLayout st.config frame.registers m1 ty e2 o1 with
      | error err => rw [h2] at ih2 h; cases h; exact StepInstr.fcmp_e2_err ih1 ih2
      | ok p2 =>
        rw [h2] at ih2 h; obtain ⟨v2, m2, o2⟩ := p2; dsimp only at ih2 h
        cases hf : evalFCmpExec (frameDenormalCfg st frame) fmf pred v1 v2 o2 with
        | ok p3 => rw [hf] at h; obtain ⟨res, o3⟩ := p3; cases h; exact StepInstr.fcmp_ok ih1 ih2 ⟨_, _, hf⟩
        | error err => rw [hf] at h; cases h; exact StepInstr.fcmp_eval_err ih1 ih2 ⟨_, hf⟩
  | conversionOp op fromTy e toTy =>
    dsimp only at h
    have ih1 := execExp_sound st.dataLayout st.config frame.registers st.memory fromTy e o
    cases h1 : execExp st.dataLayout st.config frame.registers st.memory fromTy e o with
    | error err => rw [h1] at ih1 h; cases h; exact StepInstr.conversionOp_e_err ih1
    | ok p1 =>
      rw [h1] at ih1 h; obtain ⟨v, m1, o1⟩ := p1; dsimp only at ih1 h
      cases hc : evalConversionExec st.dataLayout (frameDenormalCfg st frame) m1 op fromTy v toTy o1 with
      | ok p2 => rw [hc] at h; obtain ⟨res, m2, o2⟩ := p2; cases h; exact StepInstr.conversionOp_ok ih1 ⟨_, _, hc⟩
      | error err => rw [hc] at h; cases h; exact StepInstr.conversionOp_eval_err ih1 ⟨_, hc⟩
  | select fmf condTy cond valTy tv fv =>
    dsimp only at h
    have ih1 := execExp_sound st.dataLayout st.config frame.registers st.memory condTy cond o
    cases h1 : execExp st.dataLayout st.config frame.registers st.memory condTy cond o with
    | error err => rw [h1] at ih1 h; cases h; exact StepInstr.select_cond_err ih1
    | ok p1 =>
      rw [h1] at ih1 h; obtain ⟨cV, m1, o1⟩ := p1; dsimp only at ih1 h
      have ih2 := execExp_sound st.dataLayout st.config frame.registers m1 valTy tv o1
      cases h2 : execExp st.dataLayout st.config frame.registers m1 valTy tv o1 with
      | error err => rw [h2] at ih2 h; cases h; exact StepInstr.select_tv_err ih1 ih2
      | ok p2 =>
        rw [h2] at ih2 h; obtain ⟨tV, m2, o2⟩ := p2; dsimp only at ih2 h
        have ih3 := execExp_sound st.dataLayout st.config frame.registers m2 valTy fv o2
        cases h3 : execExp st.dataLayout st.config frame.registers m2 valTy fv o2 with
        | error err => rw [h3] at ih3 h; cases h; exact StepInstr.select_fv_err ih1 ih2 ih3
        | ok p3 =>
          rw [h3] at ih3 h; obtain ⟨fV, m3, o3⟩ := p3; dsimp only at ih3 h
          cases hs : evalSelectPure cV tV fV with
          | error err => rw [hs] at h; cases h; exact StepInstr.select_eval_err ih1 ih2 ih3 hs
          | ok rawRes =>
            rw [hs] at h; dsimp only at h
            cases hfmf : applyInputFMFExec fmf valTy rawRes o3 with
            | error err => rw [hfmf] at h; cases h; exact StepInstr.select_fmf_err ih1 ih2 ih3 hs ⟨_, hfmf⟩
            | ok p4 => rw [hfmf] at h; obtain ⟨res, o4⟩ := p4; cases h; exact StepInstr.select_ok ih1 ih2 ih3 hs ⟨_, _, hfmf⟩
  | phi ty fmf incs md =>
    dsimp only at h
    cases h; exact StepInstr.stray_phi
  | alloca allocTy numEl? align? addrSpace =>
    dsimp only at h
    have finishAlloca : ∀ (count : Nat) (m1 : MemoryState) (o1 : OracleState),
        MemoryState.WellFormed m1 →
        (match (generalizing := false) numEl? with
          | none => count = 1 ∧ m1 = st.memory
          | some (nTy, nExp) => ∃ (w : Nat) (bv : BitVec w),
              EvalExp st.dataLayout st.config frame.registers st.memory nTy nExp (.ok (.bv w (.value bv), m1)) ∧
              count = bv.toNat) →
        (match m1.allocate st.dataLayout st.config (st.dataLayout.typeAllocSize allocTy * count)
            (align?.getD (st.dataLayout.typePrefAlign allocTy))
            (match (generalizing := false) iid with | .id rid => rid.toString | .void n => s!"alloca.{n}")
            addrSpace (allocaInitKind frame.defn iid) .stack false with
          | .ok (obj, mem') =>
            (none, finishRegInstr st frame callers rest iid
              (.ptr addrSpace (.value (MemoryState.derivePointer st.dataLayout obj)))
              mem' (obj.allocId :: frame.frameAllocas), o1)
          | .error err => (none, Config.ofError err, o1)) = (ev, c', o') →
        StepInstr st frame callers iid rest (.alloca allocTy numEl? align? addrSpace) ev c' := by
      intro count m1 o1 hwf1 hcnt ha
      cases halloc : m1.allocate st.dataLayout st.config (st.dataLayout.typeAllocSize allocTy * count)
          (align?.getD (st.dataLayout.typePrefAlign allocTy))
          (match (generalizing := false) iid with | .id rid => rid.toString | .void n => s!"alloca.{n}")
          addrSpace (allocaInitKind frame.defn iid) .stack false with
      | ok p =>
        rw [halloc] at ha; obtain ⟨obj, mem'⟩ := p; cases ha
        cases numEl? with
        | none => exact StepInstr.alloca_ok hcnt (MemoryState.allocate_satisfies_AllocSpec hwf1 halloc)
        | some p => exact StepInstr.alloca_ok hcnt (MemoryState.allocate_satisfies_AllocSpec hwf1 halloc)
      | error err =>
        rw [halloc] at ha; cases ha
        rcases MemoryState.allocate_error_cases halloc with ⟨rfl, hoom⟩ | ⟨msg, rfl, hsz⟩
        · cases numEl? with
          | none => exact StepInstr.alloca_oom hcnt hoom
          | some p => exact StepInstr.alloca_oom hcnt hoom
        · cases numEl? with
          | none => exact StepInstr.alloca_bad_size hcnt hsz
          | some p => exact StepInstr.alloca_bad_size hcnt hsz
    cases numEl? with
    | none =>
      dsimp only at h
      exact finishAlloca 1 st.memory o hwf ⟨rfl, rfl⟩ h
    | some pair =>
      obtain ⟨nTy, nExp⟩ := pair
      dsimp only at h
      have ih := execExp_sound st.dataLayout st.config frame.registers st.memory nTy nExp o
      cases h1 : execExp st.dataLayout st.config frame.registers st.memory nTy nExp o with
      | error err => rw [h1] at ih h; cases h; exact StepInstr.alloca_count_err ih
      | ok p1 =>
        rw [h1] at ih h; obtain ⟨nVal, m1, o1⟩ := p1; dsimp only at ih h
        cases nVal with
        | bv w iv =>
          cases iv using PoisonOr.casesOn' with
          | poison => dsimp only at h; cases h; exact StepInstr.alloca_count_poison ih
          | value bv =>
            dsimp only at h
            exact finishAlloca bv.toNat m1 o1 (EvalExp.preserves_wf hwf ih) ⟨w, bv, ih, rfl⟩ h
        | _ => dsimp only at h; cases h; exact StepInstr.alloca_count_nonint ih (by intro _ _ heq; cases heq)
  | load ty ptrTy ptrExp align? isVol noundef md =>
    dsimp only at h
    have ih1 := execExp_sound st.dataLayout st.config frame.registers st.memory ptrTy ptrExp o
    cases h1 : execExp st.dataLayout st.config frame.registers st.memory ptrTy ptrExp o with
    | error err => rw [h1] at ih1 h; cases h; exact StepInstr.load_ptr_err ih1
    | ok p1 =>
      rw [h1] at ih1 h; obtain ⟨ptrVal, m1, o1⟩ := p1; dsimp only at ih1 h
      cases ptrVal with
      | ptr as pv =>
        cases pv using PoisonOr.casesOn' with
        | poison => cases h; exact StepInstr.load_ptr_poison ih1
        | value p =>
          dsimp only at h
          cases hver : m1.verifyMemAccess p (st.dataLayout.typeStoreSize ty)
              (align?.getD (st.dataLayout.typeABIAlign ty)) false with
          | error err => rw [hver] at h; cases h; exact StepInstr.load_mem_err ih1 hver
          | ok pm =>
            rw [hver] at h; obtain ⟨mo, offset⟩ := pm; dsimp only at h
            cases hbtv : bytesToValue st.dataLayout st.config
                (MemoryState.readObjectBytes mo offset (st.dataLayout.typeStoreSize ty)) ty o1 with
            | mk rawVal restP =>
              obtain ⟨hasUndef, o2⟩ := restP
              rw [hbtv] at h; dsimp only at h
              have hrel := bytesToValue_satisfies_rel hbtv
              cases hmd : loadValueChecks st.dataLayout m1 ty rawVal hasUndef noundef md with
              | error err => rw [hmd] at h; cases h; exact StepInstr.load_md_err ih1 hver hrel hmd
              | ok val => rw [hmd] at h; cases h; exact StepInstr.load_ok ih1 hver hrel hmd
      | _ => cases h; exact StepInstr.load_ptr_nonptr ih1 (by intro _ _ heq; cases heq)
  | store valTy valExp ptrTy ptrExp align? isVol =>
    dsimp only at h
    have ih1 := execExp_sound st.dataLayout st.config frame.registers st.memory valTy valExp o
    cases h1 : execExp st.dataLayout st.config frame.registers st.memory valTy valExp o with
    | error err => rw [h1] at ih1 h; cases h; exact StepInstr.store_val_err ih1
    | ok p1 =>
      rw [h1] at ih1 h; obtain ⟨val, m1, o1⟩ := p1; dsimp only at ih1 h
      have ih2 := execExp_sound st.dataLayout st.config frame.registers m1 ptrTy ptrExp o1
      cases h2 : execExp st.dataLayout st.config frame.registers m1 ptrTy ptrExp o1 with
      | error err => rw [h2] at ih2 h; cases h; exact StepInstr.store_ptr_err ih1 ih2
      | ok p2 =>
        rw [h2] at ih2 h; obtain ⟨ptrVal, m2, o2⟩ := p2; dsimp only at ih2 h
        cases ptrVal with
        | ptr as pv =>
          cases pv using PoisonOr.casesOn' with
          | poison => cases h; exact StepInstr.store_ptr_poison ih1 ih2
          | value p =>
            dsimp only at h
            cases hver : m2.verifyMemAccess p (st.dataLayout.typeStoreSize valTy)
                (align?.getD (st.dataLayout.typeABIAlign valTy)) true with
            | error err => rw [hver] at h; cases h; exact StepInstr.store_mem_err ih1 ih2 hver
            | ok pm =>
              rw [hver] at h; obtain ⟨mo, offset⟩ := pm; cases h
              exact StepInstr.store_ok ih1 ih2 hver
        | _ => cases h; exact StepInstr.store_ptr_nonptr ih1 ih2 (by intro _ _ heq; cases heq)
  | getelementptr flags baseTy ptrTy ptrExp idxs =>
    dsimp only at h
    have ih1 := execExp_sound st.dataLayout st.config frame.registers st.memory ptrTy ptrExp o
    cases h1 : execExp st.dataLayout st.config frame.registers st.memory ptrTy ptrExp o with
    | error err => rw [h1] at ih1 h; cases h; exact StepInstr.gep_base_err ih1
    | ok p1 =>
      rw [h1] at ih1 h; obtain ⟨baseVal, m1, o1⟩ := p1; dsimp only at ih1 h
      have ih2 := execExpList_sound st.dataLayout st.config frame.registers m1 idxs o1
      cases h2 : execExpList st.dataLayout st.config frame.registers m1 idxs o1 with
      | error err => rw [h2] at ih2 h; cases h; exact StepInstr.gep_idx_err ih1 ih2
      | ok p2 =>
        rw [h2] at ih2 h; obtain ⟨idxVals, m2, o2⟩ := p2; dsimp only at ih2 h
        cases hg : evalGEPValuesPure st.dataLayout m2 flags baseTy ptrTy baseVal idxVals with
        | ok res => rw [hg] at h; cases h; exact StepInstr.gep_ok ih1 ih2 hg
        | error err => rw [hg] at h; cases h; exact StepInstr.gep_eval_err ih1 ih2 hg
  | extractvalue aggTy aggExp idxs =>
    dsimp only at h
    have ih1 := execExp_sound st.dataLayout st.config frame.registers st.memory aggTy aggExp o
    cases h1 : execExp st.dataLayout st.config frame.registers st.memory aggTy aggExp o with
    | error err => rw [h1] at ih1 h; cases h; exact StepInstr.extractvalue_e_err ih1
    | ok p1 =>
      rw [h1] at ih1 h; obtain ⟨aggV, m1, o1⟩ := p1; dsimp only at ih1 h
      cases hev : extractValueAux aggV idxs with
      | ok res => rw [hev] at h; cases h; exact StepInstr.extractvalue_ok ih1 hev
      | error err => rw [hev] at h; cases h; exact StepInstr.extractvalue_eval_err ih1 hev
  | insertvalue aggTy aggExp valTy valExp idxs =>
    dsimp only at h
    have ih1 := execExp_sound st.dataLayout st.config frame.registers st.memory aggTy aggExp o
    cases h1 : execExp st.dataLayout st.config frame.registers st.memory aggTy aggExp o with
    | error err => rw [h1] at ih1 h; cases h; exact StepInstr.insertvalue_agg_err ih1
    | ok p1 =>
      rw [h1] at ih1 h; obtain ⟨aggV, m1, o1⟩ := p1; dsimp only at ih1 h
      have ih2 := execExp_sound st.dataLayout st.config frame.registers m1 valTy valExp o1
      cases h2 : execExp st.dataLayout st.config frame.registers m1 valTy valExp o1 with
      | error err => rw [h2] at ih2 h; cases h; exact StepInstr.insertvalue_val_err ih1 ih2
      | ok p2 =>
        rw [h2] at ih2 h; obtain ⟨insV, m2, o2⟩ := p2; dsimp only at ih2 h
        cases hev : insertValueAux aggV insV idxs with
        | ok res => rw [hev] at h; cases h; exact StepInstr.insertvalue_ok ih1 ih2 hev
        | error err => rw [hev] at h; cases h; exact StepInstr.insertvalue_eval_err ih1 ih2 hev
  | extractelement vecTy vecExp idxTy idxExp =>
    dsimp only at h
    have ih1 := execExp_sound st.dataLayout st.config frame.registers st.memory vecTy vecExp o
    cases h1 : execExp st.dataLayout st.config frame.registers st.memory vecTy vecExp o with
    | error err => rw [h1] at ih1 h; cases h; exact StepInstr.extractelement_vec_err ih1
    | ok p1 =>
      rw [h1] at ih1 h; obtain ⟨vecV, m1, o1⟩ := p1; dsimp only at ih1 h
      have ih2 := execExp_sound st.dataLayout st.config frame.registers m1 idxTy idxExp o1
      cases h2 : execExp st.dataLayout st.config frame.registers m1 idxTy idxExp o1 with
      | error err => rw [h2] at ih2 h; cases h; exact StepInstr.extractelement_idx_err ih1 ih2
      | ok p2 =>
        rw [h2] at ih2 h; obtain ⟨idxV, m2, o2⟩ := p2; dsimp only at ih2 h
        cases hev : evalExtractElementPure vecV idxV with
        | ok res => rw [hev] at h; cases h; exact StepInstr.extractelement_ok ih1 ih2 hev
        | error err => rw [hev] at h; cases h; exact StepInstr.extractelement_eval_err ih1 ih2 hev
  | insertelement vecTy vecExp valTy valExp idxTy idxExp =>
    dsimp only at h
    have ih1 := execExp_sound st.dataLayout st.config frame.registers st.memory vecTy vecExp o
    cases h1 : execExp st.dataLayout st.config frame.registers st.memory vecTy vecExp o with
    | error err => rw [h1] at ih1 h; cases h; exact StepInstr.insertelement_vec_err ih1
    | ok p1 =>
      rw [h1] at ih1 h; obtain ⟨vecV, m1, o1⟩ := p1; dsimp only at ih1 h
      have ih2 := execExp_sound st.dataLayout st.config frame.registers m1 valTy valExp o1
      cases h2 : execExp st.dataLayout st.config frame.registers m1 valTy valExp o1 with
      | error err => rw [h2] at ih2 h; cases h; exact StepInstr.insertelement_val_err ih1 ih2
      | ok p2 =>
        rw [h2] at ih2 h; obtain ⟨valV, m2, o2⟩ := p2; dsimp only at ih2 h
        have ih3 := execExp_sound st.dataLayout st.config frame.registers m2 idxTy idxExp o2
        cases h3 : execExp st.dataLayout st.config frame.registers m2 idxTy idxExp o2 with
        | error err => rw [h3] at ih3 h; cases h; exact StepInstr.insertelement_idx_err ih1 ih2 ih3
        | ok p3 =>
          rw [h3] at ih3 h; obtain ⟨idxV, m3, o3⟩ := p3; dsimp only at ih3 h
          cases hev : evalInsertElementPure vecV valV idxV with
          | ok res => rw [hev] at h; cases h; exact StepInstr.insertelement_ok ih1 ih2 ih3 hev
          | error err => rw [hev] at h; cases h; exact StepInstr.insertelement_eval_err ih1 ih2 ih3 hev
  | shufflevector vecTy e1 e2 mask =>
    dsimp only at h
    have ih1 := execExp_sound st.dataLayout st.config frame.registers st.memory vecTy e1 o
    cases h1 : execExp st.dataLayout st.config frame.registers st.memory vecTy e1 o with
    | error err => rw [h1] at ih1 h; cases h; exact StepInstr.shufflevector_e1_err ih1
    | ok p1 =>
      rw [h1] at ih1 h; obtain ⟨v1, m1, o1⟩ := p1; dsimp only at ih1 h
      have ih2 := execExp_sound st.dataLayout st.config frame.registers m1 vecTy e2 o1
      cases h2 : execExp st.dataLayout st.config frame.registers m1 vecTy e2 o1 with
      | error err => rw [h2] at ih2 h; cases h; exact StepInstr.shufflevector_e2_err ih1 ih2
      | ok p2 =>
        rw [h2] at ih2 h; obtain ⟨v2, m2, o2⟩ := p2; dsimp only at ih2 h
        cases hev : evalShuffleVectorPure v1 v2 mask with
        | ok res => rw [hev] at h; cases h; exact StepInstr.shufflevector_ok ih1 ih2 hev
        | error err => rw [hev] at h; cases h; exact StepInstr.shufflevector_eval_err ih1 ih2 hev
  | freeze pair =>
    dsimp only at h
    obtain ⟨ty, e⟩ := pair
    have ih1 := execExp_sound st.dataLayout st.config frame.registers st.memory ty e o
    cases h1 : execExp st.dataLayout st.config frame.registers st.memory ty e o with
    | error err => rw [h1] at ih1 h; cases h; exact StepInstr.freeze_err ih1
    | ok p1 =>
      rw [h1] at ih1 h; obtain ⟨val, m1, o1⟩ := p1; dsimp only at ih1 h
      have hfr := freezeValue_sound st.dataLayout st.config val o1
      cases hfz : freezeValue st.dataLayout st.config val o1 with
      | mk frozen o2 =>
        rw [hfz] at hfr h; cases h
        exact StepInstr.freeze_ok ih1 hfr
  | bitinsert baseTy base valTy val offTy off =>
    dsimp only at h
    have ih1 := execExp_sound st.dataLayout st.config frame.registers st.memory baseTy base o
    cases h1 : execExp st.dataLayout st.config frame.registers st.memory baseTy base o with
    | error err => rw [h1] at ih1 h; cases h; exact StepInstr.bitinsert_err1 ih1
    | ok p1 =>
      rw [h1] at ih1 h; obtain ⟨vBase, m1, o1⟩ := p1; dsimp only at ih1 h
      have ih2 := execExp_sound st.dataLayout st.config frame.registers m1 valTy val o1
      cases h2 : execExp st.dataLayout st.config frame.registers m1 valTy val o1 with
      | error err => rw [h2] at ih2 h; cases h; exact StepInstr.bitinsert_err2 ih1 ih2
      | ok p2 =>
        rw [h2] at ih2 h; obtain ⟨vVal, m2, o2⟩ := p2; dsimp only at ih2 h
        have ih3 := execExp_sound st.dataLayout st.config frame.registers m2 offTy off o2
        cases h3 : execExp st.dataLayout st.config frame.registers m2 offTy off o2 with
        | error err => rw [h3] at ih3 h; cases h; exact StepInstr.bitinsert_err3 ih1 ih2 ih3
        | ok p3 =>
          rw [h3] at ih3 h; obtain ⟨vOff, m3, o3⟩ := p3; dsimp only at ih3 h
          cases hev : evalBitInsertPure st.dataLayout baseTy valTy vBase vVal vOff with
          | ok res => rw [hev] at h; cases h; exact StepInstr.bitinsert_ok ih1 ih2 ih3 hev
          | error err => rw [hev] at h; cases h; exact StepInstr.bitinsert_eval_err ih1 ih2 ih3 hev
  | bitextract retTy srcTy src offTy off =>
    dsimp only at h
    have ih1 := execExp_sound st.dataLayout st.config frame.registers st.memory srcTy src o
    cases h1 : execExp st.dataLayout st.config frame.registers st.memory srcTy src o with
    | error err => rw [h1] at ih1 h; cases h; exact StepInstr.bitextract_err1 ih1
    | ok p1 =>
      rw [h1] at ih1 h; obtain ⟨vSrc, m1, o1⟩ := p1; dsimp only at ih1 h
      have ih2 := execExp_sound st.dataLayout st.config frame.registers m1 offTy off o1
      cases h2 : execExp st.dataLayout st.config frame.registers m1 offTy off o1 with
      | error err => rw [h2] at ih2 h; cases h; exact StepInstr.bitextract_err2 ih1 ih2
      | ok p2 =>
        rw [h2] at ih2 h; obtain ⟨vOff, m2, o2⟩ := p2; dsimp only at ih2 h
        cases hev : evalBitExtractPure st.dataLayout retTy vSrc vOff with
        | ok res => rw [hev] at h; cases h; exact StepInstr.bitextract_ok ih1 ih2 hev
        | error err => rw [hev] at h; cases h; exact StepInstr.bitextract_eval_err ih1 ih2 hev
  | call retTy fmf calleeExp args retAttrs bundles isNoRet site =>
    dsimp only at h
    have iha := execCallArgs_sound st.dataLayout st.config frame.registers (st.memory.hide (tailHidden site frame)) args o
    cases ha : execCallArgs st.dataLayout st.config frame.registers (st.memory.hide (tailHidden site frame)) args o with
    | error err => rw [ha] at iha h; cases h; exact StepInstr.call_args_err iha
    | ok pa =>
      rw [ha] at iha h; obtain ⟨argVals, m1, o1⟩ := pa; dsimp only at iha h
      have hwf1 := EvalCallArgs.preserves_wf (MemoryState.hide_preserves_wf hwf _) iha
      have ihc := execCallee_sound st.dataLayout st.config frame.registers m1 calleeExp o1
      cases hc : execCallee st.dataLayout st.config frame.registers m1 calleeExp o1 with
      | error err => rw [hc] at ihc h; cases h; exact StepInstr.call_callee_err iha ihc
      | ok pc =>
        rw [hc] at ihc h; obtain ⟨fid, m2, o2⟩ := pc; dsimp only at ihc h
        have hwf2 := EvalCallee.preserves_wf hwf1 ihc
        by_cases halloc : (st.allowLibcallsFor fid && isAllocLibcall fid.toString) = true
        · rw [if_pos halloc] at h
          have hisAlloc : isAllocLibcall fid.toString = true := (Bool.and_eq_true _ _ |>.mp halloc).2
          obtain ⟨res, hres⟩ := execAllocLibcall_isSome_of_isAlloc (dl := st.dataLayout)
            (cfg := st.config) (mem := m2) (objName := heapObjName iid) (retTy := retTy) (argVals := argVals) hisAlloc
          rw [hres] at h
          have hspec := execAllocLibcall_sound hwf2 hres
          cases res with
          | error err => cases h; exact StepInstr.call_alloc_err iha ihc halloc hspec
          | ok pm =>
            obtain ⟨rawRet, m3⟩ := pm; dsimp only at h
            cases hattr : applyRetFMFAndAttrsPure st.dataLayout m3 retTy fmf retAttrs rawRet with
            | error err => rw [hattr] at h; cases h; exact StepInstr.call_alloc_retattr_err iha ihc halloc hspec hattr
            | ok finalRet => rw [hattr] at h; cases h; exact StepInstr.call_alloc_ok iha ihc halloc hspec hattr
        · have hallocF : (st.allowLibcallsFor fid && isAllocLibcall fid.toString) = false := Bool.eq_false_iff.mpr halloc
          rw [if_neg halloc] at h
          cases hspec : specLoadOracleCall? st m2 fid.toString argVals with
          | some pspec =>
            rw [hspec] at h
            obtain ⟨oracleDef, ptrVal, revVal, oracleArgs⟩ := pspec; dsimp only at h
            by_cases hov : (st.config.maxStackDepth != 0 && decide (st.frames.length ≥ st.config.maxStackDepth)) = true
            · rw [if_pos hov] at h; cases h
              simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, decide_eq_true_eq] at hov
              exact StepInstr.call_spec_oracle_overflow iha ihc hallocF hspec hov.1 hov.2
            · rw [if_neg hov] at h
              have hdepth : st.config.maxStackDepth == 0 ∨ st.frames.length < st.config.maxStackDepth := by
                by_cases hz : st.config.maxStackDepth = 0
                · exact Or.inl (beq_iff_eq.mpr hz)
                · simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, decide_eq_true_eq, not_and] at hov
                  exact Or.inr (Nat.lt_of_not_ge (hov hz))
              cases hmk : mkCallEntryFrameWithMem st.dataLayout st.config m2 (oracleDef.retType?.getD (.ret (.int 64))) ((args.drop 3).map (fun a => a.2.2)) oracleDef oracleArgs oracleDef.prototype.callingConv (tailHidden site frame) with
              | error err => rw [hmk] at h; cases h; exact StepInstr.call_spec_oracle_entry_err iha ihc hallocF hspec hdepth hmk
              | ok pm =>
                rw [hmk] at h; obtain ⟨calleeFrame, m3⟩ := pm; cases h
                exact StepInstr.call_spec_oracle_ok iha ihc hallocF hspec hdepth hmk
          | none =>
          rw [hspec] at h; dsimp only at h
          cases hint : evalNonAllocIntrinsicExec? st.dataLayout (frameDenormalCfg st frame) m2 fid.toString retTy fmf argVals o2 (st.allowLibcallsFor fid) (callCtx frame args) with
          | some r =>
            rw [hint] at h
            cases r with
            | error err => cases h; exact StepInstr.call_intrinsic_err iha ihc hallocF ⟨_, hint⟩
            | ok pm =>
              obtain ⟨rawRet, m3, o3⟩ := pm; dsimp only at h
              let effBundles := if strEq fid.toString "llvm.assume" then bundles else []
              have ihb := execAssumeBundles_sound st.dataLayout st.config frame.registers m3 effBundles o3
              cases hb : execAssumeBundles st.dataLayout st.config frame.registers m3 effBundles o3 with
              | error err =>
                rw [hb] at ihb h; cases h
                exact StepInstr.call_intrinsic_bundle_err iha ihc hallocF ⟨_, _, hint⟩ ihb
              | ok pb =>
                rw [hb] at ihb h; obtain ⟨m4, o4⟩ := pb; dsimp only at ihb h
                cases hattr : applyRetFMFAndAttrsPure st.dataLayout m4 retTy fmf retAttrs rawRet with
                | error err =>
                  rw [hattr] at h; cases h
                  exact StepInstr.call_intrinsic_retattr_err iha ihc hallocF ⟨_, _, hint⟩ ihb hattr
                | ok finalRet =>
                  rw [hattr] at h; cases h
                  exact StepInstr.call_intrinsic_ok iha ihc hallocF ⟨_, _, hint⟩ ihb hattr
          | none =>
            rw [hint] at h; dsimp only at h
            have hnoneAll : ∀ o0, evalNonAllocIntrinsicExec? st.dataLayout (frameDenormalCfg st frame) m2 fid.toString retTy fmf argVals o0 (st.allowLibcallsFor fid) (callCtx frame args) = none :=
              fun o0 => evalNonAllocIntrinsicExec?_none_indep hint
            cases hfn : st.functions.get? fid with
            | none => rw [hfn] at h; cases h; exact StepInstr.call_external_err iha ihc hallocF hnoneAll hfn
            | some calleeDef =>
              rw [hfn] at h; dsimp only at h
              by_cases hov : (st.config.maxStackDepth != 0 && decide (st.frames.length ≥ st.config.maxStackDepth)) = true
              · rw [if_pos hov] at h; cases h
                simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, decide_eq_true_eq] at hov
                exact StepInstr.call_user_overflow iha ihc hallocF hnoneAll hfn hov.1 hov.2
              · rw [if_neg hov] at h
                have hdepth : st.config.maxStackDepth == 0 ∨ st.frames.length < st.config.maxStackDepth := by
                  by_cases hz : st.config.maxStackDepth = 0
                  · exact Or.inl (by simp [hz])
                  · simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, decide_eq_true_eq, not_and] at hov
                    have := hov hz
                    exact Or.inr (by omega)
                cases hentry : mkCallEntryFrameWithMem st.dataLayout st.config m2 retTy (args.map (fun a => a.2.2)) calleeDef (noundefArgVals st.config calleeDef.prototype.argAttrs args argVals) site.callingConv (tailHidden site frame) site.fnTy? with
                | error err =>
                  rw [hentry] at h; cases h
                  exact StepInstr.call_user_entry_err iha ihc hallocF hnoneAll hfn hdepth hentry
                | ok pframe =>
                  obtain ⟨calleeFrame, m3⟩ := pframe
                  rw [hentry] at h; cases h
                  exact StepInstr.call_user_ok iha ihc hallocF hnoneAll hfn hdepth hentry

/-- Soundness of executable `execTerm` with respect to relational `StepTerm`. -/
theorem execTerm_sound {st frame callers tid term o c' o'}
    (h : execTerm st frame callers tid term o = (c', o')) :
    StepTerm st frame callers tid term c' := by
  unfold execTerm at h
  dsimp only at h
  cases term with
  | retVoid =>
    dsimp only at h
    by_cases hrt : frame.defn.retType? = some .void
    · rw [if_pos hrt] at h; cases h
      exact StepTerm.retVoid_ok hrt (execRet_sound ..)
    · rw [if_neg hrt] at h; cases h
      exact StepTerm.retVoid_ty_err hrt
  | ret pair =>
    dsimp only at h
    obtain ⟨ty, e⟩ := pair
    by_cases hrt : frame.defn.retType? = some (.ret ty)
    · rw [if_pos hrt] at h
      have ih := execExp_sound st.dataLayout st.config frame.registers st.memory ty
        (noundefOperand st.config (retAttrsAtReturn frame callers) e) o
      cases he : execExp st.dataLayout st.config frame.registers st.memory ty
        (noundefOperand st.config (retAttrsAtReturn frame callers) e) o with
      | error err => rw [he] at ih h; cases h; exact StepTerm.ret_exp_err hrt ih
      | ok p1 =>
        rw [he] at ih h; obtain ⟨retVal, m1, o1⟩ := p1; cases h
        exact StepTerm.ret_ok hrt ih (execRet_sound ..)
    · rw [if_neg hrt] at h; cases h
      exact StepTerm.ret_ty_err hrt
  | br dest =>
    dsimp only at h
    exact StepTerm.br_step (execJump_sound h)
  | condBr condExp tDest fDest =>
    dsimp only at h
    have ih := execExp_sound st.dataLayout st.config frame.registers st.memory .i1 (strictOperand st.config condExp) o
    cases he : execExp st.dataLayout st.config frame.registers st.memory .i1 (strictOperand st.config condExp) o with
    | error err => rw [he] at ih h; cases h; exact StepTerm.condBr_err ih
    | ok p1 =>
      rw [he] at ih h; obtain ⟨condVal, m1, o1⟩ := p1; dsimp only at ih h
      cases condVal with
      | bv w iv =>
        cases w with
        | zero => cases h; exact StepTerm.condBr_nonbool ih (by intro _ heq; cases heq)
        | succ k =>
          cases k with
          | zero =>
            cases iv using PoisonOr.casesOn' with
            | poison => cases h; exact StepTerm.condBr_poison ih
            | value b => exact StepTerm.condBr_ok ih (execJump_sound h)
          | succ _ => cases h; exact StepTerm.condBr_nonbool ih (by intro _ heq; cases heq)
      | _ => cases h; exact StepTerm.condBr_nonbool ih (by intro _ heq; cases heq)
  | switch ty condExp defDest casesList =>
    dsimp only at h
    have ih := execExp_sound st.dataLayout st.config frame.registers st.memory ty (strictOperand st.config condExp) o
    cases he : execExp st.dataLayout st.config frame.registers st.memory ty (strictOperand st.config condExp) o with
    | error err => rw [he] at ih h; cases h; exact StepTerm.switch_err ih
    | ok p1 =>
      rw [he] at ih h; obtain ⟨condVal, m1, o1⟩ := p1; dsimp only at ih h
      cases condVal with
      | bv w iv =>
        cases iv using PoisonOr.casesOn' with
        | poison => cases h; exact StepTerm.switch_poison ih
        | value bv => exact StepTerm.switch_ok ih (execJump_sound h)
      | _ => cases h; exact StepTerm.switch_nonint ih (by intro _ _ heq; cases heq)
  | indirectBr addrExp dests =>
    dsimp only at h
    have ih := execExp_sound st.dataLayout st.config frame.registers st.memory (.ptr st.dataLayout.programAddrSpace) addrExp o
    cases he : execExp st.dataLayout st.config frame.registers st.memory (.ptr st.dataLayout.programAddrSpace) addrExp o with
    | error err => rw [he] at ih h; cases h; exact StepTerm.indirectBr_err ih
    | ok p1 =>
      rw [he] at ih h; obtain ⟨addrVal, m1, o1⟩ := p1; dsimp only at ih h
      cases addrVal with
      | ptr as pv =>
        cases pv using PoisonOr.casesOn' with
        | poison => cases h; exact StepTerm.indirectBr_poison ih
        | value p =>
          dsimp only at h
          cases hfind : dests.find? (fun d => m1.addrToFunc.get? p.addr.toNat == some (blockAddrKey frame.defn.prototype.name d)) with
          | none =>
            rw [hfind] at h; cases h
            refine StepTerm.indirectBr_invalid ih ?_
            intro d hd heq
            have := List.find?_eq_none.mp hfind d hd
            simp [heq] at this
          | some dest =>
            rw [hfind] at h
            have hmem := List.mem_of_find?_eq_some hfind
            have hpred := List.find?_some hfind
            simp only [beq_iff_eq] at hpred
            exact StepTerm.indirectBr_ok ih hpred hmem (execJump_sound h)
      | _ => cases h; exact StepTerm.indirectBr_nonptr ih (by intro _ _ heq; cases heq)
  | unreachable =>
    dsimp only at h
    cases h; exact StepTerm.unreachable_ub

/-- Main single-step soundness theorem: every executable `execStep` from a well-formed running state
    is a valid transition of the primary relational `Step` specification. -/
theorem execStep_sound {st o ev c' o'}
    (hwf : MemoryState.WellFormed st.memory)
    (h : execStep o (.running st) = (ev, c', o')) :
    Step (.running st) ev c' := by
  unfold execStep at h
  dsimp only at h
  cases hf : st.frames with
  | nil => rw [hf] at h; cases h; exact Step.empty_stack hf
  | cons frame callers =>
    rw [hf] at h; dsimp only at h
    cases hc : frame.remainingCode with
    | cons hd rest =>
      rw [hc] at h; obtain ⟨iid, instr⟩ := hd; dsimp only at h
      exact Step.instr hf hc (execInstr_sound hwf h)
    | nil =>
      rw [hc] at h; dsimp only at h
      cases ht : frame.terminator with
      | mk tid term =>
        have h1 : frame.terminator.1 = tid := congrArg Prod.fst ht
        have h2 : frame.terminator.2 = term := congrArg Prod.snd ht
        rw [h1, h2] at h
        cases hterm : execTerm st frame callers tid term o with
        | mk c1 o1 =>
          rw [hterm] at h; cases h
          exact Step.term hf hc ht (execTerm_sound hterm)

theorem execStep_preserves_wf {c o ev c' o'}
    (hwf : Config.WellFormed c)
    (h : execStep o c = (ev, c', o')) :
    Config.WellFormed c' := by
  cases c with
  | running st => exact Step.preserves_wf hwf (execStep_sound hwf h)
  | halted _ _ | ub _ | staticError _ | resourceError _ =>
    unfold execStep at h; cases h; exact hwf

/-! ### Kernel-Reducible Multi-Step Driver (`runSteps`) & Soundness -/

/--
Fuel-bounded small-step execution loop using direct `Nat.rec` and strict constructor forcing
on `MachineState` and `OracleState` so Lean's call-by-name C++ kernel (`decide +kernel`)
runs in `O(actual_steps)` instead of `O(fuel)` or `O(k^N)`.
-/
def runSteps (fuel : Nat) : OracleState → Config → List TraceEvent × Config × OracleState :=
  Nat.rec
    (fun o c => ([], c, o))
    (fun _ rec o c =>
      match c with
      | .running ⟨frames, mem, cfg, dl, fns, decls, ext, hist⟩ =>
        match o with
        | ⟨ora, idx, nid, tg⟩ =>
          match execStep ⟨ora, idx, nid, tg⟩ (.running ⟨frames, mem, cfg, dl, fns, decls, ext, hist⟩) with
          | (ev, c1, ⟨ora1, idx1, nid1, tg1⟩) =>
            match rec ⟨ora1, idx1, nid1, tg1⟩ c1 with
            | (tr, cFinal, oFinal) =>
              match ev with
              | none => (tr, cFinal, oFinal)
              | some e => (e :: tr, cFinal, oFinal)
      | cTerm => ([], cTerm, o))
    fuel

private theorem runSteps_succ_running (n : Nat) (ora : NondetOracle) (idx nid : Nat) (tg : List (Nat × Nat))
    (frames : List CallFrame) (mem : MemoryState) (cfg : SemanticsConfig) (dl : DataLayout)
    (fns : AssocMap FunctionId Definition) (decls : AssocMap FunctionId Declaration) :
    runSteps (n + 1) ⟨ora, idx, nid, tg⟩ (.running ⟨frames, mem, cfg, dl, fns, decls, ext, hist⟩) =
      match execStep ⟨ora, idx, nid, tg⟩ (.running ⟨frames, mem, cfg, dl, fns, decls, ext, hist⟩) with
      | (ev, c1, ⟨ora1, idx1, nid1, tg1⟩) =>
        match runSteps n ⟨ora1, idx1, nid1, tg1⟩ c1 with
        | (tr, cFinal, oFinal) =>
          match ev with
          | none => (tr, cFinal, oFinal)
          | some e => (e :: tr, cFinal, oFinal) := rfl

/-- Main multi-step soundness theorem: every fuel-bounded `runSteps` execution from a well-formed
    configuration corresponds to a valid `StarStep` derivation with the exact same `TraceEvent`s. -/
theorem runSteps_sound (fuel : Nat) (o : OracleState) (c : Config)
    (hwf : Config.WellFormed c) :
    StarStep c (runSteps fuel o c).1 (runSteps fuel o c).2.1 := by
  induction fuel generalizing o c with
  | zero => exact StarStep.refl c
  | succ n ih =>
    cases c with
    | running st =>
      cases st with
      | mk frames mem cfg dl fns decls ext hist =>
        cases o with
        | mk ora idx nid tg =>
          rw [runSteps_succ_running]
          cases hstep : execStep ⟨ora, idx, nid, tg⟩ (.running ⟨frames, mem, cfg, dl, fns, decls, ext, hist⟩) with
          | mk ev rest1 =>
            obtain ⟨c1, o1⟩ := rest1
            cases o1 with
            | mk ora1 idx1 nid1 tg1 =>
              dsimp only
              have hs := execStep_sound hwf hstep
              have hwf1 := Step.preserves_wf hwf hs
              have hrec := ih ⟨ora1, idx1, nid1, tg1⟩ c1 hwf1
              cases hrun : runSteps n ⟨ora1, idx1, nid1, tg1⟩ c1 with
              | mk tr rest2 =>
                obtain ⟨cFinal, oFinal⟩ := rest2
                rw [hrun] at hrec
                dsimp only at hrec ⊢
                cases ev with
                | none => exact StarStep.step hs hrec
                | some e => exact StarStep.step hs hrec
    | halted _ _ | ub _ | staticError _ | resourceError _ =>
      exact StarStep.refl _

/-! ### Silent steps

Only `call`s (external calls) and `load`/`store` (volatile accesses) emit events: every other
step is silent, which a proof can use where evaluating the step is stuck on symbolic data. -/

section SilentSteps
open AST

/-- Whether an instruction may emit an event: a `call` (external calls) or a `load`/`store`
(volatile accesses). -/
def _root_.LeanNanoLlvm.AST.Instruction.mayEmitB : Instruction → Bool
  | .call .. | .load .. | .store .. => true
  | _ => false

theorem execInstr_event_none {st : MachineState} {frame : CallFrame} {callers : List CallFrame}
    {iid : InstructionId} {rest : Code} {instr : Instruction} {o : OracleState}
    (h : instr.mayEmitB = false) : (execInstr st frame callers iid rest instr o).1 = none := by
  cases instr <;> simp only [Instruction.mayEmitB, Bool.true_eq_false] at h <;>
    (simp only [execInstr] <;> (repeat' split) <;> rfl)


/-- Whether the next step of a configuration may emit an event (its next instruction may:
`Instruction.mayEmitB`; a terminator never does). -/
def Config.nextMayEmitB : Config → Bool
  | .running st =>
    match st.frames with
    | frame :: _ =>
      match frame.remainingCode with
      | (_, instr) :: _ => instr.mayEmitB
      | [] => false
    | [] => false
  | _ => false

/-- A step whose next instruction cannot emit an event is silent, whatever it computes. -/
theorem execStep_event_none {o : OracleState} {c : Config} (h : c.nextMayEmitB = false) :
    (execStep o c).1 = none := by
  cases c with
  | running st =>
    simp only [Config.nextMayEmitB] at h
    simp only [execStep]
    cases hf : st.frames with
    | nil => rfl
    | cons frame callers =>
      simp only [hf] at h
      simp only
      cases hc : frame.remainingCode with
      | nil => rfl
      | cons p rest =>
        obtain ⟨iid, instr⟩ := p
        simp only [hc] at h ⊢
        exact execInstr_event_none h
  | _ => rfl

end SilentSteps

end LeanNanoLlvm.Semantics
