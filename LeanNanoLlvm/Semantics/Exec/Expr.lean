import LeanNanoLlvm.Util.Config
import LeanNanoLlvm.Util.Oracle
import LeanNanoLlvm.Util.AssocMap
import LeanNanoLlvm.AST.AST
import LeanNanoLlvm.AST.DataLayout
import LeanNanoLlvm.AST.Print
import LeanNanoLlvm.Semantics.IntOps
import LeanNanoLlvm.Semantics.FloatOps
import LeanNanoLlvm.Semantics.Memory
import LeanNanoLlvm.Semantics.Operations
import LeanNanoLlvm.Semantics.Intrinsics
import LeanNanoLlvm.Semantics.Machine
import LeanNanoLlvm.Semantics.Step

/-! # Executable Semantics: Expression Evaluation (`execExp`, `execExpList`) and Soundness -/

namespace LeanNanoLlvm.Semantics

open AST

/-! ### Executable Expression, Argument, Phi, and Callee Evaluators -/

/-- Forget the trailing `OracleState` from an executable evaluator result (for soundness theorems). -/
@[simp]
def stripOracle {α : Type} :
    Except ExecError (α × MemoryState × OracleState) → Except ExecError (α × MemoryState)
  | .ok (a, m, _) => .ok (a, m)
  | .error e => .error e

mutual
/-- Kernel-reducible executable expression evaluator (mirroring `EvalExp`). -/
def execExp (dl : DataLayout) (cfg : SemanticsConfig)
    (regs : AssocMap Identifier RegisterValue) (mem : MemoryState)
    (ty : LlvmType) (e : Exp) (o : OracleState) :
    Except ExecError (RegisterValue × MemoryState × OracleState) :=
  match e with
  | .identifier (.local_id id) =>
    match regs.get? (.local_id id) with
    | some v => .ok (v, mem, o)
    | none => .error (.staticError s!"unknown local id [%{id}]")
  | .identifier (.global_id id) =>
    let as := match ty with | .ptr a => a | _ => 0
    match mem.globalAddrs.get? id with
    | some p => .ok (.ptr as (.value p), mem, o)
    | none =>
      match mem.funcAddrs.get? id with
      | some p => .ok (.ptr as (.value p), mem, o)
      | none => .error (.staticError s!"unknown global id [@{id}]")
  | .bool b =>
    match ty with
    | .int 1 => .ok (.bv 1 (.value (BitVec.ofBool b)), mem, o)
    | _ => .error (.staticError s!"invalid type for bool literal: expected i1, found {ty.print}")
  | .int x =>
    match ty with
    | .int w => .ok (.bv w (.value (BitVec.ofInt w x)), mem, o)
    | .byte w => .ok (RegisterValue.byteOfBitVec (BitVec.ofInt w x), mem, o)
    | _ => .error (.staticError s!"invalid type for int literal: found {ty.print}")
  | .floatBits bits =>
    match ty with
    | .float ft => .ok (floatLiteralValue ft bits, mem, o)
    | _ => .error (.staticError s!"invalid type for float bit literal: found {ty.print}")
  | .floatDec neg m e10 =>
    match ty with
    | .float ft => .ok (floatDecimalValue cfg.roundingMode ft neg m e10, mem, o)
    | _ => .error (.staticError s!"invalid type for float decimal literal: found {ty.print}")
  | .floatSpecial neg isInf quiet payload =>
    match ty with
    | .float ft => .ok (floatSpecialValue ft neg isInf quiet payload, mem, o)
    | _ => .error (.staticError s!"invalid type for special float literal: found {ty.print}")
  | .blockAddress fn blk =>
    match ty with
    | .ptr as =>
      match mem.funcAddrs.get? (blockAddrKey fn blk) with
      | some p => .ok (.ptr as (.value p), mem, o)
      | none => .ok (.ptr as (.value (Pointer.null dl as)), mem, o)
    | _ => .error (.staticError s!"`blockaddress` requires pointer type, found {ty.print}")
  | .null =>
    match ty with
    | .ptr as => .ok (.ptr as (.value (Pointer.null dl as)), mem, o)
    | _ => .error (.staticError s!"`null` requires pointer type, found {ty.print}")
  | .zeroinitializer => .ok (RegisterValue.nullOf dl ty, mem, o)
  | .poison => .ok (RegisterValue.poisonOf ty, mem, o)
  | .undef =>
    match genUndefExec dl cfg ty o with
    | .ok (v, o') => .ok (v, mem, o')
    | .error err => .error err
  | .array elems =>
    match ty with
    | .array n elemTy =>
      if elems.length != n then
        .error (.staticError s!"array constant length mismatch: expected {n}, got {elems.length}")
      else
        match execExpList dl cfg regs mem elems o with
        | .ok (vals, m', o') => .ok (.array elemTy vals, m', o')
        | .error err => .error err
    | _ => .error (.staticError s!"array constant requires array type, found {ty.print}")
  | .struct packed fields =>
    match ty with
    | .struct _ fTys =>
      if fields.length != fTys.length then
        .error (.staticError s!"struct constant field count mismatch: expected {fTys.length}, got {fields.length}")
      else
        match execExpList dl cfg regs mem fields o with
        | .ok (vals, m', o') => .ok (.struct packed fTys vals, m', o')
        | .error err => .error err
    | _ => .error (.staticError s!"struct constant requires struct type, found {ty.print}")
  | .vector elems =>
    match ty with
    | .vector n elemTy =>
      if elems.length != n then
        .error (.staticError s!"vector constant length mismatch: expected {n}, got {elems.length}")
      else
        match execExpList dl cfg regs mem elems o with
        | .ok (vals, m', o') => .ok (.vector elemTy vals, m', o')
        | .error err => .error err
    | _ => .error (.staticError s!"vector constant requires vector type, found {ty.print}")
  | .splat (eTy, e0) =>
    match ty with
    | .vector n elemTy =>
      match execExp dl cfg regs mem eTy e0 o with
      | .ok (sv, m', o') => .ok (.vector elemTy (List.replicate n sv), m', o')
      | .error err => .error err
    | _ => .error (.staticError s!"splat constant requires vector type, found {ty.print}")
  | .gepConst flags baseTy (pTy, pExp) idxs =>
    match execExp dl cfg regs mem pTy pExp o with
    | .error err => .error err
    | .ok (baseVal, m1, o1) =>
      match execExpList dl cfg regs m1 idxs o1 with
      | .error err => .error err
      | .ok (idxVals, m2, o2) =>
        match evalGEPValuesPure dl m2 flags baseTy pTy baseVal idxVals with
        | .ok res => .ok (res, m2, o2)
        | .error err => .error err
  | .convConst op fromTy e0 toTy =>
    match execExp dl cfg regs mem fromTy e0 o with
    | .error err => .error err
    | .ok (val, m1, o1) => evalConversionExec dl cfg m1 op fromTy val toTy o1
  | .binConst op cTy e1 e2 =>
    match execExp dl cfg regs mem cTy e1 o with
    | .error err => .error err
    | .ok (v1, m1, o1) =>
      match execExp dl cfg regs m1 cTy e2 o1 with
      | .error err => .error err
      | .ok (v2, m2, o2) =>
        match liftBinaryPure cTy.scalarType v1 v2 (evalIntBinaryScalarPure op) with
        | .ok res => .ok (res, m2, o2)
        | .error err => .error err
  | .insertElemConst vecTy vecE elemTy elemE idxTy idxE =>
    match execExp dl cfg regs mem vecTy vecE o with
    | .error err => .error err
    | .ok (vecV, m1, o1) =>
      match execExp dl cfg regs m1 elemTy elemE o1 with
      | .error err => .error err
      | .ok (elemV, m2, o2) =>
        match execExp dl cfg regs m2 idxTy idxE o2 with
        | .error err => .error err
        | .ok (idxV, m3, o3) =>
          match evalInsertElementPure vecV elemV idxV with
          | .ok res => .ok (res, m3, o3)
          | .error err => .error err
  | .extractElemConst vecTy vecE idxTy idxE =>
    match execExp dl cfg regs mem vecTy vecE o with
    | .error err => .error err
    | .ok (vecV, m1, o1) =>
      match execExp dl cfg regs m1 idxTy idxE o1 with
      | .error err => .error err
      | .ok (idxV, m2, o2) =>
        match evalExtractElementPure vecV idxV with
        | .ok res => .ok (res, m2, o2)
        | .error err => .error err
  | .shuffleVecConst vecTy e1 e2 mask =>
    match execExp dl cfg regs mem vecTy e1 o with
    | .error err => .error err
    | .ok (v1, m1, o1) =>
      match execExp dl cfg regs m1 vecTy e2 o1 with
      | .error err => .error err
      | .ok (v2, m2, o2) =>
        match evalShuffleVectorPure v1 v2 mask with
        | .ok res => .ok (res, m2, o2)
        | .error err => .error err

/-- Kernel-reducible list expression evaluator (mirroring `EvalExpList`). -/
def execExpList (dl : DataLayout) (cfg : SemanticsConfig)
    (regs : AssocMap Identifier RegisterValue) (mem : MemoryState) :
    List (LlvmType × Exp) → OracleState →
    Except ExecError (List RegisterValue × MemoryState × OracleState)
  | [], o => .ok ([], mem, o)
  | (t, e) :: rest, o =>
    match execExp dl cfg regs mem t e o with
    | .error err => .error err
    | .ok (v, m1, o1) =>
      match execExpList dl cfg regs m1 rest o1 with
      | .error err => .error err
      | .ok (vs, m2, o2) => .ok (v :: vs, m2, o2)
end

/-! ### Soundness of `execExp` and `execExpList` -/

mutual
private theorem genUndefZeroExec_error_spec (dl : DataLayout) :
    ∀ (ty : LlvmType) {err : ExecError},
      genUndefZeroExec dl ty = .error err →
      ty.hasFunction = true ∧ ∃ msg, err = .staticError msg
  | .int _, _, h => by unfold genUndefZeroExec at h; cases h
  | .float _, _, h => by unfold genUndefZeroExec at h; cases h
  | .ptr _, _, h => by unfold genUndefZeroExec at h; cases h
  | .vector _ elem, _, h => by
    unfold genUndefZeroExec at h
    cases he : genUndefZeroExec dl elem with
    | ok _ => rw [he] at h; cases h
    | error e => rw [he] at h; cases h; exact genUndefZeroExec_error_spec dl elem he
  | .array _ elem, _, h => by
    unfold genUndefZeroExec at h
    cases he : genUndefZeroExec dl elem with
    | ok _ => rw [he] at h; cases h
    | error e => rw [he] at h; cases h; exact genUndefZeroExec_error_spec dl elem he
  | .struct _ fields, _, h => by
    unfold genUndefZeroExec at h
    cases hf : genUndefZeroListExec dl fields with
    | ok _ => rw [hf] at h; cases h
    | error e => rw [hf] at h; cases h; exact genUndefZeroListExec_error_spec dl fields hf
  | .function .., _, h | .named _, _, h | .scalableVector .., _, h => by
    unfold genUndefZeroExec at h; cases h; exact ⟨rfl, _, rfl⟩

private theorem genUndefZeroListExec_error_spec (dl : DataLayout) :
    ∀ (ts : List LlvmType) {err : ExecError},
      genUndefZeroListExec dl ts = .error err →
      LlvmType.hasFunctionList ts = true ∧ ∃ msg, err = .staticError msg
  | [], _, h => by unfold genUndefZeroListExec at h; cases h
  | t :: ts, _, h => by
    unfold genUndefZeroListExec at h
    cases h1 : genUndefZeroExec dl t with
    | error e =>
      rw [h1] at h; cases h
      obtain ⟨hf, msg, rfl⟩ := genUndefZeroExec_error_spec dl t h1
      exact ⟨by simp [hf], msg, rfl⟩
    | ok v =>
      rw [h1] at h
      cases h2 : genUndefZeroListExec dl ts with
      | ok _ => rw [h2] at h; cases h
      | error e =>
        rw [h2] at h; cases h
        obtain ⟨hf, msg, rfl⟩ := genUndefZeroListExec_error_spec dl ts h2
        exact ⟨by simp [hf], msg, rfl⟩
end

private theorem genUndefRepeatExec_error_spec {elem : LlvmType}
    {f : OracleState → Except ExecError (RegisterValue × OracleState)}
    (hf : ∀ o err, f o = .error err → elem.hasFunction = true ∧ ∃ msg, err = .staticError msg) :
    ∀ n o err, genUndefRepeatExec f n o = .error err →
      elem.hasFunction = true ∧ ∃ msg, err = .staticError msg
  | 0, _, _, h => by unfold genUndefRepeatExec at h; cases h
  | k + 1, o, err, h => by
    unfold genUndefRepeatExec at h
    cases h1 : f o with
    | error e => rw [h1] at h; cases h; exact hf o _ h1
    | ok p =>
      rw [h1] at h; obtain ⟨v, o1⟩ := p; dsimp only at h
      cases h2 : genUndefRepeatExec f k o1 with
      | ok _ => rw [h2] at h; cases h
      | error e => rw [h2] at h; cases h; exact genUndefRepeatExec_error_spec hf k o1 _ h2

mutual
private theorem genUndefNondetExec_error_spec (dl : DataLayout) :
    ∀ (ty : LlvmType) (o : OracleState) {err : ExecError},
      genUndefNondetExec dl ty o = .error err →
      ty.hasFunction = true ∧ ∃ msg, err = .staticError msg
  | .int w, o, _, h => by unfold genUndefNondetExec at h; cases o.nextBitVec w; cases h
  | .float ft, o, _, h => by unfold genUndefNondetExec at h; cases o.nextBitVec ft.bitWidth; cases h
  | .ptr as, o, _, h => by unfold genUndefNondetExec at h; dsimp only at h; cases h
  | .vector n elem, o, _, h => by
    unfold genUndefNondetExec at h
    cases hr : genUndefRepeatExec (genUndefNondetExec dl elem) n o with
    | ok _ => rw [hr] at h; cases h
    | error e =>
      rw [hr] at h; cases h
      exact genUndefRepeatExec_error_spec (fun o0 e0 h0 => genUndefNondetExec_error_spec dl elem o0 h0) n o _ hr
  | .array n elem, o, _, h => by
    unfold genUndefNondetExec at h
    cases hr : genUndefRepeatExec (genUndefNondetExec dl elem) n o with
    | ok _ => rw [hr] at h; cases h
    | error e =>
      rw [hr] at h; cases h
      exact genUndefRepeatExec_error_spec (fun o0 e0 h0 => genUndefNondetExec_error_spec dl elem o0 h0) n o _ hr
  | .struct _ fields, o, _, h => by
    unfold genUndefNondetExec at h
    cases hl : genUndefListExec dl fields o with
    | ok _ => rw [hl] at h; cases h
    | error e => rw [hl] at h; cases h; exact genUndefListExec_error_spec dl fields o hl
  | .function .., _, _, h | .named _, _, _, h | .scalableVector .., _, _, h => by
    unfold genUndefNondetExec at h; cases h; exact ⟨rfl, _, rfl⟩

private theorem genUndefListExec_error_spec (dl : DataLayout) :
    ∀ (ts : List LlvmType) (o : OracleState) {err : ExecError},
      genUndefListExec dl ts o = .error err →
      LlvmType.hasFunctionList ts = true ∧ ∃ msg, err = .staticError msg
  | [], _, _, h => by unfold genUndefListExec at h; cases h
  | t :: ts, o, _, h => by
    unfold genUndefListExec at h
    cases h1 : genUndefNondetExec dl t o with
    | error e =>
      rw [h1] at h; cases h
      obtain ⟨hf, msg, rfl⟩ := genUndefNondetExec_error_spec dl t o h1
      exact ⟨by simp [hf], msg, rfl⟩
    | ok p =>
      rw [h1] at h; obtain ⟨v, o1⟩ := p; dsimp only at h
      cases h2 : genUndefListExec dl ts o1 with
      | ok _ => rw [h2] at h; cases h
      | error e =>
        rw [h2] at h; cases h
        obtain ⟨hf, msg, rfl⟩ := genUndefListExec_error_spec dl ts o1 h2
        exact ⟨by simp [hf], msg, rfl⟩
end

private theorem genUndefExec_error_spec {dl cfg ty o err}
    (h : genUndefExec dl cfg ty o = .error err) :
    (cfg.undefMode = .disabled ∨ ty.hasFunction = true) ∧ ∃ msg, err = .staticError msg := by
  unfold genUndefExec at h
  cases hm : cfg.undefMode with
  | disabled => rw [hm] at h; cases h; exact ⟨Or.inl rfl, _, rfl⟩
  | zero =>
    rw [hm] at h
    cases hz : genUndefZeroExec dl ty with
    | ok _ => rw [hz] at h; cases h
    | error e =>
      rw [hz] at h; cases h
      obtain ⟨hf, msg, rfl⟩ := genUndefZeroExec_error_spec dl ty hz
      exact ⟨Or.inr hf, msg, rfl⟩
  | nondet =>
    rw [hm] at h
    obtain ⟨hf, msg, rfl⟩ := genUndefNondetExec_error_spec dl ty o h
    exact ⟨Or.inr hf, msg, rfl⟩

mutual
/-- Soundness of executable `execExp` with respect to relational `EvalExp`. -/
theorem execExp_sound (dl : DataLayout) (cfg : SemanticsConfig)
    (regs : AssocMap Identifier RegisterValue) :
    ∀ (mem : MemoryState) (ty : LlvmType) (e : Exp) (o : OracleState),
      EvalExp dl cfg regs mem ty e (stripOracle (execExp dl cfg regs mem ty e o))
  | mem, ty, .identifier (.local_id id), o => by
    unfold execExp
    cases hg : regs.get? (.local_id id) with
    | some v => exact EvalExp.leaf_ok (by simp [evalPureLeafExp?, hg])
    | none => exact EvalExp.leaf_err (by simp [evalPureLeafExp?, hg])
  | mem, ty, .identifier (.global_id id), o => by
    unfold execExp
    cases hg : mem.globalAddrs.get? id with
    | some p => exact EvalExp.leaf_ok (by cases ty <;> simp [evalPureLeafExp?, hg])
    | none =>
      cases hf : mem.funcAddrs.get? id with
      | some p => exact EvalExp.leaf_ok (by cases ty <;> simp [evalPureLeafExp?, hg, hf])
      | none => exact EvalExp.leaf_err (by simp [evalPureLeafExp?, hg, hf])
  | mem, ty, .bool b, o => by
    unfold execExp
    cases ty with
    | int w =>
      cases w with
      | zero => exact EvalExp.leaf_err (by simp [evalPureLeafExp?])
      | succ k =>
        cases k with
        | zero => exact EvalExp.leaf_ok (by simp [evalPureLeafExp?])
        | succ _ => exact EvalExp.leaf_err (by simp [evalPureLeafExp?])
    | _ => exact EvalExp.leaf_err (by simp [evalPureLeafExp?])
  | mem, ty, .int x, o => by
    unfold execExp
    cases ty with
    | int w => exact EvalExp.leaf_ok (by simp [evalPureLeafExp?])
    | byte w => exact EvalExp.leaf_ok (by simp [evalPureLeafExp?])
    | _ => exact EvalExp.leaf_err (by simp [evalPureLeafExp?])
  | mem, ty, .floatBits bits, o => by
    unfold execExp
    cases ty with
    | float ft =>
      cases ft <;> exact EvalExp.leaf_ok (by simp [evalPureLeafExp?])
    | _ => exact EvalExp.leaf_err (by simp [evalPureLeafExp?])
  | mem, ty, .floatDec neg m e10, o => by
    unfold execExp
    cases ty with
    | float ft => exact EvalExp.leaf_ok (by simp [evalPureLeafExp?])
    | _ => exact EvalExp.leaf_err (by simp [evalPureLeafExp?])
  | mem, ty, .floatSpecial neg isInf quiet payload, o => by
    unfold execExp
    cases ty with
    | float ft => exact EvalExp.leaf_ok (by simp [evalPureLeafExp?])
    | _ => exact EvalExp.leaf_err (by simp [evalPureLeafExp?])
  | mem, ty, .blockAddress fn blk, o => by
    unfold execExp
    cases ty with
    | ptr as =>
      cases hfa : mem.funcAddrs.get? (blockAddrKey fn blk) with
      | some p => exact EvalExp.leaf_ok (by simp [evalPureLeafExp?, blockAddrKey] at hfa ⊢; rw [hfa])
      | none => exact EvalExp.leaf_ok (by simp [evalPureLeafExp?, blockAddrKey] at hfa ⊢; rw [hfa])
    | _ => exact EvalExp.leaf_err (by simp [evalPureLeafExp?])
  | mem, ty, .null, o => by
    unfold execExp
    cases ty with
    | ptr as => exact EvalExp.leaf_ok (by simp [evalPureLeafExp?])
    | _ => exact EvalExp.leaf_err (by simp [evalPureLeafExp?])
  | mem, ty, .zeroinitializer, o =>
    EvalExp.leaf_ok (by simp [evalPureLeafExp?])
  | mem, ty, .poison, o =>
    EvalExp.leaf_ok (by simp [evalPureLeafExp?])
  | mem, ty, .undef, o => by
    unfold execExp
    cases hu : genUndefExec dl cfg ty o with
    | ok p =>
      obtain ⟨v, o'⟩ := p
      obtain ⟨hallow, hrel⟩ := genUndefExec_sound hu
      exact EvalExp.undef_ok hallow hrel
    | error err =>
      obtain ⟨hbad, msg, rfl⟩ := genUndefExec_error_spec hu
      exact EvalExp.undef_err hbad
  | mem, ty, .array elems, o => by
    unfold execExp
    cases ty with
    | array n elemTy =>
      dsimp only
      by_cases hne : (elems.length != n) = true
      · rw [if_pos hne]
        exact EvalExp.array_len_err (by simpa [bne_iff_ne] using hne)
      · rw [if_neg hne]
        have hlen : elems.length = n := by simpa [bne_iff_ne] using hne
        have ih := execExpList_sound dl cfg regs mem elems o
        cases hl : execExpList dl cfg regs mem elems o with
        | ok p =>
          rw [hl] at ih; obtain ⟨vals, m', o'⟩ := p
          exact EvalExp.array_ok hlen ih
        | error err =>
          rw [hl] at ih
          exact EvalExp.array_err hlen ih
    | _ => exact EvalExp.array_ty_err rfl
  | mem, ty, .struct packed fields, o => by
    unfold execExp
    cases ty with
    | struct p fTys =>
      dsimp only
      by_cases hne : (fields.length != fTys.length) = true
      · rw [if_pos hne]
        exact EvalExp.struct_len_err (by simpa [bne_iff_ne] using hne)
      · rw [if_neg hne]
        have hlen : fields.length = fTys.length := by simpa [bne_iff_ne] using hne
        have ih := execExpList_sound dl cfg regs mem fields o
        cases hl : execExpList dl cfg regs mem fields o with
        | ok p =>
          rw [hl] at ih; obtain ⟨vals, m', o'⟩ := p
          exact EvalExp.struct_ok hlen ih
        | error err =>
          rw [hl] at ih
          exact EvalExp.struct_err hlen ih
    | _ => exact EvalExp.struct_ty_err rfl
  | mem, ty, .vector elems, o => by
    unfold execExp
    cases ty with
    | vector n elemTy =>
      dsimp only
      by_cases hne : (elems.length != n) = true
      · rw [if_pos hne]
        exact EvalExp.vector_len_err (by simpa [bne_iff_ne] using hne)
      · rw [if_neg hne]
        have hlen : elems.length = n := by simpa [bne_iff_ne] using hne
        have ih := execExpList_sound dl cfg regs mem elems o
        cases hl : execExpList dl cfg regs mem elems o with
        | ok p =>
          rw [hl] at ih; obtain ⟨vals, m', o'⟩ := p
          exact EvalExp.vector_ok hlen ih
        | error err =>
          rw [hl] at ih
          exact EvalExp.vector_err hlen ih
    | _ => exact EvalExp.vector_ty_err rfl
  | mem, ty, .splat (eTy, e0), o => by
    unfold execExp
    cases ty with
    | vector n elemTy =>
      have ih := execExp_sound dl cfg regs mem eTy e0 o
      cases he : execExp dl cfg regs mem eTy e0 o with
      | ok p =>
        rw [he] at ih; obtain ⟨sv, m', o'⟩ := p
        exact EvalExp.splat_ok ih
      | error err =>
        rw [he] at ih
        exact EvalExp.splat_err ih
    | _ => exact EvalExp.splat_ty_err rfl
  | mem, ty, .gepConst flags baseTy (pTy, pExp) idxs, o => by
    unfold execExp
    have ih1 := execExp_sound dl cfg regs mem pTy pExp o
    cases h1 : execExp dl cfg regs mem pTy pExp o with
    | error err => rw [h1] at ih1; exact EvalExp.gepConst_base_err ih1
    | ok p1 =>
      rw [h1] at ih1; obtain ⟨baseVal, m1, o1⟩ := p1; dsimp only at ih1 ⊢
      have ih2 := execExpList_sound dl cfg regs m1 idxs o1
      cases h2 : execExpList dl cfg regs m1 idxs o1 with
      | error err => rw [h2] at ih2; exact EvalExp.gepConst_idx_err ih1 ih2
      | ok p2 =>
        rw [h2] at ih2; obtain ⟨idxVals, m2, o2⟩ := p2; dsimp only at ih2 ⊢
        cases hgep : evalGEPValuesPure dl m2 flags baseTy pTy baseVal idxVals with
        | ok res => exact EvalExp.gepConst_ok ih1 ih2 hgep
        | error err => exact EvalExp.gepConst_eval_err ih1 ih2 hgep
  | mem, ty, .convConst op fromTy e0 toTy, o => by
    unfold execExp
    have ih := execExp_sound dl cfg regs mem fromTy e0 o
    cases h1 : execExp dl cfg regs mem fromTy e0 o with
    | error err => rw [h1] at ih; exact EvalExp.convConst_arg_err ih
    | ok p1 =>
      rw [h1] at ih; obtain ⟨val, m1, o1⟩ := p1; dsimp only at ih ⊢
      cases hc : evalConversionExec dl cfg m1 op fromTy val toTy o1 with
      | ok p2 =>
        obtain ⟨res, m2, o2⟩ := p2
        exact EvalExp.convConst_ok ih ⟨o1, o2, hc⟩
      | error err =>
        exact EvalExp.convConst_eval_err ih ⟨o1, hc⟩
  | mem, ty, .binConst op cTy e1 e2, o => by
    unfold execExp
    have ih1 := execExp_sound dl cfg regs mem cTy e1 o
    cases h1 : execExp dl cfg regs mem cTy e1 o with
    | error err => rw [h1] at ih1; exact EvalExp.binConst_lhs_err ih1
    | ok p1 =>
      rw [h1] at ih1; obtain ⟨v1, m1, o1⟩ := p1; dsimp only at ih1 ⊢
      have ih2 := execExp_sound dl cfg regs m1 cTy e2 o1
      cases h2 : execExp dl cfg regs m1 cTy e2 o1 with
      | error err => rw [h2] at ih2; exact EvalExp.binConst_rhs_err ih1 ih2
      | ok p2 =>
        rw [h2] at ih2; obtain ⟨v2, m2, o2⟩ := p2; dsimp only at ih2 ⊢
        cases hbin : liftBinaryPure cTy.scalarType v1 v2 (evalIntBinaryScalarPure op) with
        | ok res => exact EvalExp.binConst_ok ih1 ih2 hbin
        | error err => exact EvalExp.binConst_eval_err ih1 ih2 hbin
  | mem, ty, .insertElemConst vecTy vecE elemTy elemE idxTy idxE, o => by
    unfold execExp
    have ih1 := execExp_sound dl cfg regs mem vecTy vecE o
    cases h1 : execExp dl cfg regs mem vecTy vecE o with
    | error err => rw [h1] at ih1; exact EvalExp.insertElemConst_vec_err ih1
    | ok p1 =>
      rw [h1] at ih1; obtain ⟨vecV, m1, o1⟩ := p1; dsimp only at ih1 ⊢
      have ih2 := execExp_sound dl cfg regs m1 elemTy elemE o1
      cases h2 : execExp dl cfg regs m1 elemTy elemE o1 with
      | error err => rw [h2] at ih2; exact EvalExp.insertElemConst_elem_err ih1 ih2
      | ok p2 =>
        rw [h2] at ih2; obtain ⟨elemV, m2, o2⟩ := p2; dsimp only at ih2 ⊢
        have ih3 := execExp_sound dl cfg regs m2 idxTy idxE o2
        cases h3 : execExp dl cfg regs m2 idxTy idxE o2 with
        | error err => rw [h3] at ih3; exact EvalExp.insertElemConst_idx_err ih1 ih2 ih3
        | ok p3 =>
          rw [h3] at ih3; obtain ⟨idxV, m3, o3⟩ := p3; dsimp only at ih3 ⊢
          cases hins : evalInsertElementPure vecV elemV idxV with
          | ok res => exact EvalExp.insertElemConst_ok ih1 ih2 ih3 hins
          | error err => exact EvalExp.insertElemConst_eval_err ih1 ih2 ih3 hins
  | mem, ty, .extractElemConst vecTy vecE idxTy idxE, o => by
    unfold execExp
    have ih1 := execExp_sound dl cfg regs mem vecTy vecE o
    cases h1 : execExp dl cfg regs mem vecTy vecE o with
    | error err => rw [h1] at ih1; exact EvalExp.extractElemConst_vec_err ih1
    | ok p1 =>
      rw [h1] at ih1; obtain ⟨vecV, m1, o1⟩ := p1; dsimp only at ih1 ⊢
      have ih2 := execExp_sound dl cfg regs m1 idxTy idxE o1
      cases h2 : execExp dl cfg regs m1 idxTy idxE o1 with
      | error err => rw [h2] at ih2; exact EvalExp.extractElemConst_idx_err ih1 ih2
      | ok p2 =>
        rw [h2] at ih2; obtain ⟨idxV, m2, o2⟩ := p2; dsimp only at ih2 ⊢
        cases hev : evalExtractElementPure vecV idxV with
        | ok res => exact EvalExp.extractElemConst_ok ih1 ih2 hev
        | error err => exact EvalExp.extractElemConst_eval_err ih1 ih2 hev
  | mem, ty, .shuffleVecConst vecTy e1 e2 mask, o => by
    unfold execExp
    have ih1 := execExp_sound dl cfg regs mem vecTy e1 o
    cases h1 : execExp dl cfg regs mem vecTy e1 o with
    | error err => rw [h1] at ih1; exact EvalExp.shuffleVecConst_e1_err ih1
    | ok p1 =>
      rw [h1] at ih1; obtain ⟨v1, m1, o1⟩ := p1; dsimp only at ih1 ⊢
      have ih2 := execExp_sound dl cfg regs m1 vecTy e2 o1
      cases h2 : execExp dl cfg regs m1 vecTy e2 o1 with
      | error err => rw [h2] at ih2; exact EvalExp.shuffleVecConst_e2_err ih1 ih2
      | ok p2 =>
        rw [h2] at ih2; obtain ⟨v2, m2, o2⟩ := p2; dsimp only at ih2 ⊢
        cases hev : evalShuffleVectorPure v1 v2 mask with
        | ok res => exact EvalExp.shuffleVecConst_ok ih1 ih2 hev
        | error err => exact EvalExp.shuffleVecConst_eval_err ih1 ih2 hev

/-- Soundness of executable `execExpList` with respect to relational `EvalExpList`. -/
theorem execExpList_sound (dl : DataLayout) (cfg : SemanticsConfig)
    (regs : AssocMap Identifier RegisterValue) :
    ∀ (mem : MemoryState) (es : List (LlvmType × Exp)) (o : OracleState),
      EvalExpList dl cfg regs mem es (stripOracle (execExpList dl cfg regs mem es o))
  | mem, [], _ => EvalExpList.nil
  | mem, (t, e) :: rest, o => by
    unfold execExpList
    have ih1 := execExp_sound dl cfg regs mem t e o
    cases h1 : execExp dl cfg regs mem t e o with
    | error err => rw [h1] at ih1; exact EvalExpList.cons_head_err ih1
    | ok p1 =>
      rw [h1] at ih1; obtain ⟨v, m1, o1⟩ := p1; dsimp only at ih1 ⊢
      have ih2 := execExpList_sound dl cfg regs m1 rest o1
      cases h2 : execExpList dl cfg regs m1 rest o1 with
      | error err => rw [h2] at ih2; exact EvalExpList.cons_tail_err ih1 ih2
      | ok p2 =>
        rw [h2] at ih2; obtain ⟨vs, m2, o2⟩ := p2; dsimp only at ih2 ⊢
        exact EvalExpList.cons_ok ih1 ih2
end

end LeanNanoLlvm.Semantics
