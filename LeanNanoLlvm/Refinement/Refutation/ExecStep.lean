import LeanNanoLlvm.Refinement.Refutation.Avoids
import LeanNanoLlvm.Refinement.ExecStep

/-! # `Config.Avoids` stepping lemmas via `execStep` and direct instructions

Separated from `LeanNanoLlvm.Refinement.ExecStep` so that `Tactic.Refine` and refinement tests do
not need to import `Refinement.Refutation.Avoids` / `Refinement.Refutation.Lemmas`.
-/

namespace LeanNanoLlvm.Refinement

open LeanNanoLlvm AST Semantics

/-- The same for the source of a refutation (`Config.Avoids`). -/
theorem Config.Avoids.of_exec_det {callerIds : List AllocId} {st : MachineState} {b : TargetBehaviour}
    (hcf : (Config.running st).nextChoiceFree = true)
    (hdet : ∀ o, ((execStep o (.running st)).1, (execStep o (.running st)).2.1) =
      ((execStep default (.running st)).1, (execStep default (.running st)).2.1))
    (hev : (execStep default (.running st)).1 = none)
    (h : Config.Avoids callerIds (execStep default (.running st)).2.1 b) :
    Config.Avoids callerIds (.running st) b :=
  Config.Avoids.of_exec hcf fun o => by
    obtain ⟨h1, h2⟩ := Prod.mk.inj (hdet o)
    rw [h1, h2]; exact ⟨hev, h⟩

/-- **A step with an event, against a target termination**: the source's only step (up to error
messages, under every oracle) emits `e`. A run of the source refined by the target's events
starts with `e` refined by the target's first event `eY`; so the source avoids the termination
if, assuming that, its successor avoids the rest. (A choice in an event's arguments, a frozen
value, then meets the target's, e.g. as an equation of bit vectors.) -/
theorem Config.Avoids.of_exec_event_det {callerIds : List AllocId} {st : MachineState}
    {e eY : TraceEvent} {trY : List TraceEvent} {vY : RegisterValue} {memY : MemoryState}
    (hcf : (Config.running st).nextChoiceFree = true)
    (hdet : ∀ o, ((execStep o (.running st)).1, (execStep o (.running st)).2.1) =
      ((execStep default (.running st)).1, (execStep default (.running st)).2.1))
    (hev : (execStep default (.running st)).1 = some e)
    (h : (∃ inj, MemoryInjection.IdOn inj callerIds ∧ TraceEvent.IsRefinedBy inj e eY) →
      Config.Avoids callerIds (execStep default (.running st)).2.1 (.terminates trY vY memY)) :
    Config.Avoids callerIds (.running st) (.terminates (eY :: trY) vY memY) := by
  -- every step emits `e` and leads to the interpreter's successor (up to error messages)
  have hstep : ∀ ev c', Step (.running st) ev c' →
      ev = some e ∧ c'.erase = (execStep default (.running st)).2.1.erase := by
    intro ev c' hs
    obtain ⟨o, hev', hce⟩ := Step.exec_complete hcf hs
    obtain ⟨h1, h2⟩ := Prod.mk.inj (hdet o)
    rw [h1] at hev'
    rw [h2] at hce
    exact ⟨hev' ▸ hev, hce.symm⟩
  refine ⟨?_, ?_⟩
  · rintro ⟨trX, p, q, inj, hsplit, hinj, hab, htr⟩
    obtain ⟨ev, c', t', hs, hab', rfl⟩ := hab.running_inv
    obtain ⟨rfl, he⟩ := hstep _ _ hs
    cases p with
    | nil => exact htr
    | cons pY p' =>
      simp only [List.cons_append, List.cons.injEq] at hsplit
      obtain ⟨rfl, rfl⟩ := hsplit
      simp only [Option.toList, List.cons_append, List.nil_append] at htr
      have hav := Config.Avoids.of_erase he (h ⟨inj, hinj, htr.1⟩)
      exact hav.1 ⟨t', p', q, inj, rfl, hinj, hab', htr.2⟩
  · intro trX retX memX inj hinj hT htr hv hm
    cases hT with
    | step hs hrest =>
      obtain ⟨rfl, he⟩ := hstep _ _ hs
      simp only [Option.toList, List.cons_append, List.nil_append] at htr
      have hav := Config.Avoids.of_erase he (h ⟨inj, hinj, htr.1⟩)
      exact hav.2 _ retX memX inj hinj hrest htr.2 hv hm

/-- **`alloca` in a source that avoids a target behaviour**: every placement the allocation may
take leads to a configuration that avoids it, and the allocation cannot fail (its size is
allowed, and memory is not exhausted). -/
theorem Config.Avoids.of_alloca {callerIds : List AllocId} {st : MachineState}
    {frame : CallFrame} {callers : List CallFrame} {iid : InstructionId} {rest : Code}
    {allocTy : LlvmType} {align? : Option Nat} {as : Nat} {b : TargetBehaviour}
    (hf : st.frames = frame :: callers)
    (hc : frame.remainingCode = (iid, .alloca allocTy none align? as) :: rest)
    (hsize : MemoryState.exceedsMaxObjectSize st.dataLayout (st.dataLayout.typeAllocSize allocTy * 1) as = false)
    (hmem : ¬ ((st.config.maxMem ≠ 0 ∧
        st.memory.usedMem + max 1 (st.dataLayout.typeAllocSize allocTy * 1) ≥ st.config.maxMem) ∨
      ∀ b, ¬ st.memory.PlacementOk st.dataLayout (st.dataLayout.typeAllocSize allocTy * 1)
        (align?.getD (st.dataLayout.typePrefAlign allocTy)) as b))
    (h : ∀ obj mem', MemoryState.AllocSpec st.memory st.dataLayout st.config
        (st.dataLayout.typeAllocSize allocTy * 1) (align?.getD (st.dataLayout.typePrefAlign allocTy))
        (allocaObjName iid) as (allocaInitKind frame.defn iid) .stack false obj mem' →
      Config.Avoids callerIds
        (finishRegInstr st frame callers rest iid
          (.ptr as (.value (MemoryState.derivePointer st.dataLayout obj))) mem'
          (obj.allocId :: frame.frameAllocas)) b) :
    Config.Avoids callerIds (.running st) b := by
  apply Config.Avoids.of_step_forall
  intro ev c' hs
  rw [Step.instr_iff hf hc] at hs
  cases hs with
  | @alloca_ok _ _ _ _ count m1 obj mem' hcnt hspec =>
    obtain ⟨rfl, rfl⟩ := hcnt
    exact ⟨rfl, h obj mem' hspec⟩
  | alloca_bad_size hcnt hbig =>
    obtain ⟨rfl, rfl⟩ := hcnt
    rw [hsize] at hbig; cases hbig
  | alloca_oom hcnt hoom =>
    obtain ⟨rfl, rfl⟩ := hcnt
    exact absurd hoom hmem

/-- **`load` in a source that avoids a target behaviour**: the pointer operand evaluates to `p`,
the access is allowed (`hacc`), and every value the bytes may be read as passes the load's checks
and leads to a configuration that avoids `b`. -/
theorem Config.Avoids.of_load {callerIds : List AllocId} {st : MachineState}
    {frame : CallFrame} {callers : List CallFrame} {iid : InstructionId} {rest : Code}
    {ty ptrTy : LlvmType} {ptrExp : Exp} {align? : Option Nat} {noundef : Bool}
    {md : List ValueAttr} {as : Nat} {p : Pointer} {mo : MemoryObject} {off : Nat}
    {b : TargetBehaviour}
    (hf : st.frames = frame :: callers)
    (hc : frame.remainingCode = (iid, .load ty ptrTy ptrExp align? false noundef md) :: rest)
    (hptr : evalPureLeafExp? st.dataLayout st.config frame.registers st.memory ptrTy ptrExp =
      some (.ok (.ptr as (.value p))))
    (hacc : st.memory.verifyMemAccess p (st.dataLayout.typeStoreSize ty)
      (align?.getD (st.dataLayout.typeABIAlign ty)) false = .ok (mo, off))
    (h : ∀ raw hasU, BytesToValueRel st.dataLayout st.config
        (MemoryState.readObjectBytes mo off (st.dataLayout.typeStoreSize ty)) ty raw hasU →
      ∃ val, loadValueChecks st.dataLayout st.memory ty raw hasU noundef md = .ok val ∧
        Config.Avoids callerIds
          (finishRegInstr st frame callers rest iid val (st.memory.bindWildcard p.prov mo.allocId)) b) :
    Config.Avoids callerIds (.running st) b := by
  apply Config.Avoids.of_step_forall
  intro ev c' hs
  rw [Step.instr_iff hf hc] at hs
  have hE : ∀ r, EvalExp st.dataLayout st.config frame.registers st.memory ptrTy ptrExp r →
      r = .ok (.ptr as (.value p), st.memory) := fun r hr => (EvalExp.leaf_iff hptr r).mp hr
  cases hs with
  | load_ok he hv hb hcheck =>
    cases hE _ he
    rw [hacc] at hv; obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Except.ok.inj hv)
    obtain ⟨val, hval, hav⟩ := h _ _ hb
    rw [hval] at hcheck; cases hcheck
    exact ⟨rfl, hav⟩
  | load_md_err he hv hb hcheck =>
    cases hE _ he
    rw [hacc] at hv; obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Except.ok.inj hv)
    obtain ⟨val, hval, _⟩ := h _ _ hb
    rw [hval] at hcheck; cases hcheck
  | load_ptr_err he => cases hE _ he
  | load_ptr_poison he => cases hE _ he
  | load_ptr_nonptr he hne =>
    cases hE _ he
    exact absurd rfl (hne _ _)
  | load_mem_err he hv =>
    cases hE _ he
    rw [hacc] at hv; cases hv

/-- **`getelementptr` in a source that avoids a target behaviour**: the base and indices evaluate
(leaves) to `baseVal` and `idxVals`, the address computation gives `res`, and the successor avoids
`b`. -/
theorem Config.Avoids.of_gep {callerIds : List AllocId} {st : MachineState}
    {frame : CallFrame} {callers : List CallFrame} {iid : InstructionId} {rest : Code}
    {flags : GEPFlags} {baseTy ptrTy : LlvmType} {ptrExp : Exp} {idxs : List (LlvmType × Exp)}
    {baseVal : RegisterValue} {idxVals : List RegisterValue} {res : RegisterValue}
    {b : TargetBehaviour}
    (hf : st.frames = frame :: callers)
    (hc : frame.remainingCode = (iid, .getelementptr flags baseTy ptrTy ptrExp idxs) :: rest)
    (hbase : evalPureLeafExp? st.dataLayout st.config frame.registers st.memory ptrTy ptrExp =
      some (.ok baseVal))
    (hidx : ∀ r, EvalExpList st.dataLayout st.config frame.registers st.memory idxs r →
      r = .ok (idxVals, st.memory))
    (hres : evalGEPValuesPure st.dataLayout st.memory flags baseTy ptrTy baseVal idxVals = .ok res)
    (h : Config.Avoids callerIds (finishRegInstr st frame callers rest iid res st.memory) b) :
    Config.Avoids callerIds (.running st) b := by
  apply Config.Avoids.of_step_forall
  intro ev c' hs
  rw [Step.instr_iff hf hc] at hs
  have hE : ∀ r, EvalExp st.dataLayout st.config frame.registers st.memory ptrTy ptrExp r →
      r = .ok (baseVal, st.memory) := fun r hr => (EvalExp.leaf_iff hbase r).mp hr
  cases hs with
  | gep_ok he hl hv =>
    cases hE _ he
    cases hidx _ hl
    rw [hres] at hv; cases hv
    exact ⟨rfl, h⟩
  | gep_base_err he => cases hE _ he
  | gep_idx_err he hl => cases hE _ he; cases hidx _ hl
  | gep_eval_err he hl hv =>
    cases hE _ he
    cases hidx _ hl
    rw [hres] at hv; cases hv

end LeanNanoLlvm.Refinement
