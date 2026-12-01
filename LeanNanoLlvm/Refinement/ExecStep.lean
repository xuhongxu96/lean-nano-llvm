import LeanNanoLlvm.Refinement.Disprove.Avoids

/-! # Steps by the interpreter (`execStep`) in refinement proofs

A generic fallback for steps the instruction-specific lemmas of the symbolic executor do not
cover (vector operations, aggregates, intrinsic calls, ...). On the source side of a refinement
(an existential side), the interpreter's step is a step (`execStep_sound`). On a universally
quantified side (the target of a refinement, the source of a refutation), a step that is
choice-free (`Config.nextChoiceFree`) and whose interpreter result does not depend on the oracle
is the only step, up to error messages (`Step.exec_complete`). The tactic proves the independence
by `fun _ => rfl` and then reads the successor off `(execStep default c).2.1`.
-/

namespace LeanNanoLlvm.Semantics

/-! ## Events that refine themselves -/

mutual
/-- The value contains no pointer (integers, floats, vectors and aggregates of them): it is
refined by itself under every memory injection. -/
def RegisterValue.ptrFree : RegisterValue → Bool
  | .bv .. | .float .. | .void => true
  | .vector _ es | .array _ es | .struct _ _ es => RegisterValue.ptrFreeList es
  | .byte .. | .ptr .. => false
def RegisterValue.ptrFreeList : List RegisterValue → Bool
  | [] => true
  | v :: vs => RegisterValue.ptrFree v && RegisterValue.ptrFreeList vs
end

mutual
theorem RegisterValue.isRefinedBy_self_of_ptrFree (inj : MemoryInjection) :
    ∀ v : RegisterValue, v.ptrFree = true → RegisterValue.IsRefinedBy inj v v
  | .bv w x, _ => by cases x using PoisonOr.casesOn' <;> simp [RegisterValue.IsRefinedBy]
  | .float ft x, _ => by cases x using PoisonOr.casesOn' <;> simp [RegisterValue.IsRefinedBy]
  | .void, _ => trivial
  | .vector t es, h => ⟨rfl, RegisterValue.isRefinedByList_self_of_ptrFree inj es (by simpa [RegisterValue.ptrFree] using h)⟩
  | .array t es, h => ⟨rfl, RegisterValue.isRefinedByList_self_of_ptrFree inj es (by simpa [RegisterValue.ptrFree] using h)⟩
  | .struct p ts es, h => ⟨rfl, rfl, RegisterValue.isRefinedByList_self_of_ptrFree inj es (by simpa [RegisterValue.ptrFree] using h)⟩
  | .byte .., h => by simp [RegisterValue.ptrFree] at h
  | .ptr .., h => by simp [RegisterValue.ptrFree] at h
theorem RegisterValue.isRefinedByList_self_of_ptrFree (inj : MemoryInjection) :
    ∀ vs : List RegisterValue, RegisterValue.ptrFreeList vs = true → RegisterValue.IsRefinedByList inj vs vs
  | [], _ => trivial
  | v :: vs, h => by
    simp only [RegisterValue.ptrFreeList, Bool.and_eq_true] at h
    exact ⟨RegisterValue.isRefinedBy_self_of_ptrFree inj v h.1,
      RegisterValue.isRefinedByList_self_of_ptrFree inj vs h.2⟩
end

/-- An external call whose arguments carry no pointer and that observes no memory. -/
def TraceEvent.ptrFree : TraceEvent → Bool
  | .externalCall _ args seen => RegisterValue.ptrFreeList args && seen.isEmpty
  | _ => false

theorem TraceEvent.isRefinedBy_self_of_ptrFree {e : TraceEvent} (h : e.ptrFree = true)
    (inj : MemoryInjection) : TraceEvent.IsRefinedBy inj e e := by
  cases e with
  | externalCall n args seen =>
    simp only [TraceEvent.ptrFree, Bool.and_eq_true, List.isEmpty_iff] at h
    obtain ⟨h1, rfl⟩ := h
    exact ⟨rfl, RegisterValue.isRefinedByList_self_of_ptrFree inj args h1, trivial⟩
  | _ => simp [TraceEvent.ptrFree] at h

/-! ## Events that refine themselves on the objects they point into

An event's values may point into objects (`ptrIds`: the allocation ids of their provenances,
including pointer fragments in bytes). Under an injection that is the identity on those objects,
the event refines itself. After an external event, the objects it exposes are shared with the
environment, so the refinement goes on with them among the caller's (`of_event_step_escape`). -/

theorem Provenance.isRefinedBy_self_of_idOn {inj : MemoryInjection} :
    ∀ {p : Provenance}, (∀ a ∈ p.ids, inj.map a = some a) → Provenance.IsRefinedBy inj p p
  | .nullary, _ => trivial
  | .concrete a, h => h a (by simp [Provenance.ids])
  | .wildcard _ none _, _ => trivial
  | .wildcard _ (some a) _, h => h a (by simp [Provenance.ids])

theorem MemBit.isRefinedBy_self_of_idOn {inj : MemoryInjection} :
    ∀ {b : MemBit}, (∀ a ∈ b.ids, inj.map a = some a) → MemBit.IsRefinedBy inj b b
  | .poison, _ => trivial
  | .undef, _ => trivial
  | .concrete _ none, _ => ⟨rfl, trivial⟩
  | .concrete _ (some (p, _)), h => ⟨rfl, rfl, Provenance.isRefinedBy_self_of_idOn h⟩

theorem MemByte.isRefinedBy_self_of_idOn {inj : MemoryInjection} {b : MemByte}
    (h : ∀ a ∈ b.ids, inj.map a = some a) : MemByte.IsRefinedBy inj b b := by
  intro i hi
  exact MemBit.isRefinedBy_self_of_idOn fun a ha =>
    h a (List.mem_flatMap.mpr ⟨i, List.mem_range.mpr hi, ha⟩)

theorem isRefinedByBits_self_of_idOn {inj : MemoryInjection} :
    ∀ {bs : List MemBit}, (∀ b ∈ bs, ∀ a ∈ b.ids, inj.map a = some a) →
      RegisterValue.IsRefinedByBits inj bs bs
  | [], _ => trivial
  | b :: bs, h => ⟨MemBit.isRefinedBy_self_of_idOn (h b (by simp)),
      isRefinedByBits_self_of_idOn fun b' hb' => h b' (by simp [hb'])⟩

mutual
theorem RegisterValue.isRefinedBy_self_of_idOn {inj : MemoryInjection} :
    ∀ (v : RegisterValue), (∀ a ∈ v.ptrIds, inj.map a = some a) → RegisterValue.IsRefinedBy inj v v
  | .bv w x, _ => by cases x using PoisonOr.casesOn' <;> simp [RegisterValue.IsRefinedBy]
  | .float ft x, _ => by cases x using PoisonOr.casesOn' <;> simp [RegisterValue.IsRefinedBy]
  | .void, _ => trivial
  | .ptr as x, h => by
    cases x using PoisonOr.casesOn' with
    | poison => simp [RegisterValue.IsRefinedBy]
    | value p =>
      simp only [RegisterValue.IsRefinedBy, true_and]
      exact ⟨⟨rfl, rfl⟩, Provenance.isRefinedBy_self_of_idOn (by simpa [RegisterValue.ptrIds] using h)⟩
  | .byte w bits, h => ⟨rfl, isRefinedByBits_self_of_idOn fun b hb a ha =>
      h a (by simp only [RegisterValue.ptrIds, List.mem_flatMap]; exact ⟨b, hb, ha⟩)⟩
  | .vector t es, h => ⟨rfl, RegisterValue.isRefinedByList_self_of_idOn es (by simpa [RegisterValue.ptrIds] using h)⟩
  | .array t es, h => ⟨rfl, RegisterValue.isRefinedByList_self_of_idOn es (by simpa [RegisterValue.ptrIds] using h)⟩
  | .struct p ts es, h => ⟨rfl, rfl, RegisterValue.isRefinedByList_self_of_idOn es (by simpa [RegisterValue.ptrIds] using h)⟩
theorem RegisterValue.isRefinedByList_self_of_idOn {inj : MemoryInjection} :
    ∀ (vs : List RegisterValue), (∀ a ∈ RegisterValue.ptrIdsList vs, inj.map a = some a) →
      RegisterValue.IsRefinedByList inj vs vs
  | [], _ => trivial
  | v :: vs, h =>
    ⟨RegisterValue.isRefinedBy_self_of_idOn v fun a ha => h a (by simp [RegisterValue.ptrIdsList, ha]),
     RegisterValue.isRefinedByList_self_of_idOn vs fun a ha => h a (by simp [RegisterValue.ptrIdsList, ha])⟩
end

/-- The allocation ids of what an external call observes: the objects, and those their bytes'
pointer fragments refer to. -/
def Seen.ids (s : Seen) : List AllocId :=
  s.flatMap fun (a, bs) => a :: bs.toList.flatMap MemByte.ids

theorem byteArray_isRefinedBy_self_of_idOn {inj : MemoryInjection} {bs : Array MemByte}
    (h : ∀ a ∈ bs.toList.flatMap MemByte.ids, inj.map a = some a) : ByteArrayIsRefinedBy inj bs bs := by
  refine ⟨rfl, fun i hi => MemByte.isRefinedBy_self_of_idOn fun a ha => h a ?_⟩
  simp only [List.mem_flatMap]
  refine ⟨_, ?_, ha⟩
  simp only [Array.getD, dif_pos hi]
  exact Array.getElem_mem_toList ..

theorem seen_isRefinedBy_self_of_idOn {inj : MemoryInjection} :
    ∀ {s : Seen}, MemoryInjection.IdOn inj (Seen.ids s) → SeenIsRefinedBy inj s s
  | [], _ => trivial
  | (a, bs) :: r, h =>
    ⟨h a (by simp [Seen.ids]),
     byteArray_isRefinedBy_self_of_idOn fun b hb => h b (by simp [Seen.ids, hb]),
     seen_isRefinedBy_self_of_idOn fun b hb => h b (by
       simp only [Seen.ids, List.flatMap_cons, List.mem_append]; exact Or.inr hb)⟩

/-- The allocation ids an event's values point into, and what it observes: the objects it exposes
to the environment. -/
def TraceEvent.ptrIds : TraceEvent → List AllocId
  | .volatileLoad _ _ bs | .volatileStore _ _ bs => bs.toList.flatMap MemByte.ids
  | .externalCall _ args seen => RegisterValue.ptrIdsList args ++ Seen.ids seen

theorem TraceEvent.isRefinedBy_self_of_idOn {inj : MemoryInjection} {e : TraceEvent}
    (h : MemoryInjection.IdOn inj e.ptrIds) : TraceEvent.IsRefinedBy inj e e := by
  cases e with
  | externalCall n args seen =>
    exact ⟨rfl, RegisterValue.isRefinedByList_self_of_idOn args fun a ha =>
        h a (List.mem_append_left _ ha),
      seen_isRefinedBy_self_of_idOn fun a ha => h a (List.mem_append_right _ ha)⟩
  | volatileLoad as addr bs | volatileStore as addr bs =>
    refine ⟨rfl, rfl, rfl, fun i hi => MemByte.isRefinedBy_self_of_idOn fun a ha => h a ?_⟩
    simp only [TraceEvent.ptrIds, List.mem_flatMap]
    refine ⟨_, ?_, ha⟩
    simp only [Array.getD, dif_pos hi]
    exact Array.getElem_mem_toList ..

end LeanNanoLlvm.Semantics

namespace LeanNanoLlvm.Refinement

open LeanNanoLlvm AST Semantics

/-- Refinement depends on the target only up to error messages (`Config.erase`). -/
theorem Config.IsRefinedBy.of_erase_right {callerIds : List AllocId} {cX cY cY0 : Config}
    (he : cY.erase = cY0.erase) (h : Config.IsRefinedBy callerIds cX cY0) :
    Config.IsRefinedBy callerIds cX cY := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro t hab
    rcases AbortsAfter.of_erase he hab with h1 | h1
    · exact h.1 t h1
    · simpa using (h.1 [] h1).append t
  · intro t r m hT
    exact h.2.1 t r m (Terminates.of_erase he hT)
  · intro t hd
    exact h.2.2.1 t (DivergesAfter.of_erase he hd)
  · intro T hr
    exact h.2.2.2 T (Reacts.of_erase he hr)

/-- The source's step by the interpreter (default oracle), when it is silent. The successor's
memory is well formed again (`Step.preserves_wf`), for the source's next step. -/
theorem Config.IsRefinedBy.of_exec_left {callerIds : List AllocId} {st : MachineState} {cY : Config}
    (hwf : Config.WellFormed (.running st))
    (hev : (execStep default (.running st)).1 = none)
    (h : Config.WellFormed (execStep default (.running st)).2.1 →
      Config.IsRefinedBy callerIds (execStep default (.running st)).2.1 cY) :
    Config.IsRefinedBy callerIds (.running st) cY := by
  have hs := execStep_sound (o := default) (ev := (execStep default (.running st)).1)
    (c' := (execStep default (.running st)).2.1) (o' := (execStep default (.running st)).2.2) hwf rfl
  have hwf' := Step.preserves_wf hwf hs
  rw [hev] at hs
  exact Config.IsRefinedBy.of_step_left hs (h hwf')

/-- The target's only step: choice-free, the same for every oracle. -/
theorem Config.IsRefinedBy.of_exec_right {callerIds : List AllocId} {cX : Config} {st : MachineState}
    (hcf : (Config.running st).nextChoiceFree = true)
    (hdet : ∀ o, ((execStep o (.running st)).1, (execStep o (.running st)).2.1) =
      ((execStep default (.running st)).1, (execStep default (.running st)).2.1))
    (hev : (execStep default (.running st)).1 = none)
    (h : Config.IsRefinedBy callerIds cX (execStep default (.running st)).2.1) :
    Config.IsRefinedBy callerIds cX (.running st) :=
  Config.IsRefinedBy.of_step_right_forall fun ev c' hs => by
    obtain ⟨o, hev', he⟩ := Step.exec_complete hcf hs
    obtain ⟨h1, h2⟩ := Prod.mk.inj (hdet o)
    rw [h1] at hev'
    rw [h2] at he
    exact ⟨by rw [← hev']; exact hev, Config.IsRefinedBy.of_erase_right he.symm h⟩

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

/-- The name an `alloca` gives its object. -/
def allocaObjName : InstructionId → String
  | .id rid => rid.toString
  | .void n => s!"alloca.{n}"

/-- **The same `alloca` on both sides**, in the same memory: whatever placement the target's
allocation takes, the source's may take too (`MemoryState.AllocSpec` of the same request), and an
out-of-memory or size error of the target is the source's as well. So it suffices that the
successors are related for every allocation the specification allows. -/
theorem Config.IsRefinedBy.of_alloca_both {callerIds : List AllocId} {stX stY : MachineState}
    {frameX frameY : CallFrame} {callersX callersY : List CallFrame} {iidX iidY : InstructionId}
    {restX restY : Code} {allocTy : LlvmType} {align? : Option Nat} {addrSpace : Nat}
    (hfX : stX.frames = frameX :: callersX)
    (hcX : frameX.remainingCode = (iidX, .alloca allocTy none align? addrSpace) :: restX)
    (hfY : stY.frames = frameY :: callersY)
    (hcY : frameY.remainingCode = (iidY, .alloca allocTy none align? addrSpace) :: restY)
    (hmem : stX.memory = stY.memory) (hdl : stX.dataLayout = stY.dataLayout)
    (hcfg : stX.config = stY.config)
    (hname : allocaObjName iidX = allocaObjName iidY)
    (hinit : allocaInitKind frameX.defn iidX = allocaInitKind frameY.defn iidY)
    (h : ∀ obj mem', MemoryState.AllocSpec stY.memory stY.dataLayout stY.config
        (stY.dataLayout.typeAllocSize allocTy * 1) (align?.getD (stY.dataLayout.typePrefAlign allocTy))
        (allocaObjName iidY) addrSpace (allocaInitKind frameY.defn iidY) .stack false obj mem' →
      Config.IsRefinedBy callerIds
        (finishRegInstr stX frameX callersX restX iidX
          (.ptr addrSpace (.value (MemoryState.derivePointer stY.dataLayout obj))) mem'
          (obj.allocId :: frameX.frameAllocas))
        (finishRegInstr stY frameY callersY restY iidY
          (.ptr addrSpace (.value (MemoryState.derivePointer stY.dataLayout obj))) mem'
          (obj.allocId :: frameY.frameAllocas))) :
    Config.IsRefinedBy callerIds (.running stX) (.running stY) := by
  apply Config.IsRefinedBy.of_step_right_forall
  intro ev cY' hs
  rw [Step.instr_iff hfY hcY] at hs
  cases hs with
  | @alloca_ok _ _ _ _ count m1 obj mem' hcnt hspec =>
    obtain ⟨rfl, rfl⟩ := hcnt
    have hspec' : MemoryState.AllocSpec stY.memory stY.dataLayout stY.config
        (stY.dataLayout.typeAllocSize allocTy * 1) (align?.getD (stY.dataLayout.typePrefAlign allocTy))
        (allocaObjName iidY) addrSpace (allocaInitKind frameY.defn iidY) .stack false obj mem' := hspec
    refine ⟨rfl, Config.IsRefinedBy.of_step_left ((Step.instr_iff hfX hcX).mpr ?_) (h _ _ hspec')⟩
    have hsX : MemoryState.AllocSpec stX.memory stX.dataLayout stX.config
        (stX.dataLayout.typeAllocSize allocTy * 1) (align?.getD (stX.dataLayout.typePrefAlign allocTy))
        (allocaObjName iidX) addrSpace (allocaInitKind frameX.defn iidX) .stack false obj mem' := by
      rw [hmem, hdl, hcfg, hname, hinit]; exact hspec'
    have := StepInstr.alloca_ok (st := stX) (frame := frameX) (callers := callersX) (iid := iidX)
      (rest := restX) (allocTy := allocTy) (numEl? := none) (align? := align?) (addrSpace := addrSpace)
      (count := 1) (m1 := stX.memory) ⟨rfl, rfl⟩ hsX
    rwa [hdl] at this
  | alloca_bad_size hcnt hbig =>
    obtain ⟨rfl, rfl⟩ := hcnt
    refine ⟨rfl, Config.IsRefinedBy.of_step_left (cX' := .ub "")
      ((Step.instr_iff hfX hcX).mpr ?_) Config.IsRefinedBy.of_ub_left⟩
    exact StepInstr.alloca_bad_size (count := 1) (m1 := stX.memory) (msg := "") ⟨rfl, rfl⟩
      (by rw [hdl]; exact hbig)
  | alloca_oom hcnt hoom =>
    obtain ⟨rfl, rfl⟩ := hcnt
    refine ⟨rfl, Config.IsRefinedBy.of_step_left (cX' := .resourceError .outOfMemory)
      ((Step.instr_iff hfX hcX).mpr ?_) (Config.IsRefinedBy.of_canAbort (AbortsAfter.resourceError _))⟩
    exact StepInstr.alloca_oom (count := 1) (m1 := stX.memory) ⟨rfl, rfl⟩
      (by rw [hmem, hdl, hcfg]; exact hoom)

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

/-- **A step with the same event on both sides** (an external call, a volatile access): the
source takes a step emitting `e`, the target's only step emits `e` too (up to error messages),
and `e` is refined by itself under every injection the relation allows (it carries no pointer
the injection could move). The continuations' refinement is then the whole's: every target
behaviour starts with `e`, which the source matches step for step. -/
theorem Config.IsRefinedBy.of_event_step_both {callerIds : List AllocId} {cX cX' cY' : Config}
    {stY : MachineState} {e : TraceEvent}
    (hX : Step cX (some e) cX')
    (hY : ∀ ev c', Step (.running stY) ev c' → ev = some e ∧ c'.erase = cY'.erase)
    (he : ∀ inj, MemoryInjection.IdOn inj callerIds → TraceEvent.IsRefinedBy inj e e)
    (h : Config.IsRefinedBy callerIds cX' cY') :
    Config.IsRefinedBy callerIds cX (.running stY) := by
  have liftAb : ∀ t, Config.AbortsBefore callerIds cX' t → Config.AbortsBefore callerIds cX (e :: t) := by
    rintro t ⟨trX, p, q, inj, rfl, hid, hab, hr⟩
    exact ⟨e :: trX, e :: p, q, inj, rfl, hid, by simpa using AbortsAfter.of_step hX hab,
      ⟨he inj hid, hr⟩⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro t hab
    obtain ⟨ev, c', t', hs, hab', rfl⟩ := hab.running_inv
    obtain ⟨rfl, hce⟩ := hY ev c' hs
    rcases AbortsAfter.of_erase hce hab' with h1 | h1
    · simpa using liftAb t' (h.1 t' h1)
    · simpa using (liftAb [] (h.1 [] h1)).append t'
  · intro t r m hT
    cases hT with
    | step hs hrest =>
      obtain ⟨rfl, hce⟩ := hY _ _ hs
      rcases h.2.1 _ r m (Terminates.of_erase hce hrest) with
        ⟨trX, rX, mX, inj, hid, hTX, htr, hv, hm⟩ | hab
      · left
        exact ⟨e :: trX, rX, mX, inj, hid, by simpa using StarStep.step hX hTX,
          ⟨he inj hid, htr⟩, hv, hm⟩
      · right; simpa using liftAb _ hab
  · intro t hd
    obtain ⟨ev, c', t', hs, hd', rfl⟩ := hd.running_inv
    obtain ⟨rfl, hce⟩ := hY ev c' hs
    rcases h.2.2.1 t' (DivergesAfter.of_erase hce hd') with ⟨trX, inj, hid, hdX, htr⟩ | hab
    · left
      exact ⟨e :: trX, inj, hid, by simpa using DivergesAfter.of_step hX hdX, ⟨he inj hid, htr⟩⟩
    · right; simpa using liftAb t' hab
  · intro T hr
    obtain ⟨ev, c', hs, hcase⟩ := hr.step_inv
    obtain ⟨rfl, hce⟩ := hY ev c' hs
    rcases hcase with ⟨h0, _⟩ | ⟨hT0, hr'⟩
    · cases h0
    · have hT0' : T 0 = e := (Option.some.inj hT0).symm
      rcases h.2.2.2 _ (Reacts.of_erase hce hr') with ⟨TX, hrX, hst⟩ | ⟨n, hab⟩
      · left
        refine ⟨streamCons e TX, Reacts.of_step_event hX hrX, ?_⟩
        intro n
        cases n with
        | zero => exact ⟨.id, MemoryInjection.id_idOn _, trivial⟩
        | succ n =>
          obtain ⟨inj, hid, htr⟩ := hst n
          refine ⟨inj, hid, ?_⟩
          rw [streamTake_succ, streamTake_succ, hT0']
          exact ⟨he inj hid, htr⟩
      · right
        refine ⟨n + 1, ?_⟩
        rw [streamTake_succ, hT0']
        exact liftAb _ hab

/-! ### Growing the caller's objects

The relation over more caller objects (`ids'`) implies it over fewer: the injections it gives are
the identity on more objects and it compares more of the final memory. -/

theorem MemoryInjection.IdOn.mono_ids {inj : MemoryInjection} {ids ids' : List AllocId}
    (h : inj.IdOn ids') (hsub : ∀ a ∈ ids, a ∈ ids') : inj.IdOn ids :=
  fun a ha => h a (hsub a ha)

theorem MemoryState.IsRefinedBy.mono_ids {inj : MemoryInjection} {ids ids' : List AllocId}
    {mX mY : MemoryState} (h : MemoryState.IsRefinedBy inj ids' mX mY)
    (hsub : ∀ a ∈ ids, a ∈ ids') : MemoryState.IsRefinedBy inj ids mX mY :=
  fun a ha => h a (hsub a ha)

theorem Config.AbortsBefore.mono_ids {ids ids' : List AllocId} {cX : Config} {t : List TraceEvent}
    (h : Config.AbortsBefore ids' cX t) (hsub : ∀ a ∈ ids, a ∈ ids') :
    Config.AbortsBefore ids cX t := by
  obtain ⟨trX, p, q, inj, he, hid, hab, hr⟩ := h
  exact ⟨trX, p, q, inj, he, MemoryInjection.IdOn.mono_ids hid hsub, hab, hr⟩

/-- The event-step rule over more caller objects: both sides make the same event `e`, which
refines itself under every injection that is the identity on `ids'` (a superset of `callerIds`),
and the rest is refined relative to `ids'`. -/
theorem Config.IsRefinedBy.of_event_step_sub {callerIds ids' : List AllocId} {cX cX' cY' : Config}
    {stY : MachineState} {e : TraceEvent}
    (hsub : ∀ a ∈ callerIds, a ∈ ids')
    (hX : Step cX (some e) cX')
    (hY : ∀ ev c', Step (.running stY) ev c' → ev = some e ∧ c'.erase = cY'.erase)
    (he : ∀ inj, MemoryInjection.IdOn inj ids' → TraceEvent.IsRefinedBy inj e e)
    (h : Config.IsRefinedBy ids' cX' cY') :
    Config.IsRefinedBy callerIds cX (.running stY) := by
  have liftAb : ∀ t, Config.AbortsBefore ids' cX' t → Config.AbortsBefore callerIds cX (e :: t) := by
    rintro t ⟨trX, p, q, inj, rfl, hid, hab, hr⟩
    exact ⟨e :: trX, e :: p, q, inj, rfl, MemoryInjection.IdOn.mono_ids hid hsub, by simpa using AbortsAfter.of_step hX hab,
      ⟨he inj hid, hr⟩⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro t hab
    obtain ⟨ev, c', t', hs, hab', rfl⟩ := hab.running_inv
    obtain ⟨rfl, hce⟩ := hY ev c' hs
    rcases AbortsAfter.of_erase hce hab' with h1 | h1
    · simpa using liftAb t' (h.1 t' h1)
    · simpa using (liftAb [] (h.1 [] h1)).append t'
  · intro t r m hT
    cases hT with
    | step hs hrest =>
      obtain ⟨rfl, hce⟩ := hY _ _ hs
      rcases h.2.1 _ r m (Terminates.of_erase hce hrest) with
        ⟨trX, rX, mX, inj, hid, hTX, htr, hv, hm⟩ | hab
      · left
        exact ⟨e :: trX, rX, mX, inj, MemoryInjection.IdOn.mono_ids hid hsub, by simpa using StarStep.step hX hTX,
          ⟨he inj hid, htr⟩, hv, MemoryState.IsRefinedBy.mono_ids hm hsub⟩
      · right; simpa using liftAb _ hab
  · intro t hd
    obtain ⟨ev, c', t', hs, hd', rfl⟩ := hd.running_inv
    obtain ⟨rfl, hce⟩ := hY ev c' hs
    rcases h.2.2.1 t' (DivergesAfter.of_erase hce hd') with ⟨trX, inj, hid, hdX, htr⟩ | hab
    · left
      exact ⟨e :: trX, inj, MemoryInjection.IdOn.mono_ids hid hsub, by simpa using DivergesAfter.of_step hX hdX,
        ⟨he inj hid, htr⟩⟩
    · right; simpa using liftAb t' hab
  · intro T hr
    obtain ⟨ev, c', hs, hcase⟩ := hr.step_inv
    obtain ⟨rfl, hce⟩ := hY ev c' hs
    rcases hcase with ⟨h0, _⟩ | ⟨hT0, hr'⟩
    · cases h0
    · have hT0' : T 0 = e := (Option.some.inj hT0).symm
      rcases h.2.2.2 _ (Reacts.of_erase hce hr') with ⟨TX, hrX, hst⟩ | ⟨n, hab⟩
      · left
        refine ⟨streamCons e TX, Reacts.of_step_event hX hrX, ?_⟩
        intro n
        cases n with
        | zero => exact ⟨.id, MemoryInjection.id_idOn _, trivial⟩
        | succ n =>
          obtain ⟨inj, hid, htr⟩ := hst n
          refine ⟨inj, MemoryInjection.IdOn.mono_ids hid hsub, ?_⟩
          rw [streamTake_succ, streamTake_succ, hT0']
          exact ⟨he inj hid, htr⟩
      · right
        refine ⟨n + 1, ?_⟩
        rw [streamTake_succ, hT0']
        exact liftAb _ hab

/-- The event-step rule for any event: after it, the objects it exposes (`e.ptrIds`) are shared
with the environment, and the rest is refined with them among the caller's objects. -/
theorem Config.IsRefinedBy.of_event_step_escape {callerIds : List AllocId} {cX cX' cY' : Config}
    {stY : MachineState} {e : TraceEvent}
    (hX : Step cX (some e) cX')
    (hY : ∀ ev c', Step (.running stY) ev c' → ev = some e ∧ c'.erase = cY'.erase)
    (h : Config.IsRefinedBy (callerIds ++ e.ptrIds) cX' cY') :
    Config.IsRefinedBy callerIds cX (.running stY) :=
  Config.IsRefinedBy.of_event_step_sub (fun a ha => List.mem_append_left _ ha) hX hY
    (fun _ hid => TraceEvent.isRefinedBy_self_of_idOn
      (MemoryInjection.IdOn.mono_ids hid fun a ha => List.mem_append_right _ ha)) h

/-- The same with both steps by the interpreter: the source's (default oracle), and the target's
only step (choice-free, the same for every oracle), emitting the same event. -/
theorem Config.IsRefinedBy.of_exec_event_both {callerIds : List AllocId} {stX stY : MachineState}
    {e : TraceEvent}
    (hwf : Config.WellFormed (.running stX))
    (hevX : (execStep default (.running stX)).1 = some e)
    (hcf : (Config.running stY).nextChoiceFree = true)
    (hdet : ∀ o, ((execStep o (.running stY)).1, (execStep o (.running stY)).2.1) =
      ((execStep default (.running stY)).1, (execStep default (.running stY)).2.1))
    (hevY : (execStep default (.running stY)).1 = some e)
    (he : ∀ inj, MemoryInjection.IdOn inj callerIds → TraceEvent.IsRefinedBy inj e e)
    (h : Config.WellFormed (execStep default (.running stX)).2.1 →
      Config.IsRefinedBy callerIds (execStep default (.running stX)).2.1
      (execStep default (.running stY)).2.1) :
    Config.IsRefinedBy callerIds (.running stX) (.running stY) := by
  have hs := execStep_sound (o := default) (ev := (execStep default (.running stX)).1)
    (c' := (execStep default (.running stX)).2.1) (o' := (execStep default (.running stX)).2.2) hwf rfl
  have hwf' := Step.preserves_wf hwf hs
  rw [hevX] at hs
  refine Config.IsRefinedBy.of_event_step_both hs (fun ev c' hsY => ?_) he (h hwf')
  obtain ⟨o, hev', hce⟩ := Step.exec_complete hcf hsY
  obtain ⟨h1, h2⟩ := Prod.mk.inj (hdet o)
  rw [h1] at hev'
  rw [h2] at hce
  exact ⟨by rw [← hev']; exact hevY, hce.symm⟩

/-- `of_exec_event_both` for an event without pointers. -/
theorem Config.IsRefinedBy.of_exec_event_both_ptrFree {callerIds : List AllocId}
    {stX stY : MachineState} {e : TraceEvent}
    (hwf : Config.WellFormed (.running stX))
    (hevX : (execStep default (.running stX)).1 = some e)
    (hcf : (Config.running stY).nextChoiceFree = true)
    (hdet : ∀ o, ((execStep o (.running stY)).1, (execStep o (.running stY)).2.1) =
      ((execStep default (.running stY)).1, (execStep default (.running stY)).2.1))
    (hevY : (execStep default (.running stY)).1 = some e)
    (hpf : e.ptrFree = true)
    (h : Config.WellFormed (execStep default (.running stX)).2.1 →
      Config.IsRefinedBy callerIds (execStep default (.running stX)).2.1
      (execStep default (.running stY)).2.1) :
    Config.IsRefinedBy callerIds (.running stX) (.running stY) :=
  Config.IsRefinedBy.of_exec_event_both hwf hevX hcf hdet hevY
    (fun inj _ => TraceEvent.isRefinedBy_self_of_ptrFree hpf inj) h

/-- `of_exec_event_both` for any event: the rest is refined with the objects the event exposes
among the caller's (`of_event_step_escape`). -/
theorem Config.IsRefinedBy.of_exec_event_both_escape {callerIds : List AllocId}
    {stX stY : MachineState} {e : TraceEvent}
    (hwf : Config.WellFormed (.running stX))
    (hevX : (execStep default (.running stX)).1 = some e)
    (hcf : (Config.running stY).nextChoiceFree = true)
    (hdet : ∀ o, ((execStep o (.running stY)).1, (execStep o (.running stY)).2.1) =
      ((execStep default (.running stY)).1, (execStep default (.running stY)).2.1))
    (hevY : (execStep default (.running stY)).1 = some e)
    (h : Config.WellFormed (execStep default (.running stX)).2.1 →
      Config.IsRefinedBy (callerIds ++ e.ptrIds) (execStep default (.running stX)).2.1
      (execStep default (.running stY)).2.1) :
    Config.IsRefinedBy callerIds (.running stX) (.running stY) := by
  have hs := execStep_sound (o := default) (ev := (execStep default (.running stX)).1)
    (c' := (execStep default (.running stX)).2.1) (o' := (execStep default (.running stX)).2.2) hwf rfl
  have hwf' := Step.preserves_wf hwf hs
  rw [hevX] at hs
  refine Config.IsRefinedBy.of_event_step_escape hs (fun ev c' hsY => ?_) (h hwf')
  obtain ⟨o, hev', hce⟩ := Step.exec_complete hcf hsY
  obtain ⟨h1, h2⟩ := Prod.mk.inj (hdet o)
  rw [h1] at hev'
  rw [h2] at hce
  exact ⟨by rw [← hev']; exact hevY, hce.symm⟩

/-- **A step with refined events**: the source emits `eX`, the target's only step emits `eY`, and
`eX` is refined by `eY` under every injection the relation allows (a frozen value passed where the
source passes `poison`, ...). -/
theorem Config.IsRefinedBy.of_event_step_refined {callerIds ids' : List AllocId} {cX cX' cY' : Config}
    {stY : MachineState} {eX eY : TraceEvent}
    (hsub : ∀ a ∈ callerIds, a ∈ ids')
    (hX : Step cX (some eX) cX')
    (hY : ∀ ev c', Step (.running stY) ev c' → ev = some eY ∧ c'.erase = cY'.erase)
    (he : ∀ inj, MemoryInjection.IdOn inj ids' → TraceEvent.IsRefinedBy inj eX eY)
    (h : Config.IsRefinedBy ids' cX' cY') :
    Config.IsRefinedBy callerIds cX (.running stY) := by
  have liftAb : ∀ t, Config.AbortsBefore ids' cX' t → Config.AbortsBefore callerIds cX (eY :: t) := by
    rintro t ⟨trX, p, q, inj, rfl, hid, hab, hr⟩
    exact ⟨eX :: trX, eY :: p, q, inj, rfl, MemoryInjection.IdOn.mono_ids hid hsub, by simpa using AbortsAfter.of_step hX hab,
      ⟨he inj hid, hr⟩⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro t hab
    obtain ⟨ev, c', t', hs, hab', rfl⟩ := hab.running_inv
    obtain ⟨rfl, hce⟩ := hY ev c' hs
    rcases AbortsAfter.of_erase hce hab' with h1 | h1
    · simpa using liftAb t' (h.1 t' h1)
    · simpa using (liftAb [] (h.1 [] h1)).append t'
  · intro t r m hT
    cases hT with
    | step hs hrest =>
      obtain ⟨rfl, hce⟩ := hY _ _ hs
      rcases h.2.1 _ r m (Terminates.of_erase hce hrest) with
        ⟨trX, rX, mX, inj, hid, hTX, htr, hv, hm⟩ | hab
      · left
        exact ⟨eX :: trX, rX, mX, inj, MemoryInjection.IdOn.mono_ids hid hsub, by simpa using StarStep.step hX hTX,
          ⟨he inj hid, htr⟩, hv, MemoryState.IsRefinedBy.mono_ids hm hsub⟩
      · right; simpa using liftAb _ hab
  · intro t hd
    obtain ⟨ev, c', t', hs, hd', rfl⟩ := hd.running_inv
    obtain ⟨rfl, hce⟩ := hY ev c' hs
    rcases h.2.2.1 t' (DivergesAfter.of_erase hce hd') with ⟨trX, inj, hid, hdX, htr⟩ | hab
    · left
      exact ⟨eX :: trX, inj, MemoryInjection.IdOn.mono_ids hid hsub, by simpa using DivergesAfter.of_step hX hdX,
        ⟨he inj hid, htr⟩⟩
    · right; simpa using liftAb t' hab
  · intro T hr
    obtain ⟨ev, c', hs, hcase⟩ := hr.step_inv
    obtain ⟨rfl, hce⟩ := hY ev c' hs
    rcases hcase with ⟨h0, _⟩ | ⟨hT0, hr'⟩
    · cases h0
    · have hT0' : T 0 = eY := (Option.some.inj hT0).symm
      rcases h.2.2.2 _ (Reacts.of_erase hce hr') with ⟨TX, hrX, hst⟩ | ⟨n, hab⟩
      · left
        refine ⟨streamCons eX TX, Reacts.of_step_event hX hrX, ?_⟩
        intro n
        cases n with
        | zero => exact ⟨.id, MemoryInjection.id_idOn _, trivial⟩
        | succ n =>
          obtain ⟨inj, hid, htr⟩ := hst n
          refine ⟨inj, MemoryInjection.IdOn.mono_ids hid hsub, ?_⟩
          rw [streamTake_succ, streamTake_succ, hT0']
          exact ⟨he inj hid, htr⟩
      · right
        refine ⟨n + 1, ?_⟩
        rw [streamTake_succ, hT0']
        exact liftAb _ hab

/-- The same with both steps by the interpreter (the source's under the default oracle; the
target's only step, choice-free): the events may differ, the source's refined by the target's,
and the objects the source's event exposes join the caller's for the rest. -/
theorem Config.IsRefinedBy.of_exec_event_refined {callerIds : List AllocId}
    {stX stY : MachineState} {eX eY : TraceEvent}
    (hwf : Config.WellFormed (.running stX))
    (hevX : (execStep default (.running stX)).1 = some eX)
    (hcf : (Config.running stY).nextChoiceFree = true)
    (hdet : ∀ o, ((execStep o (.running stY)).1, (execStep o (.running stY)).2.1) =
      ((execStep default (.running stY)).1, (execStep default (.running stY)).2.1))
    (hevY : (execStep default (.running stY)).1 = some eY)
    (he : ∀ inj, MemoryInjection.IdOn inj (callerIds ++ eX.ptrIds) → TraceEvent.IsRefinedBy inj eX eY)
    (h : Config.WellFormed (execStep default (.running stX)).2.1 →
      Config.IsRefinedBy (callerIds ++ eX.ptrIds) (execStep default (.running stX)).2.1
      (execStep default (.running stY)).2.1) :
    Config.IsRefinedBy callerIds (.running stX) (.running stY) := by
  have hs := execStep_sound (o := default) (ev := (execStep default (.running stX)).1)
    (c' := (execStep default (.running stX)).2.1) (o' := (execStep default (.running stX)).2.2) hwf rfl
  have hwf' := Step.preserves_wf hwf hs
  rw [hevX] at hs
  refine Config.IsRefinedBy.of_event_step_refined (fun a ha => List.mem_append_left _ ha) hs
    (fun ev c' hsY => ?_) he (h hwf')
  obtain ⟨o, hev', hce⟩ := Step.exec_complete hcf hsY
  obtain ⟨h1, h2⟩ := Prod.mk.inj (hdet o)
  rw [h1] at hev'
  rw [h2] at hce
  exact ⟨by rw [← hev']; exact hevY, hce.symm⟩

/-- **The same `load` on both sides**, in the same memory and context: every outcome of the
target's load (a value, UB, an error) is the source's too, provided the source's pointer operand
evaluates to whatever the target's does (`hptr`; the memory read is the one that evaluation
leaves). It suffices that the successors are related for
every value both may read. -/
theorem Config.IsRefinedBy.of_load_both {callerIds : List AllocId} {stX stY : MachineState}
    {frameX frameY : CallFrame} {callersX callersY : List CallFrame} {iidX iidY : InstructionId}
    {restX restY : Code} {ty ptrTy : LlvmType} {ptrExpX ptrExpY : Exp} {align? : Option Nat}
    {noundef : Bool} {md : List ValueAttr}
    (hfX : stX.frames = frameX :: callersX)
    (hcX : frameX.remainingCode = (iidX, .load ty ptrTy ptrExpX align? false noundef md) :: restX)
    (hfY : stY.frames = frameY :: callersY)
    (hcY : frameY.remainingCode = (iidY, .load ty ptrTy ptrExpY align? false noundef md) :: restY)
    (hdl : stX.dataLayout = stY.dataLayout)
    (hcfg : stX.config = stY.config)
    (hptr : ∀ r, EvalExp stY.dataLayout stY.config frameY.registers stY.memory ptrTy ptrExpY r →
      EvalExp stX.dataLayout stX.config frameX.registers stX.memory ptrTy ptrExpX r)
    (h : ∀ (val : RegisterValue) (m1 : MemoryState) (p : Provenance) (mo : MemoryObject), Config.IsRefinedBy callerIds
        (finishRegInstr stX frameX callersX restX iidX val (m1.bindWildcard p mo.allocId))
        (finishRegInstr stY frameY callersY restY iidY val (m1.bindWildcard p mo.allocId))) :
    Config.IsRefinedBy callerIds (.running stX) (.running stY) := by
  apply Config.IsRefinedBy.of_step_right_forall
  intro ev cY' hs
  rw [Step.instr_iff hfY hcY] at hs
  have stepX : ∀ {c}, StepInstr stX frameX callersX iidX restX
      (.load ty ptrTy ptrExpX align? false noundef md) none c → Step (.running stX) none c :=
    fun hX => (Step.instr_iff hfX hcX).mpr hX
  cases hs with
  | load_ok he hv hb hc =>
    refine ⟨rfl, Config.IsRefinedBy.of_step_left (stepX ?_) (h _ _ _ _)⟩
    exact StepInstr.load_ok (hptr _ he) (by rw [hdl, hcfg] at *; exact hv)
      (by rw [hdl, hcfg]; exact hb) (by rw [hdl]; exact hc)
  | load_md_err he hv hb hc =>
    exact ⟨rfl, Config.IsRefinedBy.of_step_left
      (stepX (StepInstr.load_md_err (hptr _ he) (by rw [hdl, hcfg] at *; exact hv)
        (by rw [hdl, hcfg]; exact hb) (by rw [hdl]; exact hc)))
      (Config.IsRefinedBy.refl _ _)⟩
  | load_ptr_err he =>
    exact ⟨rfl, Config.IsRefinedBy.of_step_left (stepX (StepInstr.load_ptr_err (hptr _ he)))
      (Config.IsRefinedBy.refl _ _)⟩
  | @load_ptr_poison _ _ _ _ _ _ _ _ _ msg he =>
    exact ⟨rfl, Config.IsRefinedBy.of_step_left (cX' := .ub msg)
      (stepX (StepInstr.load_ptr_poison (msg := msg) (hptr _ he))) (Config.IsRefinedBy.refl _ _)⟩
  | @load_ptr_nonptr _ _ _ _ _ _ _ _ _ msg he hne =>
    exact ⟨rfl, Config.IsRefinedBy.of_step_left (cX' := .staticError msg)
      (stepX (StepInstr.load_ptr_nonptr (msg := msg) (hptr _ he) hne)) (Config.IsRefinedBy.refl _ _)⟩
  | load_mem_err he hv =>
    exact ⟨rfl, Config.IsRefinedBy.of_step_left
      (stepX (StepInstr.load_mem_err (hptr _ he) (by rw [hdl, hcfg] at *; exact hv)))
      (Config.IsRefinedBy.refl _ _)⟩


/-- A `load` whose pointer operand (a leaf) evaluates to an error steps only to that error. -/
theorem Config.IsRefinedBy.of_load_leaf_err_right {callerIds : List AllocId} {cX : Config}
    {stY : MachineState} {frameY : CallFrame} {callersY : List CallFrame} {iidY : InstructionId}
    {restY : Code} {ty ptrTy : LlvmType} {ptrExp : Exp} {align? : Option Nat} {isVol noundef : Bool}
    {md : List ValueAttr} {err : ExecError}
    (hfY : stY.frames = frameY :: callersY)
    (hcY : frameY.remainingCode = (iidY, .load ty ptrTy ptrExp align? isVol noundef md) :: restY)
    (hleaf : evalPureLeafExp? stY.dataLayout stY.config frameY.registers stY.memory ptrTy ptrExp =
      some (.error err))
    (h : Config.IsRefinedBy callerIds cX (Config.ofError err)) :
    Config.IsRefinedBy callerIds cX (.running stY) := by
  apply Config.IsRefinedBy.of_step_right_forall
  intro ev cY' hs
  rw [Step.instr_iff hfY hcY] at hs
  have hE : ∀ r, EvalExp stY.dataLayout stY.config frameY.registers stY.memory ptrTy ptrExp r →
      r = .error err := fun r hr => by
    cases hr with
    | leaf_ok h' => rw [hleaf] at h'; cases h'
    | leaf_err h' => rw [hleaf] at h'; cases h'; rfl
    | _ => simp_all [evalPureLeafExp?]
  cases hs with
  | load_ok he => cases hE _ he
  | load_md_err he => cases hE _ he
  | load_ptr_err he => cases hE _ he; exact ⟨rfl, h⟩
  | load_ptr_poison he => cases hE _ he
  | load_ptr_nonptr he => cases hE _ he
  | load_mem_err he => cases hE _ he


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

/-- An empty list of operands evaluates to `[]`. -/
theorem EvalExpList.nil_eq {dl : DataLayout} {cfg : SemanticsConfig}
    {regs : AssocMap Identifier RegisterValue} {mem : MemoryState} :
    ∀ r, EvalExpList dl cfg regs mem [] r → r = .ok ([], mem) := by
  intro r hr; cases hr; rfl

/-- A list of operands headed by a leaf evaluates to the leaf's value before the rest's. -/
theorem EvalExpList.cons_leaf_eq {dl : DataLayout} {cfg : SemanticsConfig}
    {regs : AssocMap Identifier RegisterValue} {mem : MemoryState} {t : LlvmType} {e : Exp}
    {rest : List (LlvmType × Exp)} {v : RegisterValue} {vs : List RegisterValue}
    (h : evalPureLeafExp? dl cfg regs mem t e = some (.ok v))
    (ht : ∀ r, EvalExpList dl cfg regs mem rest r → r = .ok (vs, mem)) :
    ∀ r, EvalExpList dl cfg regs mem ((t, e) :: rest) r → r = .ok (v :: vs, mem) := by
  intro r hr
  have hE := fun r hr => (EvalExp.leaf_iff h r).mp hr
  cases hr with
  | cons_ok he hl => cases hE _ he; cases ht _ hl; rfl
  | cons_head_err he => cases hE _ he
  | cons_tail_err he hl => cases hE _ he; cases ht _ hl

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

/-! ### Accesses through address 0

No object of a well-formed memory contains address 0 (`MemoryState.verifyMemAccess_addr_zero`),
so a store through a pointer to address 0 aborts, whatever the memory and the provenance. -/

theorem AbortsAfter.store_addr_zero {st : MachineState} {frame : CallFrame} {callers : List CallFrame}
    {iid : InstructionId} {rest : Code} {valTy ptrTy : LlvmType} {valExp ptrExp : Exp}
    {align? : Option Nat} {isVol : Bool} {val : RegisterValue} {as : Nat} {p : Pointer}
    (hwf : st.memory.WellFormed)
    (hf : st.frames = frame :: callers)
    (hc : frame.remainingCode = (iid, .store valTy valExp ptrTy ptrExp align? isVol) :: rest)
    (hv : evalPureLeafExp? st.dataLayout st.config frame.registers st.memory valTy valExp = some (.ok val))
    (hp : evalPureLeafExp? st.dataLayout st.config frame.registers st.memory ptrTy ptrExp =
      some (.ok (.ptr as (.value p))))
    (h0 : p.addr.toNat = 0) :
    AbortsAfter (.running st) [] := by
  obtain ⟨msg, hm⟩ := MemoryState.verifyMemAccess_addr_zero hwf h0
    (st.dataLayout.typeStoreSize valTy) (align?.getD (st.dataLayout.typeABIAlign valTy)) true
  exact Or.inl ⟨msg, StarStep.step (Step.instr hf hc
    (StepInstr.store_mem_err (EvalExp.leaf_ok hv) (EvalExp.leaf_ok hp) hm)) (StarStep.refl _)⟩

end LeanNanoLlvm.Refinement
