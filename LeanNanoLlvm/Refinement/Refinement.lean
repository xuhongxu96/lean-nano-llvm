/-
Adapted in part from Lean-MLIR.
See LICENSE and NOTICE in this repository for licensing and attribution details.

https://github.com/opencompl/lean-mlir
-/

import LeanNanoLlvm.Tactic.Simp
import LeanNanoLlvm.AST.AST
import LeanNanoLlvm.Semantics.StepLemmas
import LeanNanoLlvm.Semantics.Behaviours
import LeanNanoLlvm.Semantics.Wellformed
import LeanNanoLlvm.Refinement.Trace

class HRefinement (α β : Type) where
  /-- Heterogeneous refinement relation (`x ⊒ y` means source `x` is refined by target `y`). -/
  IsRefinedBy : α → β → Prop

@[inherit_doc] infix:50 " ⊒ " => HRefinement.IsRefinedBy

class Refinement (α : Type) where
  IsRefinedBy : α → α → Prop

instance instHRefinementOfRefinement [Refinement α] : HRefinement α α where
  IsRefinedBy := Refinement.IsRefinedBy

@[simp_llvm]
def Refinement.ofHRefinement (inst : HRefinement α α) : Refinement α where
  IsRefinedBy x y := x ⊒ y

section OfEq

def Refinement.ofEq : Refinement α where
  IsRefinedBy := Eq

instance (priority := low) :
    Std.Refl (HRefinement.IsRefinedBy (self := @instHRefinementOfRefinement α .ofEq)) where
  refl _ := rfl

instance (priority := low) :
    Trans (HRefinement.IsRefinedBy (self := @instHRefinementOfRefinement α .ofEq))
          (HRefinement.IsRefinedBy (self := @instHRefinementOfRefinement α .ofEq))
          (HRefinement.IsRefinedBy (self := @instHRefinementOfRefinement α .ofEq)) where
  trans := Eq.trans

instance (priority := low) [DecidableEq α] :
    Decidable (HRefinement.IsRefinedBy (self := @instHRefinementOfRefinement α .ofEq) x y) :=
  decidable_of_iff (x = y) (by rfl)

end OfEq

/-! ### Id Refinement -/
namespace Id
variable {α β} [inst : HRefinement α β]

instance instRefinement : HRefinement (Id α) (Id β) := inst

@[simp_llvm]
theorem pure_isRefinedBy_pure (x : α) (y : β) :
    (pure x : Id _) ⊒ (pure y : Id _) ↔ x ⊒ y := by rfl

end Id

namespace LeanNanoLlvm.Refinement

open LeanNanoLlvm
open Semantics

/-- Two function definitions have identical LLVM function types. -/
def Definition.SignatureCompatible (x y : AST.Definition) : Prop :=
  x.prototype.type = y.prototype.type

@[simp_wellform]
theorem definition_signatureCompatible_iff (x y : AST.Definition) :
    Definition.SignatureCompatible x y ↔ x.prototype.type = y.prototype.type := by
  rfl

theorem argValuesWellFormed_of_signatureCompatible {x y : AST.Definition} {v : Nat}
    {args : List RegisterValue}
    (hsig : Definition.SignatureCompatible x y)
    (hargs : Semantics.Definition.ArgValuesWellFormed v x args) :
    Semantics.Definition.ArgValuesWellFormed v y args := by
  unfold Semantics.Definition.ArgValuesWellFormed at hargs ⊢
  rw [← hsig]
  exact hargs

/-! ### Small-Step Behavioral Helpers for Refinement Proofs -/

@[simp, simp_step]
theorem terminates_halted_iff (v ret : RegisterValue) (m mem : MemoryState)
    (tr : List TraceEvent) :
    Terminates (.halted v m) tr ret mem ↔ tr = [] ∧ ret = v ∧ mem = m := by
  constructor
  · intro h
    cases h with
    | refl => exact ⟨rfl, rfl, rfl⟩
    | step hs _ => cases hs
  · rintro ⟨rfl, rfl, rfl⟩
    exact StarStep.refl _

theorem terminates_of_det_step {st : MachineState} {ev0 : Option TraceEvent} {c1 : Config}
    (hdet : ∀ ev c', Step (.running st) ev c' ↔ ev = ev0 ∧ c' = c1)
    {tr : List TraceEvent} {ret : RegisterValue} {mem : MemoryState} :
    Terminates (.running st) tr ret mem ↔
      ∃ tr', tr = ev0.toList ++ tr' ∧ Terminates c1 tr' ret mem :=
  StarStep.of_det_step hdet

theorem terminates_of_det_step_none {st : MachineState} {c1 : Config}
    (hdet : ∀ ev c', Step (.running st) ev c' ↔ ev = none ∧ c' = c1)
    {tr : List TraceEvent} {ret : RegisterValue} {mem : MemoryState} :
    Terminates (.running st) tr ret mem ↔ Terminates c1 tr ret mem := by
  rw [terminates_of_det_step hdet]
  simp

/-- A running state that deterministically steps silently to `.halted v m` cannot abort or diverge,
    and uniquely terminates with `(tr = [], ret = v, mem = m)`. -/
theorem det_step_to_halted {st : MachineState} {v : RegisterValue} {m : MemoryState}
    (hdet : ∀ ev c', Step (.running st) ev c' ↔ ev = none ∧ c' = .halted v m) :
    ¬ CanAbort (.running st) ∧
    ¬ Diverges (.running st) ∧
    (∀ tr r mem, Terminates (.running st) tr r mem → tr = [] ∧ r = v ∧ mem = m) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [CanAbort.of_det_step hdet]; exact not_canAbort_halted
  · rw [Diverges.of_det_step hdet]; exact not_diverges_halted
  · intro tr r mem ht
    rw [terminates_of_det_step_none hdet, terminates_halted_iff] at ht
    exact ht

/-- Chain a deterministic silent step onto a deterministic-termination summary. -/
theorem det_step_chain {st : MachineState} {c1 : Config}
    (hdet : ∀ ev c', Step (.running st) ev c' ↔ ev = none ∧ c' = c1)
    {v : RegisterValue} {m : MemoryState}
    (h1 : ¬ CanAbort c1 ∧ ¬ Diverges c1 ∧
      ∀ tr r mem, Terminates c1 tr r mem → tr = [] ∧ r = v ∧ mem = m) :
    ¬ CanAbort (.running st) ∧
    ¬ Diverges (.running st) ∧
    (∀ tr r mem, Terminates (.running st) tr r mem → tr = [] ∧ r = v ∧ mem = m) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [CanAbort.of_det_step hdet]; exact h1.1
  · rw [Diverges.of_det_step hdet]; exact h1.2.1
  · intro tr r mem ht
    rw [terminates_of_det_step_none hdet] at ht
    exact h1.2.2 tr r mem ht

/-! ### Configuration-Level Behavioral Refinement -/

/-- `cX` aborts after events that refine the first events of `trY` (under an injection that is the
identity on `callerIds`): every target behaviour that starts with `trY` then refines `cX`, since
behaviour after the source's UB is unconstrained, but the events before it are observable. -/
def Config.AbortsBefore (callerIds : List AllocId) (cX : Config) (trY : List TraceEvent) : Prop :=
  ∃ trX p q inj, trY = p ++ q ∧ MemoryInjection.IdOn inj callerIds ∧ AbortsAfter cX trX ∧
    Trace.IsRefinedBy inj trX p

/-- A stream of source events refines a stream of target events: every finite prefix does, under
an injection that is the identity on `callerIds` (the injection may grow along the run). -/
def Stream.IsRefinedBy (callerIds : List AllocId) (TX TY : Nat → TraceEvent) : Prop :=
  ∀ n, ∃ inj, MemoryInjection.IdOn inj callerIds ∧ Trace.IsRefinedBy inj (streamTake TX n) (streamTake TY n)

/--
Configuration-level small-step behavioral refinement (`cX` is refined by `cY` relative to
caller-owned allocations `callerIds`). Every behaviour of the target is one of the source's, up to
refinement, or follows an abort of the source after a refinement of a prefix of its events
(`Config.AbortsBefore`; behaviour after UB is unconstrained, the events before it are observable):
* a target that aborts after events `trY`;
* a target that terminates: the source terminates with refined events, value and memory;
* a target that emits `trY` and then runs forever silently: the source emits a refinement of `trY`
  and then runs forever silently;
* a target that runs forever emitting the infinite stream `T`: the source does, with a refinement
  of `T`, or aborts after a refinement of one of its finite prefixes.

So a source that makes an external call and then has UB is not refined by a target that skips the
call, and diverging runs are compared by their events.
-/
def Config.IsRefinedBy (callerIds : List AllocId) (cX cY : Config) : Prop :=
  (∀ trY, AbortsAfter cY trY → Config.AbortsBefore callerIds cX trY) ∧
  (∀ trY retY memY,
    Terminates cY trY retY memY →
    (∃ trX retX memX inj,
      inj.IdOn callerIds ∧
      Terminates cX trX retX memX ∧
      Trace.IsRefinedBy inj trX trY ∧
      RegisterValue.IsRefinedBy inj retX retY ∧
      MemoryState.IsRefinedBy inj callerIds memX memY) ∨
    Config.AbortsBefore callerIds cX trY) ∧
  (∀ trY, DivergesAfter cY trY →
    (∃ trX inj, inj.IdOn callerIds ∧ DivergesAfter cX trX ∧ Trace.IsRefinedBy inj trX trY) ∨
    Config.AbortsBefore callerIds cX trY) ∧
  (∀ T, Reacts cY T →
    (∃ TX, Reacts cX TX ∧ Stream.IsRefinedBy callerIds TX T) ∨
    ∃ n, Config.AbortsBefore callerIds cX (streamTake T n))

/-! #### Aborts before a prefix -/

theorem Config.AbortsBefore.of_silent {callerIds : List AllocId} {cX : Config} {t : List TraceEvent}
    (h : AbortsAfter cX []) : Config.AbortsBefore callerIds cX t :=
  ⟨[], [], t, .id, rfl, MemoryInjection.id_idOn _, h, trivial⟩

theorem Config.AbortsBefore.canAbort {callerIds : List AllocId} {cX : Config} {t : List TraceEvent}
    (h : Config.AbortsBefore callerIds cX t) : CanAbort cX := by
  obtain ⟨_, _, _, _, _, _, hab, _⟩ := h
  exact hab.canAbort

/-- Against a source that cannot abort, a refinement matches every termination of the target. -/
theorem Config.IsRefinedBy.term_of_noAbort {callerIds : List AllocId} {cX cY : Config}
    (hab : ¬ CanAbort cX) (h : Config.IsRefinedBy callerIds cX cY)
    {trY : List TraceEvent} {vY : RegisterValue} {mY : MemoryState} (hT : Terminates cY trY vY mY) :
    ∃ trX retX memX inj, inj.IdOn callerIds ∧ Terminates cX trX retX memX ∧
      Trace.IsRefinedBy inj trX trY ∧ RegisterValue.IsRefinedBy inj retX vY ∧
      MemoryState.IsRefinedBy inj callerIds memX mY :=
  (h.2.1 trY vY mY hT).resolve_right (fun h' => hab (Config.AbortsBefore.canAbort h'))

/-- A source that cannot abort is refined only by targets that cannot abort. -/
theorem Config.IsRefinedBy.noAbort_right {callerIds : List AllocId} {cX cY : Config}
    (hab : ¬ CanAbort cX) (h : Config.IsRefinedBy callerIds cX cY) : ¬ CanAbort cY := by
  intro hY
  obtain ⟨t, ht⟩ := hY.exists_abortsAfter
  exact hab (Config.AbortsBefore.canAbort (h.1 t ht))



theorem Config.AbortsBefore.append {callerIds : List AllocId} {cX : Config} {t : List TraceEvent}
    (u : List TraceEvent) (h : Config.AbortsBefore callerIds cX t) :
    Config.AbortsBefore callerIds cX (t ++ u) := by
  obtain ⟨trX, p, q, inj, rfl, hid, hab, hr⟩ := h
  exact ⟨trX, p, q ++ u, inj, by simp, hid, hab, hr⟩

/-- An abort before a prefix of `tY` is one before a prefix of any refinement of `tY`. -/
theorem Config.AbortsBefore.mono {callerIds : List AllocId} {cX : Config} {tY tZ : List TraceEvent}
    {inj : MemoryInjection} (hid : inj.IdOn callerIds) (hr : Trace.IsRefinedBy inj tY tZ)
    (h : Config.AbortsBefore callerIds cX tY) : Config.AbortsBefore callerIds cX tZ := by
  obtain ⟨trX, p, q, i1, rfl, hid1, hab, hr1⟩ := h
  obtain ⟨c1, c2, rfl, hp, _⟩ := Trace.IsRefinedBy.split_left hr
  exact ⟨trX, c1, c2, i1.comp inj, rfl, MemoryInjection.comp_idOn hid1 hid, hab,
    Trace.IsRefinedBy.trans hr1 hp⟩

/-- Through a middle configuration whose aborts the source covers. -/
theorem Config.AbortsBefore.trans {callerIds : List AllocId} {cX cY : Config} {tZ : List TraceEvent}
    (habY : ∀ t, AbortsAfter cY t → Config.AbortsBefore callerIds cX t)
    (h : Config.AbortsBefore callerIds cY tZ) : Config.AbortsBefore callerIds cX tZ := by
  obtain ⟨tY, p, q, i2, rfl, hid2, hab, hr⟩ := h
  exact (Config.AbortsBefore.mono hid2 hr (habY tY hab)).append q

/-- A silent run of the source in front. -/
theorem Config.AbortsBefore.of_starStep {callerIds : List AllocId} {cX cX' : Config}
    {t : List TraceEvent} (hs : StarStep cX [] cX') (h : Config.AbortsBefore callerIds cX' t) :
    Config.AbortsBefore callerIds cX t := by
  obtain ⟨trX, p, q, inj, rfl, hid, hab, hr⟩ := h
  exact ⟨trX, p, q, inj, rfl, hid, by simpa using AbortsAfter.of_starStep hs hab, hr⟩

theorem Config.AbortsBefore.of_step {callerIds : List AllocId} {cX cX' : Config}
    {t : List TraceEvent} (hs : Step cX none cX') (h : Config.AbortsBefore callerIds cX' t) :
    Config.AbortsBefore callerIds cX t :=
  Config.AbortsBefore.of_starStep (StarStep.single hs) h

theorem Config.IsRefinedBy.refl (callerIds : List AllocId) (c : Config) :
    Config.IsRefinedBy callerIds c c := by
  refine ⟨fun t h => ⟨t, t, [], .id, by simp, MemoryInjection.id_idOn callerIds, h,
    Trace.IsRefinedBy.refl t⟩, ?_,
    fun t h => Or.inl ⟨t, .id, MemoryInjection.id_idOn callerIds, h, Trace.IsRefinedBy.refl t⟩,
    fun T h => Or.inl ⟨T, h, fun n => ⟨.id, MemoryInjection.id_idOn callerIds, Trace.IsRefinedBy.refl _⟩⟩⟩
  intro tr ret mem hterm
  exact Or.inl ⟨tr, ret, mem, .id,
    MemoryInjection.id_idOn callerIds,
    hterm,
    Trace.IsRefinedBy.refl tr,
    RegisterValue.IsRefinedBy.refl ret,
    MemoryState.IsRefinedBy.refl callerIds mem⟩

theorem Config.IsRefinedBy.trans {callerIds : List AllocId} {cX cY cZ : Config}
    (hxy : Config.IsRefinedBy callerIds cX cY)
    (hyz : Config.IsRefinedBy callerIds cY cZ) :
    Config.IsRefinedBy callerIds cX cZ := by
  obtain ⟨habXY, htermXY, hdivXY, hreXY⟩ := hxy
  obtain ⟨habYZ, htermYZ, hdivYZ, hreYZ⟩ := hyz
  refine ⟨fun t h => Config.AbortsBefore.trans habXY (habYZ t h), ?_, ?_, ?_⟩
  · intro trZ retZ memZ htermZ
    rcases htermYZ trZ retZ memZ htermZ with
      ⟨trY, retY, memY, inj2, hid2, htermY, htr2, hret2, hmem2⟩ | hab
    · rcases htermXY trY retY memY htermY with
        ⟨trX, retX, memX, inj1, hid1, htermX, htr1, hret1, hmem1⟩ | hab
      · exact Or.inl ⟨trX, retX, memX, MemoryInjection.comp inj1 inj2,
          MemoryInjection.comp_idOn hid1 hid2,
          htermX,
          Trace.IsRefinedBy.trans htr1 htr2,
          RegisterValue.IsRefinedBy.trans hret1 hret2,
          MemoryState.IsRefinedBy.trans hmem1 hmem2⟩
      · exact Or.inr (Config.AbortsBefore.mono hid2 htr2 hab)
    · exact Or.inr (Config.AbortsBefore.trans habXY hab)
  · intro trZ hdZ
    rcases hdivYZ trZ hdZ with ⟨trY, inj2, hid2, hdY, htr2⟩ | hab
    · rcases hdivXY trY hdY with ⟨trX, inj1, hid1, hdX, htr1⟩ | hab
      · exact Or.inl ⟨trX, inj1.comp inj2, MemoryInjection.comp_idOn hid1 hid2, hdX,
          Trace.IsRefinedBy.trans htr1 htr2⟩
      · exact Or.inr (Config.AbortsBefore.mono hid2 htr2 hab)
    · exact Or.inr (Config.AbortsBefore.trans habXY hab)
  · intro T hrZ
    rcases hreYZ T hrZ with ⟨TY, hrY, hTY⟩ | ⟨n, hab⟩
    · rcases hreXY TY hrY with ⟨TX, hrX, hTX⟩ | ⟨m, hab⟩
      · refine Or.inl ⟨TX, hrX, fun n => ?_⟩
        obtain ⟨i1, hid1, h1⟩ := hTX n
        obtain ⟨i2, hid2, h2⟩ := hTY n
        exact ⟨i1.comp i2, MemoryInjection.comp_idOn hid1 hid2, Trace.IsRefinedBy.trans h1 h2⟩
      · obtain ⟨i2, hid2, h2⟩ := hTY m
        exact Or.inr ⟨m, Config.AbortsBefore.mono hid2 h2 hab⟩
    · exact Or.inr ⟨n, Config.AbortsBefore.trans habXY hab⟩

instance (callerIds : List AllocId) :
    Trans (Config.IsRefinedBy callerIds)
          (Config.IsRefinedBy callerIds)
          (Config.IsRefinedBy callerIds) where
  trans := Config.IsRefinedBy.trans

/-- A source that aborts before emitting anything is refined by every target. -/
theorem Config.IsRefinedBy.of_canAbort {callerIds : List AllocId} {cX cY : Config}
    (h : AbortsAfter cX []) : Config.IsRefinedBy callerIds cX cY :=
  ⟨fun _ _ => Config.AbortsBefore.of_silent h,
   fun _ _ _ _ => Or.inr (Config.AbortsBefore.of_silent h),
   fun _ _ => Or.inr (Config.AbortsBefore.of_silent h),
   fun _ _ => Or.inr ⟨0, Config.AbortsBefore.of_silent h⟩⟩

/-- What refines a source configuration `cS` refines `cT` when every behaviour of `cS` is one of
`cT` (an abort may become an abort of `cT` before emitting anything). -/
theorem Config.IsRefinedBy.of_left_transfer {callerIds : List AllocId} {cS cT cY : Config}
    (hab : ∀ t, AbortsAfter cS t → AbortsAfter cT t ∨ AbortsAfter cT [])
    (hterm : ∀ t r m, Terminates cS t r m → Terminates cT t r m)
    (hdiv : ∀ t, DivergesAfter cS t → DivergesAfter cT t)
    (hre : ∀ T, Reacts cS T → Reacts cT T)
    (h : Config.IsRefinedBy callerIds cS cY) : Config.IsRefinedBy callerIds cT cY := by
  obtain ⟨hab', hterm', hdiv', hre'⟩ := h
  have hAB : ∀ t, Config.AbortsBefore callerIds cS t → Config.AbortsBefore callerIds cT t := by
    rintro t ⟨trX, p, q, inj, rfl, hid, habX, hr⟩
    rcases hab trX habX with h1 | h1
    · exact ⟨trX, p, q, inj, rfl, hid, h1, hr⟩
    · exact Config.AbortsBefore.of_silent h1
  refine ⟨fun t ht => hAB t (hab' t ht), ?_, ?_, ?_⟩
  · intro trY retY memY htY
    rcases hterm' trY retY memY htY with ⟨trX, retX, memX, inj, hid, htX, htr, hret, hmem⟩ | habX
    · exact Or.inl ⟨trX, retX, memX, inj, hid, hterm _ _ _ htX, htr, hret, hmem⟩
    · exact Or.inr (hAB _ habX)
  · intro t ht
    rcases hdiv' t ht with ⟨trX, inj, hid, hdX, htr⟩ | habX
    · exact Or.inl ⟨trX, inj, hid, hdiv _ hdX, htr⟩
    · exact Or.inr (hAB _ habX)
  · intro T hT
    rcases hre' T hT with ⟨TX, hrX, hTX⟩ | ⟨n, habX⟩
    · exact Or.inl ⟨TX, hre _ hrX, hTX⟩
    · exact Or.inr ⟨n, hAB _ habX⟩

/-- A target that cannot diverge has no infinite behaviour to match. -/
theorem Config.IsRefinedBy.of_no_diverge {callerIds : List AllocId} {cX cY : Config}
    (hno : ¬ Diverges cY)
    (hab : ∀ trY, AbortsAfter cY trY → Config.AbortsBefore callerIds cX trY)
    (hterm : ∀ trY retY memY, Terminates cY trY retY memY →
      (∃ trX retX memX inj,
        inj.IdOn callerIds ∧
        Terminates cX trX retX memX ∧
        Trace.IsRefinedBy inj trX trY ∧
        RegisterValue.IsRefinedBy inj retX retY ∧
        MemoryState.IsRefinedBy inj callerIds memX memY) ∨
      Config.AbortsBefore callerIds cX trY) :
    Config.IsRefinedBy callerIds cX cY :=
  ⟨hab, hterm, fun _ h => absurd h.diverges hno, fun _ h => absurd h.diverges hno⟩

/-- `of_no_diverge` with the obligations in the order of the relation's clauses. -/
theorem Config.IsRefinedBy.of_no_diverge' {callerIds : List AllocId} {cX cY : Config}
    (hab : ∀ trY, AbortsAfter cY trY → Config.AbortsBefore callerIds cX trY)
    (hterm : ∀ trY retY memY, Terminates cY trY retY memY →
      (∃ trX retX memX inj,
        inj.IdOn callerIds ∧
        Terminates cX trX retX memX ∧
        Trace.IsRefinedBy inj trX trY ∧
        RegisterValue.IsRefinedBy inj retX retY ∧
        MemoryState.IsRefinedBy inj callerIds memX memY) ∨
      Config.AbortsBefore callerIds cX trY)
    (hno : ¬ Diverges cY) :
    Config.IsRefinedBy callerIds cX cY :=
  Config.IsRefinedBy.of_no_diverge hno hab hterm

/-- Prove `Config.IsRefinedBy` when target `cY` deterministically halts at `(retY, memY)`
    and source `cX` can silently reach `(retX, memX)` with refined return value and memory. -/
theorem Config.IsRefinedBy.of_det_halted {callerIds : List AllocId} {cX cY : Config}
    {retX retY : RegisterValue} {memX memY : MemoryState}
    (hY : ¬ CanAbort cY ∧ ¬ Diverges cY ∧
      ∀ tr r m, Terminates cY tr r m → tr = [] ∧ r = retY ∧ m = memY)
    (hX_term : Terminates cX [] retX memX)
    (hret : RegisterValue.IsRefinedBy .id retX retY)
    (hmem : MemoryState.IsRefinedBy .id callerIds memX memY) :
    Config.IsRefinedBy callerIds cX cY := by
  refine Config.IsRefinedBy.of_no_diverge hY.2.1 (fun t h => absurd h.canAbort hY.1) ?_
  intro trY rY mY ht
  obtain ⟨rfl, rfl, rfl⟩ := hY.2.2 trY rY mY ht
  exact Or.inl ⟨[], retX, memX, .id, MemoryInjection.id_idOn _, hX_term, trivial, hret, hmem⟩

/-- Stutter any silent `StarStep` prefix on the source side. -/
theorem Config.IsRefinedBy.of_starStep_left {callerIds : List AllocId} {cX cX' cY : Config}
    (hsX : StarStep cX [] cX')
    (h : Config.IsRefinedBy callerIds cX' cY) :
    Config.IsRefinedBy callerIds cX cY := by
  obtain ⟨hab, hterm, hdiv, hre⟩ := h
  refine ⟨fun t ht => Config.AbortsBefore.of_starStep hsX (hab t ht), ?_, ?_, ?_⟩
  · intro trY retY memY htY
    rcases hterm trY retY memY htY with ⟨trX, retX, memX, inj, hid, htermX, htr, hret, hmem⟩ | hab'
    · exact Or.inl ⟨trX, retX, memX, inj, hid, by simpa using StarStep.trans hsX htermX, htr, hret, hmem⟩
    · exact Or.inr (Config.AbortsBefore.of_starStep hsX hab')
  · intro trY hdY
    rcases hdiv trY hdY with ⟨trX, inj, hid, hdX, htr⟩ | hab'
    · exact Or.inl ⟨trX, inj, hid, by simpa using DivergesAfter.of_starStep hsX hdX, htr⟩
    · exact Or.inr (Config.AbortsBefore.of_starStep hsX hab')
  · intro T hrY
    rcases hre T hrY with ⟨TX, hrX, hTX⟩ | ⟨n, hab'⟩
    · exact Or.inl ⟨TX, Reacts.of_starStep_silent hsX rfl hrX, hTX⟩
    · exact Or.inr ⟨n, Config.AbortsBefore.of_starStep hsX hab'⟩

/-- Stutter a single silent source step `cX → cX'` (preserving `Config.IsRefinedBy`). -/
theorem Config.IsRefinedBy.of_step_left {callerIds : List AllocId} {cX cX' cY : Config}
    (hsX : Step cX none cX')
    (h : Config.IsRefinedBy callerIds cX' cY) :
    Config.IsRefinedBy callerIds cX cY :=
  Config.IsRefinedBy.of_starStep_left (StarStep.single hsX) h

/-- An abort of a configuration that deterministically steps silently is one of its successor. -/
theorem AbortsAfter.of_det_step {st : MachineState} {c1 : Config} {t : List TraceEvent}
    (hdet : ∀ ev c', Step (.running st) ev c' ↔ ev = none ∧ c' = c1)
    (h : AbortsAfter (.running st) t) : AbortsAfter c1 t := by
  obtain ⟨ev, c', t', hs, hab, rfl⟩ := h.running_inv
  obtain ⟨rfl, rfl⟩ := (hdet _ _).mp hs
  simpa using hab

/-- Peel a possibly nondeterministic silent target step: if every step from `.running stY`
    is silent (`ev = none`) and leads to some `cY'` refined by `cX`, then `.running stY`
    refines `cX`. -/
theorem Config.IsRefinedBy.of_step_right_forall {callerIds : List AllocId}
    {stY : MachineState} {cX : Config}
    (hinv : ∀ ev cY', Step (.running stY) ev cY' → ev = none ∧ Config.IsRefinedBy callerIds cX cY') :
    Config.IsRefinedBy callerIds cX (.running stY) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro t ht
    obtain ⟨ev, c', t', hs, hab, rfl⟩ := ht.running_inv
    obtain ⟨rfl, href⟩ := hinv _ _ hs
    simpa using href.1 t' hab
  · intro trY retY memY htY
    cases htY with
    | step hs hrest =>
      obtain ⟨rfl, href⟩ := hinv _ _ hs
      simpa using href.2.1 _ _ _ hrest
  · intro t ht
    obtain ⟨ev, c', t', hs, hd, rfl⟩ := ht.running_inv
    obtain ⟨rfl, href⟩ := hinv _ _ hs
    simpa using href.2.2.1 t' hd
  · intro T hr
    obtain ⟨ev, c', hs, hcase⟩ := hr.step_inv
    obtain ⟨rfl, href⟩ := hinv _ _ hs
    rcases hcase with ⟨_, hr'⟩ | ⟨h, _⟩
    · exact href.2.2.2 T hr'
    · cases h

/-- Peel a deterministic silent step on the target side. -/
theorem Config.IsRefinedBy.of_det_step_right {callerIds : List AllocId}
    {stY : MachineState} {cX cY' : Config}
    (hdetY : ∀ ev c', Step (.running stY) ev c' ↔ ev = none ∧ c' = cY')
    (h : Config.IsRefinedBy callerIds cX cY') :
    Config.IsRefinedBy callerIds cX (.running stY) :=
  Config.IsRefinedBy.of_step_right_forall fun ev c' hs => by
    obtain ⟨rfl, rfl⟩ := (hdetY ev c').mp hs
    exact ⟨rfl, h⟩

/-- Lock-step deterministic silent transition on both source and target. -/
theorem Config.IsRefinedBy.of_det_step_both {callerIds : List AllocId}
    {stX stY : MachineState} {cX' cY' : Config}
    (hsX : Step (.running stX) none cX')
    (hdetY : ∀ ev c', Step (.running stY) ev c' ↔ ev = none ∧ c' = cY')
    (h : Config.IsRefinedBy callerIds cX' cY') :
    Config.IsRefinedBy callerIds (.running stX) (.running stY) :=
  Config.IsRefinedBy.of_step_left hsX (Config.IsRefinedBy.of_det_step_right hdetY h)

/-- An immediately-UB source configuration is refined by any target configuration. -/
theorem Config.IsRefinedBy.of_ub_left {callerIds : List AllocId} {msg : String} {cY : Config} :
    Config.IsRefinedBy callerIds (.ub msg) cY :=
  Config.IsRefinedBy.of_canAbort (AbortsAfter.ub msg)

/-- Refinement between two halted configurations reduces directly to return value and memory refinement. -/
theorem Config.IsRefinedBy.of_halted {callerIds : List AllocId}
    {retX retY : RegisterValue} {memX memY : MemoryState}
    (hret : RegisterValue.IsRefinedBy .id retX retY)
    (hmem : MemoryState.IsRefinedBy .id callerIds memX memY) :
    Config.IsRefinedBy callerIds (.halted retX memX) (.halted retY memY) :=
  Config.IsRefinedBy.of_det_halted
    ⟨not_canAbort_halted, not_diverges_halted, fun _ _ _ ht => (terminates_halted_iff _ _ _ _ _).mp ht⟩
    (StarStep.refl _) hret hmem

/-- Refinement between two halted configurations with identical memory reduces to return value refinement. -/
theorem Config.IsRefinedBy.of_halted_same_mem {callerIds : List AllocId}
    {retX retY : RegisterValue} {mem : MemoryState}
    (hret : RegisterValue.IsRefinedBy .id retX retY) :
    Config.IsRefinedBy callerIds (.halted retX mem) (.halted retY mem) :=
  Config.IsRefinedBy.of_halted hret (MemoryState.IsRefinedBy.refl callerIds mem)

/-- Memory refinement looks at the objects only (not the exposed provenances, ...). -/
theorem MemoryState.IsRefinedBy.of_objects_eq {callerIds : List AllocId} {memX memY : MemoryState}
    (h : memX.objects = memY.objects) : MemoryState.IsRefinedBy .id callerIds memX memY := by
  intro id hid
  rw [h]
  exact MemoryState.IsRefinedBy.refl callerIds memY id hid

/-- Halted configurations whose memories have the same objects (one has exposed a provenance the
other has not, ...): value refinement suffices. -/
theorem Config.IsRefinedBy.of_halted_same_objects {callerIds : List AllocId}
    {retX retY : RegisterValue} {memX memY : MemoryState}
    (hobj : memX.objects = memY.objects)
    (hret : RegisterValue.IsRefinedBy .id retX retY) :
    Config.IsRefinedBy callerIds (.halted retX memX) (.halted retY memY) :=
  Config.IsRefinedBy.of_halted hret (MemoryState.IsRefinedBy.of_objects_eq hobj)

/-! ### General Backward Simulation Theorem (for CFG, Loops, Traces & Memory) -/

/-- `cX` aborts after events refining a prefix of `t`, under an extension of `inj` (the invariant
of `Config.IsRefinedBy.of_simulation`). -/
private def SimAborts (inj : MemoryInjection) (cX : Config) (t : List TraceEvent) : Prop :=
  ∃ trX p q inj', inj.Extends inj' ∧ t = p ++ q ∧ AbortsAfter cX trX ∧ Trace.IsRefinedBy inj' trX p

private theorem SimAborts.of_silent {inj : MemoryInjection} {cX : Config} {t : List TraceEvent}
    (h : AbortsAfter cX []) : SimAborts inj cX t :=
  ⟨[], [], t, inj, MemoryInjection.Extends.refl _, rfl, h, trivial⟩

private theorem SimAborts.cons {inj inj1 : MemoryInjection} {cX cX1 : Config}
    {trX1 : List TraceEvent} {evY : Option TraceEvent} {t : List TraceEvent}
    (hstar : StarStep cX trX1 cX1) (hext : inj.Extends inj1)
    (htr : Trace.IsRefinedBy inj1 trX1 evY.toList) (h : SimAborts inj1 cX1 t) :
    SimAborts inj cX (evY.toList ++ t) := by
  obtain ⟨trX2, p, q, inj2, hext2, rfl, hab, hr⟩ := h
  exact ⟨trX1 ++ trX2, evY.toList ++ p, q, inj2, hext.trans hext2, by simp,
    AbortsAfter.of_starStep hstar hab, Trace.IsRefinedBy.append (Trace.IsRefinedBy.mono hext2 htr) hr⟩

private theorem SimAborts.abortsBefore {callerIds : List AllocId} {inj : MemoryInjection}
    {cX : Config} {t : List TraceEvent} (hid : inj.IdOn callerIds) (h : SimAborts inj cX t) :
    Config.AbortsBefore callerIds cX t := by
  obtain ⟨trX, p, q, inj', hext, rfl, hab, hr⟩ := h
  exact ⟨trX, p, q, inj', rfl, hext.idOn hid, hab, hr⟩

private theorem SimAborts.of_prefix {inj inj' : MemoryInjection} {cX cX' : Config}
    {trX t : List TraceEvent} (hs : StarStep cX trX cX') (hext : inj.Extends inj')
    (htr : Trace.IsRefinedBy inj' trX t) (hab : AbortsAfter cX' []) : SimAborts inj cX t :=
  ⟨trX ++ [], t, [], inj', hext, by simp, AbortsAfter.of_starStep hs hab, by simpa using htr⟩

private theorem Trace.IsRefinedBy.nil_right {inj : MemoryInjection} :
    ∀ {t : List TraceEvent}, Trace.IsRefinedBy inj t [] → t = []
  | [], _ => rfl
  | _ :: _, h => False.elim h

private theorem Trace.IsRefinedBy.singleton_right {inj : MemoryInjection} {x : TraceEvent} :
    ∀ {t : List TraceEvent}, Trace.IsRefinedBy inj t [x] → ∃ e, t = [e]
  | [], h => False.elim h
  | [e], _ => ⟨e, rfl⟩
  | _ :: _ :: _, h => False.elim h.2

/--
General CompCert-style backward simulation theorem for `Config.IsRefinedBy`.

Given a simulation invariant `R : MemoryInjection → Config → Config → Prop` and a well-founded
target-stuttering measure `measure : Config → Nat`:
- `hHalted`: related halted target configs match source termination (or the source aborts
  before emitting anything more),
- `hAbort`: related aborting target configs imply the source aborts (before emitting anything
  more),
- `hStep`: every target step `cY →[evY] cY'` either is matched by an abort of the source (before
  emitting anything more), or by ≥1 source steps (`PlusStep`) or 0 source steps with strictly
  decreasing `measure cY'`, extending `inj` monotonically (`inj.Extends inj'`) and preserving
  refined trace events.

Then `inj.IdOn callerIds → R inj cX cY → Config.IsRefinedBy callerIds cX cY`. A source abort the
hypotheses use comes after the source events matched so far, so it covers the target behaviours
continuing the target events matched so far.
-/
theorem Config.IsRefinedBy.of_simulation
    {callerIds : List AllocId}
    (R : MemoryInjection → Config → Config → Prop)
    (measure : Config → Nat := fun _ => 0)
    (hHalted : ∀ inj cX retY memY,
      R inj cX (.halted retY memY) →
      AbortsAfter cX [] ∨
      ∃ trX retX memX inj',
        inj.Extends inj' ∧
        Terminates cX trX retX memX ∧
        Trace.IsRefinedBy inj' trX [] ∧
        RegisterValue.IsRefinedBy inj' retX retY ∧
        MemoryState.IsRefinedBy inj' callerIds memX memY)
    (hAbort : ∀ inj cX cY,
      R inj cX cY →
      ((∃ msg, cY = .ub msg) ∨ (∃ err, cY = .resourceError err)) →
      AbortsAfter cX [])
    (hStep : ∀ inj cX cY evY cY',
      R inj cX cY →
      Step cY evY cY' →
      AbortsAfter cX [] ∨
      ∃ trX cX' inj',
        inj.Extends inj' ∧
        (PlusStep cX trX cX' ∨ (cX' = cX ∧ trX = [] ∧ measure cY' < measure cY)) ∧
        Trace.IsRefinedBy inj' trX evY.toList ∧
        R inj' cX' cY')
    {inj0 : MemoryInjection} {cX0 cY0 : Config}
    (hid0 : inj0.IdOn callerIds) (hR0 : R inj0 cX0 cY0) :
    Config.IsRefinedBy callerIds cX0 cY0 := by
  -- the source's move for one target step
  have hmove : ∀ {trX cX cX'} {cY cY' : Config}, (PlusStep cX trX cX' ∨
      (cX' = cX ∧ trX = [] ∧ measure cY' < measure cY)) → StarStep cX trX cX' := by
    intro trX cX cX' cY cY' hmv
    rcases hmv with hplus | ⟨rfl, rfl, _⟩
    · exact StarStep.of_plusStep hplus
    · exact StarStep.refl _
  -- every finite run of the target is matched by a run of the source, or follows its abort
  have hpre : ∀ cY tY cYend, StarStep cY tY cYend → ∀ inj cX, R inj cX cY →
      (∃ trX cX' inj', inj.Extends inj' ∧ StarStep cX trX cX' ∧ Trace.IsRefinedBy inj' trX tY ∧
        R inj' cX' cYend) ∨ SimAborts inj cX tY := by
    intro cY tY cYend hstar
    induction hstar with
    | refl c =>
      intro inj cX hR
      exact Or.inl ⟨[], cX, inj, MemoryInjection.Extends.refl _, StarStep.refl _, trivial, hR⟩
    | step hs _ ih =>
      intro inj cX hR
      rcases hStep inj cX _ _ _ hR hs with hAb | ⟨trX1, cX1, inj1, hext1, hmv, htr1, hR1⟩
      · exact Or.inr (SimAborts.of_silent hAb)
      · rcases ih inj1 cX1 hR1 with ⟨trX2, cX2, inj2, hext2, hs2, htr2, hR2⟩ | hab
        · exact Or.inl ⟨trX1 ++ trX2, cX2, inj2, hext1.trans hext2, StarStep.trans (hmove hmv) hs2,
            Trace.IsRefinedBy.append (Trace.IsRefinedBy.mono hext2 htr1) htr2, hR2⟩
        · exact Or.inr (SimAborts.cons (hmove hmv) hext1 htr1 hab)
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- 1. aborting target executions: the source aborts before them
    intro t ht
    have hend : ∀ cYend, StarStep cY0 t cYend →
        ((∃ msg, cYend = .ub msg) ∨ (∃ err, cYend = .resourceError err)) →
        Config.AbortsBefore callerIds cX0 t := by
      intro cYend hs hk
      rcases hpre _ _ _ hs inj0 cX0 hR0 with ⟨trX, cX', inj', hext, hsX, htr, hR'⟩ | hab
      · exact (SimAborts.of_prefix hsX hext htr (hAbort inj' cX' cYend hR' hk)).abortsBefore hid0
      · exact hab.abortsBefore hid0
    rcases ht with ⟨msg, hs⟩ | ⟨err, hs⟩
    · exact hend _ hs (Or.inl ⟨msg, rfl⟩)
    · exact hend _ hs (Or.inr ⟨err, rfl⟩)
  · -- 2. terminating target executions: matched, or the source aborts before them
    intro trY retY memY htY
    rcases hpre _ _ _ htY inj0 cX0 hR0 with ⟨trX, cX', inj', hext, hsX, htr, hR'⟩ | hab
    · rcases hHalted inj' cX' retY memY hR' with hAb |
        ⟨trX2, retX, memX, inj2, hext2, htermX2, htr2, hret2, hmem2⟩
      · exact Or.inr ((SimAborts.of_prefix hsX hext htr hAb).abortsBefore hid0)
      · refine Or.inl ⟨trX ++ trX2, retX, memX, inj2, (hext.trans hext2).idOn hid0,
          StarStep.trans hsX htermX2, ?_, hret2, hmem2⟩
        simpa using Trace.IsRefinedBy.append (Trace.IsRefinedBy.mono hext2 htr) htr2
    · exact Or.inr (hab.abortsBefore hid0)
  · -- 3. a target that runs forever silently after `t`: the source does after a refinement of
    -- `t`, or aborts before
    intro t ⟨cY', hsY, hsil⟩
    rcases hpre _ _ _ hsY inj0 cX0 hR0 with ⟨trX, cX', inj', hext, hsX, htr, hR'⟩ | hab
    · by_cases hA : ∃ cA, StarStep cX' [] cA ∧ AbortsAfter cA []
      · obtain ⟨cA, hsA, habA⟩ := hA
        exact Or.inr ((SimAborts.of_prefix hsX hext htr
          (by simpa using AbortsAfter.of_starStep hsA habA)).abortsBefore hid0)
      · let P : Config → Prop := fun c =>
          (∃ inj cY, R inj c cY ∧ DivergesSilently cY) ∧ ¬ ∃ cA, StarStep c [] cA ∧ AbortsAfter cA []
        have hAdv : ∀ m c inj cY, measure cY = m → R inj c cY → DivergesSilently cY →
            (¬ ∃ cA, StarStep c [] cA ∧ AbortsAfter cA []) → ∃ c', PlusStep c [] c' ∧ P c' := by
          intro m
          induction m using Nat.strongRecOn with
          | ind m ih =>
            intro c inj cY hm hR hd hno
            obtain ⟨cY1, hs1, hd1⟩ := hd.step_inv
            rcases hStep inj c cY none cY1 hR hs1 with hAb | ⟨trX1, c1, inj1, _, hmv, htr1, hR1⟩
            · exact absurd ⟨c, StarStep.refl _, hAb⟩ hno
            · have htr0 : trX1 = [] := Trace.IsRefinedBy.nil_right (by simpa using htr1)
              subst htr0
              rcases hmv with hplus | ⟨heq, _, hlt⟩
              · refine ⟨c1, hplus, ⟨inj1, cY1, hR1, hd1⟩, ?_⟩
                rintro ⟨cA, hsA, habA⟩
                exact hno ⟨cA, by simpa using StarStep.trans (StarStep.of_plusStep hplus) hsA, habA⟩
              · rw [hm] at hlt
                exact ih (measure cY1) hlt c inj1 cY1 rfl (heq ▸ hR1) hd1 hno
        have hdX : DivergesSilently cX' :=
          DivergesSilently.of_plusStep_progress (P := P)
            (fun c ⟨⟨inj, cY, hR, hd⟩, hno⟩ => hAdv _ c inj cY rfl hR hd hno)
            ⟨⟨inj', cY', hR', hsil⟩, hA⟩
        exact Or.inl ⟨trX, inj', hext.idOn hid0, ⟨cX', hsX, hdX⟩, htr⟩
    · exact Or.inr (hab.abortsBefore hid0)
  · -- 4. a target that emits an infinite stream: the source emits a refinement of it, or aborts
    -- before one of its finite prefixes
    intro T hrY
    by_cases hA : ∃ n, Config.AbortsBefore callerIds cX0 (streamTake T n)
    · exact Or.inr hA
    left
    -- the state of the construction: the source's configuration, the events it emitted, the
    -- injection, the target's configuration and the number of events matched
    let Inv : Config × List TraceEvent × MemoryInjection × Config × Nat → Prop := fun x =>
      inj0.Extends x.2.2.1 ∧ StarStep cX0 x.2.1 x.1 ∧ Trace.IsRefinedBy x.2.2.1 x.2.1 (streamTake T x.2.2.2.2) ∧
      R x.2.2.1 x.1 x.2.2.2.1 ∧ Reacts x.2.2.2.1 (fun k => T (x.2.2.2.2 + k))
    have hnext : ∀ x, Inv x → ∃ e x', Inv x' ∧ (x'.2.1 = x.2.1 ++ [e] ∧ x'.2.2.2.2 = x.2.2.2.2 + 1) ∧
        StarStep x.1 [e] x'.1 := by
      rintro ⟨cX, trX, inj, cY, n⟩ ⟨hext, hsX, htr, hR, hrc⟩
      obtain ⟨f, h0, hseg⟩ := hrc
      have hs0 : StarStep cY [T n] (f 1) := by simpa [h0] using hseg 0
      rcases hpre _ _ _ hs0 inj cX hR with ⟨trS, cX1, inj1, hext1, hsS, htrS, hR1⟩ | hab
      · obtain ⟨e, rfl⟩ := Trace.IsRefinedBy.singleton_right htrS
        refine ⟨e, (cX1, trX ++ [e], inj1, f 1, n + 1), ⟨hext.trans hext1, StarStep.trans hsX hsS, ?_, hR1,
          fun k => f (k + 1), rfl, fun k => by simpa [Nat.add_assoc, Nat.add_comm 1] using hseg (k + 1)⟩,
          ⟨rfl, rfl⟩, hsS⟩
        rw [streamTake_succ_right]
        exact Trace.IsRefinedBy.append (Trace.IsRefinedBy.mono hext1 htr) htrS
      · exfalso
        apply hA
        obtain ⟨trA, p, q, inj2, hext2, hpq, habA, hrA⟩ := hab
        refine ⟨n + 1, trX ++ trA, streamTake T n ++ p, q, inj2, ?_, (hext.trans hext2).idOn hid0,
          AbortsAfter.of_starStep hsX habA,
          Trace.IsRefinedBy.append (Trace.IsRefinedBy.mono hext2 htr) hrA⟩
        rw [streamTake_succ_right, hpq, List.append_assoc]
    let S := { x // Inv x }
    let step : S → TraceEvent × S := fun s =>
      let h := Classical.choose_spec (hnext s.1 s.2)
      (Classical.choose (hnext s.1 s.2), ⟨Classical.choose h, (Classical.choose_spec h).1⟩)
    have hstep : ∀ s : S, ((step s).2.1.2.1 = s.1.2.1 ++ [(step s).1] ∧
        (step s).2.1.2.2.2.2 = s.1.2.2.2.2 + 1) ∧ StarStep s.1.1 [(step s).1] (step s).2.1.1 := fun s =>
      (Classical.choose_spec (Classical.choose_spec (hnext s.1 s.2))).2
    let s0 : S := ⟨(cX0, [], inj0, cY0, 0), MemoryInjection.Extends.refl _, StarStep.refl _, trivial, hR0,
      by simpa using hrY⟩
    let seq : Nat → S := fun n => Nat.rec s0 (fun _ prev => (step prev).2) n
    let TX : Nat → TraceEvent := fun n => (step (seq n)).1
    have htrace : ∀ n, (seq n).1.2.1 = streamTake TX n := by
      intro n
      induction n with
      | zero => rfl
      | succ n ih =>
        show (step (seq n)).2.1.2.1 = _
        rw [(hstep (seq n)).1.1, ih, streamTake_succ_right]
    have hcount : ∀ n, (seq n).1.2.2.2.2 = n := by
      intro n
      induction n with
      | zero => rfl
      | succ n ih =>
        show (step (seq n)).2.1.2.2.2.2 = _
        rw [(hstep (seq n)).1.2, ih]
    refine ⟨TX, ⟨fun n => (seq n).1.1, rfl, fun n => (hstep (seq n)).2⟩, fun n => ?_⟩
    obtain ⟨hext, _, htr, _, _⟩ := (seq n).2
    refine ⟨(seq n).1.2.2.1, hext.idOn hid0, ?_⟩
    rw [← htrace n]
    simpa [hcount n] using htr

/-! ### Module-Aware Behavioral Definition Refinement (`RefinementEnv`) -/

/--
Execution environment for behavioral refinement: semantics configuration, data layout,
and surrounding module functions and external declarations.
-/
structure RefinementEnv : Type where
  cfg   : SemanticsConfig := .modern
  dl    : AST.DataLayout := .default64LE
  fns   : AssocMap AST.FunctionId AST.Definition := ∅
  decls : AssocMap AST.FunctionId AST.Declaration := ∅

namespace RefinementEnv

/-- Default environment (`SemanticsConfig.modern`, `DataLayout.default64LE`, empty module). -/
def default : RefinementEnv := {}

/-- Extract a `RefinementEnv` (module functions & external declarations) from an `AST.TopLevel`. -/
def ofTopLevel (m : AST.TopLevel) (cfg : SemanticsConfig := .modern)
    (dl : AST.DataLayout := .default64LE) : RefinementEnv :=
  let (fns, decls) := m.entities.foldl (fun (acc : AssocMap AST.FunctionId AST.Definition × AssocMap AST.FunctionId AST.Declaration) ent =>
    match ent with
    | .definition d => (acc.1.insert d.prototype.name d, acc.2)
    | .declaration decl => (acc.1, acc.2.insert decl.name decl)
    | .global _ | .typeDef _ _ => acc) (∅, ∅)
  { cfg := cfg, dl := dl, fns := fns, decls := decls }

end RefinementEnv

/--
Full behavioral small-step semantic refinement on LLVM definitions in a `RefinementEnv`
(source `x` is refined by target `y`).

Source `x` is refined by target `y` in `env` iff:
- `x` and `y` have compatible function signatures (`Definition.SignatureCompatible x y`), and
- For every well-formed initial caller memory `initMem`, well-formed argument list `args` and
  monotone external environment `ext` (`ExtEnv.Monotone`), where pointer arguments are as wide as
  the layout's pointers and nothing names a future allocation (`MemoryState.noFutureIdsB`):
  `Config.IsRefinedBy initMem.allocIds cX cY`, where `cX` and `cY` are the initial call
  configurations of `x` and `y` in `(env.cfg, env.dl, initMem, env.fns, env.decls)`.
-/
def Definition.IsRefinedByIn (env : RefinementEnv) (x y : AST.Definition) : Prop :=
  Definition.SignatureCompatible x y ∧
  ∀ (initMem : MemoryState) (args : List RegisterValue) (ext : ExtEnv),
    MemoryState.WellFormed initMem →
    Semantics.Definition.ArgValuesWellFormed env.cfg.vscale x args →
    -- both run against the same external environment (`SemanticsConfig.extCalls`), one that
    -- behaves like a function (`ExtEnv.Monotone`); pointer arguments are as wide as the data
    -- layout's pointers; no pointer in the caller's memory or arguments names an allocation
    -- that does not exist yet
    ext.Monotone →
    RegisterValue.ptrWidthsOkListB env.dl args = true →
    initMem.noFutureIdsB args = true →
    let cX := initCallConfig env.cfg env.dl initMem env.fns env.decls x args ext
    let cY := initCallConfig env.cfg env.dl initMem env.fns env.decls y args ext
    Config.IsRefinedBy initMem.allocIds cX cY

/-- Config/layout-parameterized refinement (standalone definition with empty module context). -/
abbrev Definition.IsRefinedByWith (cfg : SemanticsConfig) (dl : AST.DataLayout := .default64LE)
    (x y : AST.Definition) : Prop :=
  Definition.IsRefinedByIn { cfg := cfg, dl := dl } x y

/-- Config-explicit refinement notation: `x ⊒[cfg] y` (source `x` is refined by target `y`). -/
notation:50 x " ⊒[" cfg "] " y => Definition.IsRefinedByWith cfg AST.DataLayout.default64LE x y

/-- Module-environment refinement notation: `x ⊒⟨env⟩ y` (source `x` is refined by target `y` in `env`). -/
notation:50 x " ⊒⟨" env "⟩ " y => Definition.IsRefinedByIn env x y

/-- Default refinement uses `SemanticsConfig.modern` (`undef` disabled). -/
def Definition.IsRefinedBy (x y : AST.Definition) : Prop :=
  Definition.IsRefinedByIn {} x y

instance : Refinement AST.Definition where
  IsRefinedBy := Definition.IsRefinedBy

/-- Reflexivity holds for every LLVM definition in any `RefinementEnv`. -/
theorem Definition.IsRefinedByIn.refl (env : RefinementEnv) (d : AST.Definition) :
    Definition.IsRefinedByIn env d d :=
  ⟨rfl, fun initMem _ _ _ _ _ _ _ => Config.IsRefinedBy.refl initMem.allocIds _⟩

theorem Definition.IsRefinedByWith.refl (cfg : SemanticsConfig)
    (dl : AST.DataLayout := .default64LE) (d : AST.Definition) :
    Definition.IsRefinedByWith cfg dl d d :=
  Definition.IsRefinedByIn.refl { cfg := cfg, dl := dl } d

theorem Definition.IsRefinedBy.refl (d : AST.Definition) : d ⊒ d :=
  Definition.IsRefinedByIn.refl {} d

/-- Transitivity holds unconditionally via `MemoryInjection.comp`, enabling multi-pass
    refinement chaining and Lean `calc` blocks (`x ⊒ y ⊒ z`). -/
theorem Definition.IsRefinedByIn.trans {env : RefinementEnv}
    {x y z : AST.Definition}
    (hxy : Definition.IsRefinedByIn env x y)
    (hyz : Definition.IsRefinedByIn env y z) :
    Definition.IsRefinedByIn env x z := by
  obtain ⟨hsigXY, hbehXY⟩ := hxy
  obtain ⟨hsigYZ, hbehYZ⟩ := hyz
  refine ⟨hsigXY.trans hsigYZ, ?_⟩
  intro initMem args ext hwfMem hargsX hmono hptrw hids
  have hargsY := argValuesWellFormed_of_signatureCompatible hsigXY hargsX
  exact Config.IsRefinedBy.trans (hbehXY initMem args ext hwfMem hargsX hmono hptrw hids)
    (hbehYZ initMem args ext hwfMem hargsY hmono hptrw hids)

theorem Definition.IsRefinedByWith.trans {cfg : SemanticsConfig} {dl : AST.DataLayout}
    {x y z : AST.Definition}
    (hxy : Definition.IsRefinedByWith cfg dl x y)
    (hyz : Definition.IsRefinedByWith cfg dl y z) :
    Definition.IsRefinedByWith cfg dl x z :=
  Definition.IsRefinedByIn.trans hxy hyz

theorem Definition.IsRefinedBy.trans {x y z : AST.Definition}
    (hxy : x ⊒ y) (hyz : y ⊒ z) : x ⊒ z :=
  Definition.IsRefinedByIn.trans hxy hyz

instance (env : RefinementEnv) :
    Trans (Definition.IsRefinedByIn env)
          (Definition.IsRefinedByIn env)
          (Definition.IsRefinedByIn env) where
  trans := Definition.IsRefinedByIn.trans

instance (cfg : SemanticsConfig) (dl : AST.DataLayout) :
    Trans (Definition.IsRefinedByWith cfg dl)
          (Definition.IsRefinedByWith cfg dl)
          (Definition.IsRefinedByWith cfg dl) where
  trans := Definition.IsRefinedByWith.trans

instance : Trans Definition.IsRefinedBy Definition.IsRefinedBy Definition.IsRefinedBy where
  trans := Definition.IsRefinedBy.trans

instance :
    Trans (HRefinement.IsRefinedBy (α := AST.Definition) (β := AST.Definition))
          (HRefinement.IsRefinedBy (α := AST.Definition) (β := AST.Definition))
          (HRefinement.IsRefinedBy (α := AST.Definition) (β := AST.Definition)) where
  trans := Definition.IsRefinedBy.trans

/-! ### Contextual / Common-Tail Congruence -/

/--
Common-tail congruence: if source `cX` silently steps to a shared continuation `cMid`, and
target `cY` cannot abort/terminate/diverge except through `cMid`, then `Config.IsRefinedBy callerIds cX cY`.
-/
theorem Config.IsRefinedBy.of_common_tail {callerIds : List AllocId}
    {cX cY cMid : Config}
    (hX : StarStep cX [] cMid)
    (hY_abort : ∀ t, AbortsAfter cY t → AbortsAfter cMid t)
    (hY_term : ∀ tr ret mem, Terminates cY tr ret mem → Terminates cMid tr ret mem)
    (hY_div : ∀ t, DivergesAfter cY t → DivergesAfter cMid t)
    (hY_react : ∀ T, Reacts cY T → Reacts cMid T) :
    Config.IsRefinedBy callerIds cX cY :=
  Config.IsRefinedBy.of_starStep_left hX
    ⟨fun t ht => ⟨t, t, [], .id, by simp, MemoryInjection.id_idOn _, hY_abort t ht,
      Trace.IsRefinedBy.refl t⟩,
     fun trY retY memY htY => Or.inl ⟨trY, retY, memY, .id,
      MemoryInjection.id_idOn callerIds,
      hY_term trY retY memY htY,
      Trace.IsRefinedBy.refl trY,
      RegisterValue.IsRefinedBy.refl retY,
      MemoryState.IsRefinedBy.refl callerIds memY⟩,
     fun t ht => Or.inl ⟨t, .id, MemoryInjection.id_idOn _, hY_div t ht, Trace.IsRefinedBy.refl t⟩,
     fun T hT => Or.inl ⟨T, hY_react T hT, fun _ => ⟨.id, MemoryInjection.id_idOn _,
       Trace.IsRefinedBy.refl _⟩⟩⟩

end LeanNanoLlvm.Refinement
