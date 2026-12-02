import LeanNanoLlvm.Refinement.Refutation.Reloc.Reflect

/-! # Relocation: Evented Runs and Sources That Abort After Events -/

namespace LeanNanoLlvm.Refinement

open LeanNanoLlvm AST Semantics

/-! ## Section 7: Runs That Emit Events

A certified run may emit events (calls to external functions, `SemanticsConfig.extCalls`): each
step's event is the interpreter's (`stepEvOf default c`), the same on every relocation, and every
run of the source has the interpreter run's trace (`traceOf`). -/

/-- An event relocated: an external call's pointer arguments moved with their objects (what it
observes is bytes, which a certified run never makes hold a moved pointer). -/
def relocEv (objs : AssocMap AllocId MemoryObject) (k0 : AllocId) (β : AllocId → Nat) :
    TraceEvent → TraceEvent
  | .externalCall n args seen => .externalCall n (relocVs objs k0 β args) seen
  | e => e

/-- The objects of a running configuration (where its pointers point). -/
def cfgObjs : Config → AssocMap AllocId MemoryObject
  | .running st => st.memory.objects
  | _ => ∅

/-- One certified step emitting the event `e`, relocated with the configuration. -/
def RelocStepE (k0 : AllocId) (c d : Config) (e : Option TraceEvent) : Prop :=
  ∀ β n, c.relocValid k0 β → ∀ ev c', Step (relocCfg k0 β n c) ev c' →
    ev = e.map (relocEv (cfgObjs c) k0 β) ∧
      ∃ β' n', d.relocValid k0 β' ∧ c'.erase = (relocCfg k0 β' n' d).erase

theorem RelocStep.toE {k0 : AllocId} {c d : Config} (h : RelocStep k0 c d) : RelocStepE k0 c d none :=
  fun β n hv ev c' hs => by
    obtain ⟨h1, h2⟩ := h β n hv ev c' hs
    exact ⟨h1, h2⟩

/-- The interpreter's events over the first `n` steps. -/
def traceOf : Nat → Config → List TraceEvent
  | 0, _ => []
  | n + 1, c => (stepEvOf default c).toList ++ traceOf n (succCfg c)

/-- Each of the first `N` interpreter steps from `c` is certified, with its event. -/
def RelocRunE (k0 : AllocId) : Nat → Config → Prop
  | 0, _ => True
  | n + 1, c => c.isRunningB = true ∧ RelocStepE k0 c (succCfg c) (stepEvOf default c) ∧
      RelocRunE k0 n (succCfg c)

theorem RelocRunE.cons {k0 : AllocId} {n : Nat} {c : Config} (h1 : c.isRunningB = true)
    (h2 : RelocStepE k0 c (succCfg c) (stepEvOf default c)) (h3 : RelocRunE k0 n (succCfg c)) :
    RelocRunE k0 (n + 1) c := ⟨h1, h2, h3⟩

/-- A step that emits no event, as a step of a run with events. -/
theorem RelocStepE.of_none {k0 : AllocId} {c : Config} (h : RelocStep k0 c (succCfg c))
    (he : stepEvOf default c = none) : RelocStepE k0 c (succCfg c) (stepEvOf default c) := by
  rw [he]; exact h

/-- **A step certified by kernel evaluation, with its event** (`RelocStep.of_exec` with events). -/
theorem RelocStepE.of_exec {k0 : AllocId} {c : Config} (hrun : c.isRunningB = true)
    (hcf : ∀ β n, (relocCfg k0 β n c).nextChoiceFree = true)
    (hex : ∀ o β n, (execStep o (relocCfg k0 β n c)).1 =
        (stepEvOf default c).map (relocEv (cfgObjs c) k0 β) ∧
      (execStep o (relocCfg k0 β n c)).2.1.erase = (relocCfg k0 β n (succCfg c)).erase)
    (hgeo : geometryKept c (succCfg c) = true) :
    RelocStepE k0 c (succCfg c) (stepEvOf default c) := by
  intro β n hv ev c' hs
  obtain ⟨st', hst'⟩ : ∃ st', relocCfg k0 β n c = .running st' := by
    cases c <;> simp_all [Config.isRunningB, relocCfg]
  rw [hst'] at hs
  have hind : ∀ o, (execStep o (.running st')).1 = (execStep default (.running st')).1 ∧
      (execStep o (.running st')).2.1.erase = (execStep default (.running st')).2.1.erase := by
    intro o
    obtain ⟨a1, a2⟩ := hex o β n
    obtain ⟨b1, b2⟩ := hex default β n
    rw [hst'] at a1 a2 b1 b2
    exact ⟨a1.trans b1.symm, a2.trans b2.symm⟩
  have hcf' := hcf β n
  rw [hst'] at hcf'
  obtain ⟨h1, h2⟩ := Step.det_of_exec hcf' hind hs
  obtain ⟨b1, b2⟩ := hex default β n
  rw [hst'] at b1 b2
  exact ⟨h1.trans b1, β, n, Config.relocValid_of_geometryKept hgeo hv, h2.trans b2⟩

/-- A trace is the interpreter's up to where moved objects are: each event relocated (with the
placement of its step). -/
def TrVar (k0 : AllocId) : List TraceEvent → List TraceEvent → Prop
  | [], [] => True
  | e' :: r', e :: r => (∃ objs β, e' = relocEv objs k0 β e) ∧ TrVar k0 r' r
  | _, _ => False

theorem TrVar.cons_opt {k0 : AllocId} {objs : AssocMap AllocId MemoryObject} {β : AllocId → Nat}
    {t' t : List TraceEvent} (h : TrVar k0 t' t) :
    ∀ (o : Option TraceEvent), TrVar k0 ((o.map (relocEv objs k0 β)).toList ++ t') (o.toList ++ t)
  | none => by simpa using h
  | some e => ⟨⟨objs, β, rfl⟩, h⟩

theorem RelocRunE.reach {k0 : AllocId} :
    ∀ (N : Nat) (c : Config), RelocRunE k0 N c → (finalRun N c).isRunningB = false →
      ∀ β n, c.relocValid k0 β → ∀ tr x, StarStep (relocCfg k0 β n c) tr x →
        ∃ j, j ≤ N ∧ TrVar k0 tr (traceOf j c) ∧
          ∃ β' n', x.erase = (relocCfg k0 β' n' (finalRun j c)).erase
  | 0, c, _, hfin, β, n, _, tr, x, hs => by
    have hst : ∀ st, relocCfg k0 β n c ≠ .running st := by
      intro st h
      have := relocCfg_isRunningB k0 β n c
      rw [h] at this; simp only [finalRun] at hfin; rw [hfin] at this; simp [Config.isRunningB] at this
    obtain ⟨rfl, rfl⟩ := StarStep.eq_of_stuck hs hst
    exact ⟨0, Nat.le_refl _, trivial, β, n, rfl⟩
  | N + 1, c, ⟨_, hstep, hrest⟩, hfin, β, n, hv, tr, x, hs => by
    cases hs with
    | refl => exact ⟨0, Nat.zero_le _, trivial, β, n, rfl⟩
    | step h1 hs' =>
      rename_i y ev tr'
      obtain ⟨rfl, β', n', hv', hy⟩ := hstep β n hv ev y h1
      cases hc1 : (succCfg c).isRunningB with
      | true =>
        obtain ⟨st1, hst1⟩ : ∃ st1, succCfg c = .running st1 := by
          cases h : succCfg c <;> simp_all [Config.isRunningB]
        have hyeq : y = relocCfg k0 β' n' (succCfg c) := by
          rw [hst1] at hy ⊢; exact Config.eq_of_erase_running hy
        subst hyeq
        obtain ⟨j, hj, htr, β'', n'', hx⟩ := RelocRunE.reach N (succCfg c) hrest hfin β' n' hv' tr' x hs'
        refine ⟨j + 1, by omega, ?_, β'', n'', ?_⟩
        · simp only [traceOf]
          exact TrVar.cons_opt htr _
        · simpa only [finalRun] using hx
      | false =>
        have hd : (relocCfg k0 β' n' (succCfg c)).isRunningB = false := by
          rw [relocCfg_isRunningB]; exact hc1
        obtain ⟨rfl, rfl⟩ := StarStep.eq_of_stuck hs' (Config.not_running_of_erase hy hd)
        refine ⟨1, by omega, ?_, β', n', by simpa only [finalRun] using hy⟩
        simpa [traceOf] using TrVar.cons_opt (k0 := k0) (objs := cfgObjs c) (β := β)
          (t' := []) (t := []) trivial (stepEvOf default c)

theorem RelocRunE.running_before {k0 : AllocId} :
    ∀ (N : Nat) (c : Config), RelocRunE k0 N c → ∀ j, j < N → (finalRun j c).isRunningB = true
  | 0, _, _, j, hj => absurd hj (Nat.not_lt_zero _)
  | N + 1, c, ⟨h1, _, hrest⟩, j, hj => by
    cases j with
    | zero => exact h1
    | succ j => exact RelocRunE.running_before N (succCfg c) hrest j (by omega)

/-- Every run of every valid relocation of a certified run ending in `halted v m` cannot abort and
terminates only with the run's trace and (a relocation of) its value. -/
theorem RelocRunE.outcomes {k0 : AllocId} {N : Nat} {c : Config} {v : RegisterValue} {m : MemoryState}
    (hrun : RelocRunE k0 N c) (hfin : finalRun N c = .halted v m)
    (β : AllocId → Nat) (n : Nat) (hv : c.relocValid k0 β) :
    ¬ CanAbort (relocCfg k0 β n c) ∧
    ∀ tr ret mem, Terminates (relocCfg k0 β n c) tr ret mem →
      TrVar k0 tr (traceOf N c) ∧ ∃ β', ret = relocV m.objects k0 β' v := by
  have hfinR : (finalRun N c).isRunningB = false := by rw [hfin]; rfl
  have hshape : ∀ tr x, StarStep (relocCfg k0 β n c) tr x →
      ((∃ st, x = .running st) ∨
        (TrVar k0 tr (traceOf N c) ∧ ∃ β' n', x = relocCfg k0 β' n' (.halted v m))) := by
    intro tr x hs
    obtain ⟨j, hj, htr, β', n', hx⟩ := RelocRunE.reach N c hrun hfinR β n hv tr x hs
    rcases Nat.lt_or_eq_of_le hj with hlt | rfl
    · have hr := RelocRunE.running_before N c hrun j hlt
      obtain ⟨st, hst⟩ : ∃ st, finalRun j c = .running st := by
        cases h : finalRun j c <;> simp_all [Config.isRunningB]
      rw [hst] at hx
      exact Or.inl ⟨_, Config.eq_of_erase_running hx⟩
    · rw [hfin] at hx
      exact Or.inr ⟨htr, β', n', Config.eq_of_erase_halted hx⟩
  refine ⟨?_, ?_⟩
  · rintro (⟨tr, msg, hs⟩ | ⟨tr, err, hs⟩)
    · rcases hshape tr _ hs with ⟨st, h⟩ | ⟨_, _, _, h⟩ <;> cases h
    · rcases hshape tr _ hs with ⟨st, h⟩ | ⟨_, _, _, h⟩ <;> cases h
  · intro tr ret mem hs
    rcases hshape tr _ hs with ⟨st, h⟩ | ⟨htr, β', n', h⟩
    · cases h
    · simp only [relocCfg, Config.halted.injEq] at h
      exact ⟨htr, β', h.1⟩

/-- `true` only if no injection relates the bits: a concrete source bit against a different
concrete bit (neither a pointer fragment), or against a non-concrete one. -/
def bitNotRefinesB : MemBit → MemBit → Bool
  | .concrete x none, .concrete y none => x != y
  | .concrete _ _, .poison | .concrete _ _, .undef => true
  | _, _ => false

theorem not_bitIsRefinedBy_of_bitNotRefinesB {bX bY : MemBit} (h : bitNotRefinesB bX bY = true)
    (inj : MemoryInjection) : ¬ MemBit.IsRefinedBy inj bX bY := by
  cases bX with
  | concrete x px =>
    cases bY with
    | concrete y py =>
      cases px <;> cases py <;> simp_all [bitNotRefinesB, MemBit.IsRefinedBy]
    | _ => simp [MemBit.IsRefinedBy]
  | _ => simp [bitNotRefinesB] at h

/-- `true` only if no injection relates the two bytes (direct bit checks, no `List.range`). -/
def byteNotRefinesB (x y : MemByte) : Bool :=
  bitNotRefinesB x.b0 y.b0 || bitNotRefinesB x.b1 y.b1 ||
  bitNotRefinesB x.b2 y.b2 || bitNotRefinesB x.b3 y.b3 ||
  bitNotRefinesB x.b4 y.b4 || bitNotRefinesB x.b5 y.b5 ||
  bitNotRefinesB x.b6 y.b6 || bitNotRefinesB x.b7 y.b7

theorem not_byteIsRefinedBy_of_byteNotRefinesB {x y : MemByte} (h : byteNotRefinesB x y = true)
    (inj : MemoryInjection) : ¬ MemByte.IsRefinedBy inj x y := by
  intro hb
  simp only [byteNotRefinesB, Bool.or_eq_true] at h
  rcases h with ((((((h | h) | h) | h) | h) | h) | h) | h
  · exact not_bitIsRefinedBy_of_bitNotRefinesB h inj (hb 0 (by omega))
  · exact not_bitIsRefinedBy_of_bitNotRefinesB h inj (hb 1 (by omega))
  · exact not_bitIsRefinedBy_of_bitNotRefinesB h inj (hb 2 (by omega))
  · exact not_bitIsRefinedBy_of_bitNotRefinesB h inj (hb 3 (by omega))
  · exact not_bitIsRefinedBy_of_bitNotRefinesB h inj (hb 4 (by omega))
  · exact not_bitIsRefinedBy_of_bitNotRefinesB h inj (hb 5 (by omega))
  · exact not_bitIsRefinedBy_of_bitNotRefinesB h inj (hb 6 (by omega))
  · exact not_bitIsRefinedBy_of_bitNotRefinesB h inj (hb 7 (by omega))

/-- Lockstep O(N) check on byte lists (avoids O(N²) `Array.getD` in kernel reduction). -/
def byteListNotRefinesB : List MemByte → List MemByte → Bool
  | [], [] => false
  | x :: xs, y :: ys => byteNotRefinesB x y || byteListNotRefinesB xs ys
  | _, _ => true

theorem not_byteListRefined_of_byteListNotRefinesB :
    ∀ {xs ys : List MemByte}, byteListNotRefinesB xs ys = true → ∀ inj,
      ¬ (xs.length = ys.length ∧
        ∀ i < xs.length, MemByte.IsRefinedBy inj (xs.getD i MemByte.poison) (ys.getD i MemByte.poison))
  | [], [], h, _, _ => by simp [byteListNotRefinesB] at h
  | [], _ :: _, _, _, ⟨hs, _⟩ => by simp at hs
  | _ :: _, [], _, _, ⟨hs, _⟩ => by simp at hs
  | x :: xs, y :: ys, h, inj, ⟨hs, hb⟩ => by
    simp only [byteListNotRefinesB, Bool.or_eq_true] at h
    rcases h with h | h
    · exact not_byteIsRefinedBy_of_byteNotRefinesB h inj (hb 0 (Nat.zero_lt_succ _))
    · refine not_byteListRefined_of_byteListNotRefinesB h inj ⟨Nat.succ.inj hs, fun i hi => ?_⟩
      exact hb (i + 1) (Nat.succ_lt_succ hi)

/-- `true` only if no injection relates the byte arrays: different sizes, or a differing bit. -/
def bytesNotRefinesB (bX bY : Array MemByte) : Bool :=
  byteListNotRefinesB bX.toList bY.toList

theorem not_byteArrayIsRefinedBy_of_bytesNotRefinesB {bX bY : Array MemByte}
    (h : bytesNotRefinesB bX bY = true) (inj : MemoryInjection) : ¬ ByteArrayIsRefinedBy inj bX bY := by
  intro ⟨hs, hb⟩
  refine not_byteListRefined_of_byteListNotRefinesB h inj ⟨hs, fun i hi => ?_⟩
  simpa only [Array.getD_eq_getD_getElem?, List.getD_eq_getElem?_getD, ← Array.getElem?_toList] using hb i hi

/-- `true` only if no injection relates the objects two external calls observe. -/
def seenObjsNotRefinesB : List (AllocId × Array MemByte) → List (AllocId × Array MemByte) → Bool
  | [], [] => false
  | (_, bX) :: rX, (_, bY) :: rY => bytesNotRefinesB bX bY || seenObjsNotRefinesB rX rY
  | _, _ => true

theorem not_seenObjsIsRefinedBy_of_seenObjsNotRefinesB :
    ∀ {sX sY : List (AllocId × Array MemByte)}, seenObjsNotRefinesB sX sY = true → ∀ inj,
      ¬ SeenObjsIsRefinedBy inj sX sY
  | [], [], h, _, _ => by simp [seenObjsNotRefinesB] at h
  | [], _ :: _, _, _, hr => hr
  | _ :: _, [], _, _, hr => hr
  | (_, bX) :: rX, (_, bY) :: rY, h, inj, hr => by
    simp only [seenObjsNotRefinesB, Bool.or_eq_true] at h
    rcases h with h | h
    · exact not_byteArrayIsRefinedBy_of_bytesNotRefinesB h inj hr.2.1
    · exact not_seenObjsIsRefinedBy_of_seenObjsNotRefinesB h inj hr.2.2

/-- `true` only if no injection relates what two external calls observe. -/
def seenNotRefinesB (sX sY : Seen) : Bool := seenObjsNotRefinesB sX.objs sY.objs

theorem not_seenIsRefinedBy_of_seenNotRefinesB {sX sY : Seen} (h : seenNotRefinesB sX sY = true)
    (inj : MemoryInjection) : ¬ SeenIsRefinedBy inj sX sY :=
  fun hr => not_seenObjsIsRefinedBy_of_seenObjsNotRefinesB h inj hr.1

mutual
/-- `true` only if no injection relates the event lists (decided by evaluation). -/
def traceNotRefinesB : List TraceEvent → List TraceEvent → Bool
  | [], [] => false
  | eX :: rX, eY :: rY => eventNotRefinesB eX eY || traceNotRefinesB rX rY
  | _, _ => true
def eventNotRefinesB : TraceEvent → TraceEvent → Bool
  | .externalCall nX aX sX, .externalCall nY aY sY =>
    nX != nY || notRefinesListB aX aY || seenNotRefinesB sX sY
  | .externalCall .., _ | _, .externalCall .. => true
  | _, _ => false
end

theorem not_traceRefinedBy_of_traceNotRefinesB :
    ∀ (tX tY : List TraceEvent), traceNotRefinesB tX tY = true →
      ∀ inj, ¬ Trace.IsRefinedBy inj tX tY
  | [], [], h, _, _ => by simp [traceNotRefinesB] at h
  | [], _ :: _, _, _, hr => by simp [Trace.IsRefinedBy] at hr
  | _ :: _, [], _, _, hr => by simp [Trace.IsRefinedBy] at hr
  | eX :: rX, eY :: rY, h, inj, hr => by
    simp only [traceNotRefinesB, Bool.or_eq_true] at h
    simp only [Trace.IsRefinedBy] at hr
    rcases h with h | h
    · obtain ⟨hev, _⟩ := hr
      cases eX with
      | externalCall nX aX sX =>
        cases eY with
        | externalCall nY aY sY =>
          simp only [eventNotRefinesB, Bool.or_eq_true, bne_iff_ne, ne_eq] at h
          simp only [TraceEvent.IsRefinedBy] at hev
          rcases h with (h | h) | h
          · exact h hev.1
          · exact not_isRefinedByList_of_notRefinesListB aX aY h inj hev.2.1
          · exact not_seenIsRefinedBy_of_seenNotRefinesB h inj hev.2.2
        | _ => simp [TraceEvent.IsRefinedBy] at hev
      | _ => cases eY <;> simp_all [eventNotRefinesB, TraceEvent.IsRefinedBy]
    · exact not_traceRefinedBy_of_traceNotRefinesB rX rY h inj hr.2

/-- `true` on a halted configuration. -/
def _root_.LeanNanoLlvm.Semantics.Config.isHaltedB : Config → Bool
  | .halted _ _ => true
  | _ => false

/-- An interpreter run of the target that halts, with whatever events it emits. -/
theorem Terminates.of_runCfgO_halted (o : OracleState) (fuel : Nat) {c : Config}
    (hwf : Config.WellFormed c) (h : (runCfgO o fuel c).isHaltedB = true) :
    Terminates c (runTraceO o fuel c) (runCfgO o fuel c).haltedVal! (runCfgO o fuel c).haltedMem! := by
  have hs := runSteps_sound fuel o c hwf
  unfold runCfgO runTraceO at *
  revert h hs
  generalize (runSteps fuel o c).2.1 = cf
  intro h hs
  cases cf <;> simp_all [Config.isHaltedB, Config.haltedVal!, Config.haltedMem!, Terminates]

theorem Terminates.halted_self (v : RegisterValue) (m : MemoryState) :
    Terminates (.halted v m) [] v m := StarStep.refl _

theorem CanAbort.ub_self (msg : String) : CanAbort (.ub msg) := Or.inl ⟨[], msg, StarStep.refl _⟩

/-! ### Comparisons that hold wherever the moved objects are -/

theorem relocPtr_addrWidth (objs : AssocMap AllocId MemoryObject) (k0 : AllocId) (β : AllocId → Nat)
    (p : Pointer) : (relocPtr objs k0 β p).addrWidth = p.addrWidth := by
  unfold relocPtr
  split
  · split
    · split <;> rfl
    · rfl
  · rfl

/-- The provenance of a pointer into a moved object (`id ≥ k0`): its address depends on where. -/
def movedProv (k0 : AllocId) : Provenance → Bool
  | .concrete id => decide (k0 ≤ id)
  | _ => false

theorem relocPtr_of_not_moved {objs : AssocMap AllocId MemoryObject} {k0 : AllocId}
    {β : AllocId → Nat} {p : Pointer} (h : movedProv k0 p.prov = false) : relocPtr objs k0 β p = p := by
  unfold relocPtr
  cases hp : p.prov with
  | concrete id =>
    rw [hp] at h
    simp only [movedProv, decide_eq_false_iff_not] at h
    simp [h]
  | _ => rfl

/-- A pointer or an aggregate (what relocation may change). -/
def _root_.LeanNanoLlvm.Semantics.RegisterValue.isAggOrPtrB : RegisterValue → Bool
  | .ptr .. | .vector .. | .array .. | .struct .. => true
  | _ => false

theorem relocV_of_not_aggOrPtr {objs : AssocMap AllocId MemoryObject} {k0 : AllocId}
    {β : AllocId → Nat} : ∀ {v : RegisterValue}, v.isAggOrPtrB = false → relocV objs k0 β v = v
  | .bv .., _ | .float .., _ | .byte .., _ | .void, _ => by simp [relocV]
  | .ptr .., h | .vector .., h | .array .., h | .struct .., h => by
    simp [RegisterValue.isAggOrPtrB] at h

mutual
/-- `notRefinesB` that holds for the value relocated by any placement: the address of a pointer
into a moved object is not compared (its width and kind of provenance are). -/
def notRefinesRelocB (k0 : AllocId) : RegisterValue → RegisterValue → Bool
  | .ptr asx px, .ptr asy py =>
    !(asx == asy) ||
    match px, py with
    | .value a, .value b =>
      a.addrWidth != b.addrWidth || provNotRefinesB a.prov b.prov ||
        (!movedProv k0 a.prov && a.addr.toNat != b.addr.toNat)
    | .value _, .poison => true
    | .poison, _ => false
  | .vector tx esx, .vector ty esy => !(decide (tx = ty)) || notRefinesListRelocB k0 esx esy
  | .array tx esx, .array ty esy => !(decide (tx = ty)) || notRefinesListRelocB k0 esx esy
  | .struct px tsx fsx, .struct py tsy fsy =>
    !(px == py) || !(decide (tsx = tsy)) || notRefinesListRelocB k0 fsx fsy
  | .ptr .., .vector .. | .ptr .., .array .. | .ptr .., .struct .. => true
  | .vector .., .ptr .. | .array .., .ptr .. | .struct .., .ptr .. => true
  | vX, vY => !vX.isAggOrPtrB && notRefinesB vX vY
def notRefinesListRelocB (k0 : AllocId) : List RegisterValue → List RegisterValue → Bool
  | [], [] => false
  | x :: xs, y :: ys => notRefinesRelocB k0 x y || notRefinesListRelocB k0 xs ys
  | _, _ => true
end

mutual
theorem not_isRefinedBy_reloc_of_notRefinesRelocB {objs : AssocMap AllocId MemoryObject}
    {k0 : AllocId} {β : AllocId → Nat} :
    ∀ (vX vY : RegisterValue), notRefinesRelocB k0 vX vY = true →
      ∀ inj, ¬ RegisterValue.IsRefinedBy inj (relocV objs k0 β vX) vY
  | .ptr asx px, .ptr asy py, h, inj, hr => by
    cases px using PoisonOr.casesOn' with
    | poison =>
      cases py using PoisonOr.casesOn' <;>
        simp_all [notRefinesRelocB, relocV, RegisterValue.IsRefinedBy]
    | value a =>
      cases py using PoisonOr.casesOn' with
      | poison => simp [relocV, RegisterValue.IsRefinedBy] at hr
      | value b =>
        simp only [relocV, RegisterValue.IsRefinedBy] at hr
        simp only [notRefinesRelocB, Bool.or_eq_true, Bool.not_eq_true', beq_eq_false_iff_ne,
          ne_eq, bne_iff_ne, Bool.and_eq_true] at h
        rcases h with h | (h | h) | h
        · exact h hr.1
        · obtain ⟨_, ⟨hw, _⟩, _⟩ := hr
          rw [relocPtr_addrWidth] at hw
          exact h hw
        · obtain ⟨_, _, hp⟩ := hr
          rw [relocPtr_prov] at hp
          exact not_provIsRefinedBy_of_provNotRefinesB h inj hp
        · obtain ⟨hm, hne⟩ := h
          rw [relocPtr_of_not_moved hm] at hr
          obtain ⟨_, ⟨hw, ha⟩, _⟩ := hr
          obtain ⟨pa, wa, xa⟩ := a; obtain ⟨pb, wb, xb⟩ := b
          simp only at hw ha hne
          subst hw; subst ha; exact hne rfl
  | .vector tx esx, .vector ty esy, h, inj, hr => by
    simp only [notRefinesRelocB, Bool.or_eq_true, Bool.not_eq_true'] at h
    simp only [relocV, RegisterValue.IsRefinedBy] at hr
    rcases h with h | h
    · exact absurd hr.1 (by simpa using h)
    · exact not_isRefinedByList_reloc_of_notRefinesListRelocB esx esy h inj hr.2
  | .array tx esx, .array ty esy, h, inj, hr => by
    simp only [notRefinesRelocB, Bool.or_eq_true, Bool.not_eq_true'] at h
    simp only [relocV, RegisterValue.IsRefinedBy] at hr
    rcases h with h | h
    · exact absurd hr.1 (by simpa using h)
    · exact not_isRefinedByList_reloc_of_notRefinesListRelocB esx esy h inj hr.2
  | .struct px tsx fsx, .struct py tsy fsy, h, inj, hr => by
    simp only [notRefinesRelocB, Bool.or_eq_true, Bool.not_eq_true'] at h
    simp only [relocV, RegisterValue.IsRefinedBy] at hr
    rcases h with (h | h) | h
    · exact absurd hr.1 (by simpa using h)
    · exact absurd hr.2.1 (by simpa using h)
    · exact not_isRefinedByList_reloc_of_notRefinesListRelocB fsx fsy h inj hr.2.2
  | .ptr _ px, .vector .., _, _, hr | .ptr _ px, .array .., _, _, hr
  | .ptr _ px, .struct .., _, _, hr => by
    cases px using PoisonOr.casesOn' <;> simp [relocV, RegisterValue.IsRefinedBy] at hr
  | .vector .., .ptr .., _, _, hr | .array .., .ptr .., _, _, hr | .struct .., .ptr .., _, _, hr => by
    simp [relocV, RegisterValue.IsRefinedBy] at hr
  | .bv w x, vY, h, inj, hr | .float w x, vY, h, inj, hr | .byte w x, vY, h, inj, hr => by
    rw [relocV_of_not_aggOrPtr rfl] at hr
    exact not_isRefinedBy_of_notRefinesB _ vY
      (by cases vY <;> simp_all [notRefinesRelocB, RegisterValue.isAggOrPtrB]) inj hr
  | .void, vY, h, inj, hr => by
    rw [relocV_of_not_aggOrPtr rfl] at hr
    exact not_isRefinedBy_of_notRefinesB _ vY
      (by cases vY <;> simp_all [notRefinesRelocB, RegisterValue.isAggOrPtrB]) inj hr
  | .ptr .., .bv .., h, _, _ | .ptr .., .float .., h, _, _ | .ptr .., .byte .., h, _, _
  | .ptr .., .void, h, _, _ | .vector .., .bv .., h, _, _ | .vector .., .float .., h, _, _
  | .vector .., .byte .., h, _, _ | .vector .., .void, h, _, _ | .array .., .bv .., h, _, _
  | .array .., .float .., h, _, _ | .array .., .byte .., h, _, _ | .array .., .void, h, _, _
  | .struct .., .bv .., h, _, _ | .struct .., .float .., h, _, _ | .struct .., .byte .., h, _, _
  | .struct .., .void, h, _, _ => by simp [notRefinesRelocB, RegisterValue.isAggOrPtrB] at h
  | .vector .., .array .., _, _, hr | .vector .., .struct .., _, _, hr
  | .array .., .vector .., _, _, hr | .array .., .struct .., _, _, hr
  | .struct .., .vector .., _, _, hr | .struct .., .array .., _, _, hr => by
    simp [relocV, RegisterValue.IsRefinedBy] at hr
theorem not_isRefinedByList_reloc_of_notRefinesListRelocB {objs : AssocMap AllocId MemoryObject}
    {k0 : AllocId} {β : AllocId → Nat} :
    ∀ (xs ys : List RegisterValue), notRefinesListRelocB k0 xs ys = true →
      ∀ inj, ¬ RegisterValue.IsRefinedByList inj (relocVs objs k0 β xs) ys
  | [], [], h, _, _ => by simp [notRefinesListRelocB] at h
  | [], _ :: _, _, _, hr => by simp [relocVs, RegisterValue.IsRefinedByList] at hr
  | _ :: _, [], _, _, hr => by simp [relocVs, RegisterValue.IsRefinedByList] at hr
  | x :: xs, y :: ys, h, inj, hr => by
    simp only [notRefinesListRelocB, Bool.or_eq_true] at h
    simp only [relocVs, RegisterValue.IsRefinedByList] at hr
    rcases h with h | h
    · exact not_isRefinedBy_reloc_of_notRefinesRelocB x y h inj hr.1
    · exact not_isRefinedByList_reloc_of_notRefinesListRelocB xs ys h inj hr.2
end

/-- `eventNotRefinesB` that holds for the event relocated by any placement. -/
def eventNotRefinesRelocB (k0 : AllocId) : TraceEvent → TraceEvent → Bool
  | .externalCall nX aX sX, .externalCall nY aY sY =>
    nX != nY || notRefinesListRelocB k0 aX aY || seenNotRefinesB sX sY
  | .externalCall .., _ | _, .externalCall .. => true
  | _, _ => false

/-- `traceNotRefinesB` that holds for every relocated variant of the trace (`TrVar`). -/
def traceNotRefinesRelocB (k0 : AllocId) : List TraceEvent → List TraceEvent → Bool
  | [], [] => false
  | eX :: rX, eY :: rY => eventNotRefinesRelocB k0 eX eY || traceNotRefinesRelocB k0 rX rY
  | _, _ => true

theorem not_eventRefinedBy_reloc {k0 : AllocId} {objs : AssocMap AllocId MemoryObject}
    {β : AllocId → Nat} {e eY : TraceEvent} (h : eventNotRefinesRelocB k0 e eY = true)
    (inj : MemoryInjection) : ¬ TraceEvent.IsRefinedBy inj (relocEv objs k0 β e) eY := by
  intro hr
  cases e with
  | externalCall nX aX sX =>
    cases eY with
    | externalCall nY aY sY =>
      simp only [relocEv, TraceEvent.IsRefinedBy] at hr
      simp only [eventNotRefinesRelocB, Bool.or_eq_true, bne_iff_ne, ne_eq] at h
      rcases h with (h | h) | h
      · exact h hr.1
      · exact not_isRefinedByList_reloc_of_notRefinesListRelocB aX aY h inj hr.2.1
      · exact not_seenIsRefinedBy_of_seenNotRefinesB h inj hr.2.2
    | _ => simp [relocEv, TraceEvent.IsRefinedBy] at hr
  | _ => cases eY <;> simp_all [eventNotRefinesRelocB, relocEv, TraceEvent.IsRefinedBy]

theorem not_traceRefinedBy_of_TrVar {k0 : AllocId} :
    ∀ (tr tr0 tY : List TraceEvent), TrVar k0 tr tr0 → traceNotRefinesRelocB k0 tr0 tY = true →
      ∀ inj, ¬ Trace.IsRefinedBy inj tr tY
  | [], [], [], _, h, _, _ => by simp [traceNotRefinesRelocB] at h
  | [], [], _ :: _, _, _, _, hr => hr
  | e' :: r', e :: r, [], _, _, _, hr => hr
  | e' :: r', e :: r, eY :: rY, hv, h, inj, hr => by
    obtain ⟨⟨objs, β, rfl⟩, hv'⟩ := hv
    simp only [traceNotRefinesRelocB, Bool.or_eq_true] at h
    rcases h with h | h
    · exact not_eventRefinedBy_reloc h inj hr.1
    · exact not_traceRefinedBy_of_TrVar r' r rY hv' h inj hr.2
  | [], _ :: _, _, hv, _, _, _ | _ :: _, [], _, hv, _, _, _ => hv

theorem TrVar.length_eq {k0 : AllocId} :
    ∀ {tr tr0 : List TraceEvent}, TrVar k0 tr tr0 → tr.length = tr0.length
  | [], [], _ => rfl
  | _ :: _, _ :: _, h => by simp [TrVar.length_eq h.2]
  | [], _ :: _, h | _ :: _, [], h => False.elim h

/-- **Refutation by behaviours**: the target terminates with `(trY, vY)`; no run of the source (a
certified relocated run) aborts or terminates with a refinement of it. -/
theorem Config.IsRefinedBy.not_of_relocRunE {callerIds : List AllocId} {k0 : AllocId}
    {N : Nat} {cX cY : Config} {v vY : RegisterValue} {m mY : MemoryState} {trY : List TraceEvent}
    {n0 : Nat}
    (hrun : RelocRunE k0 N cX) (hfin : finalRun N cX = .halted v m)
    (hid : relocCfg k0 (fun _ => 0) n0 cX = cX) (hv : cX.relocValid k0 (fun _ => 0))
    (hfix : ∀ β, relocV m.objects k0 β v = v)
    (hT : Terminates cY trY vY mY)
    (hne : traceNotRefinesRelocB k0 (traceOf N cX) trY = true ∨ notRefinesB v vY = true) :
    ¬ Config.IsRefinedBy callerIds cX cY := by
  obtain ⟨hab, hterm⟩ := RelocRunE.outcomes hrun hfin (fun _ => 0) n0 hv
  rw [hid] at hab hterm
  intro hr
  obtain ⟨trX, retX, memX, inj, _, htX, htr, hret, _⟩ := hr.term_of_noAbort hab hT
  obtain ⟨hvar, β', rfl⟩ := hterm trX retX memX htX
  rw [hfix] at hret
  rcases hne with h | h
  · exact not_traceRefinedBy_of_TrVar _ _ _ hvar h inj htr
  · exact not_isRefinedBy_of_notRefinesB _ _ h inj hret

/-- An aborting target against a source certified by a relocated run (with events) that halts. -/
theorem Config.IsRefinedBy.not_of_relocRunE_abort {callerIds : List AllocId} {k0 : AllocId}
    {N : Nat} {cX cY : Config} {v : RegisterValue} {m : MemoryState} {n0 : Nat}
    (hrun : RelocRunE k0 N cX) (hfin : finalRun N cX = .halted v m)
    (hid : relocCfg k0 (fun _ => 0) n0 cX = cX) (hv : cX.relocValid k0 (fun _ => 0))
    (hY : CanAbort cY) :
    ¬ Config.IsRefinedBy callerIds cX cY := by
  obtain ⟨hab, _⟩ := RelocRunE.outcomes hrun hfin (fun _ => 0) n0 hv
  rw [hid] at hab
  intro hr
  exact hr.noAbort_right hab hY

/-! ## Section 8: Sources That Abort After Events

A source whose certified run (with events) ends in UB aborts after exactly its events, on every
relocation, and never terminates. Such a source is refined only by targets whose behaviours start
with a refinement of those events (an abort is UB only from where it happens); a target run that
does not is a refutation (`Config.IsRefinedBy.not_of_relocRunE_aborts`). -/

/-- `true` only if `tX` refines no prefix of `tY` (decided by evaluation): `tY` is shorter, or its
first `tX.length` events are not refined by `tX`. -/
def tracePrefixNotB (tX tY : List TraceEvent) : Bool :=
  tY.length < tX.length || traceNotRefinesB tX (tY.take tX.length)

theorem Trace.IsRefinedBy.length_eq {inj : MemoryInjection} :
    ∀ {a b : List TraceEvent}, Trace.IsRefinedBy inj a b → a.length = b.length
  | [], [], _ => rfl
  | _ :: _, _ :: _, h => by simp [Trace.IsRefinedBy.length_eq h.2]
  | [], _ :: _, h | _ :: _, [], h => False.elim h

/-- `tracePrefixNotB` that holds for every relocated variant of `tX`. -/
def tracePrefixNotRelocB (k0 : AllocId) (tX tY : List TraceEvent) : Bool :=
  tY.length < tX.length || traceNotRefinesRelocB k0 tX (tY.take tX.length)

theorem not_prefix_of_TrVar {k0 : AllocId} {trX tX p q : List TraceEvent} (hv : TrVar k0 trX tX)
    (h : tracePrefixNotRelocB k0 tX (p ++ q) = true) (inj : MemoryInjection) :
    ¬ Trace.IsRefinedBy inj trX p := by
  intro hr
  have hl := Trace.IsRefinedBy.length_eq hr
  have hl0 := TrVar.length_eq hv
  simp only [tracePrefixNotRelocB, Bool.or_eq_true, decide_eq_true_eq, List.length_append] at h
  rcases h with h | h
  · omega
  · have : (p ++ q).take tX.length = p := by rw [← hl0, hl]; simp
    rw [this] at h
    exact not_traceRefinedBy_of_TrVar _ _ _ hv h inj hr

theorem not_prefix_of_tracePrefixNotB {tX p q : List TraceEvent} (h : tracePrefixNotB tX (p ++ q) = true)
    (inj : MemoryInjection) : ¬ Trace.IsRefinedBy inj tX p := by
  intro hr
  have hl := Trace.IsRefinedBy.length_eq hr
  simp only [tracePrefixNotB, Bool.or_eq_true, decide_eq_true_eq, List.length_append] at h
  rcases h with h | h
  · omega
  · have : (p ++ q).take tX.length = p := by rw [hl]; simp
    rw [this] at h
    exact not_traceRefinedBy_of_traceNotRefinesB _ _ h inj hr

/-- Every run of a valid relocation of a certified run ending in UB is running, or has aborted
after the run's events; none terminates. -/
theorem RelocRunE.outcomes_ub {k0 : AllocId} {N : Nat} {c : Config} {msg : String}
    (hrun : RelocRunE k0 N c) (hfin : finalRun N c = .ub msg)
    (β : AllocId → Nat) (n : Nat) (hv : c.relocValid k0 β) :
    (∀ t, AbortsAfter (relocCfg k0 β n c) t → TrVar k0 t (traceOf N c)) ∧
    ∀ tr ret mem, ¬ Terminates (relocCfg k0 β n c) tr ret mem := by
  have hfinR : (finalRun N c).isRunningB = false := by rw [hfin]; rfl
  -- where a run can end
  have hend : ∀ tr x, StarStep (relocCfg k0 β n c) tr x →
      (∃ st, x = .running st) ∨ (TrVar k0 tr (traceOf N c) ∧ x.erase = (Config.ub msg).erase) := by
    intro tr x hs
    obtain ⟨j, hj, htr, β', n', hx⟩ := RelocRunE.reach N c hrun hfinR β n hv tr x hs
    rcases Nat.lt_or_eq_of_le hj with hlt | rfl
    · have hr := RelocRunE.running_before N c hrun j hlt
      obtain ⟨st, hst⟩ : ∃ st, finalRun j c = .running st := by
        cases h : finalRun j c <;> simp_all [Config.isRunningB]
      rw [hst] at hx
      exact Or.inl ⟨_, Config.eq_of_erase_running hx⟩
    · rw [hfin] at hx
      exact Or.inr ⟨htr, by simpa [relocCfg] using hx⟩
  refine ⟨?_, ?_⟩
  · rintro t (⟨m, hs⟩ | ⟨e, hs⟩)
    · rcases hend t _ hs with ⟨st, h⟩ | ⟨htr, _⟩
      · cases h
      · exact htr
    · rcases hend t _ hs with ⟨st, h⟩ | ⟨_, he⟩
      · cases h
      · simp [Config.erase] at he
  · intro tr ret mem hs
    rcases hend tr _ hs with ⟨st, h⟩ | ⟨_, he⟩
    · cases h
    · simp [Config.erase] at he

theorem tgtBehaviour_terminates {cY : Config} {trY : List TraceEvent} {vY : RegisterValue}
    {mY : MemoryState} (h : Terminates cY trY vY mY) :
    (∃ vY mY, Terminates cY trY vY mY) ∨ AbortsAfter cY trY := Or.inl ⟨vY, mY, h⟩

theorem tgtBehaviour_aborts {cY : Config} {trY : List TraceEvent} (h : AbortsAfter cY trY) :
    (∃ vY mY, Terminates cY trY vY mY) ∨ AbortsAfter cY trY := Or.inr h

/-- **Refutation of a source that aborts after events**: every run of the source aborts after its
events `traceOf N cX` and none terminates; the target terminates or aborts after events `trY`
that do not start with a refinement of them, so the target's behaviour is no source behaviour and
follows no abort of the source. -/
theorem Config.IsRefinedBy.not_of_relocRunE_aborts {callerIds : List AllocId} {k0 : AllocId}
    {N : Nat} {cX cY : Config} {msg : String} {trY : List TraceEvent} {n0 : Nat}
    (hrun : RelocRunE k0 N cX) (hfin : finalRun N cX = .ub msg)
    (hid : relocCfg k0 (fun _ => 0) n0 cX = cX) (hv : cX.relocValid k0 (fun _ => 0))
    (hY : (∃ vY mY, Terminates cY trY vY mY) ∨ AbortsAfter cY trY)
    (hne : tracePrefixNotRelocB k0 (traceOf N cX) trY = true) :
    ¬ Config.IsRefinedBy callerIds cX cY := by
  obtain ⟨hab, hterm⟩ := RelocRunE.outcomes_ub hrun hfin (fun _ => 0) n0 hv
  rw [hid] at hab hterm
  have hnotAB : ¬ Config.AbortsBefore callerIds cX trY := by
    rintro ⟨trX, p, q, inj, rfl, _, habX, hr⟩
    exact not_prefix_of_TrVar (hab trX habX) hne inj hr
  intro hr
  rcases hY with ⟨vY, mY, hT⟩ | habY
  · rcases hr.2.1 trY vY mY hT with ⟨trX, retX, memX, _, _, htX, _⟩ | habX
    · exact hterm trX retX memX htX
    · exact hnotAB habX
  · exact hnotAB (hr.1 trY habY)
end LeanNanoLlvm.Refinement
