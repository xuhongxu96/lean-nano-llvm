import LeanNanoLlvm.Refinement.Refutation.Lemmas

/-! # Relocation: Certifying Sources That Allocate

The relational semantics places an `alloca` (or heap) object at *any* valid address, so a source
that allocates has one run per placement, and a refutation must cover all of them. The interpreter
makes one placement. This file shows that, as long as the run never looks at where its objects
are, every other placement behaves the same.

A relocated configuration `relocCfg k0 β n c` is `c` with every object `id ≥ k0` (the objects the
source allocated) moved to base address `β id`, every pointer into such an object moved with it,
and the bump pointer set to `n`. A certified run (`RelocRun`) shows, step by step, that every
successor of a relocated configuration is a relocated configuration of the interpreter's successor
(`RelocStep`); so every run of the source, for every placement, is a relocated interpreter run
(`RelocRun.reach`), and a refutation against the interpreter's final configuration covers them all.

A step is certified either by kernel evaluation with `β`, `n` and the oracle free variables (the
step does not inspect a moved address: `RelocStep.of_exec`), or by a lemma for the steps that do
(`alloca`, memory accesses). A step that observes an address (`ptrtoint`, storing a moved pointer,
an alignment the object does not guarantee, ...) has no certificate, and the refutation fails
rather than over-claiming. -/

namespace LeanNanoLlvm.Refinement

open LeanNanoLlvm AST Semantics

/-! ## Section 1: Relocation -/

/-- Move a pointer into an object `id ≥ k0` from the object's base address in `objs` to `β id`. -/
def relocPtr (objs : AssocMap AllocId MemoryObject) (k0 : AllocId) (β : AllocId → Nat)
    (p : Pointer) : Pointer :=
  match p.prov with
  | .concrete id =>
    if k0 ≤ id then
      match objs.get? id with
      | some mo => ⟨p.prov, p.addrWidth,
          p.addr - BitVec.ofNat p.addrWidth mo.baseAddr + BitVec.ofNat p.addrWidth (β id)⟩
      | none => p
    else p
  | _ => p

mutual
/-- Relocate the pointers in a value. -/
def relocV (objs : AssocMap AllocId MemoryObject) (k0 : AllocId) (β : AllocId → Nat) :
    RegisterValue → RegisterValue
  | .ptr as (.value p) => .ptr as (.value (relocPtr objs k0 β p))
  | .vector t es => .vector t (relocVs objs k0 β es)
  | .array t es => .array t (relocVs objs k0 β es)
  | .struct pk ts es => .struct pk ts (relocVs objs k0 β es)
  | v => v
/-- Relocate the pointers in a list of values. -/
def relocVs (objs : AssocMap AllocId MemoryObject) (k0 : AllocId) (β : AllocId → Nat) :
    List RegisterValue → List RegisterValue
  | [] => []
  | v :: vs => relocV objs k0 β v :: relocVs objs k0 β vs
end

/-- Move the objects `id ≥ k0` to `β id`. -/
def relocObjs (k0 : AllocId) (β : AllocId → Nat) (objs : AssocMap AllocId MemoryObject) :
    AssocMap AllocId MemoryObject :=
  objs.mapVals fun id mo => if k0 ≤ id then { mo with baseAddr := β id } else mo

/-- Relocated memory: objects moved, bump pointer `n`, bytes unchanged (a certified run stores no
moved pointer). -/
def relocMem (k0 : AllocId) (β : AllocId → Nat) (n : Nat) (m : MemoryState) : MemoryState :=
  { m with nextAddr := n, objects := relocObjs k0 β m.objects }

def relocFrame (objs : AssocMap AllocId MemoryObject) (k0 : AllocId) (β : AllocId → Nat)
    (f : CallFrame) : CallFrame :=
  { f with registers := f.registers.mapVals fun _ v => relocV objs k0 β v }

/-- Relocate the pointer arguments of the external calls made so far (what they observed is bytes,
which a certified run never makes hold a moved pointer). -/
abbrev relocHist (objs : AssocMap AllocId MemoryObject) (k0 : AllocId) (β : AllocId → Nat)
    (h : List ExtCall) : List ExtCall :=
  -- by cases on the history first: the kernel then reduces an empty history (the common case)
  -- without comparing the object tables of the configurations it relates
  match h with
  | [] => []
  | c :: t => (c.1, relocVs objs k0 β c.2.1, c.2.2) :: t.map fun c => (c.1, relocVs objs k0 β c.2.1, c.2.2)

theorem relocHist_eq_map (objs : AssocMap AllocId MemoryObject) (k0 : AllocId) (β : AllocId → Nat)
    (h : List ExtCall) :
    relocHist objs k0 β h = h.map fun c => (c.1, relocVs objs k0 β c.2.1, c.2.2) := by
  cases h <;> rfl

/-- Relocated configuration (pointers are moved relative to the bases in `c`'s own memory). -/
def relocCfg (k0 : AllocId) (β : AllocId → Nat) (n : Nat) : Config → Config
  | .running st => .running { st with
      frames := st.frames.map (relocFrame st.memory.objects k0 β),
      memory := relocMem k0 β n st.memory,
      extHistory := relocHist st.memory.objects k0 β st.extHistory }
  | .halted v m => .halted (relocV m.objects k0 β v) (relocMem k0 β n m)
  | c => c

theorem relocCfg_isRunningB (k0 : AllocId) (β : AllocId → Nat) (n : Nat) (c : Config) :
    (relocCfg k0 β n c).isRunningB = c.isRunningB := by
  cases c <;> rfl

/-- The address facts a relocation must satisfy: a moved object stays aligned and inside its
address space (as `AllocSpec` guarantees for the placement it was created with). -/
def RelocValid (k0 : AllocId) (β : AllocId → Nat) (dl : DataLayout)
    (objs : AssocMap AllocId MemoryObject) : Prop :=
  ∀ e ∈ objs.entries, k0 ≤ e.1 →
    β e.1 % max 1 e.2.align = 0 ∧
    β e.1 + max 1 e.2.size < 1 <<< dl.getAddressSizeInBits e.2.addrSpace ∧
    1 ≤ β e.1

/-- An object's base address after relocation. -/
def newBase (k0 : AllocId) (β : AllocId → Nat) (id : AllocId) (mo : MemoryObject) : Nat :=
  if k0 ≤ id then β id else mo.baseAddr

/-- The objects stay pairwise disjoint after relocation (as `AllocSpec` placed them). -/
def RelocDisj (k0 : AllocId) (β : AllocId → Nat) (objs : AssocMap AllocId MemoryObject) : Prop :=
  ∀ i j mi mj, objs.get? i = some mi → objs.get? j = some mj → i ≠ j →
    newBase k0 β i mi + max 1 mi.size ≤ newBase k0 β j mj ∨
    newBase k0 β j mj + max 1 mj.size ≤ newBase k0 β i mi

/-- `RelocValid` and `RelocDisj` for a configuration (no condition once it has stopped). -/
def _root_.LeanNanoLlvm.Semantics.Config.relocValid (k0 : AllocId) (β : AllocId → Nat) : Config → Prop
  | .running st => RelocValid k0 β st.dataLayout st.memory.objects ∧ RelocDisj k0 β st.memory.objects
  | _ => True

/-- The address-relevant shape of an object table. -/
def objGeometry (objs : AssocMap AllocId MemoryObject) : List (AllocId × Nat × Nat × Nat) :=
  objs.entries.map fun e => (e.1, e.2.align, e.2.size, e.2.addrSpace)

/-- Validity only depends on the geometry of the objects (in any order). -/
theorem RelocValid.of_geometry {k0 β dl dl'} {objs objs' : AssocMap AllocId MemoryObject}
    (hdl : dl' = dl) (hg : ∀ g ∈ objGeometry objs', g ∈ objGeometry objs)
    (h : RelocValid k0 β dl objs) : RelocValid k0 β dl' objs' := by
  intro e he hk
  have hm : (e.1, e.2.align, e.2.size, e.2.addrSpace) ∈ objGeometry objs :=
    hg _ (List.mem_map.mpr ⟨e, he, rfl⟩)
  obtain ⟨e', he', heq⟩ := List.mem_map.mp hm
  simp only [Prod.mk.injEq] at heq
  obtain ⟨h1, h2, h3, h4⟩ := heq
  have := h e' he' (h1 ▸ hk)
  rw [← h1, ← h2, ← h3, ← h4, hdl]
  exact this

/-- A table without relocatable objects makes every relocation valid. -/
theorem RelocValid.of_none {k0 β dl} {objs : AssocMap AllocId MemoryObject}
    (h : (objs.entries.all fun e => decide (e.1 < k0)) = true) : RelocValid k0 β dl objs := by
  intro e he hk
  have := List.all_eq_true.mp h e he
  simp only [decide_eq_true_eq] at this
  exact absurd hk (Nat.not_le.mpr this)

/-- No object of the configuration is relocatable (decidable form of initial validity). -/
def _root_.LeanNanoLlvm.Semantics.Config.noObjsFromB (k0 : AllocId) : Config → Bool
  | .running st => st.memory.objects.entries.all fun e => decide (e.1 < k0)
  | _ => true

/-- The objects of a table are pairwise disjoint (decidable, for the start of a run). -/
def objsDisjB (objs : AssocMap AllocId MemoryObject) : Bool :=
  objs.entries.all fun e1 => objs.entries.all fun e2 =>
    match objs.get? e1.1, objs.get? e2.1 with
    | some m1, some m2 => decide (e1.1 = e2.1) ||
        decide (m1.baseAddr + max 1 m1.size ≤ m2.baseAddr ∨ m2.baseAddr + max 1 m2.size ≤ m1.baseAddr)
    | _, _ => true

theorem RelocDisj.of_none {k0 β} {objs : AssocMap AllocId MemoryObject}
    (h : (objs.entries.all fun e => decide (e.1 < k0)) = true) (hd : objsDisjB objs = true) :
    RelocDisj k0 β objs := by
  intro i j mi mj hi hj hne
  have hei := AssocMap.mem_entries_of_get? _ hi
  have hej := AssocMap.mem_entries_of_get? _ hj
  have ki := List.all_eq_true.mp h _ hei
  have kj := List.all_eq_true.mp h _ hej
  simp only [decide_eq_true_eq] at ki kj
  have := List.all_eq_true.mp (List.all_eq_true.mp hd _ hei) _ hej
  simp only [hi, hj, Bool.or_eq_true, decide_eq_true_eq] at this
  simp only [newBase, if_neg (Nat.not_le.mpr ki), if_neg (Nat.not_le.mpr kj)]
  rcases this with h | h
  · exact absurd h hne
  · exact h

theorem _root_.LeanNanoLlvm.Semantics.Config.relocValid_of_noObjs {k0 β} {c : Config}
    (h : c.noObjsFromB k0 = true)
    (hd : (match c with | .running st => objsDisjB st.memory.objects | _ => true) = true) :
    c.relocValid k0 β := by
  cases c with
  | running st => exact ⟨RelocValid.of_none h, RelocDisj.of_none h hd⟩
  | _ => trivial

/-! ## Section 2: Certified Relocated Runs -/

/-- One certified step: every step of every valid relocation of `c` is, without an event, a valid
relocation of `d` (up to error messages). -/
def RelocStep (k0 : AllocId) (c d : Config) : Prop :=
  ∀ β n, c.relocValid k0 β → ∀ ev c', Step (relocCfg k0 β n c) ev c' →
    ev = none ∧ ∃ β' n', d.relocValid k0 β' ∧ c'.erase = (relocCfg k0 β' n' d).erase

/-- Each of the first `N` interpreter steps from `c` is a certified relocated step. -/
def RelocRun (k0 : AllocId) : Nat → Config → Prop
  | 0, _ => True
  | n + 1, c => c.isRunningB = true ∧ RelocStep k0 c (succCfg c) ∧ RelocRun k0 n (succCfg c)

theorem RelocRun.cons {k0 : AllocId} {n : Nat} {c : Config} (h1 : c.isRunningB = true)
    (h2 : RelocStep k0 c (succCfg c)) (h3 : RelocRun k0 n (succCfg c)) : RelocRun k0 (n + 1) c :=
  ⟨h1, h2, h3⟩

private theorem Config.erase_isRunningB (c : Config) : c.erase.isRunningB = c.isRunningB := by
  cases c <;> rfl

private theorem Config.not_running_of_erase {c d : Config} (h : c.erase = d.erase)
    (hd : d.isRunningB = false) : ∀ st, c ≠ .running st := by
  rintro st rfl
  have := congrArg Config.isRunningB h
  rw [Config.erase_isRunningB, Config.erase_isRunningB, hd] at this
  simp [Config.isRunningB] at this

/-- **Every run of every valid relocation of a certified run's start is a relocation of the
interpreter's run.** -/
theorem RelocRun.reach {k0 : AllocId} :
    ∀ (N : Nat) (c : Config), RelocRun k0 N c → (finalRun N c).isRunningB = false →
      ∀ β n, c.relocValid k0 β → ∀ tr x, StarStep (relocCfg k0 β n c) tr x →
        tr = [] ∧ ∃ j, j ≤ N ∧ ∃ β' n', x.erase = (relocCfg k0 β' n' (finalRun j c)).erase
  | 0, c, _, hfin, β, n, _, tr, x, hs => by
    have hst : ∀ st, relocCfg k0 β n c ≠ .running st := by
      intro st h
      have := relocCfg_isRunningB k0 β n c
      rw [h] at this; simp only [finalRun] at hfin; rw [hfin] at this; simp [Config.isRunningB] at this
    obtain ⟨rfl, rfl⟩ := StarStep.eq_of_stuck hs hst
    exact ⟨rfl, 0, Nat.le_refl _, β, n, rfl⟩
  | N + 1, c, ⟨_, hstep, hrest⟩, hfin, β, n, hv, tr, x, hs => by
    cases hs with
    | refl => exact ⟨rfl, 0, Nat.zero_le _, β, n, rfl⟩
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
        obtain ⟨htr, j, hj, β'', n'', hx⟩ := RelocRun.reach N (succCfg c) hrest hfin β' n' hv' tr' x hs'
        refine ⟨by simp [htr], j + 1, by omega, β'', n'', ?_⟩
        simpa only [finalRun] using hx
      | false =>
        have hd : (relocCfg k0 β' n' (succCfg c)).isRunningB = false := by
          rw [relocCfg_isRunningB]; exact hc1
        obtain ⟨rfl, rfl⟩ := StarStep.eq_of_stuck hs' (Config.not_running_of_erase hy hd)
        exact ⟨rfl, 1, by omega, β', n', by simpa only [finalRun] using hy⟩

/-- Along a certified run every configuration before the last is running. -/
theorem RelocRun.running_before {k0 : AllocId} :
    ∀ (N : Nat) (c : Config), RelocRun k0 N c → ∀ j, j < N → (finalRun j c).isRunningB = true
  | 0, _, _, j, hj => absurd hj (Nat.not_lt_zero _)
  | N + 1, c, ⟨h1, _, hrest⟩, j, hj => by
    cases j with
    | zero => exact h1
    | succ j => exact RelocRun.running_before N (succCfg c) hrest j (by omega)

/-- What a certified run ending in `halted v m` says about every run of the source. -/
theorem RelocRun.outcomes {k0 : AllocId} {N : Nat} {c : Config} {v : RegisterValue} {m : MemoryState}
    (hrun : RelocRun k0 N c) (hfin : finalRun N c = .halted v m)
    (β : AllocId → Nat) (n : Nat) (hv : c.relocValid k0 β) :
    ¬ CanAbort (relocCfg k0 β n c) ∧
    ∀ tr ret mem, Terminates (relocCfg k0 β n c) tr ret mem →
      tr = [] ∧ ∃ β' n', ret = relocV m.objects k0 β' v ∧ mem = relocMem k0 β' n' m := by
  have hfinR : (finalRun N c).isRunningB = false := by rw [hfin]; rfl
  have hshape : ∀ tr x, StarStep (relocCfg k0 β n c) tr x →
      tr = [] ∧ ((∃ st, x = .running st) ∨ ∃ β' n', x = relocCfg k0 β' n' (.halted v m)) := by
    intro tr x hs
    obtain ⟨htr, j, hj, β', n', hx⟩ := RelocRun.reach N c hrun hfinR β n hv tr x hs
    refine ⟨htr, ?_⟩
    rcases Nat.lt_or_eq_of_le hj with hlt | rfl
    · have hr := RelocRun.running_before N c hrun j hlt
      obtain ⟨st, hst⟩ : ∃ st, finalRun j c = .running st := by
        cases h : finalRun j c <;> simp_all [Config.isRunningB]
      rw [hst] at hx
      exact Or.inl ⟨_, Config.eq_of_erase_running hx⟩
    · rw [hfin] at hx
      exact Or.inr ⟨β', n', Config.eq_of_erase_halted hx⟩
  refine ⟨?_, ?_⟩
  · rintro (⟨tr, msg, hs⟩ | ⟨tr, err, hs⟩)
    · rcases (hshape tr _ hs).2 with ⟨st, h⟩ | ⟨_, _, h⟩ <;> cases h
    · rcases (hshape tr _ hs).2 with ⟨st, h⟩ | ⟨_, _, h⟩ <;> cases h
  · intro tr ret mem hs
    obtain ⟨htr, hx⟩ := hshape tr _ hs
    rcases hx with ⟨st, h⟩ | ⟨β', n', h⟩
    · cases h
    · simp only [relocCfg, Config.halted.injEq] at h
      exact ⟨htr, β', n', h.1, h.2⟩

/-- **Refutation against a source certified by a relocated run** whose final value has no moved
pointer, for a halted target. -/
theorem Config.IsRefinedBy.not_of_relocRun_halted {callerIds : List AllocId} {k0 : AllocId}
    {N : Nat} {cX : Config} {v vY : RegisterValue} {m mY : MemoryState} {n0 : Nat}
    (hrun : RelocRun k0 N cX) (hfin : finalRun N cX = .halted v m)
    (hid : relocCfg k0 (fun _ => 0) n0 cX = cX) (hv : cX.relocValid k0 (fun _ => 0))
    (hfix : ∀ β, relocV m.objects k0 β v = v)
    (hne : ∀ inj, ¬ RegisterValue.IsRefinedBy inj v vY) :
    ¬ Config.IsRefinedBy callerIds cX (.halted vY mY) := by
  obtain ⟨hab, hterm⟩ := RelocRun.outcomes hrun hfin (fun _ => 0) n0 hv
  rw [hid] at hab hterm
  intro hr
  obtain ⟨trX, retX, memX, inj, _, htX, _, hret, _⟩ := hr.term_of_noAbort hab (StarStep.refl _)
  obtain ⟨_, β', _, rfl, _⟩ := hterm trX retX memX htX
  rw [hfix] at hret
  exact hne inj hret

/-- **Refutation against a source certified by a relocated run** that halts, for an aborting
target: the source can never abort. -/
theorem Config.IsRefinedBy.not_of_relocRun_ub {callerIds : List AllocId} {k0 : AllocId}
    {N : Nat} {cX : Config} {v : RegisterValue} {m : MemoryState} {n0 : Nat} {msg : String}
    (hrun : RelocRun k0 N cX) (hfin : finalRun N cX = .halted v m)
    (hid : relocCfg k0 (fun _ => 0) n0 cX = cX) (hv : cX.relocValid k0 (fun _ => 0)) :
    ¬ Config.IsRefinedBy callerIds cX (.ub msg) := by
  obtain ⟨hab, _⟩ := RelocRun.outcomes hrun hfin (fun _ => 0) n0 hv
  rw [hid] at hab
  intro hr
  exact hr.noAbort_right hab (Or.inl ⟨[], msg, StarStep.refl _⟩)

/-! ## Section 3: Steps Certified by Kernel Evaluation -/

/-- Validity carries over a step that creates no object (decidable on the interpreter's run). -/
def geometryKept (c d : Config) : Bool :=
  match c, d with
  | .running s, .running s' =>
    decide (s'.dataLayout = s.dataLayout) &&
      (objGeometry s'.memory.objects).all (fun g => (objGeometry s.memory.objects).contains g) &&
      (s'.memory.objects.entries.all fun e =>
        match s'.memory.objects.get? e.1, s.memory.objects.get? e.1 with
        | some a, some b => decide (a.baseAddr = b.baseAddr ∧ a.size = b.size)
        | none, _ => true
        | some _, none => false)
  | _, .running _ => false
  | _, _ => true

theorem RelocDisj.of_kept {k0 β} {objs objs' : AssocMap AllocId MemoryObject}
    (hk : (objs'.entries.all fun e =>
        match objs'.get? e.1, objs.get? e.1 with
        | some a, some b => decide (a.baseAddr = b.baseAddr ∧ a.size = b.size)
        | none, _ => true
        | some _, none => false) = true)
    (h : RelocDisj k0 β objs) : RelocDisj k0 β objs' := by
  have back : ∀ i mi, objs'.get? i = some mi → ∃ mo, objs.get? i = some mo ∧
      mi.baseAddr = mo.baseAddr ∧ mi.size = mo.size := by
    intro i mi hi
    have := List.all_eq_true.mp hk _ (AssocMap.mem_entries_of_get? _ hi)
    simp only [hi] at this
    cases ho : objs.get? i with
    | none => simp [ho] at this
    | some mo =>
      simp only [ho, decide_eq_true_eq] at this
      exact ⟨mo, rfl, this.1, this.2⟩
  intro i j mi mj hi hj hne
  obtain ⟨a, ha, hab, has⟩ := back i mi hi
  obtain ⟨b, hb, hbb, hbs⟩ := back j mj hj
  have := h i j a b ha hb hne
  simp only [newBase] at this ⊢
  rw [hab, has, hbb, hbs]
  exact this

theorem _root_.LeanNanoLlvm.Semantics.Config.relocValid_of_geometryKept {k0 β} {c d : Config} (h : geometryKept c d = true)
    (hv : c.relocValid k0 β) : d.relocValid k0 β := by
  cases d with
  | running s' =>
    cases c with
    | running s =>
      simp only [geometryKept, Bool.and_eq_true] at h
      obtain ⟨⟨h1, h2⟩, h3⟩ := h
      simp only [decide_eq_true_eq] at h1
      simp only [List.all_eq_true, List.contains_iff_mem] at h2
      exact ⟨RelocValid.of_geometry h1 h2 hv.1, RelocDisj.of_kept h3 hv.2⟩
    | _ => simp [geometryKept] at h
  | _ => trivial

/-- **A step that does not inspect moved addresses**, certified by kernel evaluation of the
interpreter on the relocated configuration, with the oracle, `β` and `n` free variables: every
relocation steps (by determinism, `Step.det_of_exec`) to the same relocation of the successor. -/
theorem RelocStep.of_exec {k0 : AllocId} {c : Config} (hrun : c.isRunningB = true)
    (hcf : ∀ β n, (relocCfg k0 β n c).nextChoiceFree = true)
    (hex : ∀ o β n, (execStep o (relocCfg k0 β n c)).1 = none ∧
      (execStep o (relocCfg k0 β n c)).2.1.erase = (relocCfg k0 β n (succCfg c)).erase)
    (hgeo : geometryKept c (succCfg c) = true) : RelocStep k0 c (succCfg c) := by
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

/-! ## Section 4: Allocation

A relocated `alloca` may be placed anywhere valid; the successor is the interpreter's successor
with the new object moved there. It cannot fail for lack of space while the objects' total size
leaves room, wherever they were placed (`MemoryState.placement_exists`). -/

theorem alignTo_le_add (n a : Nat) (ha : 1 ≤ a) : DataLayout.alignTo n a + 1 ≤ n + a := by
  unfold DataLayout.alignTo
  split
  · omega
  · have := Nat.div_mul_le_self (n + a - 1) a
    omega

private theorem sum_map_of_mem {α : Type} [BEq α] [LawfulBEq α] (f : α → Nat) {l : List α} {p : α}
    (hp : p ∈ l) : (l.map f).sum = f p + ((l.erase p).map f).sum := by
  induction l with
  | nil => simp at hp
  | cons q t ih =>
    by_cases hqp : q = p
    · subst hqp; simp
    · have hpt : p ∈ t := by
        rcases List.mem_cons.mp hp with h | h
        · exact absurd h.symm hqp
        · exact h
      rw [List.erase_cons_tail (by intro h; exact hqp (eq_of_beq h))]
      simp only [List.map_cons, List.sum_cons]
      rw [ih hpt]; omega

/-- What one existing object `(base, len)` can cost the first-fit sweep. -/
def placementCost (s a : Nat) (p : Nat × Nat) : Nat := p.2 + s + a

/-- First-fit sweep: below the budget, some aligned address avoids every interval `[b, b+len)`. -/
theorem placement_sweep (s a L : Nat) (ha : 1 ≤ a) :
    ∀ (k : Nat) (l : List (Nat × Nat)) (x : Nat), l.length ≤ k →
      1 ≤ x → x % a = 0 → x + s + (l.map (placementCost s a)).sum < L →
      ∃ y, x ≤ y ∧ y % a = 0 ∧ y + s < L ∧ ∀ p ∈ l, y + s ≤ p.1 ∨ p.1 + p.2 ≤ y
  | k, l, x, hk, h1, h2, h3 => by
    by_cases hov : ∃ p ∈ l, p.1 < x + s ∧ x < p.1 + p.2
    · obtain ⟨p, hp, hlo, hhi⟩ := hov
      cases k with
      | zero =>
        cases l with
        | nil => simp at hp
        | cons _ _ => simp at hk
      | succ k =>
        have hsum := sum_map_of_mem (placementCost s a) hp
        simp only [placementCost] at hsum
        have hx1 : p.1 + p.2 ≤ DataLayout.alignTo (p.1 + p.2) a := MemoryState.alignTo_ge _ _
        have hx2 : DataLayout.alignTo (p.1 + p.2) a + 1 ≤ p.1 + p.2 + a := alignTo_le_add _ _ ha
        have hlen : (l.erase p).length ≤ k := by rw [List.length_erase_of_mem hp]; omega
        rw [hsum] at h3
        obtain ⟨y, hy1, hy2, hy3, hy4⟩ := placement_sweep s a L ha k (l.erase p)
          (DataLayout.alignTo (p.1 + p.2) a) hlen (by omega) (MemoryState.alignTo_mod _ _ ha)
          (by omega)
        refine ⟨y, by omega, hy2, hy3, fun q hq => ?_⟩
        by_cases hqp : q = p
        · subst hqp; exact Or.inr (by omega)
        · exact hy4 q ((List.mem_erase_of_ne hqp).mpr hq)
    · refine ⟨x, Nat.le_refl _, h2, by omega, fun p hp => ?_⟩
      have : ¬ (p.1 < x + s ∧ x < p.1 + p.2) := fun h => hov ⟨p, hp, h⟩
      omega

/-- The placement budget: room for the new object after every existing one. Only sizes and
alignments enter, so it holds for every relocation of a table if it holds for one. -/
def placementNeed (objs : AssocMap AllocId MemoryObject) (size align : Nat) : Nat :=
  DataLayout.alignTo 1 (max 1 align) + max 1 size +
    (objs.entries.map fun e => max 1 e.2.size + max 1 size + max 1 align).sum

theorem MemoryState.placement_exists {m : MemoryState} {dl : DataLayout} {size align as : Nat}
    (h : placementNeed m.objects size align < 1 <<< dl.getAddressSizeInBits as) :
    ∃ b, m.PlacementOk dl size align as b := by
  have hx : 1 ≤ DataLayout.alignTo 1 (max 1 align) := MemoryState.alignTo_ge 1 _
  have hl : ((m.objects.entries.map fun e => (e.2.baseAddr, max 1 e.2.size)).map
      (placementCost (max 1 size) (max 1 align))).sum =
      (m.objects.entries.map fun e => max 1 e.2.size + max 1 size + max 1 align).sum := by
    simp only [List.map_map, Function.comp_def, placementCost]
  obtain ⟨y, hy1, hy2, hy3, hy4⟩ := placement_sweep (max 1 size) (max 1 align) _
    (Nat.le_max_left _ _) _ (m.objects.entries.map fun e => (e.2.baseAddr, max 1 e.2.size)) _
    (Nat.le_refl _) hx (MemoryState.alignTo_mod _ _ (Nat.le_max_left _ _))
    (by rw [hl]; exact h)
  refine ⟨y, by omega, hy2, hy3, fun id mo hget => ?_⟩
  exact hy4 _ (List.mem_map.mpr ⟨(id, mo), AssocMap.mem_entries_of_get? _ hget, rfl⟩)

theorem placementNeed_relocObjs (k0 : AllocId) (β : AllocId → Nat)
    (objs : AssocMap AllocId MemoryObject) (size align : Nat) :
    placementNeed (relocObjs k0 β objs) size align = placementNeed objs size align := by
  simp only [placementNeed, relocObjs, AssocMap.mapVals, List.map_map, Function.comp_def]
  congr 2
  apply List.map_congr_left
  intro e _
  split <;> rfl

/-- The initial bytes and state of a new object. -/
def allocFill (cfg : SemanticsConfig) : MemInitKind → MemByte
  | .zeroed => MemByte.zero
  | .uninitialized => MemByte.uninitFor cfg
  | .poisoned => MemByte.poison

def allocState : MemInitKind → MemoryObjectState
  | .poisoned => .dead
  | _ => .alive

/-- What `allocate` fixes regardless of the placement (the fields of `AllocSpec` but the address
facts). -/
structure AllocShape (mem : MemoryState) (dl : DataLayout) (cfg : SemanticsConfig)
    (size align : Nat) (name : String) (addrSpace : Nat)
    (initKind : MemInitKind) (allocKind : MemAllocKind) (isConstant : Bool)
    (obj : MemoryObject) (mem' : MemoryState) : Prop where
  size_ok : MemoryState.exceedsMaxObjectSize dl size addrSpace = false
  mem_budget : cfg.maxMem = 0 ∨ mem.usedMem + max 1 size < cfg.maxMem
  id_eq : obj.allocId = mem.nextAllocId
  size_eq : obj.size = size
  align_eq : obj.align = max 1 align
  as_eq : obj.addrSpace = addrSpace
  name_eq : obj.name = name
  kind_eq : obj.allocKind = allocKind
  const_eq : obj.isConstant = isConstant
  state_eq : obj.state = allocState initKind
  bytes_eq : obj.bytes = Array.replicate size (allocFill cfg initKind)
  mem'_eq : mem' =
    ⟨mem.nextAllocId + 1, max mem.nextAddr (obj.baseAddr + max 1 size + 1),
     mem.usedMem + max 1 size, mem.objects.insert obj.allocId obj,
     mem.exposedGeneration, mem.exposedProvenances,
     mem.globalAddrs, mem.funcAddrs, mem.addrToFunc, mem.wildcardResolved,
     mem.inaccessible.filter (· != obj.allocId)⟩

theorem MemoryState.AllocSpec.shape {mem dl cfg size align name as initK allocK isC obj mem'}
    (h : MemoryState.AllocSpec mem dl cfg size align name as initK allocK isC obj mem') :
    AllocShape mem dl cfg size align name as initK allocK isC obj mem' :=
  ⟨h.size_ok, h.mem_budget, h.id_eq, h.size_eq, h.align_eq, h.as_eq, h.name_eq, h.kind_eq,
   h.const_eq, by have := h.state_eq; cases initK <;> exact this,
   by have := h.bytes_eq; cases initK <;> exact this, h.mem'_eq⟩

theorem MemoryState.allocate_shape {mem dl cfg size align name as initK allocK isC obj mem'}
    (h : mem.allocate dl cfg size align name as initK allocK isC = .ok (obj, mem')) :
    AllocShape mem dl cfg size align name as initK allocK isC obj mem' := by
  cases mem with
  | mk nextAllocId nextAddr usedMem objects exposedGeneration exposedProvenances globalAddrs funcAddrs addrToFunc wildcardResolved inaccessible =>
    simp only [MemoryState.allocate] at h
    split at h
    · simp at h
    · rename_i hSizeOk
      simp only [Bool.not_eq_true] at hSizeOk
      split at h
      · simp at h
      · rename_i hMemOk
        have hBudget : cfg.maxMem = 0 ∨ usedMem + max 1 size < cfg.maxMem := by
          simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, decide_eq_true_eq, not_and] at hMemOk
          by_cases h0 : cfg.maxMem = 0
          · exact Or.inl h0
          · have := hMemOk h0
            exact Or.inr (by omega)
        split at h
        · simp at h
        · simp only [Except.ok.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl⟩ := h
          exact ⟨hSizeOk, hBudget, rfl, rfl, rfl, rfl, rfl, rfl, rfl, by cases initK <;> rfl,
            by cases initK <;> rfl, rfl⟩

/-- Two allocations with the same parameters differ only in the base address. -/
theorem AllocShape.obj_eq {mem mem2 dl cfg size align name as initK allocK isC obj obj' m1 m2}
    (h : AllocShape mem dl cfg size align name as initK allocK isC obj m1)
    (h' : AllocShape mem2 dl cfg size align name as initK allocK isC obj' m2)
    (hid : mem2.nextAllocId = mem.nextAllocId) :
    obj' = { obj with baseAddr := obj'.baseAddr } := by
  obtain ⟨_, _, i1, s1, a1, as1, n1, k1, c1, st1, b1, _⟩ := h
  obtain ⟨_, _, i2, s2, a2, as2, n2, k2, c2, st2, b2, _⟩ := h'
  cases obj; cases obj'
  simp only [MemoryObject.mk.injEq]
  exact ⟨i2.trans (hid.trans i1.symm), trivial, s2.trans s1.symm, a2.trans a1.symm,
    as2.trans as1.symm, n2.trans n1.symm, st2.trans st1.symm, k2.trans k1.symm,
    c2.trans c1.symm, b2.trans b1.symm⟩

/-! ### Pointers into objects that do not exist yet -/

mutual
/-- Every concrete provenance in the value is below `bound`. -/
def ptrIdsBelow (bound : AllocId) : RegisterValue → Bool
  | .ptr _ (.value p) =>
    match p.prov with
    | .concrete id => decide (id < bound)
    | _ => true
  | .vector _ es => ptrIdsBelowL bound es
  | .array _ es => ptrIdsBelowL bound es
  | .struct _ _ es => ptrIdsBelowL bound es
  | _ => true
def ptrIdsBelowL (bound : AllocId) : List RegisterValue → Bool
  | [] => true
  | v :: vs => ptrIdsBelow bound v && ptrIdsBelowL bound vs
end

/-- Every register of every frame holds only pointers into objects below `bound`. -/
def framesPtrIdsBelow (bound : AllocId) (frames : List CallFrame) : Bool :=
  frames.all fun f => f.registers.entries.all fun e => ptrIdsBelow bound e.2

theorem relocPtr_congr {objs1 objs2 : AssocMap AllocId MemoryObject} {k0 : AllocId}
    {β1 β2 : AllocId → Nat} {bound : AllocId}
    (hag : ∀ i, i < bound → objs1.get? i = objs2.get? i ∧ β1 i = β2 i) (p : Pointer)
    (hp : (match p.prov with | .concrete id => decide (id < bound) | _ => true) = true) :
    relocPtr objs1 k0 β1 p = relocPtr objs2 k0 β2 p := by
  unfold relocPtr
  split
  · rename_i id hprov
    rw [hprov] at hp
    simp only [decide_eq_true_eq] at hp
    obtain ⟨h1, h2⟩ := hag id hp
    rw [h1, h2]
  · rfl

mutual
theorem relocV_congr {objs1 objs2 : AssocMap AllocId MemoryObject} {k0 : AllocId}
    {β1 β2 : AllocId → Nat} {bound : AllocId}
    (hag : ∀ i, i < bound → objs1.get? i = objs2.get? i ∧ β1 i = β2 i) :
    ∀ v, ptrIdsBelow bound v = true → relocV objs1 k0 β1 v = relocV objs2 k0 β2 v
  | .ptr as (.value p), h => by
    simp only [relocV]
    rw [relocPtr_congr hag p (by simpa only [ptrIdsBelow] using h)]
  | .ptr _ .poison, _ => rfl
  | .bv _ _, _ => rfl
  | .byte _ _, _ => rfl
  | .float _ _, _ => rfl
  | .void, _ => rfl
  | .vector t es, h => by
    simp only [relocV]; rw [relocVs_congr hag es (by simpa only [ptrIdsBelow] using h)]
  | .array t es, h => by
    simp only [relocV]; rw [relocVs_congr hag es (by simpa only [ptrIdsBelow] using h)]
  | .struct pk ts es, h => by
    simp only [relocV]; rw [relocVs_congr hag es (by simpa only [ptrIdsBelow] using h)]
theorem relocVs_congr {objs1 objs2 : AssocMap AllocId MemoryObject} {k0 : AllocId}
    {β1 β2 : AllocId → Nat} {bound : AllocId}
    (hag : ∀ i, i < bound → objs1.get? i = objs2.get? i ∧ β1 i = β2 i) :
    ∀ vs, ptrIdsBelowL bound vs = true → relocVs objs1 k0 β1 vs = relocVs objs2 k0 β2 vs
  | [], _ => rfl
  | v :: vs, h => by
    simp only [ptrIdsBelowL, Bool.and_eq_true] at h
    simp only [relocVs]
    rw [relocV_congr hag v h.1, relocVs_congr hag vs h.2]
end

theorem relocFrame_congr {objs1 objs2 : AssocMap AllocId MemoryObject} {k0 : AllocId}
    {β1 β2 : AllocId → Nat} {bound : AllocId}
    (hag : ∀ i, i < bound → objs1.get? i = objs2.get? i ∧ β1 i = β2 i) (f : CallFrame)
    (hf : (f.registers.entries.all fun e => ptrIdsBelow bound e.2) = true) :
    relocFrame objs1 k0 β1 f = relocFrame objs2 k0 β2 f := by
  simp only [relocFrame]
  rw [AssocMap.mapVals_congr _ (fun _ v => relocV objs1 k0 β1 v) (fun _ v => relocV objs2 k0 β2 v)
    (fun e he => relocV_congr (k0 := k0) hag e.2 (List.all_eq_true.mp hf e he))]

/-- Every pointer argument of the external calls made so far points into an object below `bound`. -/
def histPtrIdsBelow (bound : AllocId) (h : List ExtCall) : Bool :=
  h.all fun c => ptrIdsBelowL bound c.2.1

theorem relocHist_congr {objs1 objs2 : AssocMap AllocId MemoryObject} {k0 : AllocId}
    {β1 β2 : AllocId → Nat} {bound : AllocId}
    (hag : ∀ i, i < bound → objs1.get? i = objs2.get? i ∧ β1 i = β2 i) (h : List ExtCall)
    (hh : histPtrIdsBelow bound h = true) :
    relocHist objs1 k0 β1 h = relocHist objs2 k0 β2 h := by
  rw [relocHist_eq_map, relocHist_eq_map]
  apply List.map_congr_left
  intro c hc
  rw [relocVs_congr hag c.2.1 (List.all_eq_true.mp hh c hc)]

/-- A placement extended with the base `b` of a new object `id`. -/
def placeAt (β : AllocId → Nat) (id b : Nat) : AllocId → Nat := fun i => if i = id then b else β i

theorem relocObjs_insert_fresh {k0 : AllocId} {β : AllocId → Nat} {objs : AssocMap AllocId MemoryObject}
    {id : AllocId} {obj : MemoryObject} {b : Nat} (hk : k0 ≤ id)
    (hids : (objs.entries.all fun e => decide (e.1 < id)) = true) :
    relocObjs k0 (placeAt β id b) (objs.insert id obj) =
      (relocObjs k0 β objs).insert id { obj with baseAddr := b } := by
  unfold relocObjs
  rw [AssocMap.insert_mapVals]
  have hc : objs.mapVals (fun i mo => if k0 ≤ i then { mo with baseAddr := placeAt β id b i } else mo) =
      objs.mapVals (fun i mo => if k0 ≤ i then { mo with baseAddr := β i } else mo) := by
    apply AssocMap.mapVals_congr
    intro e he
    have := List.all_eq_true.mp hids e he
    simp only [decide_eq_true_eq] at this
    simp only [placeAt, if_neg (Nat.ne_of_lt this)]
  rw [hc]
  simp only [placeAt, if_pos hk, if_true]

/-- The count premise of the `alloca` rules is the interpreter's count when every evaluation of the
count expression gives it (and leaves memory unchanged). -/
theorem allocaCnt_fix {st' : MachineState} {regs : AssocMap Identifier RegisterValue}
    {numEl? : Option (LlvmType × Exp)} {count cnt : Nat} {m1 : MemoryState}
    (h : match numEl?, m1 with
      | none, m1 => count = 1 ∧ m1 = st'.memory
      | some (nTy, nExp), m1 => ∃ (w : Nat) (bv : BitVec w),
          EvalExp st'.dataLayout st'.config regs st'.memory nTy nExp (.ok (.bv w (.value bv), m1)) ∧
          count = bv.toNat)
    (hnone : numEl? = none → cnt = 1)
    (hEval : ∀ nTy nExp, numEl? = some (nTy, nExp) → ∃ (w : Nat) (bv : BitVec w), cnt = bv.toNat ∧
      ∀ r, EvalExp st'.dataLayout st'.config regs st'.memory nTy nExp r →
        r = .ok (.bv w (.value bv), st'.memory)) :
    count = cnt ∧ m1 = st'.memory := by
  cases numEl? with
  | none => exact ⟨h.1.trans (hnone rfl).symm, h.2⟩
  | some p =>
    obtain ⟨nTy, nExp⟩ := p
    obtain ⟨w, bv, hev, rfl⟩ := h
    obtain ⟨w', bv', hcnt', hall⟩ := hEval nTy nExp rfl
    have := hall _ hev
    simp only [Except.ok.injEq, Prod.mk.injEq, RegisterValue.bv.injEq] at this
    obtain ⟨⟨rfl, hb⟩, rfl⟩ := this
    refine ⟨?_, rfl⟩
    rw [hcnt']
    have hb' := congrArg PoisonOr.toOption (eq_of_heq hb)
    simp only [PoisonOr.value, Option.some.injEq] at hb'
    rw [hb']

/-- `allocaCnt_fix` for the form of the premise in `alloca_ok`. The count premise is the interpreter's count when every evaluation of the
count expression gives it (and leaves memory unchanged). -/
theorem allocaCnt_fix1 {st' : MachineState} {regs : AssocMap Identifier RegisterValue}
    {numEl? : Option (LlvmType × Exp)} {count cnt : Nat} {m1 : MemoryState}
    (h : match numEl? with
      | none => count = 1 ∧ m1 = st'.memory
      | some (nTy, nExp) => ∃ (w : Nat) (bv : BitVec w),
          EvalExp st'.dataLayout st'.config regs st'.memory nTy nExp (.ok (.bv w (.value bv), m1)) ∧
          count = bv.toNat)
    (hnone : numEl? = none → cnt = 1)
    (hEval : ∀ nTy nExp, numEl? = some (nTy, nExp) → ∃ (w : Nat) (bv : BitVec w), cnt = bv.toNat ∧
      ∀ r, EvalExp st'.dataLayout st'.config regs st'.memory nTy nExp r →
        r = .ok (.bv w (.value bv), st'.memory)) :
    count = cnt ∧ m1 = st'.memory := by
  cases numEl? with
  | none => exact ⟨h.1.trans (hnone rfl).symm, h.2⟩
  | some p =>
    obtain ⟨nTy, nExp⟩ := p
    obtain ⟨w, bv, hev, rfl⟩ := h
    obtain ⟨w', bv', hcnt', hall⟩ := hEval nTy nExp rfl
    have := hall _ hev
    simp only [Except.ok.injEq, Prod.mk.injEq, RegisterValue.bv.injEq] at this
    obtain ⟨⟨rfl, hb⟩, rfl⟩ := this
    refine ⟨?_, rfl⟩
    rw [hcnt']
    have hb' := congrArg PoisonOr.toOption (eq_of_heq hb)
    simp only [PoisonOr.value, Option.some.injEq] at hb'
    rw [hb']

/-- **An `alloca` with a constant count of one.** Every relocation of the source may place the new
object at any valid address; its successor is the interpreter's successor with the object moved
there (`placeAt`). It cannot fail: the size is fine and the budget holds (the interpreter's
allocation succeeded), and the space suffices wherever the other objects are (`placementNeed`). -/
theorem RelocStep.alloca {k0 : AllocId} {st : MachineState} {frame : CallFrame}
    {callers : List CallFrame} {rid : RawId} {rest : Code} {allocTy : LlvmType}
    {numEl? : Option (LlvmType × Exp)} {cnt : Nat}
    {align? : Option Nat} {as : Nat} {obj : MemoryObject} {mem' : MemoryState}
    (hfr : st.frames = frame :: callers)
    (hcode : frame.remainingCode = (.id rid, .alloca allocTy numEl? align? as) :: rest)
    (halloc : st.memory.allocate st.dataLayout st.config (st.dataLayout.typeAllocSize allocTy * cnt)
      (align?.getD (st.dataLayout.typePrefAlign allocTy)) rid.toString as
      (allocaInitKind frame.defn (.id rid)) .stack false = .ok (obj, mem'))
    (hsucc : succCfg (.running st) = finishRegInstr st frame callers rest (.id rid)
      (.ptr as (.value (MemoryState.derivePointer st.dataLayout obj))) mem'
      (obj.allocId :: frame.frameAllocas))
    (hnone : numEl? = none → cnt = 1)
    (hEval : ∀ nTy nExp, numEl? = some (nTy, nExp) → ∃ (w : Nat) (bv : BitVec w), cnt = bv.toNat ∧
      ∀ β n r, EvalExp st.dataLayout st.config (relocFrame st.memory.objects k0 β frame).registers
        (relocMem k0 β n st.memory) nTy nExp r → r = .ok (.bv w (.value bv), relocMem k0 β n st.memory))
    (hk0 : k0 ≤ st.memory.nextAllocId)
    (hids : (st.memory.objects.entries.all fun e => decide (e.1 < st.memory.nextAllocId)) = true)
    (hfresh : framesPtrIdsBelow st.memory.nextAllocId st.frames = true)
    (hhist : histPtrIdsBelow st.memory.nextAllocId st.extHistory = true)
    (hneed : placementNeed st.memory.objects (st.dataLayout.typeAllocSize allocTy * cnt)
      (align?.getD (st.dataLayout.typePrefAlign allocTy)) <
        1 <<< st.dataLayout.getAddressSizeInBits as) :
    RelocStep k0 (.running st) (succCfg (.running st)) := by
  have hsh := MemoryState.allocate_shape halloc
  rw [hsucc]
  intro β n hv ev c' hs
  obtain ⟨frames, mem, cfg, dl, fns, decls, ext, hist⟩ := st
  simp only at hfr hcode halloc hk0 hids hfresh hhist hneed hsh hv hEval
  subst hfr
  simp only [relocCfg, List.map_cons] at hs
  cases hs with
  | empty_stack h => simp at h
  | term h1 h2 _ _ =>
    simp only [List.cons.injEq] at h1
    obtain ⟨rfl, rfl⟩ := h1
    have h2' : frame.remainingCode = [] := h2
    rw [hcode] at h2'; cases h2'
  | instr h1 h2 h3 =>
    simp only [List.cons.injEq] at h1
    obtain ⟨rfl, rfl⟩ := h1
    have h2' : frame.remainingCode = _ := h2
    rw [hcode] at h2'
    simp only [List.cons.injEq, Prod.mk.injEq] at h2'
    obtain ⟨⟨rfl, rfl⟩, rfl⟩ := h2'
    -- the count of every rule is the interpreter's
    have hE : ∀ nTy nExp, numEl? = some (nTy, nExp) → ∃ (w : Nat) (bv : BitVec w), cnt = bv.toNat ∧
        ∀ r, EvalExp dl cfg (relocFrame mem.objects k0 β frame).registers (relocMem k0 β n mem) nTy nExp r →
          r = .ok (.bv w (.value bv), relocMem k0 β n mem) := fun nTy nExp hn => by
      obtain ⟨w, bv, h1, h2⟩ := hEval nTy nExp hn
      exact ⟨w, bv, h1, h2 β n⟩
    cases h3 with
    | alloca_count_err hev =>
      obtain ⟨w', bv', _, hall⟩ := hEval _ _ rfl
      cases hall β n _ hev
    | alloca_count_poison hev =>
      obtain ⟨w', bv', _, hall⟩ := hEval _ _ rfl
      have := hall β n _ hev
      simp only [Except.ok.injEq, Prod.mk.injEq, RegisterValue.bv.injEq] at this
      obtain ⟨⟨rfl, hb⟩, _⟩ := this
      cases eq_of_heq hb
    | alloca_count_nonint hev hni =>
      obtain ⟨w', bv', _, hall⟩ := hEval _ _ rfl
      have := hall β n _ hev
      simp only [Except.ok.injEq, Prod.mk.injEq] at this
      exact absurd this.1 (hni _ _)
    | alloca_bad_size hcnt hbad =>
      obtain ⟨rfl, rfl⟩ := allocaCnt_fix hcnt hnone hE
      rw [hsh.size_ok] at hbad; cases hbad
    | alloca_oom hcnt hoom =>
      obtain ⟨rfl, rfl⟩ := allocaCnt_fix hcnt hnone hE
      rcases hoom with ⟨h0, hge⟩ | hno
      · rcases hsh.mem_budget with h | h
        · exact absurd h h0
        · simp only [relocMem] at hge; omega
      · obtain ⟨b, hb⟩ := MemoryState.placement_exists (m := relocMem k0 β n mem) (dl := dl)
          (as := as) (by simp only [relocMem]; rw [placementNeed_relocObjs]; exact hneed)
        exact absurd hb (hno b)
    | alloca_ok hcnt hspec =>
      rename_i count m1 obj' mem''
      obtain ⟨rfl, rfl⟩ := allocaCnt_fix1 hcnt hnone hE
      have hsh' := MemoryState.AllocSpec.shape hspec
      have hid' : obj'.allocId = obj.allocId := by rw [hsh'.id_eq, hsh.id_eq]; rfl
      have hobj' := AllocShape.obj_eq hsh hsh' rfl
      have hk : k0 ≤ obj.allocId := by rw [hsh.id_eq]; exact hk0
      have hidsO : (mem.objects.entries.all fun e => decide (e.1 < obj.allocId)) = true := by
        rw [hsh.id_eq]; exact hids
      refine ⟨rfl, placeAt β obj.allocId obj'.baseAddr, mem''.nextAddr, ?_, ?_⟩
      · -- the extended placement is valid
        rw [hsh.mem'_eq]
        refine ⟨?_, ?_⟩
        · intro e he hke
          rcases AssocMap.mem_insert_entries _ _ _ e he with rfl | ⟨hne, hold⟩
          · have h1 := hspec.addr_aligned
            have h2 := hspec.addr_in_space
            have h3 := hspec.addr_pos
            simp only [placeAt, if_true, hsh.align_eq, hsh.size_eq, hsh.as_eq]
            exact ⟨by rw [Nat.max_eq_right (Nat.le_max_left 1 _)]; exact h1, h2, h3⟩
          · have := hv.1 e hold hke
            simp only [placeAt, if_neg hne]
            exact this
        · -- the new object is disjoint from every object (`AllocSpec.disjoint`), the others are
          have hnb : ∀ j mj, j ≠ obj.allocId →
              newBase k0 (placeAt β obj.allocId obj'.baseAddr) j mj = newBase k0 β j mj := by
            intro j mj hj; simp [newBase, placeAt, hj]
          have hnew : newBase k0 (placeAt β obj.allocId obj'.baseAddr) obj.allocId obj = obj'.baseAddr := by
            simp [newBase, placeAt, hk]
          have hdis : ∀ j mj, mem.objects.get? j = some mj →
              obj'.baseAddr + max 1 obj.size ≤ newBase k0 β j mj ∨
              newBase k0 β j mj + max 1 mj.size ≤ obj'.baseAddr := by
            intro j mj hj
            have := hspec.disjoint j { mj with baseAddr := newBase k0 β j mj } (by
              simp only [relocMem, relocObjs, AssocMap.get?_mapVals, hj, Option.map_some]
              simp only [newBase]; split <;> rfl)
            simp only at this
            simpa [hsh.size_eq] using this
          intro i j mi mj hi hj hne
          simp only [MachineState.withFramesAndMemory, AssocMap.get?_insert] at hi hj
          by_cases hio : obj.allocId = i
          · subst hio
            simp only [beq_self_eq_true, if_true, Option.some.injEq] at hi
            subst hi
            have hjo : (obj.allocId == j) = false := beq_false_of_ne hne
            simp only [hjo, Bool.false_eq_true, if_false] at hj
            rw [hnew, hnb j mj (Ne.symm hne)]
            exact hdis j mj hj
          · have hio' : (obj.allocId == i) = false := beq_false_of_ne hio
            simp only [hio', Bool.false_eq_true, if_false] at hi
            by_cases hjo : obj.allocId = j
            · subst hjo
              simp only [beq_self_eq_true, if_true, Option.some.injEq] at hj
              subst hj
              rw [hnew, hnb i mi (Ne.symm hio)]
              exact (hdis i mi hi).symm
            · have hjo' : (obj.allocId == j) = false := beq_false_of_ne hjo
              simp only [hjo', Bool.false_eq_true, if_false] at hj
              rw [hnb i mi (Ne.symm hio), hnb j mj (Ne.symm hjo)]
              exact hv.2 i j mi mj hi hj hne
      · -- the successor is the relocated interpreter successor
        simp only [finishRegInstr, relocCfg, MachineState.withFramesAndMemory, Config.erase,
          List.map_cons, Config.running.injEq, MachineState.mk.injEq]
        have hagree : ∀ i, i < mem.nextAllocId →
            mem'.objects.get? i = mem.objects.get? i ∧ placeAt β obj.allocId obj'.baseAddr i = β i := by
          intro i hi
          have hi : i < obj.allocId := hsh.id_eq ▸ hi
          rw [hsh.mem'_eq]
          simp only [AssocMap.get?_insert, placeAt, if_neg (Nat.ne_of_lt hi)]
          have : (obj.allocId == i) = false := beq_false_of_ne (Nat.ne_of_gt hi)
          simp [this]
        have hfr' := hfresh
        simp only [framesPtrIdsBelow, List.all_cons, Bool.and_eq_true] at hfr'
        refine ⟨List.cons_eq_cons.mpr ⟨?_, ?_⟩, ?_, trivial, trivial, trivial, trivial, trivial,
          relocHist_congr (fun i hi => ⟨(hagree i hi).1.symm, (hagree i hi).2.symm⟩) hist hhist⟩
        · -- the current frame
          cases frame
          simp only [relocFrame, CallFrame.advance, CallFrame.mk.injEq, true_and]
          refine ⟨?_, by simp [hid']⟩
          rw [AssocMap.insert_mapVals]
          rw [AssocMap.mapVals_congr _ (fun _ v => relocV mem'.objects k0 (placeAt β obj.allocId obj'.baseAddr) v)
            (fun _ v => relocV mem.objects k0 β v)
            (fun e he => relocV_congr (k0 := k0) hagree e.2 (List.all_eq_true.mp hfr'.1 e he))]
          congr 1
          -- the new pointer
          have hget : mem'.objects.get? obj.allocId = some obj := by
            rw [hsh.mem'_eq]; simp
          simp only [relocV, relocPtr, MemoryState.derivePointer, if_pos hk, hget, placeAt, if_true,
            BitVec.sub_self, BitVec.zero_add, hid']
          rw [hsh'.as_eq, hsh.as_eq]
        · -- the callers
          apply List.map_congr_left
          intro f hf
          exact (relocFrame_congr hagree f (List.all_eq_true.mp hfr'.2 f hf)).symm
        · -- the memory
          rw [hsh'.mem'_eq, hsh.mem'_eq]
          simp only [relocMem, MemoryState.mk.injEq, true_and]
          rw [relocObjs_insert_fresh hk hidsO, ← hobj', hid']
          exact ⟨rfl, rfl⟩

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
    (hk : k0 ≤ id) (hget : mem.objects.get? id = some mo)
    (hβs : β id + mo.size < 2 ^ 64) (hbs : mo.baseAddr + mo.size < 2 ^ 64)
    (hfl : flags.inbounds = true ∨ (flags.nuw = false ∧ flags.nusw = false)) :
    computePtrAddStep (relocMem k0 β n mem) flags (relocPtr mem.objects k0 β ⟨.concrete id, 64, addr⟩) off acc =
      relocStepRes mem.objects k0 β (computePtrAddStep mem flags ⟨.concrete id, 64, addr⟩ off acc) := by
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
  simp only [hres, hres', BitVec.truncate_eq_setWidth, BitVec.setWidth_eq]
  by_cases h0 : (off == 0) = true
  · simp only [h0, if_true, relocStepRes, hp']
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

theorem computePtrAddStep_into {mem flags id a idxW} {off : BitVec idxW} {acc : PoisonOr (BitVec idxW)} :
    PtrInto id (computePtrAddStep mem flags ⟨.concrete id, 64, a⟩ off acc).1 := by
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
    (hpo : PtrInto id po) (hk : k0 ≤ id) (hget : mem.objects.get? id = some mo)
    (hβs : β id + mo.size < 2 ^ 64) (hbs : mo.baseAddr + mo.size < 2 ^ 64)
    (hfl : flags.inbounds = true ∨ (flags.nuw = false ∧ flags.nusw = false)) :
    computeScaledPtrAdd (relocMem k0 β n mem) flags (relocPO mem.objects k0 β po) io scale acc =
      relocStepRes mem.objects k0 β (computeScaledPtrAdd mem flags po io scale acc) ∧
    PtrInto id (computeScaledPtrAdd mem flags po io scale acc).1 := by
  rcases po with ⟨_ | p⟩
  · cases io <;> simp [computeScaledPtrAdd, relocPO, relocStepRes, PtrInto]
  · obtain ⟨a, rfl⟩ := hpo
    rcases io with ⟨_ | i⟩
    · simp [computeScaledPtrAdd, relocPO, relocStepRes, PtrInto]
    · simp only [relocPO, computeScaledPtrAdd]
      split
      · simp [relocStepRes, PtrInto]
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
    {AS1 AS2 : RegisterValue → Nat → RegisterValue → List (PoisonOr (BitVec idxW)) →
      Except ExecError (RegisterValue × List (PoisonOr (BitVec idxW)))}
    (R : RegisterValue → RegisterValue) (G : RegisterValue → Prop)
    (hAS : ∀ idx scale r acc, isScalarIdx idx = true → G r →
      AS2 idx scale (R r) acc = (AS1 idx scale r acc).map (fun p => (R p.1, p.2)) ∧
      ∀ r' acc', AS1 idx scale r acc = .ok (r', acc') → G r') :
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
    have step : ∀ scale (idx : RegisterValue) curTy',
        isScalarIdx idx = true →
        (do let (r', a') ← AS2 idx scale (R cur) acc
            evalGEPValuesPure.stepIdxs dl baseTy idxW AS2 false r' a' curTy' rest) =
        (do let (r', a') ← AS1 idx scale cur acc
            evalGEPValuesPure.stepIdxs dl baseTy idxW AS1 false r' a' curTy' rest).map R := by
      intro scale idx curTy' hs
      obtain ⟨h1, h2⟩ := hAS idx scale cur acc hs hG
      rw [h1]
      cases h : AS1 idx scale cur acc with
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
      · exact step _ _ _ hall.1
      · exact step _ _ _ hall.1
      · rfl
      · rfl
    · simp only [if_true]
      exact step _ _ _ hall.1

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
  intro idx scale r acc hs hG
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
