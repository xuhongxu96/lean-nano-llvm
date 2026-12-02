import LeanNanoLlvm.Refinement.Refutation.Lemmas

/-! # Relocation Core: Relocated Configurations, Certified Runs, and Kernel-Eval Steps -/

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

theorem Config.not_running_of_erase {c d : Config} (h : c.erase = d.erase)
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
end LeanNanoLlvm.Refinement
