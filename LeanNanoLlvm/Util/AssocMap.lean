namespace LeanNanoLlvm

/-- A pure, kernel-reducible finite map backed by a deduplicated association list.
    Unlike `Std.ExtHashMap` (which wraps `Quot`), `AssocMap` reduces directly inside
    Lean's kernel (`rfl` / `decide`) without relying on `native_decide` or compiler trust. -/
structure AssocMap (α β : Type) : Type where
  entries : List (α × β) := []
deriving Repr, DecidableEq, Inhabited

namespace AssocMap

def empty {α β : Type} : AssocMap α β := ⟨[]⟩

instance {α β : Type} : EmptyCollection (AssocMap α β) := ⟨empty⟩

private def lookupAux {α β : Type} [BEq α] (k : α) : List (α × β) → Option β
  | [] => none
  | (k0, v0) :: rest => if k0 == k then some v0 else lookupAux k rest

private def eraseAux {α β : Type} [BEq α] (k : α) : List (α × β) → List (α × β)
  | [] => []
  | (k0, v0) :: rest => if k0 == k then eraseAux k rest else (k0, v0) :: eraseAux k rest

def get? {α β : Type} [BEq α] (m : AssocMap α β) (k : α) : Option β :=
  lookupAux k m.entries

def insert {α β : Type} [BEq α] (m : AssocMap α β) (k : α) (v : β) : AssocMap α β :=
  ⟨(k, v) :: eraseAux k m.entries⟩

def erase {α β : Type} [BEq α] (m : AssocMap α β) (k : α) : AssocMap α β :=
  ⟨eraseAux k m.entries⟩

def contains {α β : Type} [BEq α] (m : AssocMap α β) (k : α) : Bool :=
  (m.get? k).isSome

def toList {α β : Type} (m : AssocMap α β) : List (α × β) :=
  m.entries

def fold {α β γ : Type} (f : γ → α → β → γ) (init : γ) (m : AssocMap α β) : γ :=
  m.entries.foldl (fun acc (k, v) => f acc k v) init

instance {α β : Type} [BEq α] : GetElem? (AssocMap α β) α β (fun m k => (m.get? k).isSome) where
  getElem m k h := (m.get? k).get h
  getElem? m k := m.get? k

private theorem lookupAux_eraseAux_ne {α β : Type} [BEq α] [LawfulBEq α]
    (k k' : α) (hne : (k == k') = false) :
    ∀ (l : List (α × β)), lookupAux k' (eraseAux k l) = lookupAux k' l
  | [] => rfl
  | (k0, v0) :: rest => by
    simp only [eraseAux, lookupAux]
    by_cases h0 : (k0 == k) = true
    · simp only [h0, ↓reduceIte]
      have hk0 : k0 = k := eq_of_beq h0
      subst hk0
      simp only [hne, Bool.false_eq_true, ↓reduceIte]
      exact lookupAux_eraseAux_ne _ k' hne rest
    · have h0f : (k0 == k) = false := Bool.eq_false_iff.mpr h0
      simp only [h0f, Bool.false_eq_true, ↓reduceIte, lookupAux]
      by_cases h1 : (k0 == k') = true
      · simp only [h1, ↓reduceIte]
      · have h1f : (k0 == k') = false := Bool.eq_false_iff.mpr h1
        simp only [h1f, Bool.false_eq_true, ↓reduceIte]
        exact lookupAux_eraseAux_ne k k' hne rest

private theorem lookupAux_eraseAux_eq {α β : Type} [BEq α] [LawfulBEq α]
    (k : α) : ∀ (l : List (α × β)), lookupAux k (eraseAux k l) = none
  | [] => rfl
  | (k0, v0) :: rest => by
    simp only [eraseAux]
    by_cases h0 : (k0 == k) = true
    · simp only [h0, ↓reduceIte]
      exact lookupAux_eraseAux_eq k rest
    · have h0f : (k0 == k) = false := Bool.eq_false_iff.mpr h0
      simp only [h0f, Bool.false_eq_true, ↓reduceIte, lookupAux]
      exact lookupAux_eraseAux_eq k rest

@[simp]
theorem get?_empty {α β : Type} [BEq α] (k : α) :
    (∅ : AssocMap α β).get? k = none := rfl

@[simp]
theorem get?_empty' {α β : Type} [BEq α] (k : α) :
    (AssocMap.empty : AssocMap α β).get? k = none := rfl

@[simp]
theorem get?_mk_nil {α β : Type} [BEq α] (k : α) :
    (AssocMap.mk ([] : List (α × β))).get? k = none := rfl

@[simp]
theorem get?_insert {α β : Type} [BEq α] [LawfulBEq α] (m : AssocMap α β) (k k' : α) (v : β) :
    (m.insert k v).get? k' = if k == k' then some v else m.get? k' := by
  simp only [insert, get?, lookupAux]
  by_cases h : (k == k') = true
  · simp only [h, ↓reduceIte]
  · have hf : (k == k') = false := Bool.eq_false_iff.mpr h
    simp only [hf, Bool.false_eq_true, ↓reduceIte]
    exact lookupAux_eraseAux_ne k k' hf m.entries

@[simp]
theorem get?_erase {α β : Type} [BEq α] [LawfulBEq α] (m : AssocMap α β) (k k' : α) :
    (m.erase k).get? k' = if k == k' then none else m.get? k' := by
  simp only [erase, get?]
  by_cases h : (k == k') = true
  · have heq : k = k' := eq_of_beq h
    subst heq
    simp only [h, ↓reduceIte]
    exact lookupAux_eraseAux_eq _ m.entries
  · have hf : (k == k') = false := Bool.eq_false_iff.mpr h
    simp only [hf, Bool.false_eq_true, ↓reduceIte]
    exact lookupAux_eraseAux_ne k k' hf m.entries

@[simp]
theorem getElem?_eq_get? {α β : Type} [BEq α] (m : AssocMap α β) (k : α) :
    m[k]? = m.get? k := rfl

@[simp]
theorem contains_eq_isSome {α β : Type} [BEq α] (m : AssocMap α β) (k : α) :
    m.contains k = (m.get? k).isSome := rfl

theorem get?_isSome_of_mem_keys {α β : Type} [BEq α] [LawfulBEq α]
    (m : AssocMap α β) {k : α} (hk : k ∈ m.entries.map Prod.fst) :
    ∃ v, m.get? k = some v := by
  cases m with
  | mk entries =>
    dsimp only [get?]
    induction entries with
    | nil => simp at hk
    | cons hd rest ih =>
      obtain ⟨k0, v0⟩ := hd
      simp only [List.map_cons, List.mem_cons] at hk
      unfold lookupAux
      by_cases h0 : (k0 == k) = true
      · rw [if_pos h0]; exact ⟨v0, rfl⟩
      · rw [if_neg h0]
        rcases hk with rfl | hrest
        · exact False.elim (h0 (beq_self_eq_true _))
        · exact ih hrest

/-- A key found by `get?` occurs in the entry list. -/
theorem mem_entries_of_get? {α β : Type} [BEq α] [LawfulBEq α]
    (m : AssocMap α β) {k : α} {v : β} (h : m.get? k = some v) :
    (k, v) ∈ m.entries := by
  cases m with
  | mk entries =>
    dsimp only [get?] at h
    induction entries with
    | nil => simp [lookupAux] at h
    | cons hd rest ih =>
      obtain ⟨k0, v0⟩ := hd
      unfold lookupAux at h
      by_cases h0 : (k0 == k) = true
      · rw [if_pos h0] at h
        cases h; rw [eq_of_beq h0]; exact List.mem_cons_self
      · rw [if_neg h0] at h
        exact List.mem_cons_of_mem _ (ih h)

private theorem eraseAux_idem {α β : Type} [BEq α] (k : α) :
    ∀ (l : List (α × β)), eraseAux k (eraseAux k l) = eraseAux k l
  | [] => rfl
  | (k0, v0) :: rest => by
    simp only [eraseAux]
    by_cases h0 : (k0 == k) = true
    · rw [if_pos h0]; exact eraseAux_idem k rest
    · rw [if_neg h0]; simp only [eraseAux, if_neg h0, eraseAux_idem k rest]

@[simp]
theorem insert_insert_same {α β : Type} [BEq α] [LawfulBEq α]
    (m : AssocMap α β) (k : α) (v1 v2 : β) :
    (m.insert k v1).insert k v2 = m.insert k v2 := by
  simp only [insert, eraseAux, beq_self_eq_true, ↓reduceIte, eraseAux_idem]

/-- Transform every value (keys unchanged). Structural, so it reduces in the kernel. -/
def mapVals {α β γ : Type} (m : AssocMap α β) (f : α → β → γ) : AssocMap α γ :=
  ⟨m.entries.map fun e => (e.1, f e.1 e.2)⟩

private theorem lookupAux_map {α β γ : Type} [BEq α] [LawfulBEq α] (f : α → β → γ) (k : α) :
    ∀ (l : List (α × β)),
      lookupAux k (l.map fun e => (e.1, f e.1 e.2)) = (lookupAux k l).map (f k)
  | [] => rfl
  | (k0, v0) :: rest => by
    simp only [List.map_cons, lookupAux]
    by_cases h : (k0 == k) = true
    · rw [if_pos h, if_pos h, eq_of_beq h]; rfl
    · rw [if_neg h, if_neg h]; exact lookupAux_map f k rest

@[simp]
theorem get?_mapVals {α β γ : Type} [BEq α] [LawfulBEq α] (m : AssocMap α β) (f : α → β → γ) (k : α) :
    (m.mapVals f).get? k = (m.get? k).map (f k) :=
  lookupAux_map f k m.entries

private theorem eraseAux_map {α β γ : Type} [BEq α] (f : α → β → γ) (k : α) :
    ∀ (l : List (α × β)),
      eraseAux k (l.map fun e => (e.1, f e.1 e.2)) = (eraseAux k l).map fun e => (e.1, f e.1 e.2)
  | [] => rfl
  | (k0, v0) :: rest => by
    simp only [List.map_cons, eraseAux]
    by_cases h : (k0 == k) = true
    · rw [if_pos h, if_pos h]; exact eraseAux_map f k rest
    · rw [if_neg h, if_neg h, List.map_cons, eraseAux_map f k rest]

theorem insert_mapVals {α β γ : Type} [BEq α] (m : AssocMap α β) (f : α → β → γ) (k : α) (v : β) :
    (m.insert k v).mapVals f = (m.mapVals f).insert k (f k v) := by
  simp only [insert, mapVals, List.map_cons, eraseAux_map]

/-- `mapVals` with functions agreeing on every entry of the map gives the same map. -/
theorem mapVals_congr {α β γ : Type} (m : AssocMap α β) (f g : α → β → γ)
    (h : ∀ e ∈ m.entries, f e.1 e.2 = g e.1 e.2) : m.mapVals f = m.mapVals g := by
  simp only [mapVals, AssocMap.mk.injEq]
  exact List.map_congr_left (fun e he => by rw [h e he])

theorem mem_eraseAux_ne {α β : Type} [BEq α] [LawfulBEq α] (k : α) :
    ∀ (l : List (α × β)) (e : α × β), e ∈ eraseAux k l → e.1 ≠ k ∧ e ∈ l
  | [], e, he => by simp [eraseAux] at he
  | (k0, v0) :: rest, e, he => by
    simp only [eraseAux] at he
    by_cases h : (k0 == k) = true
    · rw [if_pos h] at he
      obtain ⟨h1, h2⟩ := mem_eraseAux_ne k rest e he
      exact ⟨h1, List.mem_cons_of_mem _ h2⟩
    · rw [if_neg h] at he
      rcases List.mem_cons.mp he with rfl | hr
      · exact ⟨fun h' => h (by simp only at h'; rw [h']; exact beq_self_eq_true _), List.mem_cons_self⟩
      · obtain ⟨h1, h2⟩ := mem_eraseAux_ne k rest e hr
        exact ⟨h1, List.mem_cons_of_mem _ h2⟩

/-- Every entry of `m.insert k v` is `(k, v)` or an entry of `m` with another key. -/
theorem mem_insert_entries {α β : Type} [BEq α] [LawfulBEq α] (m : AssocMap α β) (k : α) (v : β)
    (e : α × β) (he : e ∈ (m.insert k v).entries) : e = (k, v) ∨ (e.1 ≠ k ∧ e ∈ m.entries) := by
  simp only [insert, List.mem_cons] at he
  rcases he with rfl | he
  · exact Or.inl rfl
  · exact Or.inr (mem_eraseAux_ne k m.entries e he)

end AssocMap

end LeanNanoLlvm
