import LeanNanoLlvm.Semantics.Value
import LeanNanoLlvm.Refinement.Memory

/-!
# Value Refinement

Poison-aware refinement of `RegisterValue` and `List MemBit` under a `MemoryInjection`,
with reflexivity, transitivity, and monotonicity under injection extension.
-/

namespace LeanNanoLlvm.Semantics

namespace RegisterValue

/-! ### Value Refinement (under `MemoryInjection`, poison-aware) -/

@[simp]
def IsRefinedByBits (inj : MemoryInjection) : List MemBit → List MemBit → Prop
  | [], [] => True
  | x :: xs, y :: ys => MemBit.IsRefinedBy inj x y ∧ IsRefinedByBits inj xs ys
  | _, _ => False

theorem IsRefinedByBits.refl : ∀ (bs : List MemBit), IsRefinedByBits .id bs bs
  | [] => trivial
  | b :: bs => ⟨MemBit.IsRefinedBy.refl b, IsRefinedByBits.refl bs⟩

theorem IsRefinedByBits.trans {f g : MemoryInjection} :
    ∀ {xs ys zs : List MemBit},
      IsRefinedByBits f xs ys → IsRefinedByBits g ys zs → IsRefinedByBits (f.comp g) xs zs
  | [], [], [], _, _ => trivial
  | _ :: _, _ :: _, _ :: _, h12, h23 => ⟨MemBit.IsRefinedBy.trans h12.1 h23.1, IsRefinedByBits.trans h12.2 h23.2⟩
  | [], _ :: _, _, h12, _ | _ :: _, [], _, h12, _ => False.elim h12
  | [], [], _ :: _, _, h23 | _ :: _, _ :: _, [], _, h23 => False.elim h23

theorem IsRefinedByBits.mono {f g : MemoryInjection} (hext : f.Extends g) :
    ∀ {xs ys : List MemBit}, IsRefinedByBits f xs ys → IsRefinedByBits g xs ys
  | [], [], _ => trivial
  | _ :: _, _ :: _, h => ⟨MemBit.IsRefinedBy.mono hext h.1, IsRefinedByBits.mono hext h.2⟩
  | [], _ :: _, h | _ :: _, [], h => False.elim h

mutual
@[simp]
def IsRefinedBy (inj : MemoryInjection) : RegisterValue → RegisterValue → Prop
  | .bv wx vx, .bv wy vy =>
    match vx, vy with
    | .poison, _ => wx = wy
    | .value vx, .value vy => ∃ h : wx = wy, h ▸ vx = vy
    | .value _, .poison => False
  | .byte wx bsx, .byte wy bsy => wx = wy ∧ IsRefinedByBits inj bsx bsy
  | .float ftx fx, .float fty fy =>
    match fx, fy with
    | .poison, _ => ftx = fty
    | .value fx, .value fy => ∃ h : ftx = fty, h ▸ fx = fy
    | .value _, .poison => False
  | .ptr asx px, .ptr asy py =>
    match px, py with
    | .poison, _ => asx = asy
    | .value px, .value py => asx = asy ∧ Pointer.IsRefinedBy inj px py
    | .value _, .poison => False
  | .vector tx esx, .vector ty esy => tx = ty ∧ IsRefinedByList inj esx esy
  | .array tx esx, .array ty esy => tx = ty ∧ IsRefinedByList inj esx esy
  | .struct px tsx fsx, .struct py tsy fsy =>
      px = py ∧ tsx = tsy ∧ IsRefinedByList inj fsx fsy
  | .void, .void => True
  | _, _ => False

@[simp]
def IsRefinedByList (inj : MemoryInjection) : List RegisterValue → List RegisterValue → Prop
  | [], [] => True
  | x :: xs, y :: ys => IsRefinedBy inj x y ∧ IsRefinedByList inj xs ys
  | _, _ => False
end

mutual
theorem IsRefinedBy.refl : ∀ (v : RegisterValue), IsRefinedBy .id v v
  | .bv _ .poison => rfl
  | .bv _ (.value _) => ⟨rfl, rfl⟩
  | .byte _ bs => ⟨rfl, IsRefinedByBits.refl bs⟩
  | .float _ .poison => rfl
  | .float _ (.value _) => ⟨rfl, rfl⟩
  | .ptr _ .poison => rfl
  | .ptr _ (.value p) => ⟨rfl, Pointer.IsRefinedBy.refl p⟩
  | .vector _ elems => ⟨rfl, IsRefinedByList.refl elems⟩
  | .array _ elems => ⟨rfl, IsRefinedByList.refl elems⟩
  | .struct _ _ fields => ⟨rfl, rfl, IsRefinedByList.refl fields⟩
  | .void => trivial

theorem IsRefinedByList.refl : ∀ (vs : List RegisterValue), IsRefinedByList .id vs vs
  | [] => trivial
  | v :: vs => ⟨IsRefinedBy.refl v, IsRefinedByList.refl vs⟩
end

mutual
theorem IsRefinedBy.trans {f g : MemoryInjection} :
    ∀ {v1 v2 v3 : RegisterValue},
      IsRefinedBy f v1 v2 → IsRefinedBy g v2 v3 → IsRefinedBy (f.comp g) v1 v3 := by
  intro v1 v2 v3 h12 h23
  cases v1 with
  | bv w1 x1 => cases v2 with
    | bv w2 x2 => cases v3 with
      | bv w3 x3 =>
        cases x1 using PoisonOr.casesOn' <;> cases x2 using PoisonOr.casesOn' <;> cases x3 using PoisonOr.casesOn'
        · exact Eq.trans h12 h23
        · exact Eq.trans h12 h23
        · exact False.elim h23
        · exact Eq.trans h12 h23.1
        · exact False.elim h12
        · exact False.elim h12
        · exact False.elim h23
        · obtain ⟨hw12, hv12⟩ := h12; obtain ⟨hw23, hv23⟩ := h23
          subst hw12; subst hw23; exact ⟨rfl, Eq.trans hv12 hv23⟩
      | _ => exact False.elim h23
    | _ => exact False.elim h12
  | byte w1 b1 => cases v2 with
    | byte w2 b2 => cases v3 with
      | byte w3 b3 => exact ⟨Eq.trans h12.1 h23.1, IsRefinedByBits.trans h12.2 h23.2⟩
      | _ => exact False.elim h23
    | _ => exact False.elim h12
  | float ft1 x1 => cases v2 with
    | float ft2 x2 => cases v3 with
      | float ft3 x3 =>
        cases x1 using PoisonOr.casesOn' <;> cases x2 using PoisonOr.casesOn' <;> cases x3 using PoisonOr.casesOn'
        · exact Eq.trans h12 h23
        · exact Eq.trans h12 h23
        · exact False.elim h23
        · exact Eq.trans h12 h23.1
        · exact False.elim h12
        · exact False.elim h12
        · exact False.elim h23
        · obtain ⟨hf12, hv12⟩ := h12; obtain ⟨hf23, hv23⟩ := h23
          subst hf12; subst hf23; exact ⟨rfl, Eq.trans hv12 hv23⟩
      | _ => exact False.elim h23
    | _ => exact False.elim h12
  | ptr as1 x1 => cases v2 with
    | ptr as2 x2 => cases v3 with
      | ptr as3 x3 =>
        cases x1 using PoisonOr.casesOn' <;> cases x2 using PoisonOr.casesOn' <;> cases x3 using PoisonOr.casesOn'
        · exact Eq.trans h12 h23
        · exact Eq.trans h12 h23
        · exact False.elim h23
        · exact Eq.trans h12 h23.1
        · exact False.elim h12
        · exact False.elim h12
        · exact False.elim h23
        · exact ⟨Eq.trans h12.1 h23.1, Pointer.IsRefinedBy.trans h12.2 h23.2⟩
      | _ => exact False.elim h23
    | _ => exact False.elim h12
  | vector t1 es1 => cases v2 with
    | vector t2 es2 => cases v3 with
      | vector t3 es3 =>
        simp only [IsRefinedBy] at h12 h23 ⊢
        exact ⟨h12.1.trans h23.1, IsRefinedByList.trans h12.2 h23.2⟩
      | _ => exact False.elim h23
    | _ => exact False.elim h12
  | array t1 es1 => cases v2 with
    | array t2 es2 => cases v3 with
      | array t3 es3 =>
        simp only [IsRefinedBy] at h12 h23 ⊢
        exact ⟨h12.1.trans h23.1, IsRefinedByList.trans h12.2 h23.2⟩
      | _ => exact False.elim h23
    | _ => exact False.elim h12
  | struct p1 ts1 fs1 => cases v2 with
    | struct p2 ts2 fs2 => cases v3 with
      | struct p3 ts3 fs3 =>
        simp only [IsRefinedBy] at h12 h23 ⊢
        exact ⟨h12.1.trans h23.1, h12.2.1.trans h23.2.1, IsRefinedByList.trans h12.2.2 h23.2.2⟩
      | _ => exact False.elim h23
    | _ => exact False.elim h12
  | void => cases v2 with
    | void => cases v3 with
      | void => trivial
      | _ => exact False.elim h23
    | _ => exact False.elim h12

theorem IsRefinedByList.trans {f g : MemoryInjection} :
    ∀ {xs ys zs : List RegisterValue},
      IsRefinedByList f xs ys → IsRefinedByList g ys zs → IsRefinedByList (f.comp g) xs zs
  | [], [], [], _, _ => trivial
  | _ :: _, _ :: _, _ :: _, h12, h23 => ⟨IsRefinedBy.trans h12.1 h23.1, IsRefinedByList.trans h12.2 h23.2⟩
  | [], _ :: _, _, h12, _ | _ :: _, [], _, h12, _ => False.elim h12
  | [], [], _ :: _, _, h23 | _ :: _, _ :: _, [], _, h23 => False.elim h23
end

mutual
theorem IsRefinedBy.mono {f g : MemoryInjection} (hext : f.Extends g) :
    ∀ {v1 v2 : RegisterValue}, IsRefinedBy f v1 v2 → IsRefinedBy g v1 v2 := by
  intro v1 v2 h
  cases v1 with
  | bv _ x1 => cases v2 with
    | bv _ x2 => cases x1 using PoisonOr.casesOn' <;> cases x2 using PoisonOr.casesOn' <;> exact h
    | _ => exact False.elim h
  | byte _ _ => cases v2 with
    | byte _ _ => exact ⟨h.1, IsRefinedByBits.mono hext h.2⟩
    | _ => exact False.elim h
  | float _ x1 => cases v2 with
    | float _ x2 => cases x1 using PoisonOr.casesOn' <;> cases x2 using PoisonOr.casesOn' <;> exact h
    | _ => exact False.elim h
  | ptr _ x1 => cases v2 with
    | ptr _ x2 =>
      cases x1 using PoisonOr.casesOn' <;> cases x2 using PoisonOr.casesOn'
      · exact h
      · exact h
      · exact h
      · exact ⟨h.1, Pointer.IsRefinedBy.mono hext h.2⟩
    | _ => exact False.elim h
  | vector _ _ => cases v2 with
    | vector _ _ => exact ⟨h.1, IsRefinedByList.mono hext h.2⟩
    | _ => exact False.elim h
  | array _ _ => cases v2 with
    | array _ _ => exact ⟨h.1, IsRefinedByList.mono hext h.2⟩
    | _ => exact False.elim h
  | struct _ _ _ => cases v2 with
    | struct _ _ _ => exact ⟨h.1, h.2.1, IsRefinedByList.mono hext h.2.2⟩
    | _ => exact False.elim h
  | void => cases v2 with
    | void => trivial
    | _ => exact False.elim h

theorem IsRefinedByList.mono {f g : MemoryInjection} (hext : f.Extends g) :
    ∀ {xs ys : List RegisterValue}, IsRefinedByList f xs ys → IsRefinedByList g xs ys
  | [], [], _ => trivial
  | _ :: _, _ :: _, h => ⟨IsRefinedBy.mono hext h.1, IsRefinedByList.mono hext h.2⟩
  | [], _ :: _, h | _ :: _, [], h => False.elim h
end

end RegisterValue

end LeanNanoLlvm.Semantics
