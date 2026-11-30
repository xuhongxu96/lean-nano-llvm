import FpTactics.RoundExact

/-!
# Order & Monotonicity Theory of `IEEEFloat`

Establishes:
1. `fpLe`: IEEE-754 `≤` (`!x.isNaN && !y.isNaN && compareNonNaN x y != .gt`, matching LLVM `ole` and `fp-lean`'s `smtBle false`).
2. Basic `compareNonNaN` algebra (`refl`, `swap`, `neg_neg`, special values).
3. **Order Bridge** (`compareNonNaN_fin_iff_posRatLe`): for finite non-zero floats of the same sign,
   `compareNonNaN x y ≠ .gt` is equivalent to `PosRatLe` on their exact dyadic magnitudes.
4. **`roundExact_mono`**: `roundExact` is monotone in its positive rational argument for ALL
   `ValidFormat fmt` and ALL rounding modes `rm`.
-/

namespace FpTactics

open LeanNanoLlvm
open ValidFormat

/-- IEEE-754 ordered less-than-or-equal (`x ≤ y`), false if either operand is NaN, `+0 = -0`.
    Matches LLVM `fcmp ole` and `fp-lean`'s `PackedFloat.smtBle false`. -/
def fpLe {fmt : FloatFormat} (x y : IEEEFloat fmt) : Bool :=
  !x.isNaN && !y.isNaN && (IEEEFloat.compareNonNaN x y != .gt)

section CompareBasic

variable {fmt : FloatFormat} [hv : ValidFormat fmt]

@[fp_simp] theorem compareNonNaN_refl (x : IEEEFloat fmt) :
    IEEEFloat.compareNonNaN x x = .eq := by
  unfold IEEEFloat.compareNonNaN
  simp only [effExp_eq, Bool.and_self, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
  split
  · rfl
  · have h1 : compare x.rawExp x.rawExp = .eq := by simp [compare, compareOfLessAndEq]
    have h2 : compare x.rawSig x.rawSig = .eq := by simp [compare, compareOfLessAndEq]
    rw [h1, h2]
    cases x.sign <;> rfl

@[fp_simp] theorem compareNonNaN_zero_zero (s₁ s₂ : Bool) :
    IEEEFloat.compareNonNaN (IEEEFloat.zero fmt s₁) (IEEEFloat.zero fmt s₂) = .eq := by
  unfold IEEEFloat.compareNonNaN
  simp only [fp_simp, Bool.and_self, ↓reduceIte]

@[fp_simp] theorem compareNonNaN_inf_left (s : Bool) (y : IEEEFloat fmt) (hy : y.isNaN = false) :
    IEEEFloat.compareNonNaN (IEEEFloat.inf fmt s) y =
      if y.isInf && y.sign == s then .eq else if s then .lt else .gt := by
  unfold IEEEFloat.compareNonNaN
  simp only [fp_simp, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
  cases hyi : y.isInf
  · simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte]
    have hre : y.rawExp < fmt.expMask := by
      unfold IEEEFloat.isNaN at hy
      unfold IEEEFloat.isInf at hyi
      simp only [fp_simp, Bool.or_false, Bool.not_false, Bool.and_true] at hy hyi
      have hlt := rawExp_lt y
      have hge := pow_expBits_ge (fmt := fmt)
      rw [expMask_eq] at hy hyi ⊢
      cases h1 : (y.rawExp == 2 ^ fmt.expBits - 1)
      · have : y.rawExp ≠ 2 ^ fmt.expBits - 1 := beq_eq_false_iff_ne.mp h1
        omega
      · rw [h1, Bool.true_and] at hy hyi
        cases h2 : (y.rawSig == 0) <;> simp_all [bne]
    have hcmp : compare fmt.expMask y.rawExp = .gt := by
      simp only [compare, compareOfLessAndEq, show ¬(fmt.expMask < y.rawExp) by omega,
        show ¬(fmt.expMask = y.rawExp) by omega, ↓reduceIte]
    rw [hcmp]
    cases hs : s <;> cases hys : y.sign <;> rfl
  · rw [(isInf_iff_eq_inf y).mp hyi]
    cases hs : s <;> cases hys : y.sign <;>
      simp only [fp_simp, beq_self_eq_true, Bool.true_and, bne_self_eq_false,
        Bool.false_eq_true, ↓reduceIte, bne, Bool.true_eq_false, not_false_eq_true] <;>
      (try simp [compare, compareOfLessAndEq])

@[fp_simp] theorem compareNonNaN_inf_right (x : IEEEFloat fmt) (s : Bool) (hx : x.isNaN = false) :
    IEEEFloat.compareNonNaN x (IEEEFloat.inf fmt s) =
      if x.isInf && x.sign == s then .eq else if s then .gt else .lt := by
  unfold IEEEFloat.compareNonNaN
  simp only [fp_simp, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
  cases hxi : x.isInf
  · simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte]
    have hre : x.rawExp < fmt.expMask := by
      unfold IEEEFloat.isNaN at hx
      unfold IEEEFloat.isInf at hxi
      simp only [fp_simp, Bool.or_false, Bool.not_false, Bool.and_true] at hx hxi
      have hlt := rawExp_lt x
      have hge := pow_expBits_ge (fmt := fmt)
      rw [expMask_eq] at hx hxi ⊢
      cases h1 : (x.rawExp == 2 ^ fmt.expBits - 1)
      · have : x.rawExp ≠ 2 ^ fmt.expBits - 1 := beq_eq_false_iff_ne.mp h1
        omega
      · rw [h1, Bool.true_and] at hx hxi
        cases h2 : (x.rawSig == 0) <;> simp_all [bne]
    have hcmp : compare x.rawExp fmt.expMask = .lt := by
      simp only [compare, compareOfLessAndEq, hre, ↓reduceIte]
    rw [hcmp]
    cases hxs : x.sign <;> cases hs : s <;> rfl
  · rw [(isInf_iff_eq_inf x).mp hxi]
    cases hxs : x.sign <;> cases hs : s <;>
      simp only [fp_simp, beq_self_eq_true, Bool.true_and, bne_self_eq_false,
        Bool.false_eq_true, ↓reduceIte, bne, Bool.true_eq_false, not_false_eq_true] <;>
      (try simp [compare, compareOfLessAndEq])

omit hv in
theorem compareNonNaN_sign_false_true {x y : IEEEFloat fmt}
    (hx : x.sign = false) (hy : y.sign = true) (hnotz : !(x.isZero && y.isZero)) :
    IEEEFloat.compareNonNaN x y = .gt := by
  unfold IEEEFloat.compareNonNaN
  simp only [hx, hy]
  cases hz : (x.isZero && y.isZero)
  · simp
  · rw [hz] at hnotz; simp at hnotz

omit hv in
theorem compareNonNaN_sign_true_false {x y : IEEEFloat fmt}
    (hx : x.sign = true) (hy : y.sign = false) (hnotz : !(x.isZero && y.isZero)) :
    IEEEFloat.compareNonNaN x y = .lt := by
  unfold IEEEFloat.compareNonNaN
  simp only [hx, hy]
  cases hz : (x.isZero && y.isZero)
  · simp
  · rw [hz] at hnotz; simp at hnotz

/-- Same-sign `compareNonNaN` reduces to lexicographic `(rawExp, rawSig)` comparison. -/
theorem compareNonNaN_same_sign_ne_gt {x y : IEEEFloat fmt}
    (hs : x.sign = y.sign) :
    (IEEEFloat.compareNonNaN x y != .gt) = true ↔
      (x.isZero = true ∧ y.isZero = true) ∨
      (if x.sign then
        (y.rawExp < x.rawExp ∨ (y.rawExp = x.rawExp ∧ y.rawSig ≤ x.rawSig))
       else
        (x.rawExp < y.rawExp ∨ (x.rawExp = y.rawExp ∧ x.rawSig ≤ y.rawSig))) := by
  unfold IEEEFloat.compareNonNaN
  simp only [effExp_eq, hs, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
  by_cases hz : (x.isZero && y.isZero) = true
  · simp only [hz, ↓reduceIte]
    exact ⟨fun _ => Or.inl (Bool.and_eq_true _ _ |>.mp hz), fun _ => rfl⟩
  · simp only [hz, Bool.false_eq_true, ↓reduceIte]
    have hnotz : ¬(x.isZero = true ∧ y.isZero = true) := by
      intro ⟨h1, h2⟩; exact hz (by simp only [h1, h2, Bool.and_self])
    simp only [hnotz, false_or]
    by_cases hre1 : x.rawExp < y.rawExp
    · have hcmp : compare x.rawExp y.rawExp = .lt := by
        simp only [compare, compareOfLessAndEq, hre1, ↓reduceIte]
      rw [hcmp]; cases y.sign <;> simp only [Bool.false_eq_true, ↓reduceIte]
      · exact ⟨fun _ => Or.inl hre1, fun _ => rfl⟩
      · exact ⟨fun h => (by cases h), fun h => by omega⟩
    · by_cases hre2 : x.rawExp = y.rawExp
      · have hcmp : compare x.rawExp y.rawExp = .eq := by
          simp only [compare, compareOfLessAndEq, hre2, Nat.lt_irrefl, ↓reduceIte]
        rw [hcmp]
        by_cases hrs1 : x.rawSig < y.rawSig
        · have hscmp : compare x.rawSig y.rawSig = .lt := by
            simp only [compare, compareOfLessAndEq, hrs1, ↓reduceIte]
          rw [hscmp]; cases y.sign <;> simp only [Bool.false_eq_true, ↓reduceIte]
          · exact ⟨fun _ => Or.inr ⟨hre2, Nat.le_of_lt hrs1⟩, fun _ => rfl⟩
          · exact ⟨fun h => (by cases h), fun h => by omega⟩
        · by_cases hrs2 : x.rawSig = y.rawSig
          · have hscmp : compare x.rawSig y.rawSig = .eq := by
              simp only [compare, compareOfLessAndEq, hrs2, Nat.lt_irrefl, ↓reduceIte]
            rw [hscmp]; cases y.sign <;> simp only [Bool.false_eq_true, ↓reduceIte] <;>
              exact ⟨fun _ => Or.inr ⟨by omega, by omega⟩, fun _ => rfl⟩
          · have hscmp : compare x.rawSig y.rawSig = .gt := by
              simp only [compare, compareOfLessAndEq, hrs1, hrs2, ↓reduceIte]
            rw [hscmp]; cases y.sign <;> simp only [Bool.false_eq_true, ↓reduceIte]
            · exact ⟨fun h => (by cases h), fun h => by omega⟩
            · exact ⟨fun _ => Or.inr ⟨hre2.symm, by omega⟩, fun _ => rfl⟩
      · have hcmp : compare x.rawExp y.rawExp = .gt := by
          simp only [compare, compareOfLessAndEq, hre1, hre2, ↓reduceIte]
        rw [hcmp]; cases y.sign <;> simp only [Bool.false_eq_true, ↓reduceIte]
        · exact ⟨fun h => (by cases h), fun h => by omega⟩
        · exact ⟨fun _ => Or.inl (by omega), fun _ => rfl⟩

/-! ### Order Bridge: Lexicographic `(rawExp, rawSig)` ↔ Exact Dyadic Magnitude -/

/-- Exact magnitude of a finite non-zero float `x` is strictly monotone in `(x.rawExp, x.rawSig)`. -/
theorem posRatLe_toDyadic_iff {x y : IEEEFloat fmt}
    (_hx_fin : x.isFinite = true) (_hx_nz : x.isZero = false)
    (_hy_fin : y.isFinite = true) (_hy_nz : y.isZero = false) :
    PosRatLe x.toDyadic.2.1 1 x.toDyadic.2.2 y.toDyadic.2.1 1 y.toDyadic.2.2 ↔
      (x.rawExp < y.rawExp ∨ (x.rawExp = y.rawExp ∧ x.rawSig ≤ y.rawSig)) := by
  have hx_sig := rawSig_lt x
  have hy_sig := rawSig_lt y
  let q : Int := fmt.eMin - (fmt.sigBits : Int)
  have hval : ∀ (z : IEEEFloat fmt),
      z.toDyadic.2.2 ≥ q ∧
      z.toDyadic.2.1 * 2 ^ (z.toDyadic.2.2 - q).toNat =
        if z.rawExp = 0 then z.rawSig
        else (2 ^ fmt.sigBits + z.rawSig) * 2 ^ (z.rawExp - 1) := by
    intro z
    unfold IEEEFloat.toDyadic
    simp only [effExp_eq, q, FloatFormat.eMin]
    split
    · rename_i he0
      dsimp only
      have hre0 : z.rawExp = 0 := beq_iff_eq.mp he0
      simp only [hre0, ↓reduceIte, Int.sub_self, Int.toNat_zero, Nat.pow_zero, Nat.mul_one]
      exact ⟨Int.le_refl _, trivial⟩
    · rename_i he_ne0
      dsimp only
      have hre_pos : z.rawExp > 0 := by
        have : z.rawExp ≠ 0 := fun h => he_ne0 (beq_iff_eq.mpr h); omega
      have hne0 : ¬(z.rawExp = 0) := by omega
      have hor : (1 <<< fmt.sigBits) ||| z.rawSig = 2 ^ fmt.sigBits + z.rawSig := by
        have := nat_shiftLeft_or_eq_add (b := 1) (rawSig_lt z)
        simpa [Nat.one_mul] using this
      simp only [hne0, ↓reduceIte, hor]
      refine ⟨by omega, ?_⟩
      congr 2; omega
  have ⟨hxq, hxval⟩ := hval x
  have ⟨hyq, hyval⟩ := hval y
  rw [posRatLe_iff_common _ _ _ _ _ _ q hxq hyq]
  simp only [Nat.mul_one, hxval, hyval]
  -- Compare `f(e, s) = if e = 0 then s else (2^sigBits + s) * 2^(e - 1)`
  have hbound : ∀ (e s : Nat), s < 2 ^ fmt.sigBits →
      (if e = 0 then s else (2 ^ fmt.sigBits + s) * 2 ^ (e - 1)) < 2 ^ fmt.sigBits * 2 ^ e ∧
      (e > 0 → 2 ^ fmt.sigBits * 2 ^ (e - 1) ≤ (2 ^ fmt.sigBits + s) * 2 ^ (e - 1)) := by
    intro e s hs
    constructor
    · split
      · rename_i he0; subst he0; simp [hs]
      · rename_i hne
        have h1 : 2 ^ fmt.sigBits + s < 2 * 2 ^ fmt.sigBits := by omega
        have h2 : (2 ^ fmt.sigBits + s) * 2 ^ (e - 1) < (2 * 2 ^ fmt.sigBits) * 2 ^ (e - 1) :=
          Nat.mul_lt_mul_of_pos_right h1 (Nat.two_pow_pos _)
        have h3 : (2 * 2 ^ fmt.sigBits) * 2 ^ (e - 1) = 2 ^ fmt.sigBits * 2 ^ e := by
          have he : e = (e - 1) + 1 := by omega
          calc (2 * 2 ^ fmt.sigBits) * 2 ^ (e - 1) = 2 ^ fmt.sigBits * (2 ^ (e - 1) * 2) := by ac_rfl
            _ = 2 ^ fmt.sigBits * 2 ^ ((e - 1) + 1) := by rw [Nat.pow_succ]
            _ = 2 ^ fmt.sigBits * 2 ^ e := by rw [← he]
        omega
    · intro _; exact Nat.mul_le_mul_right _ (by omega)
  have ⟨hx_hi, hx_lo⟩ := hbound x.rawExp x.rawSig hx_sig
  have ⟨hy_hi, hy_lo⟩ := hbound y.rawExp y.rawSig hy_sig
  rcases Nat.lt_trichotomy x.rawExp y.rawExp with hlt | heq | hgt
  · constructor
    · intro _; exact Or.inl hlt
    · intro _
      have hypos : y.rawExp > 0 := by omega
      have hyne : ¬(y.rawExp = 0) := by omega
      simp only [hyne, ↓reduceIte]
      have hpow : 2 ^ x.rawExp ≤ 2 ^ (y.rawExp - 1) := Nat.pow_le_pow_right (by omega) (by omega)
      have hmid : 2 ^ fmt.sigBits * 2 ^ x.rawExp ≤ 2 ^ fmt.sigBits * 2 ^ (y.rawExp - 1) :=
        Nat.mul_le_mul_left _ hpow
      have := hy_lo hypos
      omega
  · rw [heq]
    by_cases hy0 : y.rawExp = 0
    · simp only [hy0, ↓reduceIte, Nat.lt_irrefl, false_or, true_and]
    · simp only [hy0, ↓reduceIte, Nat.lt_irrefl, false_or, true_and]
      constructor
      · intro h
        have := Nat.le_of_mul_le_mul_right h (Nat.two_pow_pos (y.rawExp - 1))
        omega
      · intro h; exact Nat.mul_le_mul_right _ (by omega)
  · constructor
    · intro hle
      have hxpos : x.rawExp > 0 := by omega
      have hxne : ¬(x.rawExp = 0) := by omega
      simp only [hxne, ↓reduceIte] at hle
      have hpow : 2 ^ y.rawExp ≤ 2 ^ (x.rawExp - 1) := Nat.pow_le_pow_right (by omega) (by omega)
      have hmid : 2 ^ fmt.sigBits * 2 ^ y.rawExp ≤ 2 ^ fmt.sigBits * 2 ^ (x.rawExp - 1) :=
        Nat.mul_le_mul_left _ hpow
      have := hx_lo hxpos
      omega
    · intro h; rcases h with h | ⟨h, _⟩ <;> omega

/-! ### Universal Monotonicity of `roundExact` -/

/-- Exact magnitude comparison of two `pack`ed non-NaN floats with the same sign. -/
private theorem lex_le_pack_of_le {fmt : FloatFormat} [ValidFormat fmt] {s : Bool}
    {e₁ m₁ e₂ m₂ : Nat}
    (he₁ : e₁ < 2 ^ fmt.expBits) (hm₁ : m₁ < 2 ^ fmt.sigBits)
    (he₂ : e₂ < 2 ^ fmt.expBits) (hm₂ : m₂ < 2 ^ fmt.sigBits)
    (h : e₁ < e₂ ∨ (e₁ = e₂ ∧ m₁ ≤ m₂)) :
    let x := IEEEFloat.pack fmt s e₁ m₁
    let y := IEEEFloat.pack fmt s e₂ m₂
    x.rawExp < y.rawExp ∨ (x.rawExp = y.rawExp ∧ x.rawSig ≤ y.rawSig) := by
  dsimp only
  rw [pack_rawExp_of_lt s he₁, pack_rawExp_of_lt s he₂,
      pack_rawSig_of_lt s e₁ hm₁, pack_rawSig_of_lt s e₂ hm₂]
  exact h

/-- `floorLog2Rat n d + e` is monotone in the positive rational `(n / d) * 2^e`. -/
theorem floorLog2Rat_add_mono {n₁ d₁ n₂ d₂ : Nat} {e₁ e₂ : Int}
    (hn₁ : n₁ > 0) (hd₁ : d₁ > 0) (hn₂ : n₂ > 0) (hd₂ : d₂ > 0)
    (hle : PosRatLe n₁ d₁ e₁ n₂ d₂ e₂) :
    IEEEFloat.floorLog2Rat n₁ d₁ + e₁ ≤ IEEEFloat.floorLog2Rat n₂ d₂ + e₂ := by
  have hs₁ := floorLog2Rat_spec hn₁ hd₁
  have hs₂ := floorLog2Rat_spec hn₂ hd₂
  dsimp only at hs₁ hs₂
  generalize hk₁ : IEEEFloat.floorLog2Rat n₁ d₁ = k₁ at hs₁ ⊢
  generalize hk₂ : IEEEFloat.floorLog2Rat n₂ d₂ = k₂ at hs₂ ⊢
  -- `2^(k₁+e₁) ≤ r₁ ≤ r₂ < 2^(k₂+e₂+1)` ⇒ `k₁+e₁ ≤ k₂+e₂`
  have hb1_lo : PosRatLe 1 1 (k₁ + e₁) n₁ d₁ e₁ := by
    rw [posRatLe_iff_shift]
    by_cases hk : k₁ ≥ 0
    · simp only [hk, ↓reduceIte] at hs₁
      have hge : k₁ + e₁ ≥ e₁ := by omega
      simp only [hge, ↓reduceIte, Nat.one_mul, Nat.mul_one]
      have : (k₁ + e₁ - e₁).toNat = k₁.toNat := by omega
      rw [this]; exact hs₁.1
    · simp only [hk, ↓reduceIte] at hs₁
      have hlt : ¬(k₁ + e₁ ≥ e₁) := by omega
      have : (e₁ - (k₁ + e₁)).toNat = (-k₁).toNat := by omega
      simp only [hlt, ↓reduceIte, Nat.one_mul, Nat.mul_one, this]
      exact hs₁.1
  have hb2_hi : ¬PosRatLe 1 1 (k₂ + e₂ + 1) n₂ d₂ e₂ := by
    rw [posRatLe_iff_shift]
    by_cases hk : k₂ ≥ 0
    · simp only [hk, ↓reduceIte] at hs₂
      have hge : k₂ + e₂ + 1 ≥ e₂ := by omega
      simp only [hge, ↓reduceIte, Nat.one_mul, Nat.mul_one]
      have : (k₂ + e₂ + 1 - e₂).toNat = k₂.toNat + 1 := by omega
      rw [this]; omega
    · simp only [hk, ↓reduceIte] at hs₂
      by_cases hk1 : k₂ + e₂ + 1 ≥ e₂
      · simp only [hk1, ↓reduceIte, Nat.one_mul, Nat.mul_one]
        have hk_eq : k₂ = -1 := by omega
        have he2 : (k₂ + e₂ + 1 - e₂).toNat = 0 := by omega
        have hneg0 : (-k₂ - 1).toNat = 0 := by omega
        rw [hneg0, Nat.pow_zero, Nat.mul_one] at hs₂
        rw [he2, Nat.pow_zero, Nat.mul_one]; omega
      · simp only [hk1, ↓reduceIte, Nat.one_mul, Nat.mul_one]
        have he2 : (e₂ - (k₂ + e₂ + 1)).toNat = (-k₂ - 1).toNat := by omega
        rw [he2]; omega
  let q := min (min (k₁ + e₁) (k₂ + e₂)) (min e₁ e₂)
  have h1 := (posRatLe_iff_common 1 1 (k₁ + e₁) n₁ d₁ e₁ q (by omega) (by omega)).mp hb1_lo
  have h12 := (posRatLe_iff_common n₁ d₁ e₁ n₂ d₂ e₂ q (by omega) (by omega)).mp hle
  have h2 : ¬(1 * d₂ * 2 ^ (k₂ + e₂ + 1 - q).toNat ≤ n₂ * 1 * 2 ^ (e₂ - q).toNat) :=
    fun h => hb2_hi ((posRatLe_iff_common 1 1 (k₂ + e₂ + 1) n₂ d₂ e₂ q (by omega) (by omega)).mpr h)
  simp only [Nat.one_mul, Nat.mul_one] at h1 h2
  by_cases hok : k₁ + e₁ ≤ k₂ + e₂
  · exact hok
  · have hpow : 2 ^ (k₂ + e₂ + 1 - q).toNat ≤ 2 ^ (k₁ + e₁ - q).toNat :=
      Nat.pow_le_pow_right (by omega) (by omega)
    have hstep : d₂ * 2 ^ (k₂ + e₂ + 1 - q).toNat * d₁ ≤ n₂ * 2 ^ (e₂ - q).toNat * d₁ := by
      calc d₂ * 2 ^ (k₂ + e₂ + 1 - q).toNat * d₁
          ≤ d₂ * 2 ^ (k₁ + e₁ - q).toNat * d₁ :=
            Nat.mul_le_mul_right d₁ (Nat.mul_le_mul_left d₂ hpow)
        _ = d₂ * (d₁ * 2 ^ (k₁ + e₁ - q).toNat) := by ac_rfl
        _ ≤ d₂ * (n₁ * 2 ^ (e₁ - q).toNat) := Nat.mul_le_mul_left d₂ h1
        _ = n₁ * d₂ * 2 ^ (e₁ - q).toNat := by ac_rfl
        _ ≤ n₂ * d₁ * 2 ^ (e₂ - q).toNat := h12
        _ = n₂ * 2 ^ (e₂ - q).toNat * d₁ := by ac_rfl
    exact False.elim (h2 (Nat.le_of_mul_le_mul_right hstep hd₁))

/-- Monotonicity of rounded quotient `quot' = quot + shouldRoundUp` wrt exact rational order `n₁ / d₁ ≤ n₂ / d₂`. -/
private theorem rounded_quot_mono (rm : RoundingMode) (s : Bool)
    {n₁ d₁ n₂ d₂ : Nat} (hd₁ : d₁ > 0) (hd₂ : d₂ > 0) (hle : n₁ * d₂ ≤ n₂ * d₁) :
    (if IEEEFloat.shouldRoundUp rm s (n₁ / d₁) (n₁ % d₁) d₁ then n₁ / d₁ + 1 else n₁ / d₁) ≤
    (if IEEEFloat.shouldRoundUp rm s (n₂ / d₂) (n₂ % d₂) d₂ then n₂ / d₂ + 1 else n₂ / d₂) := by
  have h1 := Nat.div_add_mod n₁ d₁
  have h2 := Nat.div_add_mod n₂ d₂
  have hm1 := Nat.mod_lt n₁ hd₁
  have hm2 := Nat.mod_lt n₂ hd₂
  have hqle : n₁ / d₁ ≤ n₂ / d₂ := by
    by_cases h : n₁ / d₁ ≤ n₂ / d₂
    · exact h
    · have hgt : n₂ / d₂ + 1 ≤ n₁ / d₁ := by omega
      have hA : n₂ * d₁ < (n₂ / d₂ + 1) * d₂ * d₁ := by
        have : n₂ < (n₂ / d₂ + 1) * d₂ := by
          rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm (n₂ / d₂)]; omega
        exact Nat.mul_lt_mul_of_pos_right this hd₁
      have hB : (n₂ / d₂ + 1) * d₂ * d₁ ≤ (n₁ / d₁) * d₂ * d₁ :=
        Nat.mul_le_mul_right d₁ (Nat.mul_le_mul_right d₂ hgt)
      have hC : (n₁ / d₁) * d₂ * d₁ ≤ n₁ * d₂ := by
        have : (n₁ / d₁) * d₂ * d₁ = (d₁ * (n₁ / d₁)) * d₂ := by ac_rfl
        rw [this]; exact Nat.mul_le_mul_right d₂ (by omega)
      omega
  rcases Nat.lt_or_eq_of_le hqle with hqlt | hqeq
  · split <;> split <;> omega
  · have hrle : (n₁ % d₁) * d₂ ≤ (n₂ % d₂) * d₁ := by
      have ha : n₁ * d₂ = d₁ * (n₁ / d₁) * d₂ + (n₁ % d₁) * d₂ := by
        rw [← Nat.add_mul, Nat.div_add_mod]
      have hb : n₂ * d₁ = d₂ * (n₂ / d₂) * d₁ + (n₂ % d₂) * d₁ := by
        rw [← Nat.add_mul, Nat.div_add_mod]
      have hc : d₁ * (n₁ / d₁) * d₂ = d₂ * (n₂ / d₂) * d₁ := by rw [hqeq]; ac_rfl
      omega
    rw [hqeq]
    have hru : IEEEFloat.shouldRoundUp rm s (n₂ / d₂) (n₁ % d₁) d₁ = true →
               IEEEFloat.shouldRoundUp rm s (n₂ / d₂) (n₂ % d₂) d₂ = true := by
      intro h
      unfold IEEEFloat.shouldRoundUp at h ⊢
      by_cases hr1 : (n₁ % d₁ == 0) = true
      · simp [hr1] at h
      · have hr1_ne : n₁ % d₁ ≠ 0 := by intro h0; exact hr1 (beq_iff_eq.mpr h0)
        have hr2_ne : n₂ % d₂ ≠ 0 := by
          intro h0; rw [h0, Nat.zero_mul] at hrle
          have hpos : (n₁ % d₁) * d₂ > 0 := Nat.mul_pos (by omega) hd₂
          omega
        have hr2 : (n₂ % d₂ == 0) = false := beq_false_of_ne hr2_ne
        simp only [hr1, hr2, Bool.false_eq_true, ↓reduceIte] at h ⊢
        cases rm with
        | RTZ => exact h
        | RTP => exact h
        | RTN => exact h
        | RNA =>
          simp only [decide_eq_true_eq] at h ⊢
          have : d₂ * d₁ ≤ 2 * (n₂ % d₂) * d₁ := by
            calc d₂ * d₁ = d₁ * d₂ := Nat.mul_comm d₂ d₁
              _ ≤ (2 * (n₁ % d₁)) * d₂ := Nat.mul_le_mul_right d₂ h
              _ = 2 * ((n₁ % d₁) * d₂) := Nat.mul_assoc _ _ _
              _ ≤ 2 * ((n₂ % d₂) * d₁) := Nat.mul_le_mul_left 2 hrle
              _ = 2 * (n₂ % d₂) * d₁ := (Nat.mul_assoc _ _ _).symm
          exact Nat.le_of_mul_le_mul_right this hd₁
        | RNE =>
          by_cases hgt2 : 2 * (n₂ % d₂) > d₂
          · simp [hgt2]
          · by_cases hlt2 : 2 * (n₂ % d₂) < d₂
            · have hlt1 : 2 * (n₁ % d₁) < d₁ := by
                have : 2 * (n₁ % d₁) * d₂ < d₁ * d₂ := by
                  calc 2 * (n₁ % d₁) * d₂ = 2 * ((n₁ % d₁) * d₂) := Nat.mul_assoc _ _ _
                    _ ≤ 2 * ((n₂ % d₂) * d₁) := Nat.mul_le_mul_left 2 hrle
                    _ = (2 * (n₂ % d₂)) * d₁ := (Nat.mul_assoc _ _ _).symm
                    _ < d₂ * d₁ := Nat.mul_lt_mul_of_pos_right hlt2 hd₁
                    _ = d₁ * d₂ := Nat.mul_comm d₂ d₁
                exact Nat.lt_of_mul_lt_mul_right this
              have hng1 : ¬(2 * (n₁ % d₁) > d₁) := by omega
              simp only [hng1, hlt1, ↓reduceIte] at h
              exact False.elim (Bool.false_ne_true h)
            · have heq2 : 2 * (n₂ % d₂) = d₂ := by omega
              have hle1 : 2 * (n₁ % d₁) ≤ d₁ := by
                have : 2 * (n₁ % d₁) * d₂ ≤ d₁ * d₂ := by
                  calc 2 * (n₁ % d₁) * d₂ = 2 * ((n₁ % d₁) * d₂) := Nat.mul_assoc _ _ _
                    _ ≤ 2 * ((n₂ % d₂) * d₁) := Nat.mul_le_mul_left 2 hrle
                    _ = (2 * (n₂ % d₂)) * d₁ := (Nat.mul_assoc _ _ _).symm
                    _ = d₂ * d₁ := by rw [heq2]
                    _ = d₁ * d₂ := Nat.mul_comm d₂ d₁
                exact Nat.le_of_mul_le_mul_right this hd₂
              have hng1 : ¬(2 * (n₁ % d₁) > d₁) := by omega
              simp only [hgt2, hlt2, ↓reduceIte]
              by_cases hlt1 : 2 * (n₁ % d₁) < d₁
              · simp only [hng1, hlt1, ↓reduceIte] at h
                exact False.elim (Bool.false_ne_true h)
              · simp only [hng1, hlt1, ↓reduceIte] at h; exact h
    split
    · rename_i h1'; simp [hru h1']
    · split <;> omega

/-- Exact magnitude (rawExp, rawSig) of `roundExact` is monotone in the positive rational input. -/
theorem roundExact_mag_mono {fmt : FloatFormat} [ValidFormat fmt] (rm : RoundingMode) (s : Bool)
    {n₁ d₁ n₂ d₂ : Nat} {e₁ e₂ : Int}
    (hn₁ : n₁ > 0) (hd₁ : d₁ > 0) (hn₂ : n₂ > 0) (hd₂ : d₂ > 0)
    (hle : PosRatLe n₁ d₁ e₁ n₂ d₂ e₂) :
    let r₁ := IEEEFloat.roundExact fmt rm s n₁ d₁ e₁
    let r₂ := IEEEFloat.roundExact fmt rm s n₂ d₂ e₂
    r₁.rawExp < r₂.rawExp ∨ (r₁.rawExp = r₂.rawExp ∧ r₁.rawSig ≤ r₂.rawSig) := by
  have he_le := floorLog2Rat_add_mono hn₁ hd₁ hn₂ hd₂ hle
  have hmax_ge : ∀ (e' m' : Nat), e' < fmt.expMask → m' < 2 ^ fmt.sigBits →
      let x := IEEEFloat.pack fmt s e' m'
      let ov := IEEEFloat.overflowResult fmt rm s
      x.rawExp < ov.rawExp ∨ (x.rawExp = ov.rawExp ∧ x.rawSig ≤ ov.rawSig) := by
    intro e' m' he' hm'
    have he'_lt : e' < 2 ^ fmt.expBits := by rw [expMask_eq] at he'; have := pow_expBits_ge (fmt := fmt); omega
    have hmax_lt : fmt.expMask - 1 < 2 ^ fmt.expBits := by rw [expMask_eq]; have := pow_expBits_ge (fmt := fmt); omega
    have hsig_lt : fmt.sigMask < 2 ^ fmt.sigBits := by rw [sigMask_eq]; have := pow_sigBits_ge (fmt := fmt); omega
    have hinf_ge : (IEEEFloat.pack fmt s e' m').rawExp < (IEEEFloat.inf fmt s).rawExp := by
      rw [pack_rawExp_of_lt s he'_lt, inf_rawExp]; exact he'
    have hmf_ge : ∀ b, (IEEEFloat.pack fmt s e' m').rawExp < (IEEEFloat.maxFinite fmt b).rawExp ∨
        ((IEEEFloat.pack fmt s e' m').rawExp = (IEEEFloat.maxFinite fmt b).rawExp ∧
         (IEEEFloat.pack fmt s e' m').rawSig ≤ (IEEEFloat.maxFinite fmt b).rawSig) := by
      intro b
      unfold IEEEFloat.maxFinite
      rw [pack_rawExp_of_lt s he'_lt, pack_rawExp_of_lt b hmax_lt,
          pack_rawSig_of_lt s e' hm', pack_rawSig_of_lt b _ hsig_lt, sigMask_eq]
      omega
    unfold IEEEFloat.overflowResult
    cases rm <;> cases s <;> dsimp only
    · exact Or.inl hinf_ge
    · exact Or.inl hinf_ge
    · exact Or.inl hinf_ge
    · exact Or.inl hinf_ge
    · exact Or.inl hinf_ge
    · exact hmf_ge true
    · exact hmf_ge false
    · exact Or.inl hinf_ge
    · exact hmf_ge false
    · exact hmf_ge true
  have hzero_le : ∀ (y : IEEEFloat fmt),
      (IEEEFloat.zero fmt s).rawExp < y.rawExp ∨
      ((IEEEFloat.zero fmt s).rawExp = y.rawExp ∧ (IEEEFloat.zero fmt s).rawSig ≤ y.rawSig) := by
    intro y; rw [zero_rawExp, zero_rawSig]; omega
  have hre_bounds : ∀ {n d : Nat} {ex : Int} (_hn : n > 0) (_hd : d > 0),
      let e := IEEEFloat.floorLog2Rat n d + ex
      let r := IEEEFloat.roundExact fmt rm s n d ex
      (e > fmt.eMax + 1 → r = IEEEFloat.overflowResult fmt rm s) ∧
      (e < fmt.eMin - (fmt.sigBits : Int) - 2 →
        r = if IEEEFloat.shouldRoundUp rm s 0 1 4 then IEEEFloat.pack fmt s 0 1 else IEEEFloat.zero fmt s) ∧
      (fmt.eMin - (fmt.sigBits : Int) - 2 ≤ e → e < fmt.eMin →
        (r.rawExp = 0 ∨ (r.rawExp = 1 ∧ r.rawSig = 0))) ∧
      (fmt.eMin ≤ e → e ≤ fmt.eMax →
        (e = fmt.eMax ∧ r = IEEEFloat.overflowResult fmt rm s) ∨
        (r.rawExp = (e + (fmt.bias : Int)).toNat ∧ r.rawSig < 2 ^ fmt.sigBits) ∨
        (e + 1 ≤ fmt.eMax ∧ r.rawExp = (e + 1 + (fmt.bias : Int)).toNat ∧ r.rawSig = 0)) ∧
      (e = fmt.eMax + 1 → r = IEEEFloat.overflowResult fmt rm s) := by
    intro n d ex hn hd
    have hnz : (n == 0 || d == 0) = false := by
      rw [beq_false_of_ne (by omega), beq_false_of_ne (by omega)]; rfl
    have hmax_eq := expMask_eq_two_bias_add_one (fmt := fmt)
    have hpos := expMask_pos (fmt := fmt)
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro hgt; unfold IEEEFloat.roundExact; simp only [hnz, Bool.false_eq_true, ↓reduceIte, hgt]
    · intro hlt
      have hng : ¬(IEEEFloat.floorLog2Rat n d + ex > fmt.eMax + 1) := by
        simp only [FloatFormat.eMin, FloatFormat.eMax] at hlt ⊢; have := bias_pos (fmt := fmt); omega
      unfold IEEEFloat.roundExact; simp only [hnz, Bool.false_eq_true, ↓reduceIte, hng, hlt]
    · intro hge hlt
      have hng : ¬(IEEEFloat.floorLog2Rat n d + ex > fmt.eMax + 1) := by
        simp only [FloatFormat.eMin, FloatFormat.eMax] at hlt ⊢; have := bias_pos (fmt := fmt); omega
      have hnt : ¬(IEEEFloat.floorLog2Rat n d + ex < fmt.eMin - (fmt.sigBits : Int) - 2) := by omega
      unfold IEEEFloat.roundExact
      simp only [hnz, Bool.false_eq_true, ↓reduceIte, hng, hnt, hlt]
      generalize (if ex - (fmt.eMin - ↑fmt.sigBits) ≥ 0
        then (n <<< (ex - (fmt.eMin - ↑fmt.sigBits)).toNat, d)
        else (n, d <<< (-(ex - (fmt.eMin - ↑fmt.sigBits))).toNat)) = nd
      rcases nd with ⟨n', d'⟩
      generalize (if IEEEFloat.shouldRoundUp rm s (n' / d') (n' % d') d' = true then n' / d' + 1 else n' / d') = q'
      by_cases hq0 : (q' == 0) = true
      · simp only [hq0, ↓reduceIte, zero_rawExp, true_or]
      · simp only [hq0, Bool.false_eq_true, ↓reduceIte]
        by_cases hqc : q' ≥ 1 <<< fmt.sigBits
        · simp only [hqc, ↓reduceIte]
          right; constructor
          · rw [pack_rawExp_of_lt]; have := pow_expBits_ge (fmt := fmt); omega
          · rw [pack_rawSig, Nat.zero_mod]
        · simp only [hqc, ↓reduceIte]
          left; rw [pack_rawExp, Nat.zero_mod]
    · intro hge hle'
      have hng : ¬(IEEEFloat.floorLog2Rat n d + ex > fmt.eMax + 1) := by omega
      have hnt : ¬(IEEEFloat.floorLog2Rat n d + ex < fmt.eMin - (fmt.sigBits : Int) - 2) := by omega
      have hns : ¬(IEEEFloat.floorLog2Rat n d + ex < fmt.eMin) := by omega
      unfold IEEEFloat.roundExact
      simp only [hnz, Bool.false_eq_true, ↓reduceIte, hng, hnt, hns]
      generalize he_def : IEEEFloat.floorLog2Rat n d + ex = e at hge hle' hng hnt hns ⊢
      generalize (if ex - (e - ↑fmt.sigBits) ≥ 0
        then (n <<< (ex - (e - ↑fmt.sigBits)).toNat, d)
        else (n, d <<< (-(ex - (e - ↑fmt.sigBits))).toNat)) = nd
      rcases nd with ⟨n', d'⟩
      generalize (if IEEEFloat.shouldRoundUp rm s (n' / d') (n' % d') d' = true then n' / d' + 1 else n' / d') = q'
      by_cases hqc : q' ≥ 1 <<< fmt.precision
      · simp only [hqc, ↓reduceIte]
        by_cases hov : e + 1 > fmt.eMax
        · simp only [hov, ↓reduceIte]; exact Or.inl ⟨by omega, trivial⟩
        · simp only [hov, ↓reduceIte]; right; right
          have hlt2 : (e + 1 + (fmt.bias : Int)).toNat < 2 ^ fmt.expBits := by
            rw [expMask_eq] at hmax_eq; simp only [FloatFormat.eMax] at hov; omega
          exact ⟨by omega, pack_rawExp_of_lt s hlt2 0, by rw [pack_rawSig, Nat.zero_mod]⟩
      · simp only [hqc, ↓reduceIte]
        have hnov : ¬(e > fmt.eMax) := by omega
        simp only [hnov, ↓reduceIte]; right; left
        have hlt2 : (e + (fmt.bias : Int)).toNat < 2 ^ fmt.expBits := by
          rw [expMask_eq] at hmax_eq; simp only [FloatFormat.eMax] at hle'; omega
        exact ⟨pack_rawExp_of_lt s hlt2 _, rawSig_lt _⟩
    · intro heq
      have hng : ¬(fmt.eMax + 1 > fmt.eMax + 1) := by omega
      have hnt : ¬(fmt.eMax + 1 < fmt.eMin - (fmt.sigBits : Int) - 2) := by
        simp only [FloatFormat.eMin, FloatFormat.eMax]; have := bias_pos (fmt := fmt); omega
      have hns : ¬(fmt.eMax + 1 < fmt.eMin) := by
        simp only [FloatFormat.eMin, FloatFormat.eMax]; have := bias_pos (fmt := fmt); omega
      unfold IEEEFloat.roundExact
      simp only [hnz, Bool.false_eq_true, ↓reduceIte, heq, hng, hnt, hns]
      generalize (if ex - (fmt.eMax + 1 - ↑fmt.sigBits) ≥ 0
        then (n <<< (ex - (fmt.eMax + 1 - ↑fmt.sigBits)).toNat, d)
        else (n, d <<< (-(ex - (fmt.eMax + 1 - ↑fmt.sigBits))).toNat)) = nd
      rcases nd with ⟨n', d'⟩
      generalize (if IEEEFloat.shouldRoundUp rm s (n' / d') (n' % d') d' = true then n' / d' + 1 else n' / d') = q'
      have hov1 : fmt.eMax + 1 + 1 > fmt.eMax := by omega
      have hov2 : fmt.eMax + 1 > fmt.eMax := by omega
      by_cases hqc : q' ≥ 1 <<< fmt.precision <;> simp only [hqc, hov1, hov2, ↓reduceIte]
  -- Now compare by `(e₁, e₂)` cases!
  dsimp only
  have hb1 := hre_bounds (ex := e₁) hn₁ hd₁
  have hb2 := hre_bounds (ex := e₂) hn₂ hd₂
  dsimp only at hb1 hb2
  -- Case 1: `r₂` overflows (`e₂ > fmt.eMax`), so `r₂ = overflowResult`, which is ≥ everything!
  by_cases hov2 : IEEEFloat.floorLog2Rat n₂ d₂ + e₂ > fmt.eMax
  · have hr2 : IEEEFloat.roundExact fmt rm s n₂ d₂ e₂ = IEEEFloat.overflowResult fmt rm s := by
      rcases Int.lt_or_eq_of_le (show fmt.eMax + 1 ≤ IEEEFloat.floorLog2Rat n₂ d₂ + e₂ by omega) with h | h
      · exact hb2.1 h
      · exact hb2.2.2.2.2 h.symm
    rw [hr2]
    by_cases h1ov : IEEEFloat.roundExact fmt rm s n₁ d₁ e₁ = IEEEFloat.overflowResult fmt rm s
    · rw [h1ov]; exact Or.inr ⟨rfl, Nat.le_refl _⟩
    · have h1_lt : (IEEEFloat.roundExact fmt rm s n₁ d₁ e₁).rawExp < fmt.expMask := by
        by_cases h1a : IEEEFloat.floorLog2Rat n₁ d₁ + e₁ > fmt.eMax + 1
        · exact False.elim (h1ov (hb1.1 h1a))
        · by_cases h1b : IEEEFloat.floorLog2Rat n₁ d₁ + e₁ = fmt.eMax + 1
          · exact False.elim (h1ov (hb1.2.2.2.2 h1b))
          · by_cases h1c : IEEEFloat.floorLog2Rat n₁ d₁ + e₁ < fmt.eMin - (fmt.sigBits : Int) - 2
            · rw [hb1.2.1 h1c]; split
              · rw [pack_rawExp, Nat.zero_mod]; have := expMask_pos (fmt := fmt); omega
              · rw [zero_rawExp]; have := expMask_pos (fmt := fmt); omega
            · by_cases h1d : IEEEFloat.floorLog2Rat n₁ d₁ + e₁ < fmt.eMin
              · rcases hb1.2.2.1 (by omega) h1d with h0 | ⟨h1', _⟩
                · rw [h0]; have := expMask_pos (fmt := fmt); omega
                · rw [h1']; have := expMask_pos (fmt := fmt); omega
              · rcases hb1.2.2.2.1 (by omega) (by omega) with ⟨_, h⟩ | ⟨he, _⟩ | ⟨hle_m, he, _⟩
                · exact False.elim (h1ov h)
                · rw [he]; have := expMask_eq_two_bias_add_one (fmt := fmt); simp only [FloatFormat.eMax] at h1a h1b; omega
                · rw [he]; have := expMask_eq_two_bias_add_one (fmt := fmt); simp only [FloatFormat.eMax] at hle_m; omega
      have := hmax_ge (IEEEFloat.roundExact fmt rm s n₁ d₁ e₁).rawExp
        (IEEEFloat.roundExact fmt rm s n₁ d₁ e₁).rawSig h1_lt (rawSig_lt _)
      dsimp only at this
      rwa [show IEEEFloat.pack fmt s (IEEEFloat.roundExact fmt rm s n₁ d₁ e₁).rawExp
        (IEEEFloat.roundExact fmt rm s n₁ d₁ e₁).rawSig = IEEEFloat.roundExact fmt rm s n₁ d₁ e₁ by
        apply ext_fields <;> simp only [fp_simp, pack_rawExp_of_lt _ (rawExp_lt _), pack_rawSig_of_lt _ _ (rawSig_lt _)]] at this
  · -- Case 2: `e₁ ≤ e₂ ≤ fmt.eMax`
    by_cases ht1 : IEEEFloat.floorLog2Rat n₁ d₁ + e₁ < fmt.eMin - (fmt.sigBits : Int) - 2
    · rw [hb1.2.1 ht1]
      by_cases ht2 : IEEEFloat.floorLog2Rat n₂ d₂ + e₂ < fmt.eMin - (fmt.sigBits : Int) - 2
      · rw [hb2.2.1 ht2]; exact Or.inr ⟨rfl, Nat.le_refl _⟩
      · by_cases hru : IEEEFloat.shouldRoundUp rm s 0 1 4 = true
        · simp only [hru, ↓reduceIte]
          have hpack01_e : (IEEEFloat.pack fmt s 0 1).rawExp = 0 := by rw [pack_rawExp, Nat.zero_mod]
          have hpack01_m : (IEEEFloat.pack fmt s 0 1).rawSig = 1 := by
            rw [pack_rawSig_of_lt]; have := pow_sigBits_ge (fmt := fmt); omega
          rw [hpack01_e, hpack01_m]
          have hru_any : ∀ q r d, r ≠ 0 → IEEEFloat.shouldRoundUp rm s q r d = true := by
            intro q r d hr
            unfold IEEEFloat.shouldRoundUp at hru ⊢
            rw [beq_false_of_ne hr]; simp only [Bool.false_eq_true, ↓reduceIte]
            cases rm <;> simp_all
          by_cases hs2 : IEEEFloat.floorLog2Rat n₂ d₂ + e₂ < fmt.eMin
          · have hnz2 : (n₂ == 0 || d₂ == 0) = false := by
              rw [beq_false_of_ne (by omega), beq_false_of_ne (by omega)]; rfl
            have hng2 : ¬(IEEEFloat.floorLog2Rat n₂ d₂ + e₂ > fmt.eMax + 1) := by omega
            unfold IEEEFloat.roundExact
            simp only [hnz2, Bool.false_eq_true, ↓reduceIte, hng2, ht2, hs2]
            let p₂ := if e₂ - (fmt.eMin - ↑fmt.sigBits) ≥ 0
              then (n₂ <<< (e₂ - (fmt.eMin - ↑fmt.sigBits)).toNat, d₂)
              else (n₂, d₂ <<< (-(e₂ - (fmt.eMin - ↑fmt.sigBits))).toNat)
            have hp2_1 : p₂.1 > 0 := by
              dsimp only [p₂]; split
              · rw [Nat.shiftLeft_eq]; exact Nat.mul_pos hn₂ (Nat.two_pow_pos _)
              · exact hn₂
            have hp2_2 : p₂.2 > 0 := by
              dsimp only [p₂]; split
              · exact hd₂
              · rw [Nat.shiftLeft_eq]; exact Nat.mul_pos hd₂ (Nat.two_pow_pos _)
            have hq'_pos : (if IEEEFloat.shouldRoundUp rm s (p₂.1 / p₂.2) (p₂.1 % p₂.2) p₂.2 = true
                then p₂.1 / p₂.2 + 1 else p₂.1 / p₂.2) ≥ 1 := by
              by_cases hrem : p₂.1 % p₂.2 = 0
              · have hdiv : p₂.1 / p₂.2 ≥ 1 := by
                  have := Nat.div_add_mod p₂.1 p₂.2
                  rcases Nat.eq_zero_or_pos (p₂.1 / p₂.2) with hz | hp
                  · rw [hz, hrem] at this; omega
                  · exact hp
                split <;> omega
              · rw [hru_any _ _ _ hrem]; simp
            have hq0 : ((if IEEEFloat.shouldRoundUp rm s (p₂.1 / p₂.2) (p₂.1 % p₂.2) p₂.2 = true
                then p₂.1 / p₂.2 + 1 else p₂.1 / p₂.2) == 0) = false := beq_false_of_ne (by omega)
            change
              let q2' := if IEEEFloat.shouldRoundUp rm s (p₂.1 / p₂.2) (p₂.1 % p₂.2) p₂.2 then p₂.1 / p₂.2 + 1 else p₂.1 / p₂.2
              let r2 := if q2' == 0 then IEEEFloat.zero fmt s else if q2' ≥ 1 <<< fmt.sigBits then IEEEFloat.pack fmt s 1 0 else IEEEFloat.pack fmt s 0 q2'
              0 < r2.rawExp ∨ (0 = r2.rawExp ∧ 1 ≤ r2.rawSig)
            dsimp only
            generalize (if IEEEFloat.shouldRoundUp rm s (p₂.1 / p₂.2) (p₂.1 % p₂.2) p₂.2 = true
                then p₂.1 / p₂.2 + 1 else p₂.1 / p₂.2) = q2' at hq'_pos hq0 ⊢
            simp only [hq0, Bool.false_eq_true, ↓reduceIte]
            by_cases hlt_s : q2' ≥ 1 <<< fmt.sigBits
            · simp only [hlt_s, ↓reduceIte]
              left; rw [pack_rawExp_of_lt s (by have := pow_expBits_ge (fmt := fmt); omega)]; omega
            · simp only [hlt_s, ↓reduceIte]
              right; rw [pack_rawExp, Nat.zero_mod, pack_rawSig_of_lt]
              · exact ⟨rfl, hq'_pos⟩
              · rw [Nat.shiftLeft_eq, Nat.one_mul] at hlt_s; omega
          · rcases hb2.2.2.2.1 (by omega) (by omega) with ⟨_, hov⟩ | ⟨he, _⟩ | ⟨_, he, _⟩
            · rw [hov]
              have := hmax_ge 0 1 (by have := expMask_pos (fmt := fmt); omega)
                (by have := pow_sigBits_ge (fmt := fmt); omega)
              dsimp only at this
              rwa [hpack01_e, hpack01_m] at this
            · left; rw [he]; simp only [FloatFormat.eMin] at hs2; omega
            · left; rw [he]; simp only [FloatFormat.eMin] at hs2; omega
        · simp only [hru, Bool.false_eq_true, ↓reduceIte]
          exact hzero_le _
    · by_cases hs1 : IEEEFloat.floorLog2Rat n₁ d₁ + e₁ < fmt.eMin
      · by_cases hs2 : IEEEFloat.floorLog2Rat n₂ d₂ + e₂ < fmt.eMin
        · have hnz1 : (n₁ == 0 || d₁ == 0) = false := by
            rw [beq_false_of_ne (by omega), beq_false_of_ne (by omega)]; rfl
          have hnz2 : (n₂ == 0 || d₂ == 0) = false := by
            rw [beq_false_of_ne (by omega), beq_false_of_ne (by omega)]; rfl
          have hng1 : ¬(IEEEFloat.floorLog2Rat n₁ d₁ + e₁ > fmt.eMax + 1) := by omega
          have hng2 : ¬(IEEEFloat.floorLog2Rat n₂ d₂ + e₂ > fmt.eMax + 1) := by omega
          have ht2 : ¬(IEEEFloat.floorLog2Rat n₂ d₂ + e₂ < fmt.eMin - (fmt.sigBits : Int) - 2) := by omega
          unfold IEEEFloat.roundExact
          simp only [hnz1, hnz2, Bool.false_eq_true, ↓reduceIte, hng1, hng2, ht1, ht2, hs1, hs2]
          let q := fmt.eMin - (fmt.sigBits : Int)
          let p₁ := if e₁ - q ≥ 0 then (n₁ <<< (e₁ - q).toNat, d₁) else (n₁, d₁ <<< (-(e₁ - q)).toNat)
          let p₂ := if e₂ - q ≥ 0 then (n₂ <<< (e₂ - q).toNat, d₂) else (n₂, d₂ <<< (-(e₂ - q)).toNat)
          have hp1_pos : p₁.2 > 0 := by
            dsimp only [p₁]; split
            · exact hd₁
            · rw [Nat.shiftLeft_eq]; exact Nat.mul_pos hd₁ (Nat.two_pow_pos _)
          have hp2_pos : p₂.2 > 0 := by
            dsimp only [p₂]; split
            · exact hd₂
            · rw [Nat.shiftLeft_eq]; exact Nat.mul_pos hd₂ (Nat.two_pow_pos _)
          have hcross : p₁.1 * p₂.2 ≤ p₂.1 * p₁.2 := by
            have hbase := (posRatLe_iff_shift n₁ d₁ e₁ n₂ d₂ e₂).mp hle
            dsimp only [p₁, p₂]
            split <;> split
            · rename_i h1 h2; simp only [Nat.shiftLeft_eq]
              have hpow := (posRatLe_iff_common n₁ d₁ e₁ n₂ d₂ e₂ q (by omega) (by omega)).mp hle
              calc n₁ * 2 ^ (e₁ - q).toNat * d₂ = n₁ * d₂ * 2 ^ (e₁ - q).toNat := by ac_rfl
                _ ≤ n₂ * d₁ * 2 ^ (e₂ - q).toNat := hpow
                _ = n₂ * 2 ^ (e₂ - q).toNat * d₁ := by ac_rfl
            · rename_i h1 h2; simp only [Nat.shiftLeft_eq]
              have hge : e₁ ≥ e₂ := by omega
              simp only [hge, ↓reduceIte] at hbase
              have hexp : (e₁ - e₂).toNat = (e₁ - q).toNat + (-(e₂ - q)).toNat := by omega
              calc n₁ * 2 ^ (e₁ - q).toNat * (d₂ * 2 ^ (-(e₂ - q)).toNat)
                  = n₁ * d₂ * (2 ^ (e₁ - q).toNat * 2 ^ (-(e₂ - q)).toNat) := by ac_rfl
                _ = n₁ * d₂ * 2 ^ (e₁ - e₂).toNat := by rw [← Nat.pow_add, ← hexp]
                _ ≤ n₂ * d₁ := hbase
            · rename_i h1 h2; simp only [Nat.shiftLeft_eq]
              have hlt : ¬(e₁ ≥ e₂) := by omega
              simp only [hlt, ↓reduceIte] at hbase
              have hexp : (e₂ - e₁).toNat = (e₂ - q).toNat + (-(e₁ - q)).toNat := by omega
              calc n₁ * d₂ ≤ n₂ * d₁ * 2 ^ (e₂ - e₁).toNat := hbase
                _ = n₂ * d₁ * (2 ^ (e₂ - q).toNat * 2 ^ (-(e₁ - q)).toNat) := by rw [hexp, Nat.pow_add]
                _ = n₂ * 2 ^ (e₂ - q).toNat * (d₁ * 2 ^ (-(e₁ - q)).toNat) := by ac_rfl
            · rename_i h1 h2; simp only [Nat.shiftLeft_eq]
              have hbase' := (posRatLe_iff_common n₁ d₁ e₁ n₂ d₂ e₂ (min e₁ e₂) (by omega) (by omega)).mp hle
              have he1 : (-(e₁ - q)).toNat + (e₁ - min e₁ e₂).toNat = (q - min e₁ e₂).toNat := by omega
              have he2 : (-(e₂ - q)).toNat + (e₂ - min e₁ e₂).toNat = (q - min e₁ e₂).toNat := by omega
              have hmul : n₁ * (d₂ * 2 ^ (-(e₂ - q)).toNat) * 2 ^ (e₁ - min e₁ e₂).toNat * 2 ^ (e₂ - min e₁ e₂).toNat ≤
                  n₂ * (d₁ * 2 ^ (-(e₁ - q)).toNat) * 2 ^ (e₁ - min e₁ e₂).toNat * 2 ^ (e₂ - min e₁ e₂).toNat := by
                calc n₁ * (d₂ * 2 ^ (-(e₂ - q)).toNat) * 2 ^ (e₁ - min e₁ e₂).toNat * 2 ^ (e₂ - min e₁ e₂).toNat
                    = (n₁ * d₂ * 2 ^ (e₁ - min e₁ e₂).toNat) * (2 ^ (-(e₂ - q)).toNat * 2 ^ (e₂ - min e₁ e₂).toNat) := by ac_rfl
                  _ ≤ (n₂ * d₁ * 2 ^ (e₂ - min e₁ e₂).toNat) * 2 ^ (q - min e₁ e₂).toNat := by
                      rw [← Nat.pow_add, he2]; exact Nat.mul_le_mul_right _ hbase'
                  _ = (n₂ * d₁ * 2 ^ (e₂ - min e₁ e₂).toNat) * (2 ^ (-(e₁ - q)).toNat * 2 ^ (e₁ - min e₁ e₂).toNat) := by
                      rw [← Nat.pow_add, he1]
                  _ = n₂ * (d₁ * 2 ^ (-(e₁ - q)).toNat) * 2 ^ (e₁ - min e₁ e₂).toNat * 2 ^ (e₂ - min e₁ e₂).toNat := by ac_rfl
              exact Nat.le_of_mul_le_mul_right (Nat.le_of_mul_le_mul_right hmul (Nat.two_pow_pos _)) (Nat.two_pow_pos _)
          have hqle := rounded_quot_mono rm s hp1_pos hp2_pos hcross
          change
            let q1' := if IEEEFloat.shouldRoundUp rm s (p₁.1 / p₁.2) (p₁.1 % p₁.2) p₁.2 then p₁.1 / p₁.2 + 1 else p₁.1 / p₁.2
            let q2' := if IEEEFloat.shouldRoundUp rm s (p₂.1 / p₂.2) (p₂.1 % p₂.2) p₂.2 then p₂.1 / p₂.2 + 1 else p₂.1 / p₂.2
            let r1 := if q1' == 0 then IEEEFloat.zero fmt s else if q1' ≥ 1 <<< fmt.sigBits then IEEEFloat.pack fmt s 1 0 else IEEEFloat.pack fmt s 0 q1'
            let r2 := if q2' == 0 then IEEEFloat.zero fmt s else if q2' ≥ 1 <<< fmt.sigBits then IEEEFloat.pack fmt s 1 0 else IEEEFloat.pack fmt s 0 q2'
            r1.rawExp < r2.rawExp ∨ (r1.rawExp = r2.rawExp ∧ r1.rawSig ≤ r2.rawSig)
          dsimp only
          generalize (if IEEEFloat.shouldRoundUp rm s (p₁.1 / p₁.2) (p₁.1 % p₁.2) p₁.2 = true then p₁.1 / p₁.2 + 1 else p₁.1 / p₁.2) = q1' at hqle ⊢
          generalize (if IEEEFloat.shouldRoundUp rm s (p₂.1 / p₂.2) (p₂.1 % p₂.2) p₂.2 = true then p₂.1 / p₂.2 + 1 else p₂.1 / p₂.2) = q2' at hqle ⊢
          by_cases h10 : (q1' == 0) = true
          · simp only [h10, ↓reduceIte]; exact hzero_le _
          · simp only [h10, Bool.false_eq_true, ↓reduceIte]
            have h20 : (q2' == 0) = false := beq_false_of_ne (by
              have : q1' ≠ 0 := fun h => h10 (beq_iff_eq.mpr h); omega)
            simp only [h20, Bool.false_eq_true, ↓reduceIte]
            by_cases h1c : q1' ≥ 1 <<< fmt.sigBits
            · have h2c : q2' ≥ 1 <<< fmt.sigBits := by omega
              simp only [h1c, h2c, ↓reduceIte]; exact Or.inr ⟨trivial, Nat.le_refl _⟩
            · simp only [h1c, ↓reduceIte]
              by_cases h2c : q2' ≥ 1 <<< fmt.sigBits
              · simp only [h2c, ↓reduceIte]
                left; rw [pack_rawExp, Nat.zero_mod,
                  pack_rawExp_of_lt s (by have := pow_expBits_ge (fmt := fmt); omega)]; omega
              · simp only [h2c, ↓reduceIte]
                rw [Nat.shiftLeft_eq, Nat.one_mul] at h1c h2c
                right; rw [pack_rawExp, pack_rawExp, Nat.zero_mod,
                  pack_rawSig_of_lt s 0 (by omega), pack_rawSig_of_lt s 0 (by omega)]
                exact ⟨rfl, hqle⟩
        · rcases hb1.2.2.1 (by omega) hs1 with h1_0 | ⟨h1_1, h1_m0⟩
          · rcases hb2.2.2.2.1 (by omega) (by omega) with ⟨_, hov⟩ | ⟨he2, _⟩ | ⟨_, he2, _⟩
            · rw [hov]
              have h1lt : (IEEEFloat.roundExact fmt rm s n₁ d₁ e₁).rawExp < fmt.expMask := by
                rw [h1_0]; have := expMask_pos (fmt := fmt); omega
              have := hmax_ge (IEEEFloat.roundExact fmt rm s n₁ d₁ e₁).rawExp (IEEEFloat.roundExact fmt rm s n₁ d₁ e₁).rawSig h1lt (rawSig_lt _)
              dsimp only at this
              rwa [show IEEEFloat.pack fmt s (IEEEFloat.roundExact fmt rm s n₁ d₁ e₁).rawExp
                (IEEEFloat.roundExact fmt rm s n₁ d₁ e₁).rawSig = IEEEFloat.roundExact fmt rm s n₁ d₁ e₁ by
                apply ext_fields <;> simp only [fp_simp, pack_rawExp_of_lt _ (rawExp_lt _), pack_rawSig_of_lt _ _ (rawSig_lt _)]] at this
            · left; rw [h1_0, he2]; simp only [FloatFormat.eMin] at hs2; omega
            · left; rw [h1_0, he2]; simp only [FloatFormat.eMin] at hs2; omega
          · rcases hb2.2.2.2.1 (by omega) (by omega) with ⟨_, hov⟩ | ⟨he2, _⟩ | ⟨_, he2, _⟩
            · rw [hov]
              have h1lt : (IEEEFloat.roundExact fmt rm s n₁ d₁ e₁).rawExp < fmt.expMask := by
                rw [h1_1]; have := expMask_pos (fmt := fmt); omega
              have := hmax_ge (IEEEFloat.roundExact fmt rm s n₁ d₁ e₁).rawExp (IEEEFloat.roundExact fmt rm s n₁ d₁ e₁).rawSig h1lt (rawSig_lt _)
              dsimp only at this
              rwa [show IEEEFloat.pack fmt s (IEEEFloat.roundExact fmt rm s n₁ d₁ e₁).rawExp
                (IEEEFloat.roundExact fmt rm s n₁ d₁ e₁).rawSig = IEEEFloat.roundExact fmt rm s n₁ d₁ e₁ by
                apply ext_fields <;> simp only [fp_simp, pack_rawExp_of_lt _ (rawExp_lt _), pack_rawSig_of_lt _ _ (rawSig_lt _)]] at this
            · rw [h1_1, h1_m0, he2]; simp only [FloatFormat.eMin] at hs2; omega
            · left; rw [h1_1, he2]; simp only [FloatFormat.eMin] at hs2; omega
      · have hs2 : ¬(IEEEFloat.floorLog2Rat n₂ d₂ + e₂ < fmt.eMin) := by omega
        rcases Int.lt_or_eq_of_le he_le with he_lt | he_eq
        · rcases hb1.2.2.2.1 (by omega) (by omega) with ⟨he1_max, _⟩ | ⟨he1, _⟩ | ⟨_, he1, hm1⟩
          · omega
          · rcases hb2.2.2.2.1 (by omega) (by omega) with ⟨_, hov2'⟩ | ⟨he2, _⟩ | ⟨_, he2, _⟩
            · rw [hov2']
              have h1lt : (IEEEFloat.roundExact fmt rm s n₁ d₁ e₁).rawExp < fmt.expMask := by
                rw [he1]; have := expMask_eq_two_bias_add_one (fmt := fmt); simp only [FloatFormat.eMax] at hov2; omega
              have := hmax_ge (IEEEFloat.roundExact fmt rm s n₁ d₁ e₁).rawExp (IEEEFloat.roundExact fmt rm s n₁ d₁ e₁).rawSig h1lt (rawSig_lt _)
              dsimp only at this
              rwa [show IEEEFloat.pack fmt s (IEEEFloat.roundExact fmt rm s n₁ d₁ e₁).rawExp
                (IEEEFloat.roundExact fmt rm s n₁ d₁ e₁).rawSig = IEEEFloat.roundExact fmt rm s n₁ d₁ e₁ by
                apply ext_fields <;> simp only [fp_simp, pack_rawExp_of_lt _ (rawExp_lt _), pack_rawSig_of_lt _ _ (rawSig_lt _)]] at this
            · left; rw [he1, he2]; simp only [FloatFormat.eMin] at hs1; omega
            · left; rw [he1, he2]; simp only [FloatFormat.eMin] at hs1; omega
          · rcases hb2.2.2.2.1 (by omega) (by omega) with ⟨_, hov2'⟩ | ⟨he2, _⟩ | ⟨_, he2, _⟩
            · rw [hov2']
              have h1lt : (IEEEFloat.roundExact fmt rm s n₁ d₁ e₁).rawExp < fmt.expMask := by
                rw [he1]; have := expMask_eq_two_bias_add_one (fmt := fmt); simp only [FloatFormat.eMax] at hov2; omega
              have := hmax_ge (IEEEFloat.roundExact fmt rm s n₁ d₁ e₁).rawExp (IEEEFloat.roundExact fmt rm s n₁ d₁ e₁).rawSig h1lt (rawSig_lt _)
              dsimp only at this
              rwa [show IEEEFloat.pack fmt s (IEEEFloat.roundExact fmt rm s n₁ d₁ e₁).rawExp
                (IEEEFloat.roundExact fmt rm s n₁ d₁ e₁).rawSig = IEEEFloat.roundExact fmt rm s n₁ d₁ e₁ by
                apply ext_fields <;> simp only [fp_simp, pack_rawExp_of_lt _ (rawExp_lt _), pack_rawSig_of_lt _ _ (rawSig_lt _)]] at this
            · rw [he1, hm1, he2]; simp only [FloatFormat.eMin] at hs1; omega
            · left; rw [he1, he2]; simp only [FloatFormat.eMin] at hs1; omega
        · -- Same normal exponent `e₁ = e₂`: SAME quantum `q = e₂ - sigBits`, use `rounded_quot_mono`!
          have hnz1 : (n₁ == 0 || d₁ == 0) = false := by
            rw [beq_false_of_ne (by omega), beq_false_of_ne (by omega)]; rfl
          have hnz2 : (n₂ == 0 || d₂ == 0) = false := by
            rw [beq_false_of_ne (by omega), beq_false_of_ne (by omega)]; rfl
          have hng1 : ¬(IEEEFloat.floorLog2Rat n₁ d₁ + e₁ > fmt.eMax + 1) := by omega
          have hng2 : ¬(IEEEFloat.floorLog2Rat n₂ d₂ + e₂ > fmt.eMax + 1) := by omega
          have ht2 : ¬(IEEEFloat.floorLog2Rat n₂ d₂ + e₂ < fmt.eMin - (fmt.sigBits : Int) - 2) := by omega
          unfold IEEEFloat.roundExact
          simp only [hnz1, hnz2, Bool.false_eq_true, ↓reduceIte, hng1, hng2, ht1, ht2, hs1, hs2, he_eq]
          let e := IEEEFloat.floorLog2Rat n₂ d₂ + e₂
          let q := e - (fmt.sigBits : Int)
          let p₁ := if e₁ - q ≥ 0 then (n₁ <<< (e₁ - q).toNat, d₁) else (n₁, d₁ <<< (-(e₁ - q)).toNat)
          let p₂ := if e₂ - q ≥ 0 then (n₂ <<< (e₂ - q).toNat, d₂) else (n₂, d₂ <<< (-(e₂ - q)).toNat)
          have hp1_pos : p₁.2 > 0 := by
            dsimp only [p₁]; split
            · exact hd₁
            · rw [Nat.shiftLeft_eq]; exact Nat.mul_pos hd₁ (Nat.two_pow_pos _)
          have hp2_pos : p₂.2 > 0 := by
            dsimp only [p₂]; split
            · exact hd₂
            · rw [Nat.shiftLeft_eq]; exact Nat.mul_pos hd₂ (Nat.two_pow_pos _)
          have hcross : p₁.1 * p₂.2 ≤ p₂.1 * p₁.2 := by
            have hbase := (posRatLe_iff_shift n₁ d₁ e₁ n₂ d₂ e₂).mp hle
            dsimp only [p₁, p₂]
            split <;> split
            · rename_i h1 h2; simp only [Nat.shiftLeft_eq]
              have hpow := (posRatLe_iff_common n₁ d₁ e₁ n₂ d₂ e₂ q (by omega) (by omega)).mp hle
              calc n₁ * 2 ^ (e₁ - q).toNat * d₂ = n₁ * d₂ * 2 ^ (e₁ - q).toNat := by ac_rfl
                _ ≤ n₂ * d₁ * 2 ^ (e₂ - q).toNat := hpow
                _ = n₂ * 2 ^ (e₂ - q).toNat * d₁ := by ac_rfl
            · rename_i h1 h2; simp only [Nat.shiftLeft_eq]
              have hge : e₁ ≥ e₂ := by omega
              simp only [hge, ↓reduceIte] at hbase
              have hexp : (e₁ - e₂).toNat = (e₁ - q).toNat + (-(e₂ - q)).toNat := by omega
              calc n₁ * 2 ^ (e₁ - q).toNat * (d₂ * 2 ^ (-(e₂ - q)).toNat)
                  = n₁ * d₂ * (2 ^ (e₁ - q).toNat * 2 ^ (-(e₂ - q)).toNat) := by ac_rfl
                _ = n₁ * d₂ * 2 ^ (e₁ - e₂).toNat := by rw [← Nat.pow_add, ← hexp]
                _ ≤ n₂ * d₁ := hbase
            · rename_i h1 h2; simp only [Nat.shiftLeft_eq]
              have hlt : ¬(e₁ ≥ e₂) := by omega
              simp only [hlt, ↓reduceIte] at hbase
              have hexp : (e₂ - e₁).toNat = (e₂ - q).toNat + (-(e₁ - q)).toNat := by omega
              calc n₁ * d₂ ≤ n₂ * d₁ * 2 ^ (e₂ - e₁).toNat := hbase
                _ = n₂ * d₁ * (2 ^ (e₂ - q).toNat * 2 ^ (-(e₁ - q)).toNat) := by rw [hexp, Nat.pow_add]
                _ = n₂ * 2 ^ (e₂ - q).toNat * (d₁ * 2 ^ (-(e₁ - q)).toNat) := by ac_rfl
            · rename_i h1 h2; simp only [Nat.shiftLeft_eq]
              have hbase' := (posRatLe_iff_common n₁ d₁ e₁ n₂ d₂ e₂ (min e₁ e₂) (by omega) (by omega)).mp hle
              have he1 : (-(e₁ - q)).toNat + (e₁ - min e₁ e₂).toNat = (q - min e₁ e₂).toNat := by omega
              have he2 : (-(e₂ - q)).toNat + (e₂ - min e₁ e₂).toNat = (q - min e₁ e₂).toNat := by omega
              have hmul : n₁ * (d₂ * 2 ^ (-(e₂ - q)).toNat) * 2 ^ (e₁ - min e₁ e₂).toNat * 2 ^ (e₂ - min e₁ e₂).toNat ≤
                  n₂ * (d₁ * 2 ^ (-(e₁ - q)).toNat) * 2 ^ (e₁ - min e₁ e₂).toNat * 2 ^ (e₂ - min e₁ e₂).toNat := by
                calc n₁ * (d₂ * 2 ^ (-(e₂ - q)).toNat) * 2 ^ (e₁ - min e₁ e₂).toNat * 2 ^ (e₂ - min e₁ e₂).toNat
                    = (n₁ * d₂ * 2 ^ (e₁ - min e₁ e₂).toNat) * (2 ^ (-(e₂ - q)).toNat * 2 ^ (e₂ - min e₁ e₂).toNat) := by ac_rfl
                  _ ≤ (n₂ * d₁ * 2 ^ (e₂ - min e₁ e₂).toNat) * 2 ^ (q - min e₁ e₂).toNat := by
                      rw [← Nat.pow_add, he2]; exact Nat.mul_le_mul_right _ hbase'
                  _ = (n₂ * d₁ * 2 ^ (e₂ - min e₁ e₂).toNat) * (2 ^ (-(e₁ - q)).toNat * 2 ^ (e₁ - min e₁ e₂).toNat) := by
                      rw [← Nat.pow_add, he1]
                  _ = n₂ * (d₁ * 2 ^ (-(e₁ - q)).toNat) * 2 ^ (e₁ - min e₁ e₂).toNat * 2 ^ (e₂ - min e₁ e₂).toNat := by ac_rfl
              exact Nat.le_of_mul_le_mul_right (Nat.le_of_mul_le_mul_right hmul (Nat.two_pow_pos _)) (Nat.two_pow_pos _)
          have hqle := rounded_quot_mono rm s hp1_pos hp2_pos hcross
          -- Also `q1' ≥ 2^sigBits` because `2^e ≤ r₁` ⇒ `p₁.1 / p₁.2 ≥ 2^sigBits`!
          have hq1_ge : p₁.1 / p₁.2 ≥ 2 ^ fmt.sigBits := by
            have hs1' := floorLog2Rat_spec hn₁ hd₁
            dsimp only at hs1'
            have he1_eq : IEEEFloat.floorLog2Rat n₁ d₁ + e₁ = e := he_eq
            -- `p₁.1 / p₁.2 = (n₁ / d₁) * 2^(e₁ - (e - sigBits)) ≥ 2^(e - (e - sigBits)) = 2^sigBits`
            have hle_pow : PosRatLe 1 1 e n₁ d₁ e₁ := by
              rw [← he1_eq, posRatLe_iff_shift]
              generalize hk₁ : IEEEFloat.floorLog2Rat n₁ d₁ = k₁ at hs1' ⊢
              by_cases hk : k₁ ≥ 0
              · simp only [hk, ↓reduceIte] at hs1'
                have hge : k₁ + e₁ ≥ e₁ := by omega
                simp only [hge, ↓reduceIte, Nat.one_mul, Nat.mul_one]
                have : (k₁ + e₁ - e₁).toNat = k₁.toNat := by omega
                rw [this]; exact hs1'.1
              · simp only [hk, ↓reduceIte] at hs1'
                have hlt : ¬(k₁ + e₁ ≥ e₁) := by omega
                have : (e₁ - (k₁ + e₁)).toNat = (-k₁).toNat := by omega
                simp only [hlt, ↓reduceIte, Nat.one_mul, Nat.mul_one, this]
                exact hs1'.1
            have hmul_le : 2 ^ fmt.sigBits * p₁.2 ≤ p₁.1 := by
              dsimp only [p₁]
              split
              · rename_i hge
                have hpow := (posRatLe_iff_common 1 1 e n₁ d₁ e₁ q (by omega) (by omega)).mp hle_pow
                simp only [Nat.one_mul, Nat.mul_one] at hpow
                have : (e - q).toNat = fmt.sigBits := by omega
                rw [this] at hpow
                rw [Nat.shiftLeft_eq, Nat.mul_comm (2 ^ fmt.sigBits) d₁]; exact hpow
              · rename_i hlt
                have hpow := (posRatLe_iff_common 1 1 e n₁ d₁ e₁ e₁ (by omega) (by omega)).mp hle_pow
                simp only [Nat.one_mul, Nat.mul_one, Int.sub_self, Int.toNat_zero, Nat.pow_zero] at hpow
                rw [Nat.shiftLeft_eq]
                have : fmt.sigBits + (-(e₁ - q)).toNat = (e - e₁).toNat := by omega
                calc 2 ^ fmt.sigBits * (d₁ * 2 ^ (-(e₁ - q)).toNat)
                    = d₁ * (2 ^ fmt.sigBits * 2 ^ (-(e₁ - q)).toNat) := by ac_rfl
                  _ = d₁ * 2 ^ (e - e₁).toNat := by rw [← Nat.pow_add, this]
                  _ ≤ n₁ := hpow
            exact (Nat.le_div_iff_mul_le hp1_pos).mpr hmul_le
          have hnov : ¬(e > fmt.eMax) := by omega
          change
            let q1' := if IEEEFloat.shouldRoundUp rm s (p₁.1 / p₁.2) (p₁.1 % p₁.2) p₁.2 then p₁.1 / p₁.2 + 1 else p₁.1 / p₁.2
            let q2' := if IEEEFloat.shouldRoundUp rm s (p₂.1 / p₂.2) (p₂.1 % p₂.2) p₂.2 then p₂.1 / p₂.2 + 1 else p₂.1 / p₂.2
            let r1 := if q1' ≥ 1 <<< fmt.precision then if e + 1 > fmt.eMax then IEEEFloat.overflowResult fmt rm s else IEEEFloat.pack fmt s (e + 1 + ↑fmt.bias).toNat 0 else if e > fmt.eMax then IEEEFloat.overflowResult fmt rm s else IEEEFloat.pack fmt s (e + ↑fmt.bias).toNat (q1' - 1 <<< fmt.sigBits)
            let r2 := if q2' ≥ 1 <<< fmt.precision then if e + 1 > fmt.eMax then IEEEFloat.overflowResult fmt rm s else IEEEFloat.pack fmt s (e + 1 + ↑fmt.bias).toNat 0 else if e > fmt.eMax then IEEEFloat.overflowResult fmt rm s else IEEEFloat.pack fmt s (e + ↑fmt.bias).toNat (q2' - 1 <<< fmt.sigBits)
            r1.rawExp < r2.rawExp ∨ (r1.rawExp = r2.rawExp ∧ r1.rawSig ≤ r2.rawSig)
          dsimp only
          have hq1'_ge : (if IEEEFloat.shouldRoundUp rm s (p₁.1 / p₁.2) (p₁.1 % p₁.2) p₁.2 = true then p₁.1 / p₁.2 + 1 else p₁.1 / p₁.2) ≥ 2 ^ fmt.sigBits := by
            split <;> omega
          generalize (if IEEEFloat.shouldRoundUp rm s (p₁.1 / p₁.2) (p₁.1 % p₁.2) p₁.2 = true then p₁.1 / p₁.2 + 1 else p₁.1 / p₁.2) = q1' at hqle hq1'_ge ⊢
          generalize (if IEEEFloat.shouldRoundUp rm s (p₂.1 / p₂.2) (p₂.1 % p₂.2) p₂.2 = true then p₂.1 / p₂.2 + 1 else p₂.1 / p₂.2) = q2' at hqle ⊢
          have he_lt2 : (e + (fmt.bias : Int)).toNat < 2 ^ fmt.expBits := by
            have := expMask_eq_two_bias_add_one (fmt := fmt)
            rw [expMask_eq] at this; simp only [FloatFormat.eMax] at hov2; omega
          have he_ltm : (e + (fmt.bias : Int)).toNat < fmt.expMask := by
            have := expMask_eq_two_bias_add_one (fmt := fmt)
            simp only [FloatFormat.eMax] at hov2; omega
          by_cases h1c : q1' ≥ 1 <<< fmt.precision
          · have h2c : q2' ≥ 1 <<< fmt.precision := by omega
            simp only [h1c, h2c, ↓reduceIte]; exact Or.inr ⟨trivial, Nat.le_refl _⟩
          · simp only [h1c, hnov, ↓reduceIte]
            have hsig1_lt : q1' - 1 <<< fmt.sigBits < 2 ^ fmt.sigBits := by
              simp only [FloatFormat.precision, Nat.shiftLeft_eq, Nat.one_mul, Nat.pow_succ, Nat.mul_comm] at h1c ⊢
              omega
            by_cases h2c : q2' ≥ 1 <<< fmt.precision
            · simp only [h2c, ↓reduceIte]
              by_cases hov' : e + 1 > fmt.eMax
              · simp only [hov', ↓reduceIte]; exact hmax_ge _ _ he_ltm hsig1_lt
              · simp only [hov', ↓reduceIte]
                have he1_lt2 : (e + 1 + (fmt.bias : Int)).toNat < 2 ^ fmt.expBits := by
                  have := expMask_eq_two_bias_add_one (fmt := fmt)
                  rw [expMask_eq] at this; simp only [FloatFormat.eMax] at hov'; omega
                left; rw [pack_rawExp_of_lt s he_lt2, pack_rawExp_of_lt s he1_lt2]
                simp only [FloatFormat.eMin] at hs2; omega
            · simp only [h2c, ↓reduceIte]
              have hsig2_lt : q2' - 1 <<< fmt.sigBits < 2 ^ fmt.sigBits := by
                simp only [FloatFormat.precision, Nat.shiftLeft_eq, Nat.one_mul, Nat.pow_succ, Nat.mul_comm] at h2c ⊢
                omega
              right
              rw [pack_rawExp_of_lt s he_lt2, pack_rawExp_of_lt s he_lt2,
                  pack_rawSig_of_lt s _ hsig1_lt, pack_rawSig_of_lt s _ hsig2_lt]
              exact ⟨rfl, by omega⟩

/-- **Universal Monotonicity of `roundExact`** (positive sign):
    `r₁ ≤ r₂ → roundExact(r₁) ≤ roundExact(r₂)` for ALL `ValidFormat fmt` and ALL `rm`. -/
theorem roundExact_mono_pos {fmt : FloatFormat} [ValidFormat fmt] (rm : RoundingMode)
    {n₁ d₁ n₂ d₂ : Nat} {e₁ e₂ : Int}
    (hn₁ : n₁ > 0) (hd₁ : d₁ > 0) (hn₂ : n₂ > 0) (hd₂ : d₂ > 0)
    (hle : PosRatLe n₁ d₁ e₁ n₂ d₂ e₂) :
    (IEEEFloat.compareNonNaN (IEEEFloat.roundExact fmt rm false n₁ d₁ e₁)
      (IEEEFloat.roundExact fmt rm false n₂ d₂ e₂) != .gt) = true := by
  have hs : (IEEEFloat.roundExact fmt rm false n₁ d₁ e₁).sign =
            (IEEEFloat.roundExact fmt rm false n₂ d₂ e₂).sign := by simp only [fp_simp]
  rw [compareNonNaN_same_sign_ne_gt hs]
  right; simp only [fp_simp, Bool.false_eq_true, ↓reduceIte]
  exact roundExact_mag_mono rm false hn₁ hd₁ hn₂ hd₂ hle

/-- **Universal Monotonicity of `roundExact`** (negative sign):
    `r₁ ≤ r₂ → roundExact(-r₂) ≤ roundExact(-r₁)` for ALL `ValidFormat fmt` and ALL `rm`. -/
theorem roundExact_mono_neg {fmt : FloatFormat} [ValidFormat fmt] (rm : RoundingMode)
    {n₁ d₁ n₂ d₂ : Nat} {e₁ e₂ : Int}
    (hn₁ : n₁ > 0) (hd₁ : d₁ > 0) (hn₂ : n₂ > 0) (hd₂ : d₂ > 0)
    (hle : PosRatLe n₁ d₁ e₁ n₂ d₂ e₂) :
    (IEEEFloat.compareNonNaN (IEEEFloat.roundExact fmt rm true n₂ d₂ e₂)
      (IEEEFloat.roundExact fmt rm true n₁ d₁ e₁) != .gt) = true := by
  have hs : (IEEEFloat.roundExact fmt rm true n₂ d₂ e₂).sign =
            (IEEEFloat.roundExact fmt rm true n₁ d₁ e₁).sign := by simp only [fp_simp]
  rw [compareNonNaN_same_sign_ne_gt hs]
  right; simp only [fp_simp, ↓reduceIte]
  exact roundExact_mag_mono rm true hn₁ hd₁ hn₂ hd₂ hle

end CompareBasic

end FpTactics
