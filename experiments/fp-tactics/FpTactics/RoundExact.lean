import FpTactics.BitLevel

/-!
# Exact Rational Semantics of `roundExact` and `IEEEFloat.add`

Establishes the universal semantic laws of `IEEEFloat.roundExact` and `IEEEFloat.toDyadic`:
1. `PosRatEq` / `PosRatLe`: exact equality/inequality of positive dyadic rationals `(n / d) * 2^e` in pure `Nat`/`Int`.
2. `floorLog2Rat_spec`: `floorLog2Rat n d` is the unique `k` with `2^k ≤ n / d < 2^(k+1)`.
3. `roundExact_congr`: `roundExact` depends only on the exact positive rational value.
4. `roundExact_toDyadic`: for any finite non-zero float `x`, `roundExact fmt rm s m 1 e = x`.
5. `roundExact_sign` / `roundExact_isNaN`: `roundExact` never returns NaN and preserves sign.
-/

namespace FpTactics

open LeanNanoLlvm
open ValidFormat

/-! ### Exact Positive Rational Equality & Inequality (in pure `Nat`/`Int`) -/

/-- Exact equality `(n₁ / d₁) * 2^e₁ = (n₂ / d₂) * 2^e₂` for positive rationals,
    encoded without division as `n₁ * d₂ * 2^(e₁ - min e₁ e₂) = n₂ * d₁ * 2^(e₂ - min e₁ e₂)`. -/
def PosRatEq (n₁ d₁ : Nat) (e₁ : Int) (n₂ d₂ : Nat) (e₂ : Int) : Prop :=
  let m := min e₁ e₂
  n₁ * d₂ * 2 ^ (e₁ - m).toNat = n₂ * d₁ * 2 ^ (e₂ - m).toNat

/-- Exact inequality `(n₁ / d₁) * 2^e₁ ≤ (n₂ / d₂) * 2^e₂` for positive rationals. -/
def PosRatLe (n₁ d₁ : Nat) (e₁ : Int) (n₂ d₂ : Nat) (e₂ : Int) : Prop :=
  let m := min e₁ e₂
  n₁ * d₂ * 2 ^ (e₁ - m).toNat ≤ n₂ * d₁ * 2 ^ (e₂ - m).toNat

theorem posRatEq_iff_shift (n₁ d₁ : Nat) (e₁ : Int) (n₂ d₂ : Nat) (e₂ : Int) :
    PosRatEq n₁ d₁ e₁ n₂ d₂ e₂ ↔
      (if e₁ ≥ e₂ then n₁ * d₂ * 2 ^ (e₁ - e₂).toNat = n₂ * d₁
       else n₁ * d₂ = n₂ * d₁ * 2 ^ (e₂ - e₁).toNat) := by
  unfold PosRatEq
  by_cases h : e₁ ≥ e₂
  · have hmin : min e₁ e₂ = e₂ := Int.min_eq_right h
    simp only [h, ↓reduceIte, hmin, Int.sub_self, Int.toNat_zero, Nat.pow_zero, Nat.mul_one]
  · have hlt : e₁ ≤ e₂ := by omega
    have hmin : min e₁ e₂ = e₁ := Int.min_eq_left hlt
    simp only [h, ↓reduceIte, hmin, Int.sub_self, Int.toNat_zero, Nat.pow_zero, Nat.mul_one]

theorem posRatLe_iff_shift (n₁ d₁ : Nat) (e₁ : Int) (n₂ d₂ : Nat) (e₂ : Int) :
    PosRatLe n₁ d₁ e₁ n₂ d₂ e₂ ↔
      (if e₁ ≥ e₂ then n₁ * d₂ * 2 ^ (e₁ - e₂).toNat ≤ n₂ * d₁
       else n₁ * d₂ ≤ n₂ * d₁ * 2 ^ (e₂ - e₁).toNat) := by
  unfold PosRatLe
  by_cases h : e₁ ≥ e₂
  · have hmin : min e₁ e₂ = e₂ := Int.min_eq_right h
    simp only [h, ↓reduceIte, hmin, Int.sub_self, Int.toNat_zero, Nat.pow_zero, Nat.mul_one]
  · have hlt : e₁ ≤ e₂ := by omega
    have hmin : min e₁ e₂ = e₁ := Int.min_eq_left hlt
    simp only [h, ↓reduceIte, hmin, Int.sub_self, Int.toNat_zero, Nat.pow_zero, Nat.mul_one]

/-- Characterization of `PosRatEq` with an arbitrary common lower bound `q ≤ e₁, e₂`. -/
theorem posRatEq_iff_common (n₁ d₁ : Nat) (e₁ : Int) (n₂ d₂ : Nat) (e₂ : Int)
    (q : Int) (hq1 : q ≤ e₁) (hq2 : q ≤ e₂) :
    PosRatEq n₁ d₁ e₁ n₂ d₂ e₂ ↔
      n₁ * d₂ * 2 ^ (e₁ - q).toNat = n₂ * d₁ * 2 ^ (e₂ - q).toNat := by
  unfold PosRatEq
  have hm : q ≤ min e₁ e₂ := by omega
  have h1 : (e₁ - q).toNat = (e₁ - min e₁ e₂).toNat + (min e₁ e₂ - q).toNat := by omega
  have h2 : (e₂ - q).toNat = (e₂ - min e₁ e₂).toNat + (min e₁ e₂ - q).toNat := by omega
  rw [h1, h2, Nat.pow_add, Nat.pow_add, ← Nat.mul_assoc, ← Nat.mul_assoc]
  have hpos : 2 ^ (min e₁ e₂ - q).toNat > 0 := Nat.two_pow_pos _
  exact ⟨fun h => by rw [h], fun h => Nat.eq_of_mul_eq_mul_right hpos h⟩

/-- Characterization of `PosRatLe` with an arbitrary common lower bound `q ≤ e₁, e₂`. -/
theorem posRatLe_iff_common (n₁ d₁ : Nat) (e₁ : Int) (n₂ d₂ : Nat) (e₂ : Int)
    (q : Int) (hq1 : q ≤ e₁) (hq2 : q ≤ e₂) :
    PosRatLe n₁ d₁ e₁ n₂ d₂ e₂ ↔
      n₁ * d₂ * 2 ^ (e₁ - q).toNat ≤ n₂ * d₁ * 2 ^ (e₂ - q).toNat := by
  unfold PosRatLe
  have hm : q ≤ min e₁ e₂ := by omega
  have h1 : (e₁ - q).toNat = (e₁ - min e₁ e₂).toNat + (min e₁ e₂ - q).toNat := by omega
  have h2 : (e₂ - q).toNat = (e₂ - min e₁ e₂).toNat + (min e₁ e₂ - q).toNat := by omega
  rw [h1, h2, Nat.pow_add, Nat.pow_add, ← Nat.mul_assoc, ← Nat.mul_assoc]
  have hpos : 2 ^ (min e₁ e₂ - q).toNat > 0 := Nat.two_pow_pos _
  exact ⟨fun h => Nat.mul_le_mul_right _ h, fun h => Nat.le_of_mul_le_mul_right h hpos⟩

/-! ### Exact Specification of `floorLog2Rat` -/

/-- Exact characterization of `Nat.log2`: for `n > 0`, `2 ^ n.log2 ≤ n < 2 ^ (n.log2 + 1)`. -/
theorem nat_log2_bounds {n : Nat} (hn : n > 0) :
    2 ^ n.log2 ≤ n ∧ n < 2 ^ (n.log2 + 1) := by
  have h1 : 2 ^ n.log2 ≤ n := (Nat.le_log2 (by omega)).mp (Nat.le_refl _)
  have h2 : n < 2 ^ (n.log2 + 1) := by
    cases Nat.lt_or_ge n (2 ^ (n.log2 + 1)) with
    | inl h => exact h
    | inr hle =>
      have : n.log2 + 1 ≤ n.log2 := (Nat.le_log2 (by omega)).mpr hle
      omega
  exact ⟨h1, h2⟩

/-- Uniqueness of `Nat.log2`: if `2^k ≤ n < 2^(k+1)`, then `n.log2 = k`. -/
theorem nat_log2_eq_of_bounds {n k : Nat} (hlo : 2 ^ k ≤ n) (hhi : n < 2 ^ (k + 1)) :
    n.log2 = k := by
  have hn : n > 0 := Nat.lt_of_lt_of_le (Nat.two_pow_pos k) hlo
  have ⟨hb1, hb2⟩ := nat_log2_bounds hn
  cases Nat.lt_trichotomy n.log2 k with
  | inl hlt =>
    have : 2 ^ (n.log2 + 1) ≤ 2 ^ k := Nat.pow_le_pow_right (by omega) hlt
    omega
  | inr h =>
    cases h with
    | inl heq => exact heq
    | inr hgt =>
      have : 2 ^ (k + 1) ≤ 2 ^ n.log2 := Nat.pow_le_pow_right (by omega) hgt
      omega

/-- `floorLog2Rat` equals `Nat.log2` when `den = 1`. -/
theorem floorLog2Rat_den_one {num : Nat} (hn : num > 0) :
    IEEEFloat.floorLog2Rat num 1 = (num.log2 : Int) := by
  unfold IEEEFloat.floorLog2Rat
  have hlog1 : Nat.log2 1 = 0 := rfl
  rw [hlog1]
  have hsub : (num.log2 : Int) - (0 : Nat) = (num.log2 : Int) := by omega
  rw [hsub]
  have hge : (num.log2 : Int) ≥ 0 := by omega
  have hto : ((num.log2 : Int)).toNat = num.log2 := rfl
  simp only [hge, ↓reduceIte, hto, Nat.shiftLeft_eq, Nat.one_mul]
  have ⟨hlo, _⟩ := nat_log2_bounds hn
  have hnotlt : ¬(num < 2 ^ num.log2) := by omega
  simp only [hnotlt, ↓reduceIte]

/-- Exact specification of `k = floorLog2Rat num den`:
    `2^k ≤ num / den < 2^(k+1)`. -/
theorem floorLog2Rat_spec {num den : Nat} (hn : num > 0) (hd : den > 0) :
    let k := IEEEFloat.floorLog2Rat num den
    (if k ≥ 0 then den * 2 ^ k.toNat ≤ num ∧ num < den * 2 ^ (k.toNat + 1)
     else den ≤ num * 2 ^ (-k).toNat ∧ num * 2 ^ (-k - 1).toNat < den) := by
  have ⟨hn1, hn2⟩ := nat_log2_bounds hn
  have ⟨hd1, hd2⟩ := nat_log2_bounds hd
  unfold IEEEFloat.floorLog2Rat
  dsimp only
  generalize hd_def : ((num.log2 : Int) - (den.log2 : Int)) = d
  by_cases hd0 : d ≥ 0
  · simp only [hd0, ↓reduceIte]
    have hnd : num.log2 ≥ den.log2 := by omega
    have hdto : d.toNat = num.log2 - den.log2 := by omega
    have hpow_n1 : 2 ^ (num.log2 + 1) = 2 ^ den.log2 * 2 ^ (d.toNat + 1) := by
      rw [← Nat.pow_add]; congr 1; omega
    have hpow_n1' : 2 ^ (num.log2 + 1) = 2 ^ (den.log2 + 1) * 2 ^ d.toNat := by
      rw [← Nat.pow_add]; congr 1; omega
    have hlt_upper : num < den * 2 ^ (d.toNat + 1) := by
      have : 2 ^ (num.log2 + 1) ≤ den * 2 ^ (d.toNat + 1) := by
        rw [hpow_n1]; exact Nat.mul_le_mul_right _ hd1
      omega
    have hge_lower : den * 2 ^ d.toNat < 2 * num := by
      have h1 : den * 2 ^ d.toNat < 2 ^ (den.log2 + 1) * 2 ^ d.toNat :=
        Nat.mul_lt_mul_of_pos_right hd2 (Nat.two_pow_pos _)
      have h2 : 2 ^ (den.log2 + 1) * 2 ^ d.toNat = 2 * 2 ^ num.log2 := by
        rw [← hpow_n1', Nat.pow_succ, Nat.mul_comm]
      omega
    by_cases hcmp : num < den <<< d.toNat
    · simp only [hcmp, ↓reduceIte]
      rw [Nat.shiftLeft_eq] at hcmp
      by_cases hd1' : d - 1 ≥ 0
      · simp only [hd1', ↓reduceIte]
        have hsucc : (d - 1).toNat + 1 = d.toNat := by omega
        rw [hsucc]
        refine ⟨?_, hcmp⟩
        have h2pow : 2 ^ d.toNat = 2 * 2 ^ (d - 1).toNat := by
          rw [← hsucc, Nat.pow_succ, Nat.mul_comm]
        rw [h2pow, ← Nat.mul_assoc, Nat.mul_comm den 2, Nat.mul_assoc] at hge_lower
        omega
      · simp only [hd1', ↓reduceIte]
        have hd_eq : d = 0 := by omega
        have hdto0 : d.toNat = 0 := by omega
        rw [hdto0, Nat.pow_zero, Nat.mul_one] at hcmp hge_lower
        have hneg1 : (-(d - 1)).toNat = 1 := by omega
        have hneg0 : (-(d - 1) - 1).toNat = 0 := by omega
        rw [hneg1, hneg0]; simp; omega
    · simp only [hcmp, ↓reduceIte, hd0]
      rw [Nat.shiftLeft_eq] at hcmp
      exact ⟨by omega, hlt_upper⟩
  · simp only [hd0, ↓reduceIte]
    have hdn : den.log2 > num.log2 := by omega
    have hndto : (-d).toNat = den.log2 - num.log2 := by omega
    have hpow_d : 2 ^ den.log2 = 2 ^ num.log2 * 2 ^ (-d).toNat := by
      rw [← Nat.pow_add]; congr 1; omega
    have hlt_upper : num * 2 ^ (-d - 1).toNat < den := by
      have h1 : num * 2 ^ (-d - 1).toNat < 2 ^ (num.log2 + 1) * 2 ^ (-d - 1).toNat :=
        Nat.mul_lt_mul_of_pos_right hn2 (Nat.two_pow_pos _)
      have h2 : 2 ^ (num.log2 + 1) * 2 ^ (-d - 1).toNat = 2 ^ den.log2 := by
        rw [← Nat.pow_add]; congr 1; omega
      omega
    have hge_lower : den < 2 * (num * 2 ^ (-d).toNat) := by
      have h1 : 2 ^ (den.log2 + 1) ≤ 2 * (num * 2 ^ (-d).toNat) := by
        have h2 : 2 ^ (den.log2 + 1) = 2 * (2 ^ num.log2 * 2 ^ (-d).toNat) := by
          rw [Nat.pow_succ, Nat.mul_comm, hpow_d]
        rw [h2]
        exact Nat.mul_le_mul_left 2 (Nat.mul_le_mul_right _ hn1)
      omega
    by_cases hcmp : num <<< (-d).toNat < den
    · simp only [hcmp, ↓reduceIte]
      have hneg : ¬(d - 1 ≥ 0) := by omega
      simp only [hneg, ↓reduceIte]
      rw [Nat.shiftLeft_eq] at hcmp
      have h1 : (-(d - 1)).toNat = (-d).toNat + 1 := by omega
      have h2 : (-(d - 1) - 1).toNat = (-d).toNat := by omega
      rw [h1, h2, Nat.pow_succ, ← Nat.mul_assoc, Nat.mul_comm (num * 2 ^ (-d).toNat) 2]
      exact ⟨by omega, hcmp⟩
    · simp only [hcmp, ↓reduceIte, hd0]
      rw [Nat.shiftLeft_eq] at hcmp
      exact ⟨by omega, hlt_upper⟩

/-- Uniqueness of `e = floorLog2Rat num den + exp2`:
    `e` is uniquely determined by the positive rational `(num / den) * 2^exp2`. -/
theorem floorLog2Rat_add_eq_of_posRatEq {n₁ d₁ n₂ d₂ : Nat} {e₁ e₂ : Int}
    (hn₁ : n₁ > 0) (hd₁ : d₁ > 0) (hn₂ : n₂ > 0) (hd₂ : d₂ > 0)
    (heq : PosRatEq n₁ d₁ e₁ n₂ d₂ e₂) :
    IEEEFloat.floorLog2Rat n₁ d₁ + e₁ = IEEEFloat.floorLog2Rat n₂ d₂ + e₂ := by
  have hs₁ := floorLog2Rat_spec hn₁ hd₁
  have hs₂ := floorLog2Rat_spec hn₂ hd₂
  dsimp only at hs₁ hs₂
  generalize hk₁ : IEEEFloat.floorLog2Rat n₁ d₁ = k₁ at hs₁ ⊢
  generalize hk₂ : IEEEFloat.floorLog2Rat n₂ d₂ = k₂ at hs₂ ⊢
  have hbound₁ : PosRatLe 1 1 (k₁ + e₁) n₁ d₁ e₁ ∧ ¬PosRatLe 1 1 (k₁ + e₁ + 1) n₁ d₁ e₁ := by
    rw [posRatLe_iff_shift, posRatLe_iff_shift]
    by_cases hk : k₁ ≥ 0
    · simp only [hk, ↓reduceIte] at hs₁
      have hge1 : k₁ + e₁ ≥ e₁ := by omega
      have hge2 : k₁ + e₁ + 1 ≥ e₁ := by omega
      simp only [hge1, hge2, ↓reduceIte, Nat.one_mul]
      have he1 : (k₁ + e₁ - e₁).toNat = k₁.toNat := by omega
      have he2 : (k₁ + e₁ + 1 - e₁).toNat = k₁.toNat + 1 := by omega
      rw [he1, he2]; omega
    · simp only [hk, ↓reduceIte] at hs₁
      have hlt1 : ¬(k₁ + e₁ ≥ e₁) := by omega
      have he1 : (e₁ - (k₁ + e₁)).toNat = (-k₁).toNat := by omega
      simp only [hlt1, ↓reduceIte, Nat.one_mul, Nat.mul_one, he1]
      refine ⟨hs₁.1, ?_⟩
      by_cases hk1 : k₁ + e₁ + 1 ≥ e₁
      · simp only [hk1, ↓reduceIte, Nat.one_mul, Nat.mul_one]
        have hk_eq : k₁ = -1 := by omega
        have he2 : (k₁ + e₁ + 1 - e₁).toNat = 0 := by omega
        have hneg0 : (-k₁ - 1).toNat = 0 := by omega
        rw [hneg0, Nat.pow_zero, Nat.mul_one] at hs₁
        rw [he2, Nat.pow_zero, Nat.mul_one]; omega
      · simp only [hk1, ↓reduceIte, Nat.one_mul, Nat.mul_one]
        have he2 : (e₁ - (k₁ + e₁ + 1)).toNat = (-k₁ - 1).toNat := by omega
        rw [he2]; omega
  have hbound₂ : PosRatLe 1 1 (k₂ + e₂) n₂ d₂ e₂ ∧ ¬PosRatLe 1 1 (k₂ + e₂ + 1) n₂ d₂ e₂ := by
    rw [posRatLe_iff_shift, posRatLe_iff_shift]
    by_cases hk : k₂ ≥ 0
    · simp only [hk, ↓reduceIte] at hs₂
      have hge1 : k₂ + e₂ ≥ e₂ := by omega
      have hge2 : k₂ + e₂ + 1 ≥ e₂ := by omega
      simp only [hge1, hge2, ↓reduceIte, Nat.one_mul, Nat.mul_one]
      have he1 : (k₂ + e₂ - e₂).toNat = k₂.toNat := by omega
      have he2 : (k₂ + e₂ + 1 - e₂).toNat = k₂.toNat + 1 := by omega
      rw [he1, he2]; omega
    · simp only [hk, ↓reduceIte] at hs₂
      have hlt1 : ¬(k₂ + e₂ ≥ e₂) := by omega
      have he1 : (e₂ - (k₂ + e₂)).toNat = (-k₂).toNat := by omega
      simp only [hlt1, ↓reduceIte, Nat.one_mul, Nat.mul_one, he1]
      refine ⟨hs₂.1, ?_⟩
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
  have hq1 : q ≤ e₁ := by omega
  have hq2 : q ≤ e₂ := by omega
  have hqk1 : q ≤ k₁ + e₁ := by omega
  have hqk2 : q ≤ k₂ + e₂ := by omega
  have heq' := (posRatEq_iff_common n₁ d₁ e₁ n₂ d₂ e₂ q hq1 hq2).mp heq
  have hb1_lo := (posRatLe_iff_common 1 1 (k₁ + e₁) n₁ d₁ e₁ q hqk1 hq1).mp hbound₁.1
  have hb1_hi : ¬(1 * d₁ * 2 ^ (k₁ + e₁ + 1 - q).toNat ≤ n₁ * 1 * 2 ^ (e₁ - q).toNat) :=
    fun h => hbound₁.2 ((posRatLe_iff_common 1 1 (k₁ + e₁ + 1) n₁ d₁ e₁ q (by omega) hq1).mpr h)
  have hb2_lo := (posRatLe_iff_common 1 1 (k₂ + e₂) n₂ d₂ e₂ q hqk2 hq2).mp hbound₂.1
  have hb2_hi : ¬(1 * d₂ * 2 ^ (k₂ + e₂ + 1 - q).toNat ≤ n₂ * 1 * 2 ^ (e₂ - q).toNat) :=
    fun h => hbound₂.2 ((posRatLe_iff_common 1 1 (k₂ + e₂ + 1) n₂ d₂ e₂ q (by omega) hq2).mpr h)
  simp only [Nat.one_mul, Nat.mul_one] at hb1_lo hb1_hi hb2_lo hb2_hi
  rcases Int.lt_trichotomy (k₁ + e₁) (k₂ + e₂) with hlt | heq_ke | hgt
  · have hpow : 2 ^ (k₁ + e₁ + 1 - q).toNat ≤ 2 ^ (k₂ + e₂ - q).toNat :=
      Nat.pow_le_pow_right (by omega) (by omega)
    have hstep1 : d₁ * 2 ^ (k₁ + e₁ + 1 - q).toNat * d₂ ≤ d₁ * (n₂ * 2 ^ (e₂ - q).toNat) := by
      have : d₁ * 2 ^ (k₁ + e₁ + 1 - q).toNat * d₂ = d₁ * (d₂ * 2 ^ (k₁ + e₁ + 1 - q).toNat) := by
        rw [Nat.mul_comm (d₁ * _), ← Nat.mul_assoc, Nat.mul_comm d₂ d₁, Nat.mul_assoc]
      rw [this]
      exact Nat.mul_le_mul_left d₁ (Nat.le_trans (Nat.mul_le_mul_left d₂ hpow) hb2_lo)
    have hstep2 : d₁ * (n₂ * 2 ^ (e₂ - q).toNat) = n₁ * 2 ^ (e₁ - q).toNat * d₂ := by
      calc d₁ * (n₂ * 2 ^ (e₂ - q).toNat) = n₂ * d₁ * 2 ^ (e₂ - q).toNat := by
            rw [← Nat.mul_assoc, Nat.mul_comm d₁ n₂]
        _ = n₁ * d₂ * 2 ^ (e₁ - q).toNat := heq'.symm
        _ = n₁ * 2 ^ (e₁ - q).toNat * d₂ := by
            rw [Nat.mul_assoc, Nat.mul_comm d₂, ← Nat.mul_assoc]
    rw [hstep2] at hstep1
    exact False.elim (hb1_hi (Nat.le_of_mul_le_mul_right hstep1 hd₂))
  · exact heq_ke
  · have hpow : 2 ^ (k₂ + e₂ + 1 - q).toNat ≤ 2 ^ (k₁ + e₁ - q).toNat :=
      Nat.pow_le_pow_right (by omega) (by omega)
    have hstep1 : d₂ * 2 ^ (k₂ + e₂ + 1 - q).toNat * d₁ ≤ d₂ * (n₁ * 2 ^ (e₁ - q).toNat) := by
      have : d₂ * 2 ^ (k₂ + e₂ + 1 - q).toNat * d₁ = d₂ * (d₁ * 2 ^ (k₂ + e₂ + 1 - q).toNat) := by
        rw [Nat.mul_comm (d₂ * _), ← Nat.mul_assoc, Nat.mul_comm d₁ d₂, Nat.mul_assoc]
      rw [this]
      exact Nat.mul_le_mul_left d₂ (Nat.le_trans (Nat.mul_le_mul_left d₁ hpow) hb1_lo)
    have hstep2 : d₂ * (n₁ * 2 ^ (e₁ - q).toNat) = n₂ * 2 ^ (e₂ - q).toNat * d₁ := by
      calc d₂ * (n₁ * 2 ^ (e₁ - q).toNat) = n₁ * d₂ * 2 ^ (e₁ - q).toNat := by
            rw [← Nat.mul_assoc, Nat.mul_comm d₂ n₁]
        _ = n₂ * d₁ * 2 ^ (e₂ - q).toNat := heq'
        _ = n₂ * 2 ^ (e₂ - q).toNat * d₁ := by
            rw [Nat.mul_assoc, Nat.mul_comm d₁, ← Nat.mul_assoc]
    rw [hstep2] at hstep1
    exact False.elim (hb2_hi (Nat.le_of_mul_le_mul_right hstep1 hd₁))

/-! ### Universal Rational Congruence of `roundExact` -/

private theorem div_mod_eq_of_cross_mul {n₁ d₁ n₂ d₂ : Nat}
    (hd₁ : d₁ > 0) (hd₂ : d₂ > 0) (h : n₁ * d₂ = n₂ * d₁) :
    n₁ / d₁ = n₂ / d₂ ∧ (n₁ % d₁) * d₂ = (n₂ % d₂) * d₁ := by
  have hq : n₁ / d₁ = n₂ / d₂ := by
    have h1 := Nat.div_add_mod n₁ d₁
    have h2 := Nat.div_add_mod n₂ d₂
    have hm1 := Nat.mod_lt n₁ hd₁
    have hm2 := Nat.mod_lt n₂ hd₂
    rcases Nat.lt_trichotomy (n₁ / d₁) (n₂ / d₂) with hlt | heq | hgt
    · have : (n₁ / d₁ + 1) * d₁ * d₂ ≤ (n₂ / d₂) * d₁ * d₂ :=
        Nat.mul_le_mul_right d₂ (Nat.mul_le_mul_right d₁ hlt)
      have hA : n₁ * d₂ < (n₁ / d₁ + 1) * d₁ * d₂ := by
        have : n₁ < (n₁ / d₁ + 1) * d₁ := by
          rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm (n₁ / d₁)]; omega
        exact Nat.mul_lt_mul_of_pos_right this hd₂
      have hB : (n₂ / d₂) * d₁ * d₂ ≤ n₂ * d₁ := by
        have : (n₂ / d₂) * d₁ * d₂ = (d₂ * (n₂ / d₂)) * d₁ := by
          rw [Nat.mul_assoc, Nat.mul_comm d₁ d₂, ← Nat.mul_assoc, Nat.mul_comm (n₂ / d₂) d₂]
        rw [this]
        exact Nat.mul_le_mul_right d₁ (by omega)
      omega
    · exact heq
    · have : (n₂ / d₂ + 1) * d₂ * d₁ ≤ (n₁ / d₁) * d₂ * d₁ :=
        Nat.mul_le_mul_right d₁ (Nat.mul_le_mul_right d₂ hgt)
      have hA : n₂ * d₁ < (n₂ / d₂ + 1) * d₂ * d₁ := by
        have : n₂ < (n₂ / d₂ + 1) * d₂ := by
          rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm (n₂ / d₂)]; omega
        exact Nat.mul_lt_mul_of_pos_right this hd₁
      have hB : (n₁ / d₁) * d₂ * d₁ ≤ n₁ * d₂ := by
        have : (n₁ / d₁) * d₂ * d₁ = (d₁ * (n₁ / d₁)) * d₂ := by
          rw [Nat.mul_assoc, Nat.mul_comm d₂ d₁, ← Nat.mul_assoc, Nat.mul_comm (n₁ / d₁) d₁]
        rw [this]
        exact Nat.mul_le_mul_right d₂ (by omega)
      omega
  refine ⟨hq, ?_⟩
  have h1 : n₁ * d₂ = d₁ * (n₁ / d₁) * d₂ + (n₁ % d₁) * d₂ := by
    rw [← Nat.add_mul, Nat.div_add_mod]
  have h2 : n₂ * d₁ = d₂ * (n₂ / d₂) * d₁ + (n₂ % d₂) * d₁ := by
    rw [← Nat.add_mul, Nat.div_add_mod]
  have h3 : d₁ * (n₁ / d₁) * d₂ = d₂ * (n₂ / d₂) * d₁ := by
    rw [hq]; ac_rfl
  omega

private theorem shouldRoundUp_congr (rm : RoundingMode) (s : Bool) (q : Nat)
    {r₁ d₁ r₂ d₂ : Nat} (hd₁ : d₁ > 0) (hd₂ : d₂ > 0) (h : r₁ * d₂ = r₂ * d₁) :
    IEEEFloat.shouldRoundUp rm s q r₁ d₁ = IEEEFloat.shouldRoundUp rm s q r₂ d₂ := by
  unfold IEEEFloat.shouldRoundUp
  have hz : (r₁ == 0) = (r₂ == 0) := by
    by_cases h1 : r₁ = 0
    · have h2 : r₂ = 0 := by
        rw [h1, Nat.zero_mul] at h
        rcases Nat.mul_eq_zero.mp h.symm with h2 | h0
        · exact h2
        · omega
      simp [h1, h2]
    · have h2 : r₂ ≠ 0 := by
        intro h2; rw [h2, Nat.zero_mul] at h
        rcases Nat.mul_eq_zero.mp h with h0 | h0 <;> omega
      rw [beq_false_of_ne h1, beq_false_of_ne h2]
  rw [hz]
  split
  · rfl
  · cases rm with
    | RTZ => rfl
    | RTP => rfl
    | RTN => rfl
    | RNA =>
      have hge : (2 * r₁ ≥ d₁) ↔ (2 * r₂ ≥ d₂) := by
        constructor
        · intro h1
          have : 2 * r₂ * d₁ ≥ d₂ * d₁ := by
            calc 2 * r₂ * d₁ = 2 * (r₂ * d₁) := Nat.mul_assoc _ _ _
              _ = 2 * (r₁ * d₂) := by rw [h]
              _ = (2 * r₁) * d₂ := (Nat.mul_assoc _ _ _).symm
              _ ≥ d₁ * d₂ := Nat.mul_le_mul_right d₂ h1
              _ = d₂ * d₁ := Nat.mul_comm d₁ d₂
          exact Nat.le_of_mul_le_mul_right this hd₁
        · intro h2
          have : 2 * r₁ * d₂ ≥ d₁ * d₂ := by
            calc 2 * r₁ * d₂ = 2 * (r₁ * d₂) := Nat.mul_assoc _ _ _
              _ = 2 * (r₂ * d₁) := by rw [h]
              _ = (2 * r₂) * d₁ := (Nat.mul_assoc _ _ _).symm
              _ ≥ d₂ * d₁ := Nat.mul_le_mul_right d₁ h2
              _ = d₁ * d₂ := Nat.mul_comm d₂ d₁
          exact Nat.le_of_mul_le_mul_right this hd₂
      simp only [decide_eq_decide]; exact hge
    | RNE =>
      have hgt : (2 * r₁ > d₁) ↔ (2 * r₂ > d₂) := by
        constructor
        · intro h1
          have : 2 * r₂ * d₁ > d₂ * d₁ := by
            calc 2 * r₂ * d₁ = 2 * (r₂ * d₁) := Nat.mul_assoc _ _ _
              _ = 2 * (r₁ * d₂) := by rw [h]
              _ = (2 * r₁) * d₂ := (Nat.mul_assoc _ _ _).symm
              _ > d₁ * d₂ := Nat.mul_lt_mul_of_pos_right h1 hd₂
              _ = d₂ * d₁ := Nat.mul_comm d₁ d₂
          exact Nat.lt_of_mul_lt_mul_right this
        · intro h2
          have : 2 * r₁ * d₂ > d₁ * d₂ := by
            calc 2 * r₁ * d₂ = 2 * (r₁ * d₂) := Nat.mul_assoc _ _ _
              _ = 2 * (r₂ * d₁) := by rw [h]
              _ = (2 * r₂) * d₁ := (Nat.mul_assoc _ _ _).symm
              _ > d₂ * d₁ := Nat.mul_lt_mul_of_pos_right h2 hd₁
              _ = d₁ * d₂ := Nat.mul_comm d₂ d₁
          exact Nat.lt_of_mul_lt_mul_right this
      have hlt : (2 * r₁ < d₁) ↔ (2 * r₂ < d₂) := by
        constructor
        · intro h1
          have : 2 * r₂ * d₁ < d₂ * d₁ := by
            calc 2 * r₂ * d₁ = 2 * (r₂ * d₁) := Nat.mul_assoc _ _ _
              _ = 2 * (r₁ * d₂) := by rw [h]
              _ = (2 * r₁) * d₂ := (Nat.mul_assoc _ _ _).symm
              _ < d₁ * d₂ := Nat.mul_lt_mul_of_pos_right h1 hd₂
              _ = d₂ * d₁ := Nat.mul_comm d₁ d₂
          exact Nat.lt_of_mul_lt_mul_right this
        · intro h2
          have : 2 * r₁ * d₂ < d₁ * d₂ := by
            calc 2 * r₁ * d₂ = 2 * (r₁ * d₂) := Nat.mul_assoc _ _ _
              _ = 2 * (r₂ * d₁) := by rw [h]
              _ = (2 * r₂) * d₁ := (Nat.mul_assoc _ _ _).symm
              _ < d₂ * d₁ := Nat.mul_lt_mul_of_pos_right h2 hd₁
              _ = d₁ * d₂ := Nat.mul_comm d₂ d₁
          exact Nat.lt_of_mul_lt_mul_right this
      simp [hgt, hlt]

/-- **Universal Rational Congruence of `roundExact`**:
    If `(n₁ / d₁) * 2^e₁ = (n₂ / d₂) * 2^e₂` (as positive rationals), then `roundExact` produces
    the **exact same `IEEEFloat`** for any format `fmt`, rounding mode `rm`, and sign `s`. -/
theorem roundExact_congr (fmt : FloatFormat) (rm : RoundingMode) (s : Bool)
    {n₁ d₁ n₂ d₂ : Nat} {e₁ e₂ : Int}
    (hn₁ : n₁ > 0) (hd₁ : d₁ > 0) (hn₂ : n₂ > 0) (hd₂ : d₂ > 0)
    (heq : PosRatEq n₁ d₁ e₁ n₂ d₂ e₂) :
    IEEEFloat.roundExact fmt rm s n₁ d₁ e₁ = IEEEFloat.roundExact fmt rm s n₂ d₂ e₂ := by
  have he := floorLog2Rat_add_eq_of_posRatEq hn₁ hd₁ hn₂ hd₂ heq
  unfold IEEEFloat.roundExact
  have hnz1 : (n₁ == 0 || d₁ == 0) = false := by
    rw [beq_false_of_ne (by omega), beq_false_of_ne (by omega)]; rfl
  have hnz2 : (n₂ == 0 || d₂ == 0) = false := by
    rw [beq_false_of_ne (by omega), beq_false_of_ne (by omega)]; rfl
  simp only [hnz1, hnz2, Bool.false_eq_true, ↓reduceIte]
  rw [he]
  by_cases h1 : IEEEFloat.floorLog2Rat n₂ d₂ + e₂ > fmt.eMax + 1
  · simp only [h1, ↓reduceIte]
  · simp only [h1, ↓reduceIte]
    by_cases h2 : IEEEFloat.floorLog2Rat n₂ d₂ + e₂ < fmt.eMin - (fmt.sigBits : Int) - 2
    · simp only [h2, ↓reduceIte]
    · simp only [h2, ↓reduceIte]
      let e := IEEEFloat.floorLog2Rat n₂ d₂ + e₂
      let q : Int := if e < fmt.eMin then fmt.eMin - (fmt.sigBits : Int) else e - (fmt.sigBits : Int)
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
      have hcross : p₁.1 * p₂.2 = p₂.1 * p₁.2 := by
        have hbase := (posRatEq_iff_shift n₁ d₁ e₁ n₂ d₂ e₂).mp heq
        dsimp only [p₁, p₂]
        split <;> split
        · rename_i h1 h2
          simp only [Nat.shiftLeft_eq]
          have hpow := (posRatEq_iff_common n₁ d₁ e₁ n₂ d₂ e₂ q (by omega) (by omega)).mp heq
          calc n₁ * 2 ^ (e₁ - q).toNat * d₂ = n₁ * d₂ * 2 ^ (e₁ - q).toNat := by ac_rfl
            _ = n₂ * d₁ * 2 ^ (e₂ - q).toNat := hpow
            _ = n₂ * 2 ^ (e₂ - q).toNat * d₁ := by ac_rfl
        · rename_i h1 h2
          simp only [Nat.shiftLeft_eq]
          have hge : e₁ ≥ e₂ := by omega
          simp only [hge, ↓reduceIte] at hbase
          have hexp : (e₁ - e₂).toNat = (e₁ - q).toNat + (-(e₂ - q)).toNat := by omega
          calc n₁ * 2 ^ (e₁ - q).toNat * (d₂ * 2 ^ (-(e₂ - q)).toNat)
              = n₁ * d₂ * (2 ^ (e₁ - q).toNat * 2 ^ (-(e₂ - q)).toNat) := by ac_rfl
            _ = n₁ * d₂ * 2 ^ (e₁ - e₂).toNat := by rw [← Nat.pow_add, ← hexp]
            _ = n₂ * d₁ := hbase
        · rename_i h1 h2
          simp only [Nat.shiftLeft_eq]
          have hlt : ¬(e₁ ≥ e₂) := by omega
          simp only [hlt, ↓reduceIte] at hbase
          have hexp : (e₂ - e₁).toNat = (e₂ - q).toNat + (-(e₁ - q)).toNat := by omega
          calc n₁ * d₂ = n₂ * d₁ * 2 ^ (e₂ - e₁).toNat := hbase
            _ = n₂ * d₁ * (2 ^ (e₂ - q).toNat * 2 ^ (-(e₁ - q)).toNat) := by
                rw [hexp, Nat.pow_add]
            _ = n₂ * 2 ^ (e₂ - q).toNat * (d₁ * 2 ^ (-(e₁ - q)).toNat) := by ac_rfl
        · rename_i h1 h2
          simp only [Nat.shiftLeft_eq]
          have hbase' := (posRatEq_iff_common n₁ d₁ e₁ n₂ d₂ e₂ (min e₁ e₂) (by omega) (by omega)).mp heq
          have he1 : (-(e₁ - q)).toNat + (e₁ - min e₁ e₂).toNat = (q - min e₁ e₂).toNat := by omega
          have he2 : (-(e₂ - q)).toNat + (e₂ - min e₁ e₂).toNat = (q - min e₁ e₂).toNat := by omega
          have hmul : n₁ * (d₂ * 2 ^ (-(e₂ - q)).toNat) * 2 ^ (e₁ - min e₁ e₂).toNat * 2 ^ (e₂ - min e₁ e₂).toNat =
              n₂ * (d₁ * 2 ^ (-(e₁ - q)).toNat) * 2 ^ (e₁ - min e₁ e₂).toNat * 2 ^ (e₂ - min e₁ e₂).toNat := by
            calc n₁ * (d₂ * 2 ^ (-(e₂ - q)).toNat) * 2 ^ (e₁ - min e₁ e₂).toNat * 2 ^ (e₂ - min e₁ e₂).toNat
                = (n₁ * d₂ * 2 ^ (e₁ - min e₁ e₂).toNat) * (2 ^ (-(e₂ - q)).toNat * 2 ^ (e₂ - min e₁ e₂).toNat) := by
                  ac_rfl
              _ = (n₂ * d₁ * 2 ^ (e₂ - min e₁ e₂).toNat) * 2 ^ (q - min e₁ e₂).toNat := by
                  rw [hbase', ← Nat.pow_add, he2]
              _ = (n₂ * d₁ * 2 ^ (e₂ - min e₁ e₂).toNat) * (2 ^ (-(e₁ - q)).toNat * 2 ^ (e₁ - min e₁ e₂).toNat) := by
                  rw [← Nat.pow_add, he1]
              _ = n₂ * (d₁ * 2 ^ (-(e₁ - q)).toNat) * 2 ^ (e₁ - min e₁ e₂).toNat * 2 ^ (e₂ - min e₁ e₂).toNat := by
                  ac_rfl
          have hmul' := Nat.eq_of_mul_eq_mul_right (Nat.two_pow_pos _) hmul
          exact Nat.eq_of_mul_eq_mul_right (Nat.two_pow_pos _) hmul'
      have ⟨hquot, hrem⟩ := div_mod_eq_of_cross_mul hp1_pos hp2_pos hcross
      have hru := shouldRoundUp_congr rm s (p₁.1 / p₁.2) hp1_pos hp2_pos hrem
      have hquot' :
          (if IEEEFloat.shouldRoundUp rm s (p₁.1 / p₁.2) (p₁.1 % p₁.2) p₁.2 = true
           then p₁.1 / p₁.2 + 1 else p₁.1 / p₁.2) =
          (if IEEEFloat.shouldRoundUp rm s (p₂.1 / p₂.2) (p₂.1 % p₂.2) p₂.2 = true
           then p₂.1 / p₂.2 + 1 else p₂.1 / p₂.2) := by
        rw [← hquot, hru]
      exact congrArg (fun quot' =>
        if e < fmt.eMin then
          if quot' == 0 then IEEEFloat.zero fmt s
          else if quot' ≥ 1 <<< fmt.sigBits then IEEEFloat.pack fmt s 1 0
          else IEEEFloat.pack fmt s 0 quot'
        else
          let carryLimit := 1 <<< fmt.precision
          if quot' ≥ carryLimit then
            let e' := e + 1
            if e' > fmt.eMax then IEEEFloat.overflowResult fmt rm s
            else IEEEFloat.pack fmt s (e' + (fmt.bias : Int)).toNat 0
          else
            if e > fmt.eMax then IEEEFloat.overflowResult fmt rm s
            else IEEEFloat.pack fmt s (e + (fmt.bias : Int)).toNat (quot' - (1 <<< fmt.sigBits))) hquot'

/-! ### Exact Round-Trip: `roundExact ∘ toDyadic = id` -/

/-- **Exact Round-Trip**: rounding any finite non-zero float's exact dyadic representation
    back into the same format returns the original float, for ANY rounding mode `rm`. -/
theorem roundExact_toDyadic {fmt : FloatFormat} [hv : ValidFormat fmt] (rm : RoundingMode)
    (x : IEEEFloat fmt) (hfin : x.isFinite = true) (hnz : x.isZero = false) :
    let (s, m, e) := x.toDyadic
    IEEEFloat.roundExact fmt rm s m 1 e = x := by
  unfold IEEEFloat.toDyadic
  simp only [effExp_eq]
  split
  · rename_i he0
    have hre0 : x.rawExp = 0 := beq_iff_eq.mp he0
    have hsig_pos : x.rawSig > 0 := by
      unfold IEEEFloat.isZero at hnz
      simp only [effExp_eq, he0, Bool.true_and, beq_eq_false_iff_ne] at hnz
      omega
    have hsig_lt : x.rawSig < 2 ^ fmt.sigBits := rawSig_lt x
    have hlog_lt : x.rawSig.log2 < fmt.sigBits := by
      have ⟨hlo, _⟩ := nat_log2_bounds hsig_pos
      cases Nat.lt_or_ge x.rawSig.log2 fmt.sigBits with
      | inl h => exact h
      | inr hge =>
        have : 2 ^ fmt.sigBits ≤ 2 ^ x.rawSig.log2 := Nat.pow_le_pow_right (by omega) hge
        omega
    dsimp only
    unfold IEEEFloat.roundExact
    have hnz' : (x.rawSig == 0 || (1 : Nat) == 0) = false := by
      rw [beq_false_of_ne (by omega)]; rfl
    simp only [hnz', Bool.false_eq_true, ↓reduceIte, floorLog2Rat_den_one hsig_pos]
    have he_lt_emin : (x.rawSig.log2 : Int) + (fmt.eMin - (fmt.sigBits : Int)) < fmt.eMin := by omega
    have he_not_gt : ¬((x.rawSig.log2 : Int) + (fmt.eMin - (fmt.sigBits : Int)) > fmt.eMax + 1) := by
      simp only [FloatFormat.eMin, FloatFormat.eMax]; have := bias_pos (fmt := fmt); omega
    have he_not_tiny : ¬((x.rawSig.log2 : Int) + (fmt.eMin - (fmt.sigBits : Int)) <
        fmt.eMin - (fmt.sigBits : Int) - 2) := by omega
    have hge0 : (0 : Int) ≥ 0 := Int.le_refl 0
    simp only [he_not_gt, he_not_tiny, he_lt_emin, ↓reduceIte, Int.sub_self, hge0,
      Int.toNat_zero, Nat.shiftLeft_zero, Nat.div_one, Nat.mod_one,
      IEEEFloat.shouldRoundUp, beq_self_eq_true, Bool.false_eq_true]
    have hsig_nz : (x.rawSig == 0) = false := beq_false_of_ne (by omega)
    have hsig_not_ge : ¬(x.rawSig ≥ 1 <<< fmt.sigBits) := by
      rw [Nat.shiftLeft_eq, Nat.one_mul]; omega
    simp only [hsig_nz, Bool.false_eq_true, ↓reduceIte, hsig_not_ge]
    rw [← hre0]; exact pack_eta x
  · rename_i he_ne0
    have hre_pos : x.rawExp > 0 := by
      have : x.rawExp ≠ 0 := by intro h; exact he_ne0 (beq_iff_eq.mpr h)
      omega
    have hre_lt : x.rawExp < fmt.expMask := by
      unfold IEEEFloat.isFinite at hfin
      simp only [isPseudoNaN_eq_false, Bool.not_false, Bool.and_true, bne_iff_ne] at hfin
      have hlt2 := rawExp_lt x
      have hge := pow_expBits_ge (fmt := fmt)
      rw [expMask_eq] at hfin ⊢; omega
    have hsig_lt : x.rawSig < 2 ^ fmt.sigBits := rawSig_lt x
    have hm_eq : (1 <<< fmt.sigBits) ||| x.rawSig = 2 ^ fmt.sigBits + x.rawSig := by
      have := nat_shiftLeft_or_eq_add (b := 1) hsig_lt
      simpa [Nat.one_mul] using this
    have hm_pos' : 2 ^ fmt.sigBits + x.rawSig > 0 := by
      have := Nat.two_pow_pos fmt.sigBits; omega
    have hlog : (2 ^ fmt.sigBits + x.rawSig).log2 = fmt.sigBits := by
      apply nat_log2_eq_of_bounds
      · omega
      · rw [Nat.pow_succ, Nat.mul_comm]; omega
    dsimp only
    rw [hm_eq]
    unfold IEEEFloat.roundExact
    have hnz' : (2 ^ fmt.sigBits + x.rawSig == 0 || (1 : Nat) == 0) = false := by
      rw [beq_false_of_ne (by omega)]; rfl
    simp only [hnz', Bool.false_eq_true, ↓reduceIte, floorLog2Rat_den_one hm_pos', hlog]
    have he_val : (fmt.sigBits : Int) + ((x.rawExp : Int) - (fmt.bias : Int) - (fmt.sigBits : Int)) =
        (x.rawExp : Int) - (fmt.bias : Int) := by omega
    rw [he_val]
    have hmax_eq : fmt.expMask = 2 * fmt.bias + 1 := expMask_eq_two_bias_add_one
    have he_le_emax : (x.rawExp : Int) - (fmt.bias : Int) ≤ fmt.eMax := by
      simp only [FloatFormat.eMax]; omega
    have he_ge_emin : fmt.eMin ≤ (x.rawExp : Int) - (fmt.bias : Int) := by
      simp only [FloatFormat.eMin]; omega
    have hnot_gt : ¬((x.rawExp : Int) - (fmt.bias : Int) > fmt.eMax + 1) := by omega
    have hnot_tiny : ¬((x.rawExp : Int) - (fmt.bias : Int) < fmt.eMin - (fmt.sigBits : Int) - 2) := by omega
    have hnot_sub : ¬((x.rawExp : Int) - (fmt.bias : Int) < fmt.eMin) := by omega
    have hge0 : (0 : Int) ≥ 0 := Int.le_refl 0
    simp only [hnot_gt, hnot_tiny, hnot_sub, ↓reduceIte, Int.sub_self, hge0,
      Int.toNat_zero, Nat.shiftLeft_zero, Nat.div_one, Nat.mod_one,
      IEEEFloat.shouldRoundUp, beq_self_eq_true, Bool.false_eq_true]
    have hnot_carry : ¬(2 ^ fmt.sigBits + x.rawSig ≥ 1 <<< fmt.precision) := by
      simp only [FloatFormat.precision, Nat.shiftLeft_eq, Nat.one_mul, Nat.pow_succ, Nat.mul_comm]
      omega
    have hnot_ovf : ¬((x.rawExp : Int) - (fmt.bias : Int) > fmt.eMax) := by omega
    simp only [hnot_carry, hnot_ovf, ↓reduceIte]
    have hexp_back : ((x.rawExp : Int) - (fmt.bias : Int) + (fmt.bias : Int)).toNat = x.rawExp := by omega
    have hsig_back : 2 ^ fmt.sigBits + x.rawSig - (1 <<< fmt.sigBits) = x.rawSig := by
      rw [Nat.shiftLeft_eq, Nat.one_mul]; omega
    rw [hexp_back, hsig_back]
    exact pack_eta x

/-! ### Basic Properties of `roundExact` (Sign & Non-NaN) -/

@[fp_simp] theorem overflowResult_sign {fmt : FloatFormat} [ValidFormat fmt]
    (rm : RoundingMode) (s : Bool) :
    (IEEEFloat.overflowResult fmt rm s).sign = s := by
  unfold IEEEFloat.overflowResult IEEEFloat.maxFinite
  cases rm <;> cases s <;> simp only [Bool.false_eq_true, ↓reduceIte, fp_simp]

@[fp_simp] theorem overflowResult_isNaN {fmt : FloatFormat} [ValidFormat fmt]
    (rm : RoundingMode) (s : Bool) :
    (IEEEFloat.overflowResult fmt rm s).isNaN = false := by
  have hmax : ∀ b, (IEEEFloat.pack fmt b (fmt.expMask - 1) fmt.sigMask).isNaN = false := by
    intro b
    have hlt : fmt.expMask - 1 < 2 ^ fmt.expBits := by rw [expMask_eq]; have := pow_expBits_ge (fmt := fmt); omega
    have hpos := expMask_pos (fmt := fmt)
    unfold IEEEFloat.isNaN
    simp only [fp_simp, pack_rawExp_of_lt _ hlt, Bool.or_false, Bool.and_eq_false_iff, beq_eq_false_iff_ne]
    left; omega
  unfold IEEEFloat.overflowResult IEEEFloat.maxFinite
  cases rm <;> cases s <;> simp only [Bool.false_eq_true, ↓reduceIte, fp_simp, hmax]

@[fp_simp] theorem roundExact_sign {fmt : FloatFormat} [ValidFormat fmt]
    (rm : RoundingMode) (s : Bool) (n d : Nat) (e : Int) :
    (IEEEFloat.roundExact fmt rm s n d e).sign = s := by
  unfold IEEEFloat.roundExact
  by_cases h0 : (n == 0 || d == 0) = true
  · simp only [h0, ↓reduceIte, fp_simp]
  · simp only [h0, Bool.false_eq_true, ↓reduceIte]
    generalize IEEEFloat.floorLog2Rat n d + e = e₁
    by_cases h1 : e₁ > fmt.eMax + 1
    · simp only [h1, ↓reduceIte, fp_simp]
    · simp only [h1, ↓reduceIte]
      by_cases h2 : e₁ < fmt.eMin - (fmt.sigBits : Int) - 2
      · simp only [h2, ↓reduceIte]
        by_cases hru : IEEEFloat.shouldRoundUp rm s 0 1 4 = true
        · simp only [hru, ↓reduceIte, fp_simp]
        · simp only [hru, Bool.false_eq_true, ↓reduceIte, fp_simp]
      · simp only [h2, ↓reduceIte]
        by_cases hsub : e₁ < fmt.eMin
        · simp only [hsub, ↓reduceIte]
          generalize (if e - (fmt.eMin - ↑fmt.sigBits) ≥ 0
            then (n <<< (e - (fmt.eMin - ↑fmt.sigBits)).toNat, d)
            else (n, d <<< (-(e - (fmt.eMin - ↑fmt.sigBits))).toNat)) = nd
          rcases nd with ⟨n', d'⟩
          generalize (if IEEEFloat.shouldRoundUp rm s (n' / d') (n' % d') d' = true then n' / d' + 1 else n' / d') = quot'
          by_cases hq0 : (quot' == 0) = true
          · simp only [hq0, ↓reduceIte, fp_simp]
          · simp only [hq0, Bool.false_eq_true, ↓reduceIte]
            by_cases hqc : quot' ≥ 1 <<< fmt.sigBits <;> simp only [hqc, ↓reduceIte, fp_simp]
        · simp only [hsub, ↓reduceIte]
          generalize (if e - (e₁ - ↑fmt.sigBits) ≥ 0
            then (n <<< (e - (e₁ - ↑fmt.sigBits)).toNat, d)
            else (n, d <<< (-(e - (e₁ - ↑fmt.sigBits))).toNat)) = nd
          rcases nd with ⟨n', d'⟩
          generalize (if IEEEFloat.shouldRoundUp rm s (n' / d') (n' % d') d' = true then n' / d' + 1 else n' / d') = quot'
          by_cases hqc : quot' ≥ 1 <<< fmt.precision
          · simp only [hqc, ↓reduceIte]
            by_cases hov : e₁ + 1 > fmt.eMax <;> simp only [hov, ↓reduceIte, fp_simp]
          · simp only [hqc, ↓reduceIte]
            by_cases hov : e₁ > fmt.eMax <;> simp only [hov, ↓reduceIte, fp_simp]

@[fp_simp] theorem roundExact_isNaN {fmt : FloatFormat} [ValidFormat fmt]
    (rm : RoundingMode) (s : Bool) (n d : Nat) (e : Int) :
    (IEEEFloat.roundExact fmt rm s n d e).isNaN = false := by
  have hpack_lt : ∀ (e' m : Nat), e' < fmt.expMask → (IEEEFloat.pack fmt s e' m).isNaN = false := by
    intro e' m hlt
    have hlt2 : e' < 2 ^ fmt.expBits := by rw [expMask_eq] at hlt; omega
    unfold IEEEFloat.isNaN
    simp only [fp_simp, pack_rawExp_of_lt _ hlt2, Bool.or_false, Bool.and_eq_false_iff, beq_eq_false_iff_ne]
    left; omega
  have hpos := expMask_pos (fmt := fmt)
  have hmax_eq := expMask_eq_two_bias_add_one (fmt := fmt)
  unfold IEEEFloat.roundExact
  by_cases h0 : (n == 0 || d == 0) = true
  · simp only [h0, ↓reduceIte, fp_simp]
  · simp only [h0, Bool.false_eq_true, ↓reduceIte]
    generalize IEEEFloat.floorLog2Rat n d + e = e₁
    by_cases h1 : e₁ > fmt.eMax + 1
    · simp only [h1, ↓reduceIte, fp_simp]
    · simp only [h1, ↓reduceIte]
      by_cases h2 : e₁ < fmt.eMin - (fmt.sigBits : Int) - 2
      · simp only [h2, ↓reduceIte]
        by_cases hru : IEEEFloat.shouldRoundUp rm s 0 1 4 = true
        · simp only [hru, ↓reduceIte]; exact hpack_lt 0 1 (by omega)
        · simp only [hru, Bool.false_eq_true, ↓reduceIte, fp_simp]
      · simp only [h2, ↓reduceIte]
        by_cases hsub : e₁ < fmt.eMin
        · simp only [hsub, ↓reduceIte]
          generalize (if e - (fmt.eMin - ↑fmt.sigBits) ≥ 0
            then (n <<< (e - (fmt.eMin - ↑fmt.sigBits)).toNat, d)
            else (n, d <<< (-(e - (fmt.eMin - ↑fmt.sigBits))).toNat)) = nd
          rcases nd with ⟨n', d'⟩
          generalize (if IEEEFloat.shouldRoundUp rm s (n' / d') (n' % d') d' = true then n' / d' + 1 else n' / d') = quot'
          by_cases hq0 : (quot' == 0) = true
          · simp only [hq0, ↓reduceIte, fp_simp]
          · simp only [hq0, Bool.false_eq_true, ↓reduceIte]
            by_cases hqc : quot' ≥ 1 <<< fmt.sigBits
            · simp only [hqc, ↓reduceIte]; exact hpack_lt 1 0 (by omega)
            · simp only [hqc, ↓reduceIte]; exact hpack_lt 0 _ (by omega)
        · simp only [hsub, ↓reduceIte]
          generalize (if e - (e₁ - ↑fmt.sigBits) ≥ 0
            then (n <<< (e - (e₁ - ↑fmt.sigBits)).toNat, d)
            else (n, d <<< (-(e - (e₁ - ↑fmt.sigBits))).toNat)) = nd
          rcases nd with ⟨n', d'⟩
          generalize (if IEEEFloat.shouldRoundUp rm s (n' / d') (n' % d') d' = true then n' / d' + 1 else n' / d') = quot'
          by_cases hqc : quot' ≥ 1 <<< fmt.precision
          · simp only [hqc, ↓reduceIte]
            by_cases hov : e₁ + 1 > fmt.eMax
            · simp only [hov, ↓reduceIte, fp_simp]
            · simp only [hov, ↓reduceIte]; exact hpack_lt _ 0 (by simp only [FloatFormat.eMax] at hov; omega)
          · simp only [hqc, ↓reduceIte]
            by_cases hov : e₁ > fmt.eMax
            · simp only [hov, ↓reduceIte, fp_simp]
            · simp only [hov, ↓reduceIte]; exact hpack_lt _ _ (by simp only [FloatFormat.eMax] at hov; omega)

end FpTactics
