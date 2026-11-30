import LeanNanoLlvm.Util.IEEEFloat
import FpTactics.Attr

/-!
# Valid IEEE-754 Binary Formats and Standard Constants

Defines `ValidFormat` (a typeclass capturing standard implicit-integer-bit IEEE-754 binary
formats: `expBits ≥ 2`, `sigBits ≥ 1`, `explicitInt = false`), instances for all standard LLVM
formats (`half`, `bfloat`, `single`, `double`, `fp128`), and exact constants (`one`, `two`, `halfVal`).
-/

namespace FpTactics

open LeanNanoLlvm

/-- Standard IEEE-754 binary format with implicit integer bit, `expBits ≥ 2`, and `sigBits ≥ 1`.
    Covers `half`, `bfloat`, `single`, `double`, `fp128`, and any custom format like `e5m2`/`e3m4`. -/
class ValidFormat (fmt : FloatFormat) : Prop where
  expBits_ge : fmt.expBits ≥ 2
  sigBits_ge : fmt.sigBits ≥ 1
  no_explicitInt : fmt.explicitInt = false

instance : ValidFormat .half where
  expBits_ge := by decide
  sigBits_ge := by decide
  no_explicitInt := rfl

instance : ValidFormat .bfloat where
  expBits_ge := by decide
  sigBits_ge := by decide
  no_explicitInt := rfl

instance : ValidFormat .single where
  expBits_ge := by decide
  sigBits_ge := by decide
  no_explicitInt := rfl

instance : ValidFormat .double where
  expBits_ge := by decide
  sigBits_ge := by decide
  no_explicitInt := rfl

instance : ValidFormat .fp128 where
  expBits_ge := by decide
  sigBits_ge := by decide
  no_explicitInt := rfl

namespace ValidFormat

theorem expMask_eq (fmt : FloatFormat) : fmt.expMask = 2 ^ fmt.expBits - 1 := by
  simp [FloatFormat.expMask, Nat.shiftLeft_eq]

theorem sigMask_eq (fmt : FloatFormat) : fmt.sigMask = 2 ^ fmt.sigBits - 1 := by
  simp [FloatFormat.sigMask, Nat.shiftLeft_eq]

theorem bias_eq (fmt : FloatFormat) : fmt.bias = 2 ^ (fmt.expBits - 1) - 1 := by
  simp [FloatFormat.bias, Nat.shiftLeft_eq]

theorem quietBit_eq (fmt : FloatFormat) : fmt.quietBit = 2 ^ (fmt.sigBits - 1) := by
  simp [FloatFormat.quietBit, Nat.shiftLeft_eq]

variable {fmt : FloatFormat} [hv : ValidFormat fmt]

@[fp_simp] theorem explicitInt_eq_false : fmt.explicitInt = false := hv.no_explicitInt

@[fp_simp] theorem fieldBits_eq : fmt.fieldBits = fmt.sigBits := by
  simp [FloatFormat.fieldBits, hv.no_explicitInt]

@[fp_simp] theorem totalBits_eq : fmt.totalBits = 1 + fmt.expBits + fmt.sigBits := by
  simp [FloatFormat.totalBits, FloatFormat.fieldBits, hv.no_explicitInt]

@[fp_simp] theorem intBit_eq_false (x : IEEEFloat fmt) : x.intBit = false := by
  simp [IEEEFloat.intBit, hv.no_explicitInt]

@[fp_simp] theorem isPseudoNaN_eq_false (x : IEEEFloat fmt) : x.isPseudoNaN = false := by
  simp [IEEEFloat.isPseudoNaN, hv.no_explicitInt]

@[fp_simp] theorem effExp_eq (x : IEEEFloat fmt) : x.effExp = x.rawExp := by
  simp [IEEEFloat.effExp, hv.no_explicitInt]

theorem pow_expBits_ge : 2 ^ fmt.expBits ≥ 4 := by
  have h := hv.expBits_ge
  have : 2 ^ 2 ≤ 2 ^ fmt.expBits := Nat.pow_le_pow_right (by omega) h
  omega

theorem pow_expBits_sub_one_ge : 2 ^ (fmt.expBits - 1) ≥ 2 := by
  have h := hv.expBits_ge
  have : 2 ^ 1 ≤ 2 ^ (fmt.expBits - 1) := Nat.pow_le_pow_right (by omega) (by omega)
  omega

theorem pow_sigBits_ge : 2 ^ fmt.sigBits ≥ 2 := by
  have h := hv.sigBits_ge
  have : 2 ^ 1 ≤ 2 ^ fmt.sigBits := Nat.pow_le_pow_right (by omega) h
  omega

theorem bias_pos : fmt.bias ≥ 1 := by
  rw [bias_eq]; have := pow_expBits_sub_one_ge (fmt := fmt); omega

theorem expMask_eq_two_bias_add_one : fmt.expMask = 2 * fmt.bias + 1 := by
  rw [expMask_eq, bias_eq]
  have h := hv.expBits_ge
  have hpow : 2 ^ fmt.expBits = 2 * 2 ^ (fmt.expBits - 1) := by
    calc 2 ^ fmt.expBits = 2 ^ ((fmt.expBits - 1) + 1) := by congr 1; omega
    _ = 2 * 2 ^ (fmt.expBits - 1) := by rw [Nat.pow_succ, Nat.mul_comm]
  have hge := pow_expBits_sub_one_ge (fmt := fmt)
  omega

theorem bias_lt_expMask : fmt.bias < fmt.expMask := by
  have := expMask_eq_two_bias_add_one (fmt := fmt)
  have := bias_pos (fmt := fmt)
  omega

theorem bias_add_one_lt_expMask : fmt.bias + 1 < fmt.expMask := by
  have := expMask_eq_two_bias_add_one (fmt := fmt)
  have := bias_pos (fmt := fmt)
  omega

theorem expMask_pos : fmt.expMask ≥ 3 := by
  rw [expMask_eq]; have := pow_expBits_ge (fmt := fmt); omega

theorem sigMask_pos : fmt.sigMask ≥ 1 := by
  rw [sigMask_eq]; have := pow_sigBits_ge (fmt := fmt); omega

omit hv in
theorem quietBit_pos : fmt.quietBit ≥ 1 := by
  rw [quietBit_eq]; exact Nat.one_le_two_pow

theorem quietBit_le_sigMask : fmt.quietBit ≤ fmt.sigMask := by
  rw [quietBit_eq, sigMask_eq]
  have h := hv.sigBits_ge
  have hpow : 2 ^ fmt.sigBits = 2 * 2 ^ (fmt.sigBits - 1) := by
    calc 2 ^ fmt.sigBits = 2 ^ ((fmt.sigBits - 1) + 1) := by congr 1; omega
    _ = 2 * 2 ^ (fmt.sigBits - 1) := by rw [Nat.pow_succ, Nat.mul_comm]
  have h1 : 1 ≤ 2 ^ (fmt.sigBits - 1) := Nat.one_le_two_pow
  omega

end ValidFormat

/-- Standard IEEE-754 constant `±1.0` in format `fmt`. -/
def IEEEFloat.one (fmt : FloatFormat) (neg : Bool := false) : IEEEFloat fmt :=
  IEEEFloat.pack fmt neg fmt.bias 0

/-- Standard IEEE-754 constant `±2.0` in format `fmt`. -/
def IEEEFloat.two (fmt : FloatFormat) (neg : Bool := false) : IEEEFloat fmt :=
  IEEEFloat.pack fmt neg (fmt.bias + 1) 0

/-- Standard IEEE-754 constant `±0.5` in format `fmt` (valid for `expBits ≥ 3`, or subnormal for `expBits = 2`). -/
def IEEEFloat.halfVal (fmt : FloatFormat) (neg : Bool := false) : IEEEFloat fmt :=
  if fmt.bias ≥ 2 then
    IEEEFloat.pack fmt neg (fmt.bias - 1) 0
  else
    IEEEFloat.pack fmt neg 0 (1 <<< (fmt.sigBits - 1))

/-- Opposite rounding mode under negation (`round(-x, rm) = -round(x, rm.flip)`). -/
@[fp_simp] def flipRoundingMode : RoundingMode → RoundingMode
  | .RNE => .RNE
  | .RNA => .RNA
  | .RTZ => .RTZ
  | .RTP => .RTN
  | .RTN => .RTP

@[fp_simp] theorem flipRoundingMode_flip (rm : RoundingMode) :
    flipRoundingMode (flipRoundingMode rm) = rm := by
  cases rm <;> rfl

end FpTactics
