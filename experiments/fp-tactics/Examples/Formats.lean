import FpTactics.ValidFormat

/-!
# Mini-Float Formats from `opencompl/fp-lean`

Defines E3M4 and E5M2 with their [`ValidFormat`] instances for use in the example suites.
-/

namespace Examples

open LeanNanoLlvm
open FpTactics

/-- IEEE-754 E3M4 (8-bit minifloat: 1 sign, 3 exponent, 4 significand). -/
def FloatFormat.e3m4 : FloatFormat :=
  { expBits := 3, sigBits := 4, explicitInt := false }

/-- IEEE-754 E5M2 (8-bit FP8: 1 sign, 5 exponent, 2 significand). -/
def FloatFormat.e5m2 : FloatFormat :=
  { expBits := 5, sigBits := 2, explicitInt := false }

instance : ValidFormat FloatFormat.e3m4 where
  expBits_ge := by decide
  sigBits_ge := by decide
  no_explicitInt := rfl

instance : ValidFormat FloatFormat.e5m2 where
  expBits_ge := by decide
  sigBits_ge := by decide
  no_explicitInt := rfl

end Examples
