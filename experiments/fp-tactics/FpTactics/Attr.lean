import Lean

/-!
# `@[fp_simp]` Simp Attribute

A dedicated simp set for non-bitblasting IEEE-754 floating-point normalization and reasoning
over `LeanNanoLlvm.IEEEFloat`.
-/

register_simp_attr fp_simp
