import LeanNanoLlvm.Semantics.Exec.Expr
import LeanNanoLlvm.Semantics.Exec.Helpers
import LeanNanoLlvm.Semantics.Exec.Step
import LeanNanoLlvm.Semantics.Exec.Soundness

/-! # Executable Oracle-Driven Semantics and Soundness

Provides a structurally recursive, kernel-reducible executable interpreter (`execExp`, `execInstr`,
`execTerm`, `execStep`, `runSteps`) parameterized by an `OracleState`, together with soundness
theorems connecting every executable step to the relational `Step` / `StarStep` semantics.

Submodules:
- `Exec.Expr`: `execExp`, `execExpList`, and their soundness.
- `Exec.Helpers`: `execCallArgs`, `execPhis`, `execCallee`, `execJump`, `execAssumeBundles`, `execRet`.
- `Exec.Step`: `execInstr`, `execTerm`, `execStep`.
- `Exec.Soundness`: `execInstr_sound`, `execTerm_sound`, `execStep_sound`, `runSteps`, `SilentSteps`. -/
