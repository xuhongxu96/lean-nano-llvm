import LeanNanoLlvm.Refinement.Web
import LeanNanoLlvm.AST.Unexpander

/-! `LeanNanoLlvm.Refinement.Web`, with the unexpanders that show programs in LLVM syntax
(`[llvm-definition| ... ]`) in goals and messages.

The browser playground's file imports this module, or `LeanNanoLlvm.Refinement.Web` alone: its
**LLVM syntax** switch chooses. Without the unexpanders, Lean shows a program as the term it is. -/
