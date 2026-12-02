import LeanNanoLlvm.AST.Unexpander.Core
import LeanNanoLlvm.AST.Unexpander.TypesAndOps
import LeanNanoLlvm.AST.Unexpander.Instr
import LeanNanoLlvm.AST.Unexpander.Module

/-! # AST Pretty-Printer Unexpanders

Pretty-prints `LeanNanoLlvm.AST` terms back into `[llvm| ... ]` syntax in goal states.

Submodules:
- `Unexpander.Core`: syntax extraction and flag/attribute helpers.
- `Unexpander.TypesAndOps`: identifiers, types, operators, and expressions.
- `Unexpander.Instr`: instructions and terminators.
- `Unexpander.Module`: declarations, blocks, definitions, globals, and modules. -/
