import LeanNanoLlvm.AST.Parser.Core
import LeanNanoLlvm.AST.Parser.Expr
import LeanNanoLlvm.AST.Parser.Instr
import LeanNanoLlvm.AST.Parser.Module

/-! # LLVM IR Text Parser

Parses textual LLVM IR (`.ll`) into `LeanNanoLlvm.AST.LlvmModule`.

Submodules:
- `Parser.Core`: `target datalayout`, parser state, token primitives, types, flags, attributes.
- `Parser.Expr`: operands, constants, constant expressions, and metadata attachments.
- `Parser.Instr`: instructions, terminators, and basic blocks.
- `Parser.Module`: function headers, metadata prescans, and top-level module parsing. -/
