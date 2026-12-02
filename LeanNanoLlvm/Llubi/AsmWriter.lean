import LeanNanoLlvm.Llubi.AsmWriter.Core
import LeanNanoLlvm.Llubi.AsmWriter.Parse
import LeanNanoLlvm.Llubi.AsmWriter.Instr

/-! # Llubi AsmWriter

Formats LLVM IR instructions and constants in the canonical `llubi` / `AsmWriter` style for
differential testing output.

Submodules:
- `AsmWriter.Core`: identifiers, printable types (`PTy`), writer context (`WCtx`), constants (`CVal`).
- `AsmWriter.Parse`: token-level parsing for printing and parameter attributes.
- `AsmWriter.Instr`: instruction printing. -/
