import LeanNanoLlvm.Refinement.Refutation.Reloc.Core
import LeanNanoLlvm.Refinement.Refutation.Reloc.Alloca
import LeanNanoLlvm.Refinement.Refutation.Reloc.Memory
import LeanNanoLlvm.Refinement.Refutation.Reloc.Reflect
import LeanNanoLlvm.Refinement.Refutation.Reloc.Events

/-! # Relocation: Certifying Sources That Allocate

The relational semantics places an `alloca` (or heap) object at *any* valid address, so a source
that allocates has one run per placement, and a refutation must cover all of them. The interpreter
makes one placement. This module family shows that, as long as the run never looks at where its
objects are, every other placement behaves the same.

Submodules:
- `Reloc.Core`: relocated configurations (`relocCfg`), `RelocRun`, and kernel-eval steps.
- `Reloc.Alloca`: `alloca` relocation and pointers into unallocated objects.
- `Reloc.Memory`: memory accesses, `getelementptr`, and pointer comparisons through moved pointers.
- `Reloc.Reflect`: reflection-based step certificates.
- `Reloc.Events`: evented runs (`RelocRunE`) and sources that abort after events. -/
