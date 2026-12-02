import Tests.Refinement.Helpers
import Tests.Refinement.Basic
import Tests.Refinement.Undef
import Tests.Refinement.Poison
import Tests.Refinement.UB
import Tests.Refinement.Freeze
import Tests.Refinement.Float
import Tests.Refinement.Select
import Tests.Refinement.MemoryForwarding
import Tests.Refinement.CallerMemory
import Tests.Refinement.Transitivity
import Tests.Refinement.Simulation
import Tests.Refinement.ModuleEnv
import Tests.Refinement.DisproveCore
import Tests.Refinement.DisproveAlloca
import Tests.Refinement.DisproveChoices
import Tests.Refinement.DisproveExtCalls

/-!
# Refinement Tests

One module per topic under `Tests/Refinement/`, so editing one topic rebuilds only that file.
Shared helpers live in `Tests.Refinement.Helpers`.
-/
