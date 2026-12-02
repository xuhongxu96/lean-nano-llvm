import Tests.Semantics.Helpers
import Tests.Semantics.Integer
import Tests.Semantics.Undef
import Tests.Semantics.UB
import Tests.Semantics.Memory
import Tests.Semantics.Float
import Tests.Semantics.MathLib
import Tests.Semantics.ControlFlow
import Tests.Semantics.Traces
import Tests.Semantics.Extended
import Tests.Semantics.ExternalCalls
import Tests.Semantics.KernelEval
import Tests.Semantics.VScale

/-!
# Semantics Tests

One module per topic under `Tests/Semantics/`, so editing one topic rebuilds only that file.
Shared runners live in `Tests.Semantics.Helpers`.
-/
