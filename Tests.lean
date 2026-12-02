import Tests.AST
import Tests.Unexpander
import Tests.Semantics
import Tests.Refinement
import Tests.Tactic
import Tests.Rewrites
import Tests.Alive2
import Tests.alive2_issues

/-!
# Test suites

Kernel-checked tests (`decide +kernel`, `#guard`, and proofs), kept out of the `LeanNanoLlvm`
library. `lake build` builds them as a default target.

* `Tests.AST`: parser, syntax elaborators, and printer.
* `Tests.Unexpander`: round-trip unexpander checks (DSL, direct AST, `.ll` files) and formatting snapshots.
* `Tests.Semantics`: execution of concrete programs and semantic lemmas.
* `Tests.Refinement`: refinement proofs between programs.
* `Tests.Tactic`: focused context-and-goal unit tests for each tactic layer (`Tests/Tactic/`).
* `Tests.Rewrites`: manually constructed LLVM IR rewrite proofs and disproofs (`Tests/Rewrites/`).
* `Tests.Alive2`: Alive2 proofs and disproofs from real `llvm/llvm-project` issues and PRs (`Tests/Alive2/`).
-/
