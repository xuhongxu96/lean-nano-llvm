-- The modules whose definitions the kernel evaluates in certificates (all scanned below): the
-- semantics, its libraries, and the definitions `llvm_disprove`'s certificates use (not the
-- tactic itself, `Disprove.Stepper`).
import LeanNanoLlvm.Util
import LeanNanoLlvm.Semantics
import LeanNanoLlvm.Tactic.Disprove.Search
import LeanNanoLlvm.Refinement.Refutation.OracleRun
import LeanNanoLlvm.Refinement.Refutation.Avoids
import Tests.Semantics.Helpers

/-! Semantics tests: the semantics evaluates in the kernel.

`llvm_disprove`'s certificates are kernel evaluations of the interpreter (`Eq.refl` proofs), so
every definition the interpreter uses must reduce in the kernel. A definition by well-founded
recursion does not (its `WellFounded.fix` gets stuck on the accessibility proof), so none may be
used: write it with structural recursion (on a fuel argument, or mutually over a nested type). -/

open LeanNanoLlvm
open AST.Syntax
open Semantics
open Lean Elab Command

-- No definition of the semantics (or the libraries it uses) is by well-founded recursion.
run_cmd do
  let env ← getEnv
  let mut bad := #[]
  for (n, ci) in env.constants.toList do
    let some mod := env.getModuleIdxFor? n | continue
    let mn := (env.header.moduleNames[mod.toNat]!).toString
    let inScope := ["LeanNanoLlvm.Semantics", "LeanNanoLlvm.Util", "LeanNanoLlvm.Refinement.Disprove"]
      |>.any (fun pre => mn.startsWith pre)
    if !inScope then continue
    if let .defnInfo d := ci then
      if (d.value.find? fun e => match e with
          | .const c _ => c.getRoot == `WellFounded | _ => false).isSome then
        bad := bad.push s!"{mn}: {(privateToUserName? n).getD n}"
  unless bad.isEmpty do
    throwError "definitions by well-founded recursion (not kernel-evaluable):\n{"\n".intercalate bad.toList}"

section

open scoped LeanNanoLlvm.AST.Syntax

/-- A masked load (its lane loop used to be by well-founded recursion), evaluated by the kernel. -/
def maskedLoadDef : AST.Definition :=
  [llvm-definition|
    define <2 x i8> @f() {
    entry:
      %p = alloca <2 x i8>, align 2
      store <2 x i8> <i8 1, i8 2>, ptr %p, align 2
      %v = call <2 x i8> @llvm.masked.load.v2i8.p0(ptr align 2 %p, <2 x i1> <i1 1, i1 0>, <2 x i8> <i8 7, i8 7>)
      ret <2 x i8> %v
    }
  ]

theorem masked_load_kernel_eval :
    (match runDefinitionRet maskedLoadDef [] with
     | .ok v => decide (v = .vector (.int 8) [.bv 8 (.value 1#8), .bv 8 (.value 7#8)])
     | _ => false) = true := by
  decide +kernel

end
