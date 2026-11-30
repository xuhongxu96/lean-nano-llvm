import Lean
import LeanNanoLlvm.Refinement.Refinement
import LeanNanoLlvm.AST.Parser
import LeanNanoLlvm.AST.Syntax

/-!
# LLVM IR text in Lean terms

`ll_def% "<module>" "<fn>"` is the `Definition` of `@<fn>` in a textual LLVM module, parsed by
`LeanNanoLlvm.AST.Parser` at elaboration time (named types resolved), and `ll_env% "<module>"
"<fn>"` is the environment of that function's module: its declarations and other definitions,
with calls of declared-only functions external events (`SemanticsConfig.alive2`).
`ll_refines% "<module>"` states that the module's `@src` is refined by its `@tgt`.
-/

namespace LeanNanoLlvm.LlText

open Lean Elab Term Meta

private def definitionOf (txt name : String) (what : String) : TermElabM Expr := do
  match AST.Parser.parseLlvmModule txt with
  | .error e => throwError "{what}: parse error: {e}"
  | .ok pm =>
    let tl ← match pm.topLevel.resolveTypes with
      | .ok tl => pure tl
      | .error e => throwError "{what}: {e}"
    let found := tl.entities.findSome? fun
      | .definition d => if d.prototype.name == .name name then some d else none
      | _ => none
    match found with
    | some d => return toExpr d
    | none => throwError "{what}: no definition of @{name}"

private def envOf (txt name : String) (what : String) : TermElabM Expr := do
  match AST.Parser.parseLlvmModule txt with
  | .error e => throwError "{what}: parse error: {e}"
  | .ok pm =>
    let keep : AST.TopLevelEntity → Option AST.TopLevelEntity
      | e@(.declaration d) => if (toString d.name).startsWith "llvm." then none else some e
      | e@(.definition d) => if d.prototype.name == .name name then none else some e
      | _ => none
    let tl : AST.TopLevel := ⟨pm.topLevel.entities.filterMap keep⟩
    return mkApp3 (Lean.mkConst ``Refinement.RefinementEnv.ofTopLevel) (toExpr tl)
      (Lean.mkConst ``SemanticsConfig.alive2) (toExpr pm.dataLayout)

/-- `ll_def% "<module text>" "<function>"`: the definition of `@<function>`. -/
elab "ll_def% " s:str n:str : term => definitionOf s.getString n.getString "ll_def%"

/-- `ll_env% "<module text>" "<function>"`: the module environment of `@<function>`. -/
elab "ll_env% " s:str n:str : term => envOf s.getString n.getString "ll_env%"

/-- `ll_refines% "<module>"`: `@src` of the module is refined by its `@tgt`, in the module's
environment (the form of Alive2's single-file tests). -/
macro "ll_refines% " s:str : term =>
  `((ll_def% $s "src") ⊒⟨ll_env% $s "src"⟩ (ll_def% $s "tgt"))

end LeanNanoLlvm.LlText
