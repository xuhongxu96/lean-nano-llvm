import Lean
import LeanNanoLlvm.Refinement.Refinement
import LeanNanoLlvm.AST.Parser
import LeanNanoLlvm.AST.Syntax
import LeanNanoLlvm.Semantics.Module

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

private def definitionOf (txt name : String) (what : String) (rename? : Option String := none) :
    TermElabM Expr := do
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
    | some d =>
      match rename? with
      | some n => return toExpr { d with prototype := { d.prototype with name := .name n } }
      | none => return toExpr d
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

/-- `ll_def_as% "<module text>" "<function>" "<name>"`: the definition of `@<function>`, renamed
`@<name>`. -/
elab "ll_def_as% " s:str n:str r:str : term =>
  definitionOf s.getString n.getString "ll_def_as%" (some r.getString)

private def topLevelOf (txt : String) (what : String) : TermElabM AST.TopLevel := do
  match AST.Parser.parseLlvmModule txt with
  | .error e => throwError "{what}: parse error: {e}"
  | .ok pm => return pm.topLevel

/-- `ll_mod% "<module text>"`: the module (`AST.TopLevel`), e.g. a counterexample's initial memory
(`llvm_disprove … (module := ll_mod% "…")`, its globals at their initializers). -/
elab "ll_mod% " s:str : term => do
  return toExpr (← topLevelOf s.getString "ll_mod%")

/-- `ll_global_ptr% "<module text>" "<global>" [offset]`: the pointer to `@<global>` (plus `offset`
bytes) in the module's initialized memory (`moduleMem` under `SemanticsConfig.alive2`), as a
`RegisterValue`: a counterexample's argument that points into an object of its initial memory. -/
elab "ll_global_ptr% " s:str g:str off?:(num)? : term => do
  let off := (off?.map (·.getNat)).getD 0
  let tl ← topLevelOf s.getString "ll_global_ptr%"
  let mem := Semantics.moduleMem tl .alive2 .default64LE
  match mem.globalAddrs.get? (.name g.getString) with
  | some ⟨.concrete id, w, addr⟩ =>
    let idS := Syntax.mkNumLit (toString id)
    let wS := Syntax.mkNumLit (toString w)
    let aS := Syntax.mkNumLit (toString (addr.toNat + off))
    elabTerm (← `(LeanNanoLlvm.Semantics.RegisterValue.ptr 0 (PoisonOr.value
      { prov := LeanNanoLlvm.Semantics.Provenance.concrete $idS, addrWidth := $wS,
        addr := BitVec.ofNat $wS $aS }))) none
  | _ => throwError "ll_global_ptr%: no global @{g.getString} (with an object)"

/-- `ll_refines% "<module>"`: `@src` of the module is refined by its `@tgt`, in the module's
environment (the form of Alive2's single-file tests). Both are compared under one name (`@f`),
as functions are: a refinement is about what a function does, not what it is called. -/
macro "ll_refines% " s:str : term =>
  `((ll_def_as% $s "src" "f") ⊒⟨ll_env% $s "src"⟩ (ll_def_as% $s "tgt" "f"))

end LeanNanoLlvm.LlText
