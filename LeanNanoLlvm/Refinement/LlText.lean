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
`ll_refines% "<module>"` states that the module's `@src` is refined by its `@tgt`, and
`ll_refines% "<module>" "@a" "@b"` that its `@a` is refined by its `@b`.
`ll_refines% "<source module>" "@src" against "<target module>" "@tgt"` selects
one entry from each module and checks their shared context before stating refinement.
-/

namespace LeanNanoLlvm.LlText

open Lean Elab Term Meta

/-- Render an identifier as a function selector (`@name`, quoted when needed). -/
def functionSelector : AST.RawId → String
  | .anonymous id => s!"@{id}"
  | .name name =>
    if !name.isEmpty && !(name.front.isDigit) &&
        name.toList.all (fun c => c.isAlphanum || c == '_' || c == '.' || c == '-' || c == '$') then
      "@" ++ name
    else
      "@\"" ++ (name.replace "\\" "\\\\").replace "\"" "\\22" ++ "\""

/-- The identifier a function selector such as `@src` or `@"a b"` names. -/
def selectorId (selector : String) : Except String AST.RawId :=
  match (AST.Parser.tokenizeWithLines selector).1.toList with
  | [.globalId id, .eof] => pure id
  | _ => throw s!"invalid function selector {selector}"

private def findDefinition (txt : String) (id : AST.RawId) (what : String) (rename? : Option String := none) :
    TermElabM AST.Definition := do
  match AST.Parser.parseLlvmModule txt with
  | .error e => throwError "{what}: parse error: {e}"
  | .ok pm =>
    let tl ← match pm.topLevel.resolveTypes with
      | .ok tl => pure tl
      | .error e => throwError "{what}: {e}"
    let found := tl.entities.findSome? fun
      | .definition d => if d.prototype.name == id then some d else none
      | _ => none
    match found with
    | some d =>
      match rename? with
      | some n => return { d with prototype := { d.prototype with name := .name n } }
      | none => return d
    | none => throwError "{what}: no definition of {functionSelector id}"

private def definitionOf (txt : String) (id : AST.RawId) (what : String) (rename? : Option String := none) :
    TermElabM Expr :=
  return toExpr (← findDefinition txt id what rename?)

private def envOf (txt : String) (id : AST.RawId) (what : String) : TermElabM Expr := do
  match AST.Parser.parseLlvmModule txt with
  | .error e => throwError "{what}: parse error: {e}"
  | .ok pm =>
    let keep : AST.TopLevelEntity → Option AST.TopLevelEntity
      | e@(.declaration d) => if (toString d.name).startsWith "llvm." then none else some e
      | e@(.definition d) => if d.prototype.name == id then none else some e
      | _ => none
    let tl : AST.TopLevel := ⟨pm.topLevel.entities.filterMap keep⟩
    return mkApp3 (Lean.mkConst ``Refinement.RefinementEnv.ofTopLevel) (toExpr tl)
      (Lean.mkConst ``SemanticsConfig.alive2) (toExpr pm.dataLayout)

/-- `ll_def% "<module text>" "<function>"`: the definition of `@<function>`. -/
elab "ll_def% " s:str n:str : term => definitionOf s.getString (.name n.getString) "ll_def%"

/-- `ll_env% "<module text>" "<function>"`: the module environment of `@<function>`. -/
elab "ll_env% " s:str n:str : term => envOf s.getString (.name n.getString) "ll_env%"

/-- `ll_def_as% "<module text>" "<function>" "<name>"`: the definition of `@<function>`, renamed
`@<name>`. -/
elab "ll_def_as% " s:str n:str r:str : term =>
  definitionOf s.getString (.name n.getString) "ll_def_as%" (some r.getString)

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

/-- `ll_refines% "<module>" "@a" "@b"`: as `ll_refines% "<module>"`, with the source and target
functions chosen by selector (the web playground's form). -/
elab "ll_refines% " s:str srcName:str tgtName:str : term => do
  let src ← ofExcept <| (selectorId srcName.getString).mapError (s!"Source: " ++ ·)
  let tgt ← ofExcept <| (selectorId tgtName.getString).mapError (s!"Target: " ++ ·)
  let what := "ll_refines%"
  let x ← findDefinition s.getString src what (some "f")
  let y ← findDefinition s.getString tgt what (some "f")
  unless x.prototype.type == y.prototype.type do
    throwError "Source and target function signatures differ"
  let env ← envOf s.getString src what
  elabTerm (← `($(← exprToSyntax (toExpr x)) ⊒⟨$(← exprToSyntax env)⟩ $(← exprToSyntax (toExpr y)))) none

private def splitModule (txt selector side : String) :
    Except String (AST.Parser.ParsedModule × AST.Definition × List AST.TopLevelEntity) := do
  let parsed ← (AST.Parser.parseLlvmModule txt).mapError (fun e => s!"{side}: {e}")
  let resolved ← parsed.topLevel.resolveTypes |>.mapError (fun e => s!"{side}: {e}")
  let id ← match (AST.Parser.tokenizeWithLines selector).1.toList with
    | [.globalId id, .eof] => pure id
    | _ => throw s!"{side}: invalid function selector {selector}"
  let selected := resolved.entities.filterMap fun
    | .definition d => if d.prototype.name == id then some d else none
    | _ => none
  let [entry] := selected
    | throw s!"{side}: expected exactly one definition of {selector}"
  let context := resolved.entities.filter fun
    | .definition d => d.prototype.name != id
    | _ => true
  return (parsed, entry, context)

private def entityName : AST.TopLevelEntity → AST.RawId
  | .definition d => d.prototype.name
  | .declaration d => d.name
  | .global g => g.name
  | .typeDef id _ => id

private def refersToEntry (id : AST.RawId) (expr : Expr) : Bool :=
  let globalRef := toExpr (AST.Identifier.global_id id)
  let quotedId := toExpr id
  (expr.find? fun sub =>
    sub == globalRef ||
    (sub.isAppOfArity ``AST.Exp.blockAddress 2 && sub.getArg! 0 == quotedId)).isSome

private def hasEntryReference (id : AST.RawId) (entity : AST.TopLevelEntity) : Bool :=
  let personality := match entity with
    | .declaration d => d.personality?
    | .definition d => d.prototype.personality?
    | _ => none
  personality == some id || refersToEntry id (toExpr entity)

private def contextMap (entries : List AST.TopLevelEntity) (side : String) :
    Except String (Std.HashMap AST.RawId AST.TopLevelEntity) := do
  let mut result := {}
  for entity in entries do
    let key := entityName entity
    if result.contains key then
      throw s!"{side}: duplicate module symbol {functionSelector key}"
    result := result.insert key entity
  return result

/-- Compare selected functions in two textual modules with the same surrounding context. -/
elab "ll_refines% " src:str srcName:str " against " tgt:str tgtName:str : term => do
  let (source, x, xs) ← ofExcept <| splitModule src.getString srcName.getString "Source IR"
  let (target, y, ys) ← ofExcept <| splitModule tgt.getString tgtName.getString "Target IR"
  unless source.dataLayout == target.dataLayout do
    throwError "Source and target data layouts differ"
  unless x.prototype.type == y.prototype.type do
    throwError "Source and target function signatures differ"
  let sourceContext ← ofExcept <| contextMap xs "Source IR"
  let targetContext ← ofExcept <| contextMap ys "Target IR"
  for entity in xs ++ ys do
    let key := entityName entity
    let same := match sourceContext[key]?, targetContext[key]? with
      | some a, some b => toExpr a == toExpr b
      | _, _ => false
    unless same do
      throwError "Shared module context differs at {functionSelector key}"
  for (entry, context) in [(x, xs), (y, ys)] do
    let id := entry.prototype.name
    if context.any (fun entity => entityName entity == id) then
      throwError "Duplicate module symbol {functionSelector id}"
    if (AST.TopLevelEntity.definition entry :: context).any (hasEntryReference id) then
      throwError "References to the selected entry {functionSelector id} require separate module environments"
  let env := mkApp3 (mkConst ``Refinement.RefinementEnv.ofTopLevel)
    (toExpr (⟨xs⟩ : AST.TopLevel)) (mkConst ``SemanticsConfig.alive2) (toExpr source.dataLayout)
  return mkApp3 (mkConst ``Refinement.Definition.IsRefinedByIn) env (toExpr x) (toExpr y)

end LeanNanoLlvm.LlText
