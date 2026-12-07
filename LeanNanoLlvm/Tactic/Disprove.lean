import Lean
import LeanNanoLlvm.Tactic.Disprove.Search
import LeanNanoLlvm.Tactic.Disprove.Stepper

/-!
# Kernel-Pure Refinement Disproof Tactic (`llvm_disprove`)

Proves negations of LLVM IR refinement (`¬ (src ⊒ tgt)`) with **100% kernel purity**
(ONLY `{propext, Classical.choice, Quot.sound}`).

Supports two modes:
- `llvm_disprove [arg1, arg2, ...]` — certify a specific concrete counterexample `List RegisterValue`.
- `llvm_disprove` / `llvm_disprove (heartbeats := 400000)` — run a heartbeat-budgeted (deterministic)
  meta-level heuristic witness search (no bitwidth cap; works for `i1`..`i128`+) prioritizing
  `poison`, AST-extracted constants (`c`, `c ± 1`, `-c`, `~c`), bitwidth boundaries
  (`0, 1, -1, INT_MIN, INT_MAX, w, w-1`), powers of two, and PRNG bit patterns, then
  synthesize a kernel-pure refutation proof from the discovered witness.

This module is only the tactic front end. The implementation is split so that each part
rebuilds independently:
- `Disprove.Lemmas`  — kernel-pure refutation lemmas (no meta code).
- `Disprove.Search`  — heuristic witness search (depends on the executable interpreter).
- `Disprove.Stepper` — concrete stepper that certifies a witness.

Proof files that only use `llvm_refine` must not import this module; import
`LeanNanoLlvm.Refinement.Tactic` instead.
-/

namespace LeanNanoLlvm.Refinement

open LeanNanoLlvm AST Semantics
open Lean Elab Tactic Meta

/-- Format a single `RegisterValue` in human-readable form for `llvm_disprove?` (internal). -/
def formatRegisterValue : RegisterValue → String
  | .bv w .poison => s!"i{w} poison"
  | .bv w (.value bv) => s!"{bv.toNat}#{w}"
  | .float fty .poison => s!"{fty.print} poison"
  | .float fty (.value bits) => s!"{fty.print} bits({bits})"
  | _ => "<value>"

/-- Format the counterexample argument bindings (e.g. `%x = 2147483647#32, %y = poison`). -/
private def formatCounterexample (args : List AST.RawId) (witness : List RegisterValue) : String :=
  let pairs := (args.zip witness).map fun (id, v) =>
    let name := match id with
      | .name s => s!"%{s}"
      | .anonymous n => s!"%{n}"
    s!"{name} = {formatRegisterValue v}"
  String.intercalate ", " pairs

/-- A part of an `llvm_disprove` witness besides the arguments. -/
declare_syntax_cat disproveWitnessOpt
/-- The results of the calls of external functions, in the order made. -/
syntax "(" &"calls" " := " "[" term,* "]" ")" : disproveWitnessOpt
/-- A module whose initialized memory is the initial memory. -/
syntax "(" &"module" " := " term ")" : disproveWitnessOpt
/-- Initial contents of globals: `[("g", [byte, ...]), ...]`, each object filled with its
repeating byte pattern (`MemoryState.fillGlobals`). -/
syntax "(" &"globals" " := " term ")" : disproveWitnessOpt
/-- Addresses of globals in the initial memory: `[("g", p), ...]`, each global `@g` at the pointer
`p` (`MemoryState.placeGlobals`), e.g. an `extern_weak` global at null. -/
syntax "(" &"globalAddrs" " := " term ")" : disproveWitnessOpt
/-- An explicit initial memory and a proof that it is well formed: `(memory := m, m_wf)`, for a
memory no module gives, e.g. a large object with no bytes. Replaces `module`. -/
syntax "(" &"memory" " := " term ", " term ")" : disproveWitnessOpt
/-- Values to try first for the target's choices (`undef`, NaN payloads, ...): e.g. the target's
values in the counterexample. A heuristic only: the run they give is checked like any other. -/
syntax "(" &"hints" " := " "[" num,* "]" ")" : disproveWitnessOpt

/-- Tell an editor the counterexample: a silent message at the tactic, which the web playground
shows as a table. The language server passes it on; the command line does not print it. -/
private def reportCounterexample (stx : Syntax) (args : List AST.RawId) (values : List String) : TacticM Unit := do
  let names := args.map fun
    | .name s => s!"%{s}"
    | .anonymous n => s!"%{n}"
  let record := Json.mkObj [("args", toJson ((names.zip values).map fun (n, v) => #[n, v]))]
  logAt stx ("LLVM_WEB_COUNTEREXAMPLE " ++ record.compress) (severity := .information) (isSilent := true)

/-- Disprove an unsound LLVM IR refinement `¬ (src ⊒ tgt)` by a witness: the arguments, and
optionally the results of the calls of external functions in the order they are made
(`ExtEnv.ofResults`; default: every call returns zero) and a module whose initialized memory (its
globals, `moduleMem`) is the initial memory (default: empty memory):
and the initial contents of globals (`(globals := [("g", [byte, …])])`, each object filled with its
repeating byte pattern), and addresses of globals (`(globalAddrs := [("g", p)])`), or an explicit
well-formed initial memory (`(memory := m, m_wf)`):
`llvm_disprove [args] (calls := [r₁, …]) (module := m) (globals := gs) (globalAddrs := ps)`. -/
syntax "llvm_disprove " "[" term,* "]" (ppSpace disproveWitnessOpt)* : tactic

elab_rules : tactic
  | `(tactic| llvm_disprove [$args,*] $opts:disproveWitnessOpt*) => do
    let rvList := mkApp (mkConst ``List [levelZero]) (mkConst ``RegisterValue)
    let argsExpr ← elabTerm (← `([$args,*])) (some rvList)
    let mut extExpr? : Option Expr := none
    let mut modExpr? : Option Expr := none
    let mut globalsExpr? : Option Expr := none
    let mut hints : List Nat := []
    let mut placementsExpr? : Option Expr := none
    let mut memory? : Option (Expr × Expr) := none
    for o in opts do
      match o with
      | `(disproveWitnessOpt| (calls := [$rs,*])) =>
        extExpr? := some (mkApp (mkConst ``ExtEnv.ofResults) (← elabTerm (← `([$rs,*])) (some rvList)))
      | `(disproveWitnessOpt| (module := $m)) =>
        modExpr? := some (← elabTerm m (some (mkConst ``AST.TopLevel)))
      | `(disproveWitnessOpt| (globals := $g)) =>
        let ty := mkApp (mkConst ``List [0]) (mkApp2 (mkConst ``Prod [0, 0]) (mkConst ``String)
          (mkApp (mkConst ``List [0]) (mkConst ``Nat)))
        globalsExpr? := some (← instantiateMVars (← elabTerm g (some ty)))
      | `(disproveWitnessOpt| (globalAddrs := $g)) =>
        let ty := mkApp (mkConst ``List [0]) (mkApp2 (mkConst ``Prod [0, 0]) (mkConst ``String)
          (mkConst ``Pointer))
        placementsExpr? := some (← instantiateMVars (← elabTerm g (some ty)))
      | `(disproveWitnessOpt| (memory := $m, $h)) =>
        let memE ← instantiateMVars (← elabTerm m (some (mkConst ``MemoryState)))
        let wfE ← instantiateMVars (← elabTerm h (some (mkApp (mkConst ``MemoryState.WellFormed) memE)))
        memory? := some (memE, wfE)
      | `(disproveWitnessOpt| (hints := [$ns,*])) =>
        hints := ns.getElems.toList.map (·.getNat)
      | _ => throwUnsupportedSyntax
    let (_, srcExpr, _) ← extractNotDefRefines
    proveDisproofWithExpr argsExpr extExpr? modExpr? globalsExpr? hints placementsExpr? memory?
    reportCounterexample (← getRef) (← evalDef srcExpr).args
      (args.getElems.toList.map fun arg => (arg.raw.reprint.getD "").trimAscii.toString)

/-- A setting of `llvm_disprove`'s search: `(heartbeats := N)` (thousands; deterministic) or
`(timeout := ms)` (wall clock; a safety net, not deterministic). -/
syntax disproveCfg := "(" (&"heartbeats" <|> &"timeout") " := " num ")"

/-- Disprove an unsound LLVM IR refinement `¬ (src ⊒ tgt)` via a heuristic counterexample
    search + kernel-pure certification. The search is bounded by `heartbeats` (thousands, as in
    `maxHeartbeats`; default `defaultSearchHeartbeats`), so its outcome is deterministic.
    `timeout := ms` adds a wall-clock limit as a safety net (not deterministic; off by default). -/
syntax "llvm_disprove" (ppSpace disproveCfg)* : tactic

/-- Like `llvm_disprove`, but also displays the found counterexample and emits a clickable
    `Try this: llvm_disprove [...]` suggestion (like `simp?`). -/
syntax "llvm_disprove?" (ppSpace disproveCfg)* : tactic

private def parseDisproveCfgs (cfgs : Array (TSyntax ``disproveCfg)) : Nat × Option Nat := Id.run do
  let mut hb := defaultSearchHeartbeats
  let mut to? : Option Nat := none
  for c in cfgs do
    let isHb := (c.raw.find? fun t => t.isAtom && t.getAtomVal == "heartbeats").isSome
    let n := ((c.raw.find? fun t => t.isNatLit?.isSome).bind (·.isNatLit?)).getD 0
    if isHb then hb := n else to? := some n
  return (hb, to?)

private def runDisproveSearch (stx : Syntax) (hbBudget : Nat) (timeoutMs? : Option Nat)
    (suggest : Bool) : TacticM Unit := do
  let (envE, srcExpr, tgtExpr) ← extractNotDefRefines
  let env ← evalEnv envE
  let srcDef ← evalDef srcExpr
  let tgtDef ← evalDef tgtExpr
  let deadline? ← timeoutMs?.mapM fun ms => return (← IO.monoMsNow) + ms
  match ← findCounterexample srcDef tgtDef { heartbeats := hbBudget, deadlineMs? := deadline?, env } with
  | .error .exhausted =>
    throwError "llvm_disprove: no counterexample among the candidates searched"
  | .error .heartbeats =>
    throwError "llvm_disprove: no counterexample found within {hbBudget} heartbeats (×1000)"
  | .error .wallClock =>
    throwError "llvm_disprove: no counterexample found within {timeoutMs?.getD 0}ms (wall clock)"
  | .ok witness =>
    let argsExpr := quoteRegisterValueList witness
    proveDisproofWithExpr argsExpr
    reportCounterexample stx srcDef.args (witness.map formatRegisterValue)
    if suggest then
      let elemTerms ← witness.toArray.mapM fun v =>
        Lean.PrettyPrinter.delab (quoteRegisterValue v)
      let suggStx ← `(tactic| llvm_disprove [$elemTerms,*])
      let header := s!"Counterexample: {formatCounterexample srcDef.args witness}\nTry this:"
      Lean.Meta.Tactic.TryThis.addSuggestion stx
        { suggestion := .tsyntax suggStx }
        (origSpan? := some stx)
        (header := header)

elab_rules : tactic
  | `(tactic| llvm_disprove $cfgs:disproveCfg*) => do
    let (hb, to?) := parseDisproveCfgs cfgs
    runDisproveSearch (← getRef) hb to? false
  | `(tactic| llvm_disprove? $cfgs:disproveCfg*) => do
    let (hb, to?) := parseDisproveCfgs cfgs
    runDisproveSearch (← getRef) hb to? true

end LeanNanoLlvm.Refinement

