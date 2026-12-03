import Lean

/-!
# Lean 4 CST-Based Tactic Coverage Instrumenter

Parses each specified `.lean` tactic module with Lean 4's own `Lean.Parser` (loading the module's
compiled environment so file-local custom `syntax` parses cleanly), walks the CST of executable
declarations (`def`, `elab`, `elab_rules`, `macro`, `macro_rules`), and inserts zero-axiom
`dbg_trace` / `dbgTrace` coverage probes at every branch point:
- Every `do` block and `do`-level branch (`if`/`then`/`else`, `match` arm, `try`/`catch`, `for`,
  `unless`, `let ... | fallback`)
- Every pure / macro `matchAlt` arm (`match`, `macro_rules`, `elab_rules`, equation-compiler `def`)
- Every pure `if ... then ... else ...` branch
- Every `macro ... => ...` body

Non-executable declarations (`theorem`, `example`, `structure`, `inductive`, `syntax`, etc.) and
syntax quotations (`` `(tactic| ...) ``) are skipped.

Usage:
  lake env lean --run scripts/instrument_tactics.lean <out_dir> <manifest_json> <file1.lean> ...
-/

open Lean Parser

structure Probe where
  id : Nat
  file : String
  line : Nat
  kind : String
  code : String
  deriving Repr

/-- Byte-offset text insertion. When multiple insertions share the same `pos`, `order` breaks ties:
    higher `order` is inserted closer to the inner text (for nested wrappers). -/
structure Insertion where
  pos : Nat
  order : Int
  text : String

private def skipCommandKinds : Array SyntaxNodeKind := #[
  ``Command.theorem,
  ``Command.example,
  ``Command.inductive,
  ``Command.structure,
  ``Command.classInductive,
  ``Command.syntax,
  ``Command.syntaxAbbrev,
  ``Command.syntaxCat,
  ``Command.attribute,
  ``Command.open,
  ``Command.namespace,
  ``Command.end,
  ``Command.section,
  ``Command.variable,
  ``Command.export,
  ``Command.abbrev
]

private def isQuotKind (k : SyntaxNodeKind) : Bool :=
  let s := k.toString
  s.endsWith ".quot" || k == ``Term.quot ||
    s.startsWith "Lean.Parser.Term.stx" || s.startsWith "Lean.Parser.Term.quot"

private def isDoExpr (stx : Syntax) : Bool :=
  let k := stx.getKind
  k == ``Term.do || k == ``Term.doSeq || k == ``Term.doSeqIndent || k == ``Term.doSeqBracketed

private def moduleNameOfPath (path : String) : Name :=
  let noExt := if path.endsWith ".lean" then (path.dropEnd 5).toString else path
  (noExt.splitOn "/").foldl (fun acc seg => Name.str acc seg) Name.anonymous

private def jsonEscape (s : String) : String :=
  s.foldl (init := "") fun acc c =>
    match c with
    | '\\' => acc ++ "\\\\"
    | '"'  => acc ++ "\\\""
    | '\n' => acc ++ "\\n"
    | '\r' => acc ++ "\\r"
    | '\t' => acc ++ "\\t"
    | _    => acc.push c

private def getLineText (lines : Array String) (line1 : Nat) : String :=
  (lines.getD (line1 - 1) "").trimAscii.toString

structure CollectState where
  nextId : Nat := 0
  probes : Array Probe := #[]
  inserts : Array Insertion := #[]
  seenDoPos : Std.HashSet Nat := {}
  seenWrapRanges : Std.HashSet (Nat × Nat) := {}

abbrev CollectM := StateM CollectState

private def lineIndentAt (bytes : ByteArray) (pos : Nat) : Option String := Id.run do
  -- Scan backwards to start of line; return `some indent` if only spaces precede `pos`.
  let mut i := pos
  while i > 0 do
    let b := bytes.get! (i - 1)
    if b == '\n'.toNat.toUInt8 then break
    if b != ' '.toNat.toUInt8 then return none
    i := i - 1
  return some (String.ofList (List.replicate (pos - i) ' '))

private def addDoProbe (file : String) (bytes : ByteArray) (fmap : FileMap) (lines : Array String)
    (pos : Nat) (kind : String) : CollectM Unit := do
  let st ← get
  if st.seenDoPos.contains pos then return
  let id := st.nextId
  let line := (fmap.toPosition ⟨pos⟩).line
  let code := getLineText lines line
  let text := match lineIndentAt bytes pos with
    | some ind => s!"dbg_trace \"__COV__:{id}\"\n{ind}"
    | none     => s!"dbg_trace \"__COV__:{id}\"; "
  set { st with
    nextId := id + 1
    probes := st.probes.push { id, file, line, kind, code }
    inserts := st.inserts.push { pos, order := 0, text }
    seenDoPos := st.seenDoPos.insert pos }

private def addWrapProbe (file : String) (bytes : ByteArray) (fmap : FileMap) (lines : Array String)
    (startPos : Nat) (kind : String) : CollectM Unit := do
  let st ← get
  if st.seenDoPos.contains startPos then return
  let id := st.nextId
  let line := (fmap.toPosition ⟨startPos⟩).line
  let code := getLineText lines line
  let text := match lineIndentAt bytes startPos with
    | some ind => s!"dbgTrace \"__COV__:{id}\" fun _ =>\n{ind}"
    | none     => s!"dbgTrace \"__COV__:{id}\" fun _ => "
  set { st with
    nextId := id + 1
    probes := st.probes.push { id, file, line, kind, code }
    inserts := st.inserts.push { pos := startPos, order := 0, text }
    seenDoPos := st.seenDoPos.insert startPos }

private def collectStx (file : String) (bytes : ByteArray) (fmap : FileMap) (lines : Array String) :
    Nat → Syntax → CollectM Unit
  | 0, _ => return
  | fuel + 1, stx => do
  let .node _ k args := stx | return
  -- Skip non-executable declarations
  if skipCommandKinds.contains k then return
  if k == ``Command.declaration then
    -- args[1] is the inner declaration (`def`, `theorem`, `example`, etc.)
    if args.size >= 2 && skipCommandKinds.contains args[1]!.getKind then return
  -- Never instrument inside syntax quotations
  if isQuotKind k then return
  -- Instrument `doSeq` (both multi-line `doSeqIndent` and single-line `doSeq`) / `doSeqBracketed`
  if k == ``Term.doSeq then
    if args.size >= 1 && args[0]!.getKind != ``Term.doSeqBracketed then
      if let some p := stx.getPos? then
        addDoProbe file bytes fmap lines p.byteIdx "doSeq"
  else if k == ``Term.doSeqIndent then
    if let some p := stx.getPos? then
      addDoProbe file bytes fmap lines p.byteIdx "doSeq"
  else if k == ``Term.doSeqBracketed then
    if args.size >= 2 then
      if let some p := args[1]!.getPos? then
        addDoProbe file bytes fmap lines p.byteIdx "doSeq"
  -- Instrument pure / macro `matchAlt` and `matchAltExpr` RHS (when not already a `do` block)
  else if k == ``Term.matchAlt || k == `Lean.Parser.Term.matchAltExpr then
    if args.size >= 4 then
      let rhs := args[3]!
      if !isDoExpr rhs then
        if let some sp := rhs.getPos? then
          addWrapProbe file bytes fmap lines sp.byteIdx "matchAlt"
  -- Instrument pure `if ... then ... else ...`
  else if k == `termIfThenElse then
    if args.size >= 6 then
      let tBranch := args[3]!
      let eBranch := args[5]!
      if !isDoExpr tBranch then
        if let some sp := tBranch.getPos? then
          addWrapProbe file bytes fmap lines sp.byteIdx "ifThen"
      if !isDoExpr eBranch then
        if let some sp := eBranch.getPos? then
          addWrapProbe file bytes fmap lines sp.byteIdx "ifElse"
  for c in args do
    collectStx file bytes fmap lines fuel c

private def applyInsertions (src : String) (inserts : Array Insertion) : String := Id.run do
  let sorted := inserts.qsort fun a b =>
    if a.pos != b.pos then a.pos < b.pos else a.order < b.order
  let bytes := src.toUTF8
  let mut parts : Array String := #[]
  let mut cursor : Nat := 0
  for ins in sorted do
    if ins.pos > cursor then
      parts := parts.push (String.fromUTF8! (bytes.extract cursor ins.pos))
      cursor := ins.pos
    parts := parts.push ins.text
  if cursor < bytes.size then
    parts := parts.push (String.fromUTF8! (bytes.extract cursor bytes.size))
  return String.join parts.toList

private def instrumentFile (env : Environment) (outDir : String) (file : String) (nextId : Nat) :
    IO (Nat × Array Probe) := do
  let input ← IO.FS.readFile file
  let bytes := input.toUTF8
  let ictx := mkInputContext input file
  let (_, ps0, _) ← parseHeader ictx
  let fmap := ictx.fileMap
  let lines := (input.splitOn "\n").toArray
  let mut ps := ps0
  let mut st : CollectState := { nextId }
  repeat
    let (stx, ps', msgs) := parseCommand ictx { env, options := {} } ps {}
    if msgs.hasErrors then
      for m in msgs.toList do
        IO.eprintln (← m.toString)
    if isTerminalCommand stx || ps'.pos == ps.pos then break
    ps := ps'
    let (_, st') := (collectStx file bytes fmap lines 10000 stx).run st
    st := st'
  let instrumented := applyInsertions input st.inserts
  let outPath : System.FilePath := System.FilePath.mk outDir / file
  if let some parent := outPath.parent then
    IO.FS.createDirAll parent
  IO.FS.writeFile outPath instrumented
  return (st.nextId, st.probes)

unsafe def main (args : List String) : IO Unit := do
  match args with
  | outDir :: manifestPath :: files =>
    initSearchPath (← findSysroot)
    enableInitializersExecution
    let imports := files.toArray.map fun f => { module := moduleNameOfPath f : Import }
    let env ← importModules imports {} (loadExts := true)
    let mut nextId : Nat := 0
    let mut allProbes : Array Probe := #[]
    for f in files do
      let (nid, ps) ← instrumentFile env outDir f nextId
      nextId := nid
      allProbes := allProbes ++ ps
    let entries := allProbes.toList.map fun p =>
      s!"  \{\"id\": {p.id}, \"file\": \"{jsonEscape p.file}\", \"line\": {p.line}, \"kind\": \"{jsonEscape p.kind}\", \"code\": \"{jsonEscape p.code}\"}"
    let json := "[\n" ++ ",\n".intercalate entries ++ "\n]\n"
    IO.FS.writeFile manifestPath json
    IO.println s!"Instrumented {files.length} file(s) with {allProbes.size} branch probes."
  | _ =>
    IO.eprintln "Usage: lake env lean --run scripts/instrument_tactics.lean <out_dir> <manifest_json> <file1.lean> ..."
    IO.Process.exit 1
