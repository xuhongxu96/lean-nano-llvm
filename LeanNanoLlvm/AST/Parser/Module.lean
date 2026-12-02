import LeanNanoLlvm.AST.Parser.Instr

/-! # LLVM IR Parser: Function Headers, Metadata Prescans, and Modules -/

namespace LeanNanoLlvm.AST.Parser

/-! ### Function headers -/

/-- Skip optional LLVM linkage / visibility / dll / unnamed_addr keywords. -/
private def skipLinkageAndCC : ParseM Unit := do
  let mut guard := 16
  while guard > 0 do
    guard := guard - 1
    match ← peek with
    | .ident "private" | .ident "internal" | .ident "available_externally"
    | .ident "linkonce" | .ident "weak" | .ident "common" | .ident "appending"
    | .ident "extern_weak" | .ident "linkonce_odr" | .ident "weak_odr"
    | .ident "external" | .ident "dso_local" | .ident "dso_preemptable"
    | .ident "default" | .ident "hidden" | .ident "protected"
    | .ident "unnamed_addr" | .ident "local_unnamed_addr"
    | .ident "thread_local" | .ident "externally_initialized" =>
      let _ ← bump
    | _ => guard := 0

/-- Parse/skip optional function-level attributes (`#0`, `nounwind`, `noreturn`, `nobuiltin`, etc.),
    returning `(isNoReturn, isNoBuiltin)`. -/
private def parseDenormKind : String → Option DenormalModeKind
  | "positivezero" | "positive-zero" => some .positiveZero
  | "preservesign" | "preserve-sign" => some .preserveSign
  | "ieee" => some .ieee
  | _ => none

/-- The tokens inside `denormal_fpenv(...)`: `[out[|in]] [, float: out[|in]]` (LangRef
`denormal_fpenv`; one mode sets both output and input). Returns (general mode, `float:` mode). -/
def denormFromToks (ts : List Tok) : Option DenormalMode × Option DenormalMode :=
  let segs := (ts.foldr (init := [[]]) fun t acc =>
    if t == .comma then [] :: acc else match acc with
      | seg :: rest => (t :: seg) :: rest
      | [] => [[t]])
  let mode (kinds : List DenormalModeKind) : Option DenormalMode :=
    match kinds with
    | [m] => some { input := m, output := m }
    | [outM, inM] => some { input := inM, output := outM }
    | _ => none
  let kindsOf (seg : List Tok) : List DenormalModeKind :=
    seg.filterMap fun | .ident s => parseDenormKind s | _ => none
  segs.foldl (init := (none, none)) fun (g, f) seg =>
    match seg with
    | .ident "float" :: .colon :: rest => (g, mode (kindsOf rest))
    | _ => (mode (kindsOf seg), f)

/-- `vscale_range(min[, max])` from its argument tokens: a missing `max` is `min` (LangRef). -/
def vscaleRangeOfToks : List Tok → Option (Nat × Nat)
  | [.intLit a] => some (a.toNat, a.toNat)
  | [.intLit a, .comma, .intLit b] => some (a.toNat, b.toNat)
  | _ => none

private def skipFnAttrs (fuel : Nat) :
    ParseM (Bool × Bool × Option DenormalMode × Option DenormalMode × Option FunctionId ×
      Option (Nat × Nat)) := do
  let mut vscale? : Option (Nat × Nat) := none
  let mut personality? : Option FunctionId := none
  let mut isNoRet := false
  let mut noWrites := false
  let mut isNoBuiltin := false
  let mut denorm? : Option DenormalMode := none
  let mut denormF32? : Option DenormalMode := none
  let mut guard := 32
  while guard > 0 do
    guard := guard - 1
    match ← peek with
    | .attrGrp n =>
      let _ ← bump
      let st ← get
      if st.noReturnGrps.contains n then isNoRet := true
      if st.noWriteGrps.contains n then noWrites := true
      -- `denormal_fpenv` inside the group (`attributes #n = { denormal_fpenv(...) }`)
      if let some (_, g?, f?) := st.denormGrps.find? (·.1 == n) then
        if g?.isSome then denorm? := g?
        if f?.isSome then denormF32? := f?
      if let some (_, lo, hi) := st.vscaleGrps.find? (·.1 == n) then vscale? := some (lo, hi)
    | .ident "vscale_range" =>
      let _ ← bump
      if ← tryEat .lparen then
        let mut inner : List Tok := []
        let mut g := 8
        while g > 0 do
          g := g - 1
          let t ← bump
          if t == .rparen || t == .eof then g := 0 else inner := t :: inner
        vscale? := vscaleRangeOfToks inner.reverse
    | .ident "noreturn" =>
      let _ ← bump
      isNoRet := true
    | .ident "readonly" | .ident "readnone" =>
      let _ ← bump
      noWrites := true
    | .ident "memory" =>
      let _ ← bump
      if memoryEffectsNoWrite (← parenGroupToks fuel) then noWrites := true
    | .ident "nobuiltin" =>
      let _ ← bump
      isNoBuiltin := true
    | .ident "denormal_fpenv" =>
      let _ ← bump
      if ← tryEat .lparen then
        let mut inner : List Tok := []
        let mut depth : Nat := 1
        let mut g := fuel
        while depth > 0 && g > 0 do
          g := g - 1
          let t ← bump
          match t with
          | .lparen => depth := depth + 1
          | .rparen => depth := depth - 1
          | .eof => depth := 0
          | _ => pure ()
          if depth > 0 then inner := t :: inner
        let (g?, f?) := denormFromToks inner.reverse
        if g?.isSome then denorm? := g?
        if f?.isSome then denormF32? := f?
    | .ident "unnamed_addr" | .ident "local_unnamed_addr" | .ident "nounwind"
    | .ident "willreturn"
    | .ident "alwaysinline" | .ident "noinline" | .ident "optnone" | .ident "optsize"
    | .ident "convergent" | .ident "cold" | .ident "hot"
    | .ident "nofree" | .ident "nosync" | .ident "uwtable" | .ident "ssp"
    | .ident "speculatable" | .ident "mustprogress" | .ident "strictfp"
    | .ident "argmemonly" | .ident "inaccessiblememonly" | .ident "presplitcoroutine"
    -- (memory-effect and allocator attributes `llubi` does not model either)
    | .ident "writeonly" | .ident "allockind" | .ident "allocsize" | .ident "nocallback" =>
      let _ ← bump
      skipParenGroup fuel
    | .ident "align" =>
      let _ ← bump
      let _ ← parseNatTok "fn align"
    | .ident "section" | .ident "comdat" =>
      let _ ← bump
      let _ ← bump
    | .ident "personality" =>
      let _ ← bump
      let _ ← parseType fuel
      match ← parseExp fuel with
      | .identifier (.global_id g) => personality? := some g
      | _ => pure ()
    | .ident "addrspace" =>
      let _ ← bump
      skipParenGroup fuel
    | .strLit _ =>
      let _ ← bump
      if ← tryEat .eq then let _ ← bump
    | _ => guard := 0
  modify fun st => { st with fnNoWrites := noWrites }
  return (isNoRet, isNoBuiltin, denorm?, denormF32?, personality?, vscale?)

/-- Parse a `declare` or `define` header returning `(Declaration, paramNames)`. -/
private def parseFnHeader (fuel : Nat) : ParseM (Declaration × List LocalId) := do
  -- per function, as LLVM numbers values: the void-instruction ids of a function do not depend
  -- on the functions before it
  modify fun st => { st with sawScalable := false, nextVoid := 0 }
  skipLinkageAndCC
  let cc ← parseCallingConv
  skipLinkageAndCC
  let retAttrs ← parseValueAttrs fuel
  let retTy ← parseRetType fuel
  let fnName ← parseRawGlobalId "function name"
  expect .lparen "function params"
  let mut argTys : List LlvmType := []
  let mut argAttrs : List (List ValueAttr) := []
  let mut argNames : List LocalId := []
  let mut isVarArg := false
  let mut anonIdx : Nat := 0
  if !(← tryEat .rparen) then
    let mut go := true
    let mut guard := fuel
    while go && guard > 0 do
      guard := guard - 1
      if ← tryEat .ellipsis then
        isVarArg := true
        expect .rparen "vararg function params"
        go := false
      else
        let ty ← parseType fuel
        let attrs ← parseValueAttrs fuel
        let nm ←
          match ← peek with
          | .localId id => let _ ← bump; pure id
          | _ =>
            let id := RawId.anonymous anonIdx
            anonIdx := anonIdx + 1
            pure id
        argTys := ty :: argTys
        argAttrs := attrs :: argAttrs
        argNames := nm :: argNames
        if ← tryEat .comma then go := true
        else expect .rparen "function params"; go := false
  let (isNoRet, isNoBuiltin, denorm?, denormF32?, personality?, vscale?) ← skipFnAttrs fuel
  let decl : Declaration := {
    name := fnName
    type := .function retTy argTys.reverse isVarArg
    argAttrs := argAttrs.reverse
    retAttrs := retAttrs
    isNoReturn := isNoRet
    noWrites := (← get).fnNoWrites
    isNoBuiltin := isNoBuiltin
    denormalMode := denorm?
    denormalModeF32 := denormF32?
    callingConv := cc
    personality? := personality?
    vscaleRange? := vscale?
    hasScalable := (← get).sawScalable
  }
  return (decl, argNames.reverse)

/-! ### Modules -/

/-- Result of parsing a standalone `.ll` file. -/
structure ParsedModule where
  topLevel   : TopLevel
  dataLayout : DataLayout := .default64LE
  /-- Token stream of the source (for source-faithful printing). -/
  tokens     : Array Tok := #[]
  /-- Per-function source map (token ranges and line numbers of instructions). -/
  fnSrcs     : Array FnSrc := #[]
deriving Repr

/-- Pre-scan `!N = !{ i32 lo, i32 hi }` metadata nodes so `load ... !range !N` resolves cleanly. -/
private def prescanRangeMetadata (toks : Array Tok) : List (String × List (Int × Int)) :=
  let n := toks.size
  -- `ty v, ty v, ...}` starting at `j`: the integers, or `none` if the node is not of that form.
  let rec ints (j : Nat) (fuel : Nat) (acc : List Int) : Option (List Int × Nat) :=
    match fuel with
    | 0 => none
    | fuel + 1 =>
      match toks.getD j .eof, toks.getD (j + 1) .eof, toks.getD (j + 2) .eof with
      | .ident _, .intLit v, .comma => ints (j + 3) fuel (v :: acc)
      | .ident _, .intLit v, .rbrace => some ((v :: acc).reverse, j + 3)
      | _, _, _ => none
  let rec pairs : List Int → List (Int × Int)
    | lo :: hi :: rest => (lo, hi) :: pairs rest
    | _ => []
  let rec go (i : Nat) (acc : List (String × List (Int × Int))) : List (String × List (Int × Int)) :=
    if i + 4 ≥ n then acc
    else
      match toks.getD i .eof, toks.getD (i + 1) .eof, toks.getD (i + 2) .eof, toks.getD (i + 3) .eof with
      | .metaId id, .eq, .bang, .lbrace =>
        match ints (i + 4) 64 [] with
        | some (vs, _) =>
          if vs.length ≥ 2 && vs.length % 2 == 0 then go (i + 4) ((id, pairs vs) :: acc)
          else go (i + 4) acc
        | none => go (i + 1) acc
      | _, _, _, _ => go (i + 1) acc
  termination_by n - i
  go 0 []

/-- Pre-scan `!N = !{ i64 val }` single-integer metadata nodes (for `!dereferenceable`, `!align`). -/
private def prescanIntMetadata (toks : Array Tok) : List (String × Nat) :=
  let n := toks.size
  let rec go (i : Nat) (acc : List (String × Nat)) : List (String × Nat) :=
    if i + 6 ≥ n then acc
    else
      match toks.getD i .eof, toks.getD (i + 1) .eof, toks.getD (i + 2) .eof,
            toks.getD (i + 3) .eof, toks.getD (i + 4) .eof, toks.getD (i + 5) .eof,
            toks.getD (i + 6) .eof with
      | .metaId id, .eq, .bang, .lbrace, .ident _, .intLit v, .rbrace =>
        go (i + 7) ((id, v.toNat) :: acc)
      | _, _, _, _, _, _, _ =>
        go (i + 1) acc
  termination_by n - i
  go 0 []

/-- Pre-scan `attributes #N = { ... noreturn ... }` attribute groups. -/
private def prescanNoReturnGroups (toks : Array Tok) : List Nat :=
  let n := toks.size
  let rec scanBody (i : Nat) (found : Bool) : Bool × Nat :=
    if i ≥ n then (found, i)
    else
      match toks.getD i .eof with
      | .rbrace => (found, i + 1)
      | .ident "noreturn" => scanBody (i + 1) true
      | _ => scanBody (i + 1) found
  termination_by n - i
  let rec go (i : Nat) (acc : List Nat) : List Nat :=
    if i + 3 ≥ n then acc
    else
      match toks.getD i .eof, toks.getD (i + 1) .eof, toks.getD (i + 2) .eof, toks.getD (i + 3) .eof with
      | .ident "attributes", .attrGrp grp, .eq, .lbrace =>
        let (hasNR, nextI) := scanBody (i + 4) false
        let acc' := if hasNR then grp :: acc else acc
        if nextI > i then go nextI acc' else acc'
      | _, _, _, _ => go (i + 1) acc
  termination_by n - i
  go 0 []

/-- Pre-scan `attributes #N = { ... }` for groups making a function write no memory
(`readonly`, `readnone`, or `memory(...)` without write access). -/
private def prescanNoWriteGroups (toks : Array Tok) : List Nat :=
  let n := toks.size
  -- (saw readonly/readnone, saw memory, saw write/readwrite)
  let rec scanBody (i : Nat) (ro mem wr : Bool) : Bool × Nat :=
    if i ≥ n then (ro || (mem && !wr), i)
    else
      match toks.getD i .eof with
      | .rbrace => (ro || (mem && !wr), i + 1)
      | .ident "readonly" | .ident "readnone" => scanBody (i + 1) true mem wr
      | .ident "memory" => scanBody (i + 1) ro true wr
      | .ident "write" | .ident "readwrite" => scanBody (i + 1) ro mem true
      | _ => scanBody (i + 1) ro mem wr
  termination_by n - i
  let rec go (i : Nat) (acc : List Nat) : List Nat :=
    if i + 3 ≥ n then acc
    else
      match toks.getD i .eof, toks.getD (i + 1) .eof, toks.getD (i + 2) .eof, toks.getD (i + 3) .eof with
      | .ident "attributes", .attrGrp grp, .eq, .lbrace =>
        let (noW, nextI) := scanBody (i + 4) false false false
        let acc' := if noW then grp :: acc else acc
        if nextI > i then go nextI acc' else acc'
      | _, _, _, _ => go (i + 1) acc
  termination_by n - i
  go 0 []

/-- Pre-scan `attributes #N = { ... vscale_range(a[, b]) ... }`. -/
private def prescanVScaleGroups (toks : Array Tok) : List (Nat × Nat × Nat) :=
  -- the group a token belongs to (the innermost `attributes #N = {` before it), by one pass
  let step := fun (acc : Option Nat × List (Nat × Nat × Nat) × List Tok) (t : Tok) =>
    let (grp?, out, recent) := acc
    let recent := (t :: recent).take 6
    let grp? := match recent with
      | .lbrace :: .eq :: .attrGrp g :: .ident "attributes" :: _ => some g
      | .rbrace :: _ => none
      | _ => grp?
    let out := match grp?, recent with
      | some g, .rparen :: .intLit a :: .lparen :: .ident "vscale_range" :: _ =>
        (g, a.toNat, a.toNat) :: out
      | some g, .rparen :: .intLit b :: .comma :: .intLit a :: .lparen :: .ident "vscale_range" :: _ =>
        (g, a.toNat, b.toNat) :: out
      | _, _ => out
    (grp?, out, recent)
  (toks.foldl step (none, [], [])).2.1

/-- Pre-scan `attributes #N = { ... denormal_fpenv(...) ... }` (LLVM prints function attributes
through groups). -/
private def prescanDenormGroups (toks : Array Tok) : List (Nat × Option DenormalMode × Option DenormalMode) :=
  let n := toks.size
  -- tokens of the parenthesized group starting after `denormal_fpenv (` at `i`
  let rec inner (i : Nat) (acc : List Tok) : List Tok × Nat :=
    if i ≥ n then (acc.reverse, i)
    else match toks.getD i .eof with
      | .rparen => (acc.reverse, i + 1)
      | t => inner (i + 1) (t :: acc)
  termination_by n - i
  let rec scanBody (i : Nat) (found : Option (Option DenormalMode × Option DenormalMode)) :
      Option (Option DenormalMode × Option DenormalMode) × Nat :=
    if i ≥ n then (found, i)
    else
      match toks.getD i .eof, toks.getD (i + 1) .eof with
      | .rbrace, _ => (found, i + 1)
      | .ident "denormal_fpenv", .lparen =>
        let (ts, j) := inner (i + 2) []
        if j > i then scanBody j (some (denormFromToks ts)) else (found, n)
      | _, _ => scanBody (i + 1) found
  termination_by n - i
  let rec go (i : Nat) (acc : List (Nat × Option DenormalMode × Option DenormalMode)) :=
    if i + 3 ≥ n then acc
    else
      match toks.getD i .eof, toks.getD (i + 1) .eof, toks.getD (i + 2) .eof, toks.getD (i + 3) .eof with
      | .ident "attributes", .attrGrp grp, .eq, .lbrace =>
        let (d?, nextI) := scanBody (i + 4) none
        let acc' := match d? with | some (g, f) => (grp, g, f) :: acc | none => acc
        if nextI > i then go nextI acc' else acc'
      | _, _, _, _ => go (i + 1) acc
  termination_by n - i
  go 0 []

/-- Locate the parameter list of a function header in `[lo, hi)`: the token range strictly inside
the first top-level parenthesis pair following the function's `@name`. -/
def findParamRange (toks : Array Tok) (lo hi : Nat) : Nat × Nat := Id.run do
  let mut i := lo
  while i < hi do
    match toks.getD i .eof with
    | .globalId _ =>
      if toks.getD (i + 1) .eof == .lparen then
        let start := i + 2
        let mut depth : Nat := 1
        let mut j := start
        while j < hi && depth > 0 do
          match toks.getD j .eof with
          | .lparen => depth := depth + 1
          | .rparen => depth := depth - 1
          | _ => pure ()
          j := j + 1
        return (start, if depth == 0 then j - 1 else j)
      i := i + 1
    | _ => i := i + 1
  return (hi, hi)

/-- Parse an entire LLVM IR `.ll` text module into `ParsedModule`. -/
def parseLlvmModule (input : String) : Except String ParsedModule := do
  let (toks, lines) := tokenizeWithLines input
  let fuel := toks.size * 4 + 64
  let initSt : PState := {
    toks := toks
    lines := lines
    rangeMeta := prescanRangeMetadata toks
    intMeta := prescanIntMetadata toks
    noReturnGrps := prescanNoReturnGroups toks
    noWriteGrps := prescanNoWriteGroups toks
    denormGrps := prescanDenormGroups toks
    vscaleGrps := prescanVScaleGroups toks
  }
  let run : ParseM ParsedModule := do
    let mut entities : List TopLevelEntity := []
    let mut dl : DataLayout := .default64LE
    let mut guard := fuel
    while (← peek) != .eof && guard > 0 do
      guard := guard - 1
      match ← peek with
      | .ident "target" =>
        let _ ← bump
        match ← bump with
        | .ident "datalayout" =>
          expect .eq "target datalayout"
          match ← bump with
          | .strLit s =>
            let prevTriple := dl.targetTriple
            dl := { parseDataLayoutString s with targetTriple := prevTriple }
          | t => throw s!"parse error: expected datalayout string, got {repr t}"
        | .ident "triple" =>
          expect .eq "target triple"
          match ← bump with
          | .strLit s => dl := { dl with targetTriple := s }
          | _ => pure ()
        | t => throw s!"parse error: unexpected target directive {repr t}"
      | .ident "source_filename" | .ident "module" =>
        let _ ← bump
        if ← tryEat .eq then let _ ← bump
        else
          -- `module asm "..."`
          let _ ← bump; let _ ← bump
      | .ident "attributes" =>
        let _ ← bump
        let _ ← bump -- `#N`
        expect .eq "attributes"
        expect .lbrace "attributes"
        let mut depth : Nat := 1
        let mut g := fuel
        while depth > 0 && g > 0 do
          g := g - 1
          match ← bump with
          | .lbrace => depth := depth + 1
          | .rbrace => depth := depth - 1
          | .eof => depth := 0
          | _ => pure ()
      | .metaId _ =>
        -- Top-level metadata definition `!N = !{ ... }` or `!named = !{ ... }`
        let _ ← bump
        expect .eq "metadata def"
        let _ ← tryEatIdent "distinct"
        let _ ← tryEat .bang
        if ← tryEat .lbrace then
          let mut depth : Nat := 1
          let mut g := fuel
          while depth > 0 && g > 0 do
            g := g - 1
            match ← bump with
            | .lbrace => depth := depth + 1
            | .rbrace => depth := depth - 1
            | .eof => depth := 0
            | _ => pure ()
        else
          -- `!N = !DI...(...)`
          let _ ← bump
          skipParenGroup fuel
      | .localId typeName =>
        let _ ← bump
        expect .eq "typeDef"
        expectIdent "type" "typeDef"
        if ← tryEatIdent "opaque" then
          entities := .typeDef typeName (.struct false []) :: entities
        else
          let ty ← parseType fuel
          modify fun st => { st with typeDefs := (typeName, ty, ty.atVScale 1) :: st.typeDefs }
          entities := .typeDef typeName ty :: entities
      | .globalId gName =>
        let _ ← bump
        expect .eq "global"
        skipLinkageAndCC
        let mut addrSpace : Nat := 0
        if ← tryEatIdent "addrspace" then
          expect .lparen "global addrspace"
          addrSpace ← parseNatTok "global addrspace"
          expect .rparen "global addrspace"
        let isConst ←
          match ← bump with
          | .ident "constant" => pure true
          | .ident "global" => pure false
          | t => throw s!"parse error: expected 'global' or 'constant', got {repr t}"
        let ty ← parseType fuel
        let initExp? ←
          match (← peek), (← peekAt 1) with
          | .comma, _ | .eof, _ | .ident "define", _ | .ident "declare", _
          | .ident "attributes", _ | .metaId _, _
          | .globalId _, .eq | .localId _, .eq => pure none
          | _, _ => pure (some (← parseExp fuel))
        let mut align? : Option Nat := none
        let mut g2 := 8
        while (← tryEat .comma) && g2 > 0 do
          g2 := g2 - 1
          match ← peek with
          | .ident "align" =>
            let _ ← bump
            align? := some (← parseNatTok "global align")
          | .ident "section" | .ident "comdat" =>
            let _ ← bump; let _ ← bump
          | _ => g2 := 0
        entities := .global {
          name := gName
          ty := ty
          isConstant := isConst
          initializer := initExp?
          align := align?
          addrSpace := addrSpace
        } :: entities
      | .ident "declare" =>
        let _ ← bump
        let (decl, _) ← parseFnHeader fuel
        entities := .declaration decl :: entities
      | .ident "define" =>
        let _ ← bump
        let hdrStart := (← get).pos
        let (decl, argNames) ← parseFnHeader fuel
        -- a definition's memory effects are assumptions about its body, which we do not model
        -- (`noWrites` constrains only the external calls to a declaration)
        let decl := { decl with noWrites := false }
        let hdrEnd := (← get).pos
        modify fun st => { st with curSrc := #[] }
        expect .lbrace "define body"
        -- Unnamed values continue after the unnamed parameters (named ones take no slot).
        modify fun st => { st with nextAnon := argNames.countP (fun | .anonymous _ => true | _ => false) }
        let mut blocks : List Block := []
        let mut first := true
        let mut g := fuel
        while !(← tryEat .rbrace) && g > 0 do
          g := g - 1
          let blk ← parseBlock fuel first
          first := false
          blocks := blk :: blocks
        let defn : Definition := {
          -- the body's types count too
          prototype := { decl with hasScalable := (← get).sawScalable }
          args := argNames
          blocks := blocks.reverse
        }
        let toksNow := (← get).toks
        let (ps, pe) := findParamRange toksNow hdrStart hdrEnd
        modify fun st => { st with
          fnSrcs := st.fnSrcs.push { name := decl.name, paramsStart := ps, paramsEnd := pe, entries := st.curSrc }
          curSrc := #[] }
        entities := .definition defn :: entities
      | tok => throw s!"parse error: unexpected top-level token {repr tok}"
    return { topLevel := { entities := entities.reverse }, dataLayout := dl }
  match run.run initSt with
  | .ok (res, st) => .ok { res with tokens := toks, fnSrcs := st.fnSrcs }
  | .error msg => .error msg

end LeanNanoLlvm.AST.Parser
