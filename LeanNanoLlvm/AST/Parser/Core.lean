import LeanNanoLlvm.AST.Lexer
import LeanNanoLlvm.AST.Resolve
import LeanNanoLlvm.AST.DataLayout
import LeanNanoLlvm.AST.VScale

/-! # LLVM IR Parser Core: DataLayout, State, Primitives, Types, and Flags -/

namespace LeanNanoLlvm.AST.Parser

/-! ### `target datalayout` strings -/

/-- Parse an LLVM `target datalayout = "..."` string into `DataLayout`. -/
def parseDataLayoutString (s : String) : DataLayout :=
  let parts := s.splitOn "-"
  parts.foldl (init := DataLayout.default64LE) fun dl part =>
    if part == "e" then { dl with endianness := .little }
    else if part == "E" then { dl with endianness := .big }
    else if part.startsWith "p" then
      -- `p[<flags>][<as>][(<name>)]:...` (LangRef "Data Layout"): flags are `u` (unstable
      -- representation), `e` (external state), `z` (all-zeros null), `o` (all-ones null).
      let afterP := (part.drop 1).toString
      let flags := afterP.takeWhile (fun c => c == 'u' || c == 'e' || c == 'z' || c == 'o')
      let allOnesNull := flags.contains 'o'
      let restStr := (afterP.drop flags.positions.count).toString
      -- drop an optional address-space name `(name)` before the first `:`
      let restStr := match restStr.splitOn ":" with
        | asPart :: more => ":".intercalate ((asPart.takeWhile (· != '(')).toString :: more)
        | [] => restStr
      let fields := restStr.splitOn ":"
      match fields with
      | asStr :: sizeStr :: abiStr :: rest =>
        let asNum := if asStr.isEmpty then 0 else (parseNatStr asStr).getD 0
        let sizeBits := (parseNatStr sizeStr).getD 64
        let abiBytes := ((parseNatStr abiStr).getD 64) / 8
        let (prefBytes, idxBits) :=
          match rest with
          | [] => (abiBytes, sizeBits)
          | [prefStr] => (((parseNatStr prefStr).getD (abiBytes * 8)) / 8, sizeBits)
          | prefStr :: idxStr :: _ =>
            (((parseNatStr prefStr).getD (abiBytes * 8)) / 8, (parseNatStr idxStr).getD sizeBits)
        let pl : PointerLayout := {
          addrSpace := asNum
          sizeBits := sizeBits
          abiAlign := if abiBytes == 0 then 1 else abiBytes
          prefAlign := if prefBytes == 0 then 1 else prefBytes
          indexBits := idxBits
          nullAddr := if allOnesNull then (1 <<< sizeBits) - 1 else 0
        }
        if asNum == 0 then { dl with defaultPtr := pl }
        else { dl with addrSpacePtrs := pl :: dl.addrSpacePtrs }
      | _ => dl
    else if part.startsWith "i" then
      let fields := (part.drop 1).toString.splitOn ":"
      match fields with
      | wStr :: abiStr :: rest =>
        match parseNatStr wStr, parseNatStr abiStr with
        | some w, some abiBits =>
          let abiBytes := max 1 (abiBits / 8)
          let prefBytes := match rest with
            | prefStr :: _ => match parseNatStr prefStr with
              | some pb => max 1 (pb / 8)
              | none => abiBytes
            | [] => abiBytes
          { dl with intAligns := (w, abiBytes) :: dl.intAligns,
                    intPrefAligns := (w, prefBytes) :: dl.intPrefAligns }
        | _, _ => dl
      | _ => dl
    else if part.startsWith "P" then
      match parseNatStr (part.drop 1).toString with
      | some n => { dl with programAddrSpace := n }
      | none => dl
    else if part.startsWith "A" then
      match parseNatStr (part.drop 1).toString with
      | some n => { dl with allocaAddrSpace := n }
      | none => dl
    else if part.startsWith "G" then
      match parseNatStr (part.drop 1).toString with
      | some n => { dl with globalsAddrSpace := n }
      | none => dl
    else dl

/-! ### Parser state and token primitives -/

/-- Source location of one parsed instruction / terminator: its token range and 0-based line. -/
structure SrcEntry where
  iid      : InstructionId
  startTok : Nat
  endTok   : Nat
  line     : Nat
deriving Repr, Inhabited

/-- Source information for one function definition (used by printers needing the exact source). -/
structure FnSrc where
  name        : FunctionId
  /-- Token range of the parameter list (between, and excluding, the parentheses). -/
  paramsStart : Nat
  paramsEnd   : Nat
  entries     : Array SrcEntry
deriving Repr, Inhabited

/-- Parser state holding token stream, cursor, metadata tables, and void/anon counters. -/
structure PState where
  toks         : Array Tok
  pos          : Nat := 0
  nextVoid     : Nat := 0
  nextAnon     : Nat := 0
  rangeMeta    : List (String × List (Int × Int)) := []
  intMeta      : List (String × Nat) := []
  noReturnGrps : List Nat := []
  /-- Attribute groups that make a function write no memory. -/
  noWriteGrps : List Nat := []
  /-- Whether the last function attributes parsed say the function writes no memory. -/
  fnNoWrites : Bool := false
  /-- `denormal_fpenv` of attribute groups: group, general mode, `float:` mode. -/
  denormGrps   : List (Nat × Option DenormalMode × Option DenormalMode) := []
  /-- `vscale_range` of attribute groups: group, min, max. -/
  vscaleGrps   : List (Nat × Nat × Nat) := []
  /-- Whether a scalable vector type was parsed since the current function's header began: the
  function's `hasScalable`. -/
  sawScalable  : Bool := false
  /-- Named type definitions seen so far, as `(name, type, type at vscale = 1)`, used only to
  compute LLVM's recorded alignment for memory operations on scalable types. -/
  typeDefs     : List (LocalId × LlvmType × LlvmType) := []
  curSrc       : Array SrcEntry := #[]
  lines        : Array Nat := #[]
  fnSrcs       : Array FnSrc := #[]
  /-- The last floating-point type parsed: the type of an `f0x` literal that follows it (its bit
  pattern's word order depends on the type, see `decodeHexFloatForType`). -/
  lastFloatTy  : Option FloatType := none
deriving Inhabited

abbrev ParseM := StateT PState (Except String)

def peek : ParseM Tok := do
  let st ← get
  return st.toks.getD st.pos .eof

def peekAt (offset : Nat) : ParseM Tok := do
  let st ← get
  return st.toks.getD (st.pos + offset) .eof

def bump : ParseM Tok := do
  let st ← get
  let t := st.toks.getD st.pos .eof
  set { st with pos := st.pos + 1 }
  return t

def expect (tok : Tok) (ctx : String) : ParseM Unit := do
  let t ← bump
  if t == tok then return ()
  else throw s!"parse error ({ctx}): expected {repr tok}, got {repr t}"

def expectIdent (s : String) (ctx : String) : ParseM Unit := do
  let t ← bump
  if t == .ident s then return ()
  else throw s!"parse error ({ctx}): expected '{s}', got {repr t}"

def tryEat (tok : Tok) : ParseM Bool := do
  let t ← peek
  if t == tok then let _ ← bump; return true
  else return false

def tryEatIdent (s : String) : ParseM Bool := do
  let t ← peek
  if t == .ident s then let _ ← bump; return true
  else return false

def freshVoidId : ParseM InstructionId := do
  let st ← get
  set { st with nextVoid := st.nextVoid + 1 }
  return .void st.nextVoid

def freshAnonId : ParseM RawId := do
  let st ← get
  set { st with nextAnon := st.nextAnon + 1 }
  return .anonymous st.nextAnon

def parseNatTok (ctx : String) : ParseM Nat := do
  match ← bump with
  | .intLit n =>
    if n ≥ 0 then return n.toNat
    else throw s!"parse error ({ctx}): expected non-negative integer, got {n}"
  | t => throw s!"parse error ({ctx}): expected integer, got {repr t}"

def parseIntTok (ctx : String) : ParseM Int := do
  match ← bump with
  | .intLit n => return n
  | t => throw s!"parse error ({ctx}): expected integer, got {repr t}"

def parseRawLocalId (ctx : String) : ParseM RawId := do
  match ← bump with
  | .localId id => return id
  | t => throw s!"parse error ({ctx}): expected %id, got {repr t}"

def parseRawGlobalId (ctx : String) : ParseM RawId := do
  match ← bump with
  | .globalId id => return id
  | t => throw s!"parse error ({ctx}): expected @id, got {repr t}"

/-! ### Types, flags and attributes -/

/-- Parse an LLVM type (total on `fuel`). -/
def parseType : Nat → ParseM LlvmType
  | 0 => throw "parse error: recursion limit exceeded in parseType"
  | fuel + 1 => do
    let t ← bump
    match t with
    | .ident "half" => modify fun st => { st with lastFloatTy := some .half }; return .float .half
    | .ident "bfloat" => modify fun st => { st with lastFloatTy := some .bfloat }; return .float .bfloat
    | .ident "float" => modify fun st => { st with lastFloatTy := some .float }; return .float .float
    | .ident "double" => modify fun st => { st with lastFloatTy := some .double }; return .float .double
    | .ident "x86_fp80" =>
      modify fun st => { st with lastFloatTy := some .x86_fp80 }; return .float .x86_fp80
    | .ident "fp128" => modify fun st => { st with lastFloatTy := some .fp128 }; return .float .fp128
    | .ident "ppc_fp128" =>
      modify fun st => { st with lastFloatTy := some .ppc_fp128 }; return .float .ppc_fp128
    | .ident "metadata" => return .ptr 0
    | .ident "ptr" =>
      if ← tryEatIdent "addrspace" then
        expect .lparen "ptr addrspace"
        let as ← parseNatTok "ptr addrspace"
        expect .rparen "ptr addrspace"
        return .ptr as
      else
        return .ptr 0
    | .ident s =>
      if s.startsWith "i" then
        match parseNatStr (s.drop 1).toString with
        | some w => return .int w
        | none => throw s!"parse error: unknown type '{s}'"
      else if s.startsWith "b" then
        match parseNatStr (s.drop 1).toString with
        | some w => return .byte w
        | none => throw s!"parse error: unknown type '{s}'"
      else
        throw s!"parse error: unknown type '{s}'"
    | .localId id => return .named id
    | .langle =>
      -- Vector `<N x T>`, `<Nx T>`, or `<vscale x N x T>`
      let isScalable ← tryEatIdent "vscale"
      if isScalable then
        let _ ← tryEatIdent "x"
      let n ←
        match ← bump with
        | .intLit k =>
          if k ≥ 0 then
            let _ ← tryEatIdent "x"
            pure k.toNat
          else throw s!"parse error: negative vector length {k}"
        | .ident nx =>
          if nx.endsWith "x" then
            match parseNatStr (nx.dropEnd 1).toString with
            | some k => pure k
            | none => throw s!"parse error: bad vector length '{nx}'"
          else throw s!"parse error: expected vector length, got '{nx}'"
        | tok => throw s!"parse error: expected vector length, got {repr tok}"
      let elem ← parseType fuel
      expect .rangle "vector type"
      if isScalable then
        -- kept scalable: instantiated to the machine's `vscale` when it runs
        modify fun st => { st with sawScalable := true }
        return .scalableVector n elem
      return .vector n elem
    | .lbrack =>
      -- Array `[N x T]`
      let n ← parseNatTok "array length"
      expectIdent "x" "array type"
      let elem ← parseType fuel
      expect .rbrack "array type"
      return .array n elem
    | .lbrace =>
      -- Non-packed struct `{ T1, T2, ... }`
      let mut fields : List LlvmType := []
      if !(← tryEat .rbrace) then
        let mut go := true
        let mut guard := fuel
        while go && guard > 0 do
          guard := guard - 1
          let ft ← parseType fuel
          fields := ft :: fields
          if ← tryEat .comma then go := true
          else
            expect .rbrace "struct type"
            go := false
      return .struct false fields.reverse
    | .lpacked =>
      -- Packed struct `<{ T1, T2, ... }>`
      let mut fields : List LlvmType := []
      if !(← tryEat .rpacked) then
        let mut go := true
        let mut guard := fuel
        while go && guard > 0 do
          guard := guard - 1
          let ft ← parseType fuel
          fields := ft :: fields
          if ← tryEat .comma then go := true
          else
            expect .rpacked "packed struct type"
            go := false
      return .struct true fields.reverse
    | tok => throw s!"parse error: unexpected token {repr tok} in type"

def parseRetType (fuel : Nat) : ParseM LlvmRetType := do
  if ← tryEatIdent "void" then return .void
  else return .ret (← parseType fuel)

/-- Parse optional FastMathFlags (`nnan`, `ninf`, `nsz`, `arcp`, `contract`, `afn`, `reassoc`, `fast`). -/
def parseFMF : ParseM FastMathFlags := do
  let mut fmf : FastMathFlags := {}
  let mut cont := true
  let mut guard := 16
  while cont && guard > 0 do
    guard := guard - 1
    match ← peek with
    | .ident "nnan" => let _ ← bump; fmf := { fmf with nnan := true }
    | .ident "ninf" => let _ ← bump; fmf := { fmf with ninf := true }
    | .ident "nsz" => let _ ← bump; fmf := { fmf with nsz := true }
    | .ident "arcp" => let _ ← bump; fmf := { fmf with arcp := true }
    | .ident "contract" => let _ ← bump; fmf := { fmf with contract := true }
    | .ident "afn" => let _ ← bump; fmf := { fmf with afn := true }
    | .ident "reassoc" => let _ ← bump; fmf := { fmf with reassoc := true }
    | .ident "fast" => let _ ← bump; fmf := FastMathFlags.fast
    | _ => cont := false
  return fmf

/-- The tokens of a parenthesized group (consumed), without the parentheses. -/
def parenGroupToks (fuel : Nat) : ParseM (List Tok) := do
  if !(← tryEat .lparen) then return []
  let mut inner : List Tok := []
  let mut depth : Nat := 1
  let mut guard := fuel
  while depth > 0 && guard > 0 do
    guard := guard - 1
    let t ← bump
    match t with
    | .lparen => depth := depth + 1; inner := t :: inner
    | .rparen => depth := depth - 1; if depth > 0 then inner := t :: inner
    | .eof => depth := 0
    | _ => inner := t :: inner
  return inner.reverse

/-- `memory(...)` grants no write access: none of its locations is `write` or `readwrite`. -/
def memoryEffectsNoWrite (toks : List Tok) : Bool :=
  !(toks.any fun t => t == .ident "write" || t == .ident "readwrite")

/-- Skip balanced parenthesized group `(...)` if next token is `(`. -/
def skipParenGroup (fuel : Nat) : ParseM Unit := do
  if !(← tryEat .lparen) then return ()
  let mut depth : Nat := 1
  let mut guard := fuel
  while depth > 0 && guard > 0 do
    guard := guard - 1
    match ← bump with
    | .lparen => depth := depth + 1
    | .rparen => depth := depth - 1
    | .eof => depth := 0
    | _ => pure ()

/-- Parse a list of LLVM parameter/return value attributes. Unknown attributes are safely ignored. -/
def parseValueAttrs (fuel : Nat) : ParseM (List ValueAttr) := do
  let mut attrs : List ValueAttr := []
  let mut cont := true
  let mut guard := 32
  while cont && guard > 0 do
    guard := guard - 1
    match ← peek with
    | .ident "noundef" => let _ ← bump; attrs := .noundef :: attrs
    | .ident "nonnull" => let _ ← bump; attrs := .nonnull :: attrs
    | .ident "noalias" => let _ ← bump; attrs := .noalias :: attrs
    | .ident "readonly" => let _ ← bump; attrs := .readonly :: attrs
    | .ident "align" =>
      let _ ← bump
      if ← tryEat .lparen then
        let a ← parseNatTok "align(N)"
        expect .rparen "align(N)"
        attrs := .align a :: attrs
      else
        let a ← parseNatTok "align N"
        attrs := .align a :: attrs
    | .ident "dereferenceable" =>
      let _ ← bump
      expect .lparen "dereferenceable"
      let n ← parseNatTok "dereferenceable"
      expect .rparen "dereferenceable"
      attrs := .dereferenceable n :: attrs
    | .ident "dereferenceable_or_null" =>
      let _ ← bump
      expect .lparen "dereferenceable_or_null"
      let n ← parseNatTok "dereferenceable_or_null"
      expect .rparen "dereferenceable_or_null"
      attrs := .dereferenceableOrNull n :: attrs
    | .ident "range" =>
      let _ ← bump
      expect .lparen "range"
      -- LLVM syntax: `range(i32 lo, hi)` or `range(lo, hi)`
      let t0 ← peek
      match t0 with
      | .ident _ => let _ ← parseType fuel
      | _ => pure ()
      let lo ← parseIntTok "range lo"
      expect .comma "range"
      let hi ← parseIntTok "range hi"
      expect .rparen "range"
      attrs := .range lo hi :: attrs
    | .ident "byval" =>
      let _ ← bump
      expect .lparen "byval"
      let ty ← parseType fuel
      expect .rparen "byval"
      attrs := .byval ty :: attrs
    | .ident "sret" =>
      let _ ← bump
      expect .lparen "sret"
      let ty ← parseType fuel
      expect .rparen "sret"
      attrs := .sret ty :: attrs
    | .ident "nofpclass" =>
      let _ ← bump
      if ← tryEat .lparen then
        let mut mask : Nat := 0
        let mut g := 32
        while !(← tryEat .rparen) && g > 0 do
          g := g - 1
          match ← bump with
          | .ident "snan" => mask := mask ||| 1
          | .ident "qnan" => mask := mask ||| 2
          | .ident "nan" => mask := mask ||| 3
          | .ident "ninf" => mask := mask ||| 4
          | .ident "nnorm" => mask := mask ||| 8
          | .ident "nsub" => mask := mask ||| 16
          | .ident "nzero" => mask := mask ||| 32
          | .ident "pzero" => mask := mask ||| 64
          | .ident "psub" => mask := mask ||| 128
          | .ident "pnorm" => mask := mask ||| 256
          | .ident "pinf" => mask := mask ||| 512
          | .ident "inf" => mask := mask ||| 516
          | .ident "norm" => mask := mask ||| 264
          | .ident "sub" => mask := mask ||| 144
          | .ident "zero" => mask := mask ||| 96
          | .ident "all" => mask := mask ||| 1023
          | .intLit n => mask := mask ||| n.toNat
          | .eof => g := 0
          | _ => pure ()
        attrs := .nofpclass mask :: attrs
    -- Common LLVM attributes that do not change value semantics here
    | .ident "nocapture" =>
      let _ ← bump
      attrs := .noCapture :: attrs
    | .ident "captures" =>
      let _ ← bump
      if (← parenGroupToks fuel) == [.ident "none"] then attrs := .noCapture :: attrs
    | .ident "signext" | .ident "zeroext" | .ident "inreg"
    | .ident "nofree" | .ident "writeonly" | .ident "readnone" | .ident "returned"
    | .ident "immarg" | .ident "dead_on_unwind" | .ident "writable" | .ident "nest"
    | .ident "swiftself" | .ident "swifterror" | .ident "inalloca" | .ident "preallocated"
    | .ident "initializes" | .ident "noread"
    | .ident "nowrite" =>
      let _ ← bump
      skipParenGroup fuel
    | .ident "dead_on_return" =>
      let _ ← bump
      skipParenGroup fuel
      attrs := .deadOnReturn :: attrs
    | _ => cont := false
  return attrs.reverse

def parseGEPFlags : ParseM GEPFlags := do
  let mut flags : GEPFlags := {}
  let mut cont := true
  let mut guard := 8
  while cont && guard > 0 do
    guard := guard - 1
    match ← peek with
    | .ident "inbounds" => let _ ← bump; flags := { flags with inbounds := true, nusw := true }
    | .ident "nusw" => let _ ← bump; flags := { flags with nusw := true }
    | .ident "nuw" => let _ ← bump; flags := { flags with nuw := true }
    | .ident "inrange" =>
      -- `inrange(start, end)`: not modelled (as in `llubi`, which leaves it as a TODO; see
      -- difftest/BUGS.md M6): accepted, no effect
      let _ ← bump
      if ← tryEat .lparen then
        let mut g := 8
        while g > 0 do
          g := g - 1
          let t ← bump
          if t == .rparen || t == .eof then g := 0
    | _ => cont := false
  return flags

def parseICmpPred (ctx : String) : ParseM ICmpPred := do
  match ← bump with
  | .ident "eq" => return .eq
  | .ident "ne" => return .ne
  | .ident "ugt" => return .ugt
  | .ident "uge" => return .uge
  | .ident "ult" => return .ult
  | .ident "ule" => return .ule
  | .ident "sgt" => return .sgt
  | .ident "sge" => return .sge
  | .ident "slt" => return .slt
  | .ident "sle" => return .sle
  | t => throw s!"parse error ({ctx}): expected icmp predicate, got {repr t}"

def parseFCmpPred (ctx : String) : ParseM FCmpPred := do
  match ← bump with
  | .ident "false" => return .ffalse
  | .ident "oeq" => return .oeq
  | .ident "ogt" => return .ogt
  | .ident "oge" => return .oge
  | .ident "olt" => return .olt
  | .ident "ole" => return .ole
  | .ident "one" => return .one
  | .ident "ord" => return .ord
  | .ident "ueq" => return .ueq
  | .ident "ugt" => return .ugt
  | .ident "uge" => return .uge
  | .ident "ult" => return .ult
  | .ident "ule" => return .ule
  | .ident "une" => return .une
  | .ident "uno" => return .uno
  | .ident "true" => return .ftrue
  | t => throw s!"parse error ({ctx}): expected fcmp predicate, got {repr t}"

end LeanNanoLlvm.AST.Parser
