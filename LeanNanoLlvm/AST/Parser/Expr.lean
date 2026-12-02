import LeanNanoLlvm.AST.Parser.Core

/-! # LLVM IR Parser: Operands, Constants, and Metadata Attachments -/

namespace LeanNanoLlvm.AST.Parser

/-! ### Operands and constants -/

/-- Convert an LLVM 64-bit hex float literal (`0x...`) to bit representation for `ty` if needed. -/
private def decodeHexFloatForType (tag : Char) (val : Nat) : Exp :=
  if tag == 'L' then
    -- LLVM `0xL<lo64><hi64>` writes the low 64-bit word before the high 64-bit word
    let mask64 : Nat := (1 <<< 64) - 1
    let lo64 := val >>> 64
    let hi64 := val &&& mask64
    .floatBits ((hi64 <<< 64) ||| lo64)
  else if tag == 'K' then
    -- LLVM `0xK<80-bit>`: the x87 encoding itself (sign, 15-bit exponent, explicit integer bit,
    -- 63-bit fraction), which is also our `x86_fp80` representation (`FloatFormat.explicitInt`)
    .floatBits (val &&& ((1 <<< 80) - 1))
  else if tag == 'M' then
    -- LLVM `0xM<hi64><lo64>`: preserve raw 128-bit IBM double-double pair
    .floatBits val
  else
    .floatBits val

/-- Parse an LLVM operand expression / constant (total on `fuel`). -/
def parseExp : Nat → ParseM Exp
  | 0 => throw "parse error: recursion limit exceeded in parseExp"
  | fuel + 1 => do
    let t ← bump
    match t with
    | .localId id => return .identifier (.local_id id)
    | .globalId id => return .identifier (.global_id id)
    | .intLit n => return .int n
    | .hexLit 'f' val =>
      -- `f0x<bits>`: the type's bit pattern as an APInt; a `ppc_fp128` APInt holds the high
      -- double in its low word, while `.floatBits` of `ppc_fp128` is in `0xM` order (high first)
      if (← get).lastFloatTy == some .ppc_fp128 then
        let m64 : Nat := (1 <<< 64) - 1
        return .floatBits (((val &&& m64) <<< 64) ||| (val >>> 64))
      else return .floatBits val
    | .hexLit tag val => return decodeHexFloatForType tag val
    | .fltLit neg mant exp10 => return .floatDec neg mant exp10
    | .ident "true" => return .bool true
    | .ident "false" => return .bool false
    | .ident "null" => return .null
    | .ident "zeroinitializer" => return .zeroinitializer
    | .ident "undef" => return .undef
    | .ident "poison" => return .poison
    | .ident "splat" =>
      expect .lparen "splat"
      let ty ← parseType fuel
      let e ← parseExp fuel
      expect .rparen "splat"
      return .splat (ty, e)
    | .langle =>
      -- Vector constant `<ty e1, ty e2, ...>`
      let mut elems : List (LlvmType × Exp) := []
      if !(← tryEat .rangle) then
        let mut go := true
        let mut guard := fuel
        while go && guard > 0 do
          guard := guard - 1
          let ty ← parseType fuel
          let e ← parseExp fuel
          elems := (ty, e) :: elems
          if ← tryEat .comma then go := true
          else expect .rangle "vector const"; go := false
      return .vector elems.reverse
    | .lbrack =>
      -- Array constant `[ty e1, ty e2, ...]`
      let mut elems : List (LlvmType × Exp) := []
      if !(← tryEat .rbrack) then
        let mut go := true
        let mut guard := fuel
        while go && guard > 0 do
          guard := guard - 1
          let ty ← parseType fuel
          let e ← parseExp fuel
          elems := (ty, e) :: elems
          if ← tryEat .comma then go := true
          else expect .rbrack "array const"; go := false
      return .array elems.reverse
    | .lbrace =>
      -- Struct constant `{ ty e1, ty e2, ... }`
      let mut fields : List (LlvmType × Exp) := []
      if !(← tryEat .rbrace) then
        let mut go := true
        let mut guard := fuel
        while go && guard > 0 do
          guard := guard - 1
          let ty ← parseType fuel
          let e ← parseExp fuel
          fields := (ty, e) :: fields
          if ← tryEat .comma then go := true
          else expect .rbrace "struct const"; go := false
      return .struct false fields.reverse
    | .lpacked =>
      let mut fields : List (LlvmType × Exp) := []
      if !(← tryEat .rpacked) then
        let mut go := true
        let mut guard := fuel
        while go && guard > 0 do
          guard := guard - 1
          let ty ← parseType fuel
          let e ← parseExp fuel
          fields := (ty, e) :: fields
          if ← tryEat .comma then go := true
          else expect .rpacked "packed struct const"; go := false
      return .struct true fields.reverse
    | .ident "getelementptr" =>
      let flags ← parseGEPFlags
      expect .lparen "gep constexpr"
      let baseTy ← parseType fuel
      expect .comma "gep constexpr"
      let ptrTy ← parseType fuel
      let ptrExp ← parseExp fuel
      let mut idxs : List (LlvmType × Exp) := []
      let mut guard := fuel
      while (← tryEat .comma) && guard > 0 do
        guard := guard - 1
        let _ ← tryEatIdent "inrange"
        let ity ← parseType fuel
        let iexp ← parseExp fuel
        idxs := (ity, iexp) :: idxs
      expect .rparen "gep constexpr"
      return .gepConst flags baseTy (ptrTy, ptrExp) idxs.reverse
    | .ident "ptrtoint" =>
      expect .lparen "ptrtoint constexpr"
      let fromTy ← parseType fuel
      let e ← parseExp fuel
      expectIdent "to" "ptrtoint constexpr"
      let toTy ← parseType fuel
      expect .rparen "ptrtoint constexpr"
      return .convConst .ptrtoint fromTy e toTy
    | .ident "ptrtoaddr" =>
      expect .lparen "ptrtoaddr constexpr"
      let fromTy ← parseType fuel
      let e ← parseExp fuel
      expectIdent "to" "ptrtoaddr constexpr"
      let toTy ← parseType fuel
      expect .rparen "ptrtoaddr constexpr"
      return .convConst .ptrtoaddr fromTy e toTy
    | .ident "inttoptr" =>
      expect .lparen "inttoptr constexpr"
      let fromTy ← parseType fuel
      let e ← parseExp fuel
      expectIdent "to" "inttoptr constexpr"
      let toTy ← parseType fuel
      expect .rparen "inttoptr constexpr"
      return .convConst .inttoptr fromTy e toTy
    | .ident "bitcast" =>
      expect .lparen "bitcast constexpr"
      let fromTy ← parseType fuel
      let e ← parseExp fuel
      expectIdent "to" "bitcast constexpr"
      let toTy ← parseType fuel
      expect .rparen "bitcast constexpr"
      return .convConst .bitcast fromTy e toTy
    | .ident "add" =>
      let nuw ← tryEatIdent "nuw"
      let nsw ← tryEatIdent "nsw"
      let nuw2 ← tryEatIdent "nuw"
      expect .lparen "add constexpr"
      let ty ← parseType fuel
      let v1 ← parseExp fuel
      expect .comma "add constexpr"
      let _ ← parseType fuel
      let v2 ← parseExp fuel
      expect .rparen "add constexpr"
      return .binConst (.add (nuw || nuw2) nsw) ty v1 v2
    | .ident "sub" =>
      let nuw ← tryEatIdent "nuw"
      let nsw ← tryEatIdent "nsw"
      let nuw2 ← tryEatIdent "nuw"
      expect .lparen "sub constexpr"
      let ty ← parseType fuel
      let v1 ← parseExp fuel
      expect .comma "sub constexpr"
      let _ ← parseType fuel
      let v2 ← parseExp fuel
      expect .rparen "sub constexpr"
      return .binConst (.sub (nuw || nuw2) nsw) ty v1 v2
    | .ident "mul" =>
      let nuw ← tryEatIdent "nuw"; let nsw ← tryEatIdent "nsw"; let nuw2 ← tryEatIdent "nuw"
      expect .lparen "mul constexpr"
      let ty ← parseType fuel; let v1 ← parseExp fuel
      expect .comma "mul constexpr"
      let _ ← parseType fuel; let v2 ← parseExp fuel
      expect .rparen "mul constexpr"
      return .binConst (.mul (nuw || nuw2) nsw) ty v1 v2
    | .ident "shl" =>
      let nuw ← tryEatIdent "nuw"; let nsw ← tryEatIdent "nsw"; let nuw2 ← tryEatIdent "nuw"
      expect .lparen "shl constexpr"
      let ty ← parseType fuel; let v1 ← parseExp fuel
      expect .comma "shl constexpr"
      let _ ← parseType fuel; let v2 ← parseExp fuel
      expect .rparen "shl constexpr"
      return .binConst (.shl (nuw || nuw2) nsw) ty v1 v2
    | .ident "lshr" =>
      let ex ← tryEatIdent "exact"
      expect .lparen "lshr constexpr"
      let ty ← parseType fuel; let v1 ← parseExp fuel
      expect .comma "lshr constexpr"
      let _ ← parseType fuel; let v2 ← parseExp fuel
      expect .rparen "lshr constexpr"
      return .binConst (.lshr ex) ty v1 v2
    | .ident "ashr" =>
      let ex ← tryEatIdent "exact"
      expect .lparen "ashr constexpr"
      let ty ← parseType fuel; let v1 ← parseExp fuel
      expect .comma "ashr constexpr"
      let _ ← parseType fuel; let v2 ← parseExp fuel
      expect .rparen "ashr constexpr"
      return .binConst (.ashr ex) ty v1 v2
    | .ident "and" =>
      expect .lparen "and constexpr"
      let ty ← parseType fuel; let v1 ← parseExp fuel
      expect .comma "and constexpr"
      let _ ← parseType fuel; let v2 ← parseExp fuel
      expect .rparen "and constexpr"
      return .binConst .and ty v1 v2
    | .ident "or" =>
      let disj ← tryEatIdent "disjoint"
      expect .lparen "or constexpr"
      let ty ← parseType fuel; let v1 ← parseExp fuel
      expect .comma "or constexpr"
      let _ ← parseType fuel; let v2 ← parseExp fuel
      expect .rparen "or constexpr"
      return .binConst (.or disj) ty v1 v2
    | .ident "xor" =>
      expect .lparen "xor constexpr"
      let ty ← parseType fuel; let v1 ← parseExp fuel
      expect .comma "xor constexpr"
      let _ ← parseType fuel; let v2 ← parseExp fuel
      expect .rparen "xor constexpr"
      return .binConst .xor ty v1 v2
    | .ident "trunc" =>
      let _ ← tryEatIdent "nuw"; let _ ← tryEatIdent "nsw"
      expect .lparen "trunc constexpr"
      let fromTy ← parseType fuel
      let e ← parseExp fuel
      expectIdent "to" "trunc constexpr"
      let toTy ← parseType fuel
      expect .rparen "trunc constexpr"
      return .convConst (.trunc false false) fromTy e toTy
    | .ident "zext" =>
      let _ ← tryEatIdent "nneg"
      expect .lparen "zext constexpr"
      let fromTy ← parseType fuel
      let e ← parseExp fuel
      expectIdent "to" "zext constexpr"
      let toTy ← parseType fuel
      expect .rparen "zext constexpr"
      return .convConst (.zext false) fromTy e toTy
    | .ident "sext" =>
      expect .lparen "sext constexpr"
      let fromTy ← parseType fuel
      let e ← parseExp fuel
      expectIdent "to" "sext constexpr"
      let toTy ← parseType fuel
      expect .rparen "sext constexpr"
      return .convConst .sext fromTy e toTy
    | .ident "addrspacecast" =>
      expect .lparen "addrspacecast constexpr"
      let fromTy ← parseType fuel
      let e ← parseExp fuel
      expectIdent "to" "addrspacecast constexpr"
      let toTy ← parseType fuel
      expect .rparen "addrspacecast constexpr"
      return .convConst .addrspacecast fromTy e toTy
    | .ident "blockaddress" =>
      expect .lparen "blockaddress"
      let fn ← parseRawGlobalId "blockaddress fn"
      expect .comma "blockaddress"
      let blk ← parseRawLocalId "blockaddress blk"
      expect .rparen "blockaddress"
      return .blockAddress fn blk
    | .ident "insertelement" =>
      expect .lparen "insertelement constexpr"
      let vecTy ← parseType fuel
      let vecE ← parseExp fuel
      expect .comma "insertelement constexpr"
      let elemTy ← parseType fuel
      let elemE ← parseExp fuel
      expect .comma "insertelement constexpr"
      let idxTy ← parseType fuel
      let idxE ← parseExp fuel
      expect .rparen "insertelement constexpr"
      return .insertElemConst vecTy vecE elemTy elemE idxTy idxE
    | .ident "extractelement" =>
      expect .lparen "extractelement constexpr"
      let vecTy ← parseType fuel
      let vecE ← parseExp fuel
      expect .comma "extractelement constexpr"
      let idxTy ← parseType fuel
      let idxE ← parseExp fuel
      expect .rparen "extractelement constexpr"
      return .extractElemConst vecTy vecE idxTy idxE
    | .ident "shufflevector" =>
      expect .lparen "shufflevector constexpr"
      let vecTy ← parseType fuel
      let v1 ← parseExp fuel
      expect .comma "shufflevector constexpr"
      let _ ← parseType fuel
      let v2 ← parseExp fuel
      expect .comma "shufflevector constexpr"
      let maskTy ← parseType fuel
      let maskExp ← parseExp fuel
      expect .rparen "shufflevector constexpr"
      -- a scalable mask is stored for the known minimum (instantiation repeats it)
      let maskLen := match maskTy with | .vector n _ | .scalableVector n _ => n | _ => 1
      let mask : List (Option Nat) := match maskExp with
        | .vector es => es.map fun (_, e) => match e with | .int k => some k.toNat | _ => none
        | .zeroinitializer => List.replicate maskLen (some 0)
        | .poison | .undef => List.replicate maskLen none
        | .splat (_, .int k) => List.replicate maskLen (some k.toNat)
        | .splat _ => List.replicate maskLen none
        | _ => []
      return .shuffleVecConst vecTy v1 v2 mask
    | .ident "asm" =>
      -- Inline asm callee: `asm [sideeffect|alignstack|inteldialect|unwind]* "asm", "constraints"`
      let mut gAsm := 8
      while gAsm > 0 do
        gAsm := gAsm - 1
        match ← peek with
        | .ident "sideeffect" | .ident "alignstack" | .ident "inteldialect" | .ident "unwind" =>
          let _ ← bump
        | _ => gAsm := 0
      let _ ← bump -- asm string
      expect .comma "inline asm"
      let _ ← bump -- constraints string
      return .identifier (.global_id (.name "llvm.inlineasm.noop"))
    | .metaId _ =>
      -- Metadata operand like `!0` (used in e.g. `llvm.experimental.noalias.scope.decl(metadata !0)`)
      return .null
    | .bang =>
      -- A metadata string `!"round.tonearest"` (operands of constrained FP intrinsics)
      match ← peek with
      | .strLit str =>
        let _ ← bump
        return (metadataStringExp? str).getD .null
      | _ => pure ()
      -- Inline metadata node `!{...}`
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
      return .null
    | .ident "c" =>
      match ← bump with
      | .strLit s =>
        -- Decode LLVM `c"..."` byte string with `\XX` hex escapes into `[N x i8]` array
        let rec decodeBytes : List Char → List (LlvmType × Exp)
          | [] => []
          | '\\' :: h1 :: h2 :: rest =>
            if isHexDigit h1 && isHexDigit h2 then
              (.i8, .int (Int.ofNat (hexVal h1 * 16 + hexVal h2))) :: decodeBytes rest
            else
              (.i8, .int (Int.ofNat '\\'.toNat)) :: decodeBytes (h1 :: h2 :: rest)
          | ch :: rest =>
            (.i8, .int (Int.ofNat ch.toNat)) :: decodeBytes rest
        return .array (decodeBytes s.toList)
      | tok => throw s!"parse error: expected string after 'c', got {repr tok}"
    | .ident s =>
      -- Handle `u0x...` / `s0x...` hex integer literals
      if s.startsWith "u0x" || s.startsWith "s0x" then
        let hexChars := (s.drop 3).toString.toList
        return .int (Int.ofNat (parseHexNat hexChars))
      -- Handle special float literals: `[+|-](inf|qnan|snan|nan)` with optional `(0x...)` payload
      else
        let (neg, body) :=
          if s.startsWith "-" then (true, (s.drop 1).toString)
          else if s.startsWith "+" then (false, (s.drop 1).toString)
          else (false, s)
        if body == "inf" then
          return .floatSpecial neg true false 0
        else if body == "qnan" || body == "nan" || body == "snan" then
          let quiet := body != "snan"
          let payload ←
            if ← tryEat .lparen then
              let p ← match ← bump with
                | .hexLit _ v => pure v
                | .intLit n => pure n.toNat
                | _ => pure 0
              expect .rparen "nan payload"
              pure p
            else pure 0
          return .floatSpecial neg false quiet payload
        else
          throw s!"parse error: unexpected token {repr (Tok.ident s)} in expression"
    | tok => throw s!"parse error: unexpected token {repr tok} in expression"

def parseWrapFlags : ParseM (Bool × Bool) := do
  let mut nuw := false
  let mut nsw := false
  for _ in [0, 1] do
    if ← tryEatIdent "nuw" then nuw := true
    else if ← tryEatIdent "nsw" then nsw := true
  return (nuw, nsw)

/-! ### Metadata attachments -/

/-- Skip trailing metadata attachments like `, !dbg !12`, `, !tbaa !3`. -/
def skipTrailingMetadata (fuel : Nat) : ParseM Unit := do
  let mut guard := 16
  while guard > 0 do
    guard := guard - 1
    match (← peek), (← peekAt 1) with
    | .comma, .metaId _ =>
      let _ ← bump -- `,`
      let _ ← bump -- `!tag`
      match ← peek with
      | .metaId _ => let _ ← bump
      | .bang =>
        let _ ← bump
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
      | _ => pure ()
    | _, _ => guard := 0

/-- Parse the payload of a single `, !tag <payload>` metadata attachment into an optional `ValueAttr`. -/
def parseSingleMetaAttr (fuel : Nat) (tag : String) : ParseM (Option ValueAttr) := do
  let skipBraceGroup : ParseM Unit := do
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
  match tag with
  | "noundef" =>
    match ← peek with
    | .metaId _ => let _ ← bump
    | .bang => let _ ← bump; skipBraceGroup
    | _ => pure ()
    return some .noundef
  | "nonnull" =>
    match ← peek with
    | .metaId _ => let _ ← bump
    | .bang => let _ ← bump; skipBraceGroup
    | _ => pure ()
    return some .nonnull
  | "dereferenceable" | "dereferenceable_or_null" | "align" | "nofpclass" =>
    let n? ← match ← peek with
      | .metaId nodeId =>
        let _ ← bump
        let st ← get
        pure ((st.intMeta.find? (fun p => p.1 == nodeId)).map Prod.snd)
      | .bang =>
        let _ ← bump
        if ← tryEat .lbrace then
          let _ ← parseType fuel
          let n ← parseNatTok "meta int"
          let _ ← tryEat .rbrace
          pure (some n)
        else pure none
      | _ => pure none
    match n? with
    | some n =>
      if tag == "dereferenceable" then return some (.dereferenceable n)
      else if tag == "dereferenceable_or_null" then return some (.dereferenceableOrNull n)
      else if tag == "nofpclass" then return some (.nofpclass n)
      else return some (.align n)
    | none => return none
  | "range" =>
    match ← peek with
    | .lparen =>
      let _ ← bump
      let lo ← parseIntTok "!range lo"
      expect .comma "!range"
      let hi ← parseIntTok "!range hi"
      expect .rparen "!range"
      return some (.range lo hi)
    | .metaId nodeId =>
      let _ ← bump
      let st ← get
      match st.rangeMeta.find? (fun p => p.1 == nodeId) with
      | some (_, [(lo, hi)]) => return some (.range lo hi)
      | some (_, ps@(_ :: _)) => return some (.rangeList ps)
      | _ => return none
    | .bang =>
      let _ ← bump
      if ← tryEat .lbrace then
        let mut pairs : List (Int × Int) := []
        let mut gR := 64
        while !(← tryEat .rbrace) && gR > 0 do
          gR := gR - 1
          let _ ← parseType fuel
          let lo ← parseIntTok "!range lo"
          expect .comma "!range"
          let _ ← parseType fuel
          let hi ← parseIntTok "!range hi"
          pairs := (lo, hi) :: pairs
          let _ ← tryEat .comma
        match pairs.reverse with
        | [(lo, hi)] => return some (.range lo hi)
        | ps => return some (.rangeList ps)
      else return none
    | _ => return none
  | _ =>
    match ← peek with
    | .metaId _ => let _ ← bump
    | .bang => let _ ← bump; skipBraceGroup
    | _ => pure ()
    return none

/-- Parse all trailing `, !tag <payload>` metadata attachments into `List ValueAttr`. -/
def parseTrailingValueAttrs (fuel : Nat) : ParseM (List ValueAttr) := do
  let mut md : List ValueAttr := []
  let mut guard := 16
  while guard > 0 do
    guard := guard - 1
    match (← peek), (← peekAt 1) with
    | .comma, .metaId tag =>
      let _ ← bump -- `,`
      let _ ← bump -- `!tag`
      if let some attr ← parseSingleMetaAttr fuel tag then
        md := attr :: md
    | _, _ => guard := 0
  return md.reverse

end LeanNanoLlvm.AST.Parser
