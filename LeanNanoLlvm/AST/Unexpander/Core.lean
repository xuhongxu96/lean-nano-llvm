import LeanNanoLlvm.AST.AST
import LeanNanoLlvm.AST.Syntax

/-! # AST Unexpander Core: Syntax Extraction and Flag/Attribute Helpers -/

namespace LeanNanoLlvm.AST

open Lean PrettyPrinter PrettyPrinter.Delaborator SubExpr
open scoped LeanNanoLlvm.AST.Syntax

/-! ### Unexpander Extraction Helpers -/

def asRawId? (stx : Syntax) : Option (TSyntax `nanollvm_rawid) :=
  match stx with
  | `([llvm-rawid| $id:nanollvm_rawid]) => some id
  | _ => none

def asIdentifier? (stx : Syntax) : Option (TSyntax `nanollvm_identifier) :=
  match stx with
  | `([llvm-identifier| $id:nanollvm_identifier]) => some id
  | _ => none

def asInstructionId? (stx : Syntax) : Option (TSyntax `nanollvm_instruction_id) :=
  match stx with
  | `([llvm-instruction-id| $id:nanollvm_instruction_id]) => some id
  | _ => none

def asType? (stx : Syntax) : Option (TSyntax `nanollvm_type) :=
  match stx with
  | `([llvm-type| $ty:nanollvm_type]) => some ty
  | _ => none

def asExp? (stx : Syntax) : Option (TSyntax `nanollvm_exp) :=
  match stx with
  | `([llvm-exp| $e:nanollvm_exp]) => some e
  | _ => none

def asIntBinOp? (stx : Syntax) : Option (TSyntax `nanollvm_int_bin_op) :=
  match stx with
  | `([llvm-int-bin-op| $op:nanollvm_int_bin_op]) => some op
  | _ => none

def asConversionOp? (stx : Syntax) : Option (TSyntax `nanollvm_conversion_op) :=
  match stx with
  | `([llvm-conversion-op| $op:nanollvm_conversion_op]) => some op
  | _ => none

def asInstruction? (stx : Syntax) : Option (TSyntax `nanollvm_instruction) :=
  match stx with
  | `([llvm-instruction| $instr:nanollvm_instruction]) => some instr
  | _ => none

def asTerminator? (stx : Syntax) : Option (TSyntax `nanollvm_terminator) :=
  match stx with
  | `([llvm-terminator| $term:nanollvm_terminator]) => some term
  | _ => none

def asDeclaration? (stx : Syntax) : Option (TSyntax `nanollvm_declaration) :=
  match stx with
  | `([llvm-declaration| $decl:nanollvm_declaration]) => some decl
  | _ => none

def asDefinition? (stx : Syntax) : Option (TSyntax `nanollvm_definition) :=
  match stx with
  | `([llvm-definition| $defn:nanollvm_definition]) => some defn
  | _ => none

def asGlobal? (stx : Syntax) : Option (TSyntax `nanollvm_global) :=
  match stx with
  | `([llvm-global| $gv:nanollvm_global]) => some gv
  | _ => none

def asBlock? (stx : Syntax) : Option (TSyntax `nanollvm_block) :=
  match stx with
  | `([llvm-block| $blk:nanollvm_block]) => some blk
  | _ => none

def asEntity? (stx : Syntax) : Option (TSyntax `nanollvm_entity) :=
  match stx with
  | `([llvm-entity| $entity:nanollvm_entity]) => some entity
  | _ => none

def asCodeline (stx : Syntax) : UnexpandM (TSyntax `nanollvm_codeline) := do
  match stx with
  | `(nanollvm_codeline| %$id:nanollvm_rawid = $instr:nanollvm_instruction) =>
    `(nanollvm_codeline| %$id:nanollvm_rawid = $instr:nanollvm_instruction)
  | `(nanollvm_codeline| $instr:nanollvm_instruction) =>
    `(nanollvm_codeline| $instr:nanollvm_instruction)
  | _ => throw ()

def asCode? (stx : Syntax) : Option (TSyntax `nanollvm_code) :=
  match stx with
  | `([llvm-code| $code:nanollvm_code]) => some ⟨code⟩
  | _ => none

def stripParens (stx : Syntax) : Syntax :=
  match stx with
  | `(($x)) => x.raw
  | _ => stx

def asBool? (stx : Syntax) : Option Bool :=
  match stripParens stx with
  | `($id:ident) =>
    match id.getId.eraseMacroScopes with
    | `true | ``Bool.true => some true
    | `false | ``Bool.false => some false
    | _ => none
  | _ => none

def asStr? (stx : Syntax) : Option String :=
  match stripParens stx with
  | `($s:str) => some s.getString
  | _ => none

def asTypedExp? (stx : Syntax) : UnexpandM (TSyntax `nanollvm_typed_exp) := do
  match stripParens stx with
  | `(($ty, $e)) | `(⟨$ty, $e⟩) =>
    match asType? ty, asExp? e with
    | some ty, some e => `(nanollvm_typed_exp| $ty:nanollvm_type $e:nanollvm_exp)
    | _, _ => throw ()
  | _ => throw ()

def asSignedIntVal? (stx : Syntax) : Option Int :=
  match stripParens stx with
  | `(Int.ofNat $n:num) | `($n:num) => some (n.getNat : Int)
  | `(-$n:num) => some (-(n.getNat : Int))
  | `(Int.negSucc $n:num) => some (-(n.getNat + 1 : Int))
  | _ => none

def asSignedInt? (stx : Syntax) : UnexpandM (TSyntax `nanollvm_signed_int) := do
  match asSignedIntVal? stx with
  | some v =>
    if v ≥ 0 then
      let k := Syntax.mkNumLit (toString v.toNat)
      `(nanollvm_signed_int| $k:num)
    else
      let k := Syntax.mkNumLit (toString (-v).toNat)
      `(nanollvm_signed_int| -$k:num)
  | none => throw ()

/-- Extract `(fieldName, fieldValue)` pairs from a Lean `Term.structInst` (`{ a := v, ... }` or `{ }`). -/
def extractStructFields? (stx : Syntax) : Option (Array (Name × Syntax)) := do
  let s := stripParens stx
  if s.getKind != ``Lean.Parser.Term.structInst then
    none
  let fieldsNode := s[2]
  if fieldsNode.getKind != ``Lean.Parser.Term.structInstFields then
    none
  let mut out : Array (Name × Syntax) := #[]
  for f in fieldsNode[0].getSepArgs do
    if f.getKind != ``Lean.Parser.Term.structInstField then
      none
    let lval := f[0]
    if lval.getKind != ``Lean.Parser.Term.structInstLVal then
      none
    let nm := lval[0].getId.eraseMacroScopes
    let defNode := f[1][2]
    if defNode.getKind != ``Lean.Parser.Term.structInstFieldDef then
      none
    let val := defNode[2]
    out := out.push (nm, val)
  some out

def fmfArrayFromBools (bNnan bNinf bNsz bArcp bContract bAfn bReassoc : Bool) :
    UnexpandM (Array (TSyntax `nanollvm_fmf_flag)) := do
  if bNnan && bNinf && bNsz && bArcp && bContract && bAfn && bReassoc then
    return #[← `(nanollvm_fmf_flag| fast)]
  let mut out : Array (TSyntax `nanollvm_fmf_flag) := #[]
  if bNnan     then out := out.push (← `(nanollvm_fmf_flag| nnan))
  if bNinf     then out := out.push (← `(nanollvm_fmf_flag| ninf))
  if bNsz      then out := out.push (← `(nanollvm_fmf_flag| nsz))
  if bArcp     then out := out.push (← `(nanollvm_fmf_flag| arcp))
  if bContract then out := out.push (← `(nanollvm_fmf_flag| contract))
  if bAfn      then out := out.push (← `(nanollvm_fmf_flag| afn))
  if bReassoc  then out := out.push (← `(nanollvm_fmf_flag| reassoc))
  pure out

def unexpandFMFFlags (stx : Syntax) : UnexpandM (Array (TSyntax `nanollvm_fmf_flag)) := do
  let s := stripParens stx
  match s with
  | `($id:ident) =>
    match id.getId.eraseMacroScopes with
    | ``FastMathFlags.none | `FastMathFlags.none => return #[]
    | ``FastMathFlags.fast | `FastMathFlags.fast => return #[← `(nanollvm_fmf_flag| fast)]
    | _ => throw ()
  | `($f:ident $b1 $b2 $b3 $b4 $b5 $b6 $b7) =>
    match f.getId.eraseMacroScopes, asBool? b1, asBool? b2, asBool? b3, asBool? b4, asBool? b5, asBool? b6, asBool? b7 with
    | ``FastMathFlags.mk, some b1, some b2, some b3, some b4, some b5, some b6, some b7
    | `FastMathFlags.mk, some b1, some b2, some b3, some b4, some b5, some b6, some b7 =>
      fmfArrayFromBools b1 b2 b3 b4 b5 b6 b7
    | _, _, _, _, _, _, _, _ => throw ()
  | _ =>
    match extractStructFields? s with
    | some fields =>
      let mut bNnan := false
      let mut bNinf := false
      let mut bNsz := false
      let mut bArcp := false
      let mut bContract := false
      let mut bAfn := false
      let mut bReassoc := false
      for (nm, val) in fields do
        match asBool? val with
        | none => throw ()
        | some b =>
          match nm with
          | `nnan => bNnan := b
          | `ninf => bNinf := b
          | `nsz => bNsz := b
          | `arcp => bArcp := b
          | `contract => bContract := b
          | `afn => bAfn := b
          | `reassoc => bReassoc := b
          | _ => throw ()
      fmfArrayFromBools bNnan bNinf bNsz bArcp bContract bAfn bReassoc
    | none => throw ()

def gepArrayFromBools (hasInbounds hasNusw hasNuw : Bool) :
    UnexpandM (Array (TSyntax `nanollvm_gep_flag)) := do
  let mut out : Array (TSyntax `nanollvm_gep_flag) := #[]
  if hasInbounds then out := out.push (← `(nanollvm_gep_flag| inbounds))
  else if hasNusw then out := out.push (← `(nanollvm_gep_flag| nusw))
  if hasNuw then out := out.push (← `(nanollvm_gep_flag| nuw))
  pure out

def unexpandGEPFlags (stx : Syntax) : UnexpandM (Array (TSyntax `nanollvm_gep_flag)) := do
  let s := stripParens stx
  match s with
  | `($id:ident) =>
    match id.getId.eraseMacroScopes with
    | ``GEPFlags.none | `GEPFlags.none => return #[]
    | ``GEPFlags.mkInbounds | `GEPFlags.mkInbounds => return #[← `(nanollvm_gep_flag| inbounds)]
    | _ => throw ()
  | `($f:ident $b1 $b2 $b3) =>
    match f.getId.eraseMacroScopes, asBool? b1, asBool? b2, asBool? b3 with
    | ``GEPFlags.mk, some b1, some b2, some b3
    | `GEPFlags.mk, some b1, some b2, some b3 => gepArrayFromBools b1 b2 b3
    | _, _, _, _ => throw ()
  | _ =>
    match extractStructFields? s with
    | some fields =>
      let mut hasInbounds := false
      let mut hasNusw := false
      let mut hasNuw := false
      for (nm, val) in fields do
        match asBool? val with
        | none => throw ()
        | some b =>
          match nm with
          | `inbounds => hasInbounds := b
          | `nusw => hasNusw := b
          | `nuw => hasNuw := b
          | _ => throw ()
      gepArrayFromBools hasInbounds hasNusw hasNuw
    | none => throw ()

/-- A call's recorded function type, if it must be written (`call i32 (ptr, ...) @f(...)`): only
when it is variadic, since otherwise it is the type `[llvm-instruction| call ...]` infers from
the arguments. -/
def explicitCallType? (fnTy : Syntax) : Option (TSyntax `nanollvm_type) :=
  match stripParens fnTy with
  | `(some $t) | `(Option.some $t) =>
    match asType? (stripParens t) with
    | some ty =>
      match ty with
      | `(nanollvm_type| $_r:nanollvm_type ( $ps:nanollvm_fn_param,* )) =>
        if ps.getElems.any (fun p => match p with | `(nanollvm_fn_param| ...) => true | _ => false)
        then some ty else none
      | _ => none
    | none => none
  | _ => none

def unexpandCallSiteInfo (stx : Syntax) :
    UnexpandM (Bool × String × Option (TSyntax `nanollvm_type)) := do
  let s := stripParens stx
  match s with
  | `($id:ident) =>
    match id.getId.eraseMacroScopes with
    | ``CallSiteInfo.default | `CallSiteInfo.default => return (false, "", none)
    | _ => throw ()
  | `($f:ident $tl $ccVal $va $nw) =>
    match f.getId.eraseMacroScopes, asBool? tl, asStr? ccVal, asBool? nw with
    | ``CallSiteInfo.mk, some tl, some ccStr, some false
    | `CallSiteInfo.mk, some tl, some ccStr, some false => return (tl, ccStr, explicitCallType? va)
    | _, _, _, _ => throw ()
  | `($f:ident $tl $ccVal $va) =>
    match f.getId.eraseMacroScopes, asBool? tl, asStr? ccVal with
    | ``CallSiteInfo.mk, some tl, some ccStr
    | `CallSiteInfo.mk, some tl, some ccStr => return (tl, ccStr, explicitCallType? va)
    | _, _, _ => throw ()
  | `($f:ident $tl $ccVal) =>
    match f.getId.eraseMacroScopes, asBool? tl, asStr? ccVal with
    | ``CallSiteInfo.mk, some tl, some ccStr
    | `CallSiteInfo.mk, some tl, some ccStr => return (tl, ccStr, none)
    | _, _, _ => throw ()
  | _ =>
    match extractStructFields? s with
    | some fields =>
      let mut isTail := false
      let mut ccStr := ""
      let mut explicitTy : Option (TSyntax `nanollvm_type) := none
      for (nm, val) in fields do
        match nm with
        | `isTail =>
          match asBool? val with
          | some b => isTail := b
          | none => throw ()
        | `callingConv =>
          match asStr? val with
          | some str => ccStr := str
          | none => throw ()
        | `fnTy? => explicitTy := explicitCallType? val
        | _ => throw ()
      pure (isTail, ccStr, explicitTy)
    | none => throw ()

def unexpandDenormalModeKind (stx : Syntax) : UnexpandM (TSyntax `ident) := do
  match stripParens stx with
  | `($id:ident) =>
    match id.getId.eraseMacroScopes with
    | ``DenormalModeKind.ieee | `DenormalModeKind.ieee | `ieee => pure (mkIdent `ieee)
    | ``DenormalModeKind.preserveSign | `DenormalModeKind.preserveSign | `preserveSign => pure (mkIdent `preservesign)
    | ``DenormalModeKind.positiveZero | `DenormalModeKind.positiveZero | `positiveZero => pure (mkIdent `positivezero)
    | _ => throw ()
  | _ => throw ()

def unexpandDenormalMode (stx : Syntax) : UnexpandM (TSyntax `nanollvm_fn_attr) := do
  let s := stripParens stx
  match s with
  | `($f:ident $inK $outK) =>
    match f.getId.eraseMacroScopes with
    | ``DenormalMode.mk | `DenormalMode.mk =>
      let inId ← unexpandDenormalModeKind inK
      let outId ← unexpandDenormalModeKind outK
      `(nanollvm_fn_attr| denormal_fpenv($outId:ident | $inId:ident))
    | _ => throw ()
  | _ =>
    match extractStructFields? s with
    | some fields =>
      let mut inId := mkIdent `ieee
      let mut outId := mkIdent `ieee
      for (nm, val) in fields do
        match nm with
        | `input => inId ← unexpandDenormalModeKind val
        | `output => outId ← unexpandDenormalModeKind val
        | _ => throw ()
      `(nanollvm_fn_attr| denormal_fpenv($outId:ident | $inId:ident))
    | none => throw ()

def unexpandValueAttr (stx : Syntax) : UnexpandM (TSyntax `nanollvm_value_attr) := do
  match stripParens stx with
  | `($id:ident) =>
    match id.getId.eraseMacroScopes with
    | ``ValueAttr.noundef | `ValueAttr.noundef | `noundef => `(nanollvm_value_attr| noundef)
    | ``ValueAttr.nonnull | `ValueAttr.nonnull | `nonnull => `(nanollvm_value_attr| nonnull)
    | ``ValueAttr.noalias | `ValueAttr.noalias | `noalias => `(nanollvm_value_attr| noalias)
    | ``ValueAttr.readonly | `ValueAttr.readonly | `readonly => `(nanollvm_value_attr| readonly)
    | _ => throw ()
  | `($f:ident $n:num) =>
    match f.getId.eraseMacroScopes with
    | ``ValueAttr.align | `ValueAttr.align | `align => `(nanollvm_value_attr| align $n:num)
    | ``ValueAttr.dereferenceable | `ValueAttr.dereferenceable | `dereferenceable =>
      `(nanollvm_value_attr| dereferenceable($n:num))
    | ``ValueAttr.dereferenceableOrNull | `ValueAttr.dereferenceableOrNull | `dereferenceableOrNull =>
      `(nanollvm_value_attr| dereferenceable_or_null($n:num))
    | ``ValueAttr.nofpclass | `ValueAttr.nofpclass | `nofpclass =>
      `(nanollvm_value_attr| nofpclass($n:num))
    | _ => throw ()
  | `($f:ident $lo $hi) =>
    match f.getId.eraseMacroScopes with
    | ``ValueAttr.range | `ValueAttr.range | `range =>
      let loS ← asSignedInt? lo
      let hiS ← asSignedInt? hi
      `(nanollvm_value_attr| range($loS:nanollvm_signed_int, $hiS:nanollvm_signed_int))
    | _ => throw ()
  | `($f:ident [$pairs,*]) =>
    match f.getId.eraseMacroScopes with
    | ``ValueAttr.rangeList | `ValueAttr.rangeList | `rangeList =>
      let pairArr ← pairs.getElems.mapM fun p =>
        match stripParens p with
        | `(($lo, $hi)) | `(⟨$lo, $hi⟩) => do
          let loS ← asSignedInt? lo
          let hiS ← asSignedInt? hi
          `(nanollvm_range_pair| $loS:nanollvm_signed_int, $hiS:nanollvm_signed_int)
        | _ => throw ()
      let pairSep : Syntax.TSepArray `nanollvm_range_pair "," := pairArr
      `(nanollvm_value_attr| range_list($pairSep,*))
    | _ => throw ()
  | `($f:ident $ty) =>
    match f.getId.eraseMacroScopes, asType? (stripParens ty) with
    | ``ValueAttr.byval, some ty | `ValueAttr.byval, some ty | `byval, some ty =>
      `(nanollvm_value_attr| byval($ty:nanollvm_type))
    | ``ValueAttr.sret, some ty | `ValueAttr.sret, some ty | `sret, some ty =>
      `(nanollvm_value_attr| sret($ty:nanollvm_type))
    | _, _ => throw ()
  | _ => throw ()

def unexpandValueAttrList (stx : Syntax) : UnexpandM (Array (TSyntax `nanollvm_value_attr)) := do
  match stripParens stx with
  | `([]) => pure #[]
  | `([$attrs,*]) => attrs.getElems.mapM unexpandValueAttr
  | _ => throw ()

def unexpandICmpPred (stx : Syntax) : UnexpandM (TSyntax `ident) := do
  match stripParens stx with
  | `($id:ident) =>
    let nm? := match id.getId.eraseMacroScopes with
      | ``ICmpPred.eq  | `ICmpPred.eq  | `eq  => some `eq
      | ``ICmpPred.ne  | `ICmpPred.ne  | `ne  => some `ne
      | ``ICmpPred.ugt | `ICmpPred.ugt | `ugt => some `ugt
      | ``ICmpPred.uge | `ICmpPred.uge | `uge => some `uge
      | ``ICmpPred.ult | `ICmpPred.ult | `ult => some `ult
      | ``ICmpPred.ule | `ICmpPred.ule | `ule => some `ule
      | ``ICmpPred.sgt | `ICmpPred.sgt | `sgt => some `sgt
      | ``ICmpPred.sge | `ICmpPred.sge | `sge => some `sge
      | ``ICmpPred.slt | `ICmpPred.slt | `slt => some `slt
      | ``ICmpPred.sle | `ICmpPred.sle | `sle => some `sle
      | _ => none
    match nm? with
    | some nm => pure (mkIdent nm)
    | none => throw ()
  | _ => throw ()

def unexpandFCmpPred (stx : Syntax) : UnexpandM (TSyntax `ident) := do
  match stripParens stx with
  | `($id:ident) =>
    let nm? := match id.getId.eraseMacroScopes with
      | ``FCmpPred.ffalse | `FCmpPred.ffalse | `ffalse => some `false
      | ``FCmpPred.oeq    | `FCmpPred.oeq    | `oeq    => some `oeq
      | ``FCmpPred.ogt    | `FCmpPred.ogt    | `ogt    => some `ogt
      | ``FCmpPred.oge    | `FCmpPred.oge    | `oge    => some `oge
      | ``FCmpPred.olt    | `FCmpPred.olt    | `olt    => some `olt
      | ``FCmpPred.ole    | `FCmpPred.ole    | `ole    => some `ole
      | ``FCmpPred.one    | `FCmpPred.one    | `one    => some `one
      | ``FCmpPred.ord    | `FCmpPred.ord    | `ord    => some `ord
      | ``FCmpPred.ueq    | `FCmpPred.ueq    | `ueq    => some `ueq
      | ``FCmpPred.ugt    | `FCmpPred.ugt    | `ugt    => some `ugt
      | ``FCmpPred.uge    | `FCmpPred.uge    | `uge    => some `uge
      | ``FCmpPred.ult    | `FCmpPred.ult    | `ult    => some `ult
      | ``FCmpPred.ule    | `FCmpPred.ule    | `ule    => some `ule
      | ``FCmpPred.une    | `FCmpPred.une    | `une    => some `une
      | ``FCmpPred.uno    | `FCmpPred.uno    | `uno    => some `uno
      | ``FCmpPred.ftrue  | `FCmpPred.ftrue  | `ftrue  => some `true
      | _ => none
    match nm? with
    | some nm => pure (mkIdent nm)
    | none => throw ()
  | _ => throw ()

def isReservedRawIdKeyword (s : String) : Bool :=
  s ∈ [
    "type", "void", "true", "false", "null", "undef", "poison", "zeroinitializer",
    "def", "let", "in", "where", "match", "with", "do", "fun", "if", "then", "else",
    "for", "return", "import", "open", "end", "section", "namespace", "by", "have",
    "show", "from", "at", "as", "struct", "structure", "inductive", "theorem", "lemma",
    "global", "constant", "declare", "define", "align", "addrspace", "label", "to",
    "cc", "tail", "noreturn", "nobuiltin", "fast", "nnan", "ninf", "nsz", "arcp",
    "contract", "afn", "reassoc", "inbounds", "nusw", "nuw", "noundef", "nonnull",
    "noalias", "readonly", "volatile", "samesign", "exact", "disjoint", "nneg",
    "splat", "fbits", "fspecial", "blockaddress", "denormal_fpenv", "range", "range_list",
    "dereferenceable", "dereferenceable_or_null", "nofpclass", "byval", "sret"
  ]

def isSimpleRawIdIdent (s : String) : Bool :=
  match s.toList with
  | [] => false
  | c :: cs =>
    (c.isAlpha || c == '_') &&
    cs.all (fun ch => ch.isAlphanum || ch == '_') &&
    !isReservedRawIdKeyword s

end LeanNanoLlvm.AST
