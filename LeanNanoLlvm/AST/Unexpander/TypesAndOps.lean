import LeanNanoLlvm.AST.Unexpander.Core

/-! # AST Unexpander: Identifiers, Types, Operators, and Expressions -/

namespace LeanNanoLlvm.AST

open Lean PrettyPrinter PrettyPrinter.Delaborator SubExpr
open scoped LeanNanoLlvm.AST.Syntax

/-! ### Identifiers -/

@[app_unexpander RawId.name]
def unexpandRawIdName : Unexpander
  | `($_ $s:str) =>
    let str := s.getString
    if isSimpleRawIdIdent str then
      let name := mkIdent (Name.mkSimple str)
      `([llvm-rawid| $name:ident])
    else
      `([llvm-rawid| $s:str])
  | _ => throw ()

@[app_unexpander RawId.anonymous]
def unexpandRawIdAnonymous : Unexpander
  | `($_ $n:num) => `([llvm-rawid| $n:num])
  | _ => throw ()

@[app_unexpander Identifier.global_id]
def unexpandIdentifierGlobalId : Unexpander
  | `($_ $id) =>
    match asRawId? id with
    | some id => `([llvm-identifier| @ $id:nanollvm_rawid])
    | none => throw ()
  | _ => throw ()

@[app_unexpander Identifier.local_id]
def unexpandIdentifierLocalId : Unexpander
  | `($_ $id) =>
    match asRawId? id with
    | some id => `([llvm-identifier| % $id:nanollvm_rawid])
    | none => throw ()
  | _ => throw ()

@[app_unexpander InstructionId.id]
def unexpandLlvmInstructionIdId : Unexpander
  | `($_ $id) =>
    match asRawId? id with
    | some id => `([llvm-instruction-id| % $id:nanollvm_rawid])
    | none => throw ()
  | _ => throw ()

@[app_unexpander InstructionId.void]
def unexpandLlvmInstructionIdVoid : Unexpander
  | `($_ $n:num) => `([llvm-instruction-id| void ($n:num)])
  | _ => throw ()

/-! ### Types -/

@[app_unexpander LlvmRetType.void]
def unexpandLlvmRetTypeVoid : Unexpander
  | `($_) => `([llvm-type| void])

@[app_unexpander LlvmRetType.ret]
def unexpandLlvmRetTypeRet : Unexpander
  | `($_ $ty) =>
    match asType? ty with
    | some ty => `([llvm-type| $ty:nanollvm_type])
    | none => throw ()
  | _ => throw ()

@[app_unexpander LlvmType.int]
def unexpandLlvmTypeInt : Unexpander
  | `($_ $w:num) =>
    let id := mkIdent (Name.mkSimple s!"i{w.getNat}")
    `([llvm-type| $id:ident])
  | `($_ $w:term) =>
    `([llvm-type| i$($w:term)])
  | _ => throw ()

@[app_unexpander LlvmType.byte]
def unexpandLlvmTypeByte : Unexpander
  | `($_ $w:num) =>
    let id := mkIdent (Name.mkSimple s!"b{w.getNat}")
    `([llvm-type| $id:ident])
  | `($_ $w:term) =>
    `([llvm-type| b$($w:term)])
  | _ => throw ()

@[app_unexpander LlvmType.i1]
def unexpandLlvmTypeI1 : Unexpander | `($_) => let id := mkIdent `i1; `([llvm-type| $id:ident])
@[app_unexpander LlvmType.i8]
def unexpandLlvmTypeI8 : Unexpander | `($_) => let id := mkIdent `i8; `([llvm-type| $id:ident])
@[app_unexpander LlvmType.i16]
def unexpandLlvmTypeI16 : Unexpander | `($_) => let id := mkIdent `i16; `([llvm-type| $id:ident])
@[app_unexpander LlvmType.i32]
def unexpandLlvmTypeI32 : Unexpander | `($_) => let id := mkIdent `i32; `([llvm-type| $id:ident])
@[app_unexpander LlvmType.i64]
def unexpandLlvmTypeI64 : Unexpander | `($_) => let id := mkIdent `i64; `([llvm-type| $id:ident])
@[app_unexpander LlvmType.f16]
def unexpandLlvmTypeF16 : Unexpander | `($_) => let id := mkIdent `half; `([llvm-type| $id:ident])
@[app_unexpander LlvmType.bf16]
def unexpandLlvmTypeBF16 : Unexpander | `($_) => let id := mkIdent `bfloat; `([llvm-type| $id:ident])
@[app_unexpander LlvmType.f32]
def unexpandLlvmTypeF32 : Unexpander | `($_) => let id := mkIdent `float; `([llvm-type| $id:ident])
@[app_unexpander LlvmType.f64]
def unexpandLlvmTypeF64 : Unexpander | `($_) => let id := mkIdent `double; `([llvm-type| $id:ident])
@[app_unexpander LlvmType.f128]
def unexpandLlvmTypeF128 : Unexpander | `($_) => let id := mkIdent `fp128; `([llvm-type| $id:ident])

@[app_unexpander LlvmType.float]
def unexpandLlvmTypeFloat : Unexpander
  | `($_ $ft:ident) =>
    let name? := match ft.getId.eraseMacroScopes with
      | ``FloatType.half      | `FloatType.half      | `half      => some `half
      | ``FloatType.bfloat    | `FloatType.bfloat    | `bfloat    => some `bfloat
      | ``FloatType.float     | `FloatType.float     | `float     => some `float
      | ``FloatType.double    | `FloatType.double    | `double    => some `double
      | ``FloatType.x86_fp80  | `FloatType.x86_fp80  | `x86_fp80  => some `x86_fp80
      | ``FloatType.fp128     | `FloatType.fp128     | `fp128     => some `fp128
      | ``FloatType.ppc_fp128 | `FloatType.ppc_fp128 | `ppc_fp128 => some `ppc_fp128
      | _ => none
    match name? with
    | some nm =>
      let id := mkIdent nm
      `([llvm-type| $id:ident])
    | none => throw ()
  | _ => throw ()

@[app_unexpander LlvmType.ptr]
def unexpandLlvmTypePtr : Unexpander
  | `($_ 0) =>
    let id := mkIdent `ptr
    `([llvm-type| $id:ident])
  | `($_ $n:num) =>
    let id := mkIdent `ptr
    `([llvm-type| $id:ident addrspace($n:num)])
  | `($_) =>
    let id := mkIdent `ptr
    `([llvm-type| $id:ident])

@[app_unexpander LlvmType.vector]
def unexpandLlvmTypeVector : Unexpander
  | `($_ $n:num $elem) =>
    match asType? elem with
    | some elem => `([llvm-type| <$n:num x $elem:nanollvm_type>])
    | none => throw ()
  | _ => throw ()

@[app_unexpander LlvmType.array]
def unexpandLlvmTypeArray : Unexpander
  | `($_ $n:num $elem) =>
    match asType? elem with
    | some elem => `([llvm-type| [$n:num x $elem:nanollvm_type]])
    | none => throw ()
  | _ => throw ()

@[app_unexpander LlvmType.struct]
def unexpandLlvmTypeStruct : Unexpander
  | `($_ $packed [$fields,*]) =>
    match asBool? packed, fields.getElems.mapM asType? with
    | some false, some fs =>
      let fs : Syntax.TSepArray `nanollvm_type "," := fs
      `([llvm-type| { $fs,* }])
    | some true, some fs =>
      let fs : Syntax.TSepArray `nanollvm_type "," := fs
      `([llvm-type| <{ $fs,* }>])
    | _, _ => throw ()
  | _ => throw ()

@[app_unexpander LlvmType.named]
def unexpandLlvmTypeNamed : Unexpander
  | `($_ $nm) =>
    match asRawId? nm with
    | some nm => `([llvm-type| %$nm:nanollvm_rawid])
    | none => throw ()
  | _ => throw ()

@[app_unexpander LlvmType.function]
def unexpandLlvmTypeFunction : Unexpander
  | `($_ $retTy [$args,*] $isVarArg) => do
    match asType? retTy, args.getElems.mapM asType?, asBool? isVarArg with
    | some retTy, some args, some isVarArg =>
      let mut ps : Array (TSyntax `nanollvm_fn_param) ← args.mapM fun t =>
        `(nanollvm_fn_param| $t:nanollvm_type)
      if isVarArg then
        ps := ps.push (← `(nanollvm_fn_param| ...))
      let psSep : Syntax.TSepArray `nanollvm_fn_param "," := ps
      `([llvm-type| $retTy:nanollvm_type($psSep,*)])
    | _, _, _ => throw ()
  | `($_ $retTy [$args,*]) => do
    match asType? retTy, args.getElems.mapM asType? with
    | some retTy, some args =>
      let ps : Array (TSyntax `nanollvm_fn_param) ← args.mapM fun t =>
        `(nanollvm_fn_param| $t:nanollvm_type)
      let psSep : Syntax.TSepArray `nanollvm_fn_param "," := ps
      `([llvm-type| $retTy:nanollvm_type($psSep,*)])
    | _, _ => throw ()
  | _ => throw ()

/-! ### Operators -/

@[app_unexpander IntBinaryOp.add]
def unexpandIntBinaryOpAdd : Unexpander
  | `($_ $a $b) =>
    match asBool? a, asBool? b with
    | some true, some true   => `([llvm-int-bin-op| add nuw nsw])
    | some true, some false  => `([llvm-int-bin-op| add nuw])
    | some false, some true  => `([llvm-int-bin-op| add nsw])
    | some false, some false => `([llvm-int-bin-op| add])
    | _, _ => throw ()
  | _ => throw ()

@[app_unexpander IntBinaryOp.sub]
def unexpandIntBinaryOpSub : Unexpander
  | `($_ $a $b) =>
    match asBool? a, asBool? b with
    | some true, some true   => `([llvm-int-bin-op| sub nuw nsw])
    | some true, some false  => `([llvm-int-bin-op| sub nuw])
    | some false, some true  => `([llvm-int-bin-op| sub nsw])
    | some false, some false => `([llvm-int-bin-op| sub])
    | _, _ => throw ()
  | _ => throw ()

@[app_unexpander IntBinaryOp.mul]
def unexpandIntBinaryOpMul : Unexpander
  | `($_ $a $b) =>
    match asBool? a, asBool? b with
    | some true, some true   => `([llvm-int-bin-op| mul nuw nsw])
    | some true, some false  => `([llvm-int-bin-op| mul nuw])
    | some false, some true  => `([llvm-int-bin-op| mul nsw])
    | some false, some false => `([llvm-int-bin-op| mul])
    | _, _ => throw ()
  | _ => throw ()

@[app_unexpander IntBinaryOp.shl]
def unexpandIntBinaryOpShl : Unexpander
  | `($_ $a $b) =>
    match asBool? a, asBool? b with
    | some true, some true   => `([llvm-int-bin-op| shl nuw nsw])
    | some true, some false  => `([llvm-int-bin-op| shl nuw])
    | some false, some true  => `([llvm-int-bin-op| shl nsw])
    | some false, some false => `([llvm-int-bin-op| shl])
    | _, _ => throw ()
  | _ => throw ()

@[app_unexpander IntBinaryOp.udiv]
def unexpandIntBinaryOpUdiv : Unexpander
  | `($_ $a) =>
    match asBool? a with
    | some true  => `([llvm-int-bin-op| udiv exact])
    | some false => `([llvm-int-bin-op| udiv])
    | none => throw ()
  | _ => throw ()

@[app_unexpander IntBinaryOp.sdiv]
def unexpandIntBinaryOpSdiv : Unexpander
  | `($_ $a) =>
    match asBool? a with
    | some true  => `([llvm-int-bin-op| sdiv exact])
    | some false => `([llvm-int-bin-op| sdiv])
    | none => throw ()
  | _ => throw ()

@[app_unexpander IntBinaryOp.lshr]
def unexpandIntBinaryOpLshr : Unexpander
  | `($_ $a) =>
    match asBool? a with
    | some true  => `([llvm-int-bin-op| lshr exact])
    | some false => `([llvm-int-bin-op| lshr])
    | none => throw ()
  | _ => throw ()

@[app_unexpander IntBinaryOp.ashr]
def unexpandIntBinaryOpAshr : Unexpander
  | `($_ $a) =>
    match asBool? a with
    | some true  => `([llvm-int-bin-op| ashr exact])
    | some false => `([llvm-int-bin-op| ashr])
    | none => throw ()
  | _ => throw ()

@[app_unexpander IntBinaryOp.urem]
def unexpandIntBinaryOpUrem : Unexpander
  | `($_) => `([llvm-int-bin-op| urem])

@[app_unexpander IntBinaryOp.srem]
def unexpandIntBinaryOpSrem : Unexpander
  | `($_) => `([llvm-int-bin-op| srem])

@[app_unexpander IntBinaryOp.and]
def unexpandIntBinaryOpAnd : Unexpander
  | `($_) => `([llvm-int-bin-op| and])

@[app_unexpander IntBinaryOp.or]
def unexpandIntBinaryOpOr : Unexpander
  | `($_ $a) =>
    match asBool? a with
    | some true  => `([llvm-int-bin-op| or disjoint])
    | some false => `([llvm-int-bin-op| or])
    | none => throw ()
  | _ => throw ()

@[app_unexpander IntBinaryOp.xor]
def unexpandIntBinaryOpXor : Unexpander
  | `($_) => `([llvm-int-bin-op| xor])

@[app_unexpander ConversionOp.trunc]
def unexpandConversionOpTrunc : Unexpander
  | `($_ $a $b) =>
    match asBool? a, asBool? b with
    | some true, some true   => `([llvm-conversion-op| trunc nuw nsw])
    | some true, some false  => `([llvm-conversion-op| trunc nuw])
    | some false, some true  => `([llvm-conversion-op| trunc nsw])
    | some false, some false => `([llvm-conversion-op| trunc])
    | _, _ => throw ()
  | _ => throw ()

@[app_unexpander ConversionOp.zext]
def unexpandConversionOpZext : Unexpander
  | `($_ $a) =>
    match asBool? a with
    | some true  => `([llvm-conversion-op| zext nneg])
    | some false => `([llvm-conversion-op| zext])
    | none => throw ()
  | _ => throw ()

@[app_unexpander ConversionOp.sext]
def unexpandConversionOpSext : Unexpander
  | `($_) => `([llvm-conversion-op| sext])

@[app_unexpander ConversionOp.fptrunc]
def unexpandConversionOpFptrunc : Unexpander
  | `($_ $fmf) => do
    let flags ← unexpandFMFFlags fmf
    `([llvm-conversion-op| fptrunc $flags:nanollvm_fmf_flag*])
  | `($_) => `([llvm-conversion-op| fptrunc])

@[app_unexpander ConversionOp.fpext]
def unexpandConversionOpFpext : Unexpander
  | `($_ $fmf) => do
    let flags ← unexpandFMFFlags fmf
    `([llvm-conversion-op| fpext $flags:nanollvm_fmf_flag*])
  | `($_) => `([llvm-conversion-op| fpext])

@[app_unexpander ConversionOp.fptoui]
def unexpandConversionOpFptoui : Unexpander
  | `($_) => `([llvm-conversion-op| fptoui])

@[app_unexpander ConversionOp.fptosi]
def unexpandConversionOpFptosi : Unexpander
  | `($_) => `([llvm-conversion-op| fptosi])

@[app_unexpander ConversionOp.uitofp]
def unexpandConversionOpUitofp : Unexpander
  | `($_ $nnegV $fmf) => do
    let flags ← unexpandFMFFlags fmf
    match asBool? nnegV with
    | some true  => `([llvm-conversion-op| uitofp nneg $flags:nanollvm_fmf_flag*])
    | some false => `([llvm-conversion-op| uitofp $flags:nanollvm_fmf_flag*])
    | none => throw ()
  | `($_) => `([llvm-conversion-op| uitofp])

@[app_unexpander ConversionOp.sitofp]
def unexpandConversionOpSitofp : Unexpander
  | `($_ $fmf) => do
    let flags ← unexpandFMFFlags fmf
    `([llvm-conversion-op| sitofp $flags:nanollvm_fmf_flag*])
  | `($_) => `([llvm-conversion-op| sitofp])

@[app_unexpander ConversionOp.ptrtoint]
def unexpandConversionOpPtrtoint : Unexpander
  | `($_) => `([llvm-conversion-op| ptrtoint])

@[app_unexpander ConversionOp.ptrtoaddr]
def unexpandConversionOpPtrtoaddr : Unexpander
  | `($_) => `([llvm-conversion-op| ptrtoaddr])

@[app_unexpander ConversionOp.inttoptr]
def unexpandConversionOpInttoptr : Unexpander
  | `($_) => `([llvm-conversion-op| inttoptr])

@[app_unexpander ConversionOp.bitcast]
def unexpandConversionOpBitcast : Unexpander
  | `($_) => `([llvm-conversion-op| bitcast])

@[app_unexpander ConversionOp.addrspacecast]
def unexpandConversionOpAddrspacecast : Unexpander
  | `($_) => `([llvm-conversion-op| addrspacecast])

/-! ### Expressions -/

@[app_unexpander Exp.identifier]
def unexpandExpIdentifier : Unexpander
  | `($_ $id) =>
    match asIdentifier? id with
    | some id => `([llvm-exp| $id:nanollvm_identifier])
    | none => throw ()
  | _ => throw ()

@[app_unexpander Exp.bool]
def unexpandExpBool : Unexpander
  | `($_ $a) =>
    match asBool? a with
    | some true  => let id := mkIdent `true; `([llvm-exp| $id:ident])
    | some false => let id := mkIdent `false; `([llvm-exp| $id:ident])
    | none => throw ()
  | _ => throw ()

@[app_unexpander Exp.int]
def unexpandExpInt : Unexpander
  | `($_ $arg) =>
    match stripParens arg with
    | `(Int.ofNat $n:num) | `($n:num) => `([llvm-exp| $n:num])
    | `(Int.negSucc $n:num) =>
      let k := Syntax.mkNumLit (toString (n.getNat + 1))
      `([llvm-exp| -$k:num])
    | `(-$n:num) => `([llvm-exp| -$n:num])
    | `(Int.ofNat $id:ident) | `($id:ident) => `([llvm-exp| <$id:ident:int>])
    | _ => throw ()
  | _ => throw ()

@[app_unexpander Exp.floatBits]
def unexpandExpFloatBits : Unexpander
  | `($_ $n:num) => `([llvm-exp| fbits($n:num)])
  | _ => throw ()

private def mkFloatDecSciLit (m : Nat) (exp10 : Int) : TSyntax `scientific :=
  let s :=
    if exp10 == -1 && m == 0 then
      "0.0"
    else if exp10 < 0 then
      let digits := toString m
      let e := (-exp10).toNat
      if digits.length > e then
        let intPart := digits.take (digits.length - e)
        let fracPart := digits.drop (digits.length - e)
        s!"{intPart}.{fracPart}"
      else
        s!"{m}e{exp10}"
    else
      s!"{m}e{exp10}"
  Syntax.mkScientificLit s

@[app_unexpander Exp.floatDec]
def unexpandExpFloatDec : Unexpander
  | `($_ $neg $m:num $exp10) =>
    match asBool? neg, asSignedIntVal? exp10 with
    | some false, some e =>
      let sci := mkFloatDecSciLit m.getNat e
      `([llvm-exp| $sci:scientific])
    | some true, some e =>
      let sci := mkFloatDecSciLit m.getNat e
      `([llvm-exp| -$sci:scientific])
    | _, _ => throw ()
  | _ => throw ()

private def unexpandFloatSpecialCore (neg isInf quiet : Syntax) (pOpt : Option (TSyntax `num)) :
    UnexpandM (TSyntax `term) :=
  match asBool? neg, asBool? isInf, asBool? quiet with
  | some neg, some isInf, some quiet =>
    let kind :=
      if isInf then mkIdent `inf
      else if quiet then mkIdent `qnan
      else mkIdent `snan
    if neg then
      `([llvm-exp| fspecial(- $kind:ident $[($pOpt:num)]?)])
    else
      `([llvm-exp| fspecial(+ $kind:ident $[($pOpt:num)]?)])
  | _, _, _ => throw ()

@[app_unexpander Exp.floatSpecial]
def unexpandExpFloatSpecial : Unexpander
  | `($_ $neg $isInf $quiet $payload:num) =>
    let pOpt : Option (TSyntax `num) :=
      if payload.getNat == 0 then none else some payload
    unexpandFloatSpecialCore neg isInf quiet pOpt
  | `($_ $neg $isInf $quiet) =>
    unexpandFloatSpecialCore neg isInf quiet none
  | _ => throw ()

@[app_unexpander Exp.blockAddress]
def unexpandExpBlockAddress : Unexpander
  | `($_ $fn $blk) =>
    match asRawId? fn, asRawId? blk with
    | some fn, some blk => `([llvm-exp| blockaddress(@$fn:nanollvm_rawid, %$blk:nanollvm_rawid)])
    | _, _ => throw ()
  | _ => throw ()

@[app_unexpander Exp.null]
def unexpandExpNull : Unexpander
  | `($_) => `([llvm-exp| null])

@[app_unexpander Exp.zeroinitializer]
def unexpandExpZeroInit : Unexpander
  | `($_) => `([llvm-exp| zeroinitializer])

@[app_unexpander Exp.undef]
def unexpandExpUndef : Unexpander
  | `($_) => `([llvm-exp| undef])

@[app_unexpander Exp.poison]
def unexpandExpPoison : Unexpander
  | `($_) => `([llvm-exp| poison])

@[app_unexpander Exp.array]
def unexpandExpArray : Unexpander
  | `($_ [$elems,*]) => do
    let es ← elems.getElems.mapM asTypedExp?
    let es : Syntax.TSepArray `nanollvm_typed_exp "," := es
    `([llvm-exp| [$es,*]])
  | _ => throw ()

@[app_unexpander Exp.struct]
def unexpandExpStruct : Unexpander
  | `($_ $packed [$elems,*]) => do
    let es ← elems.getElems.mapM asTypedExp?
    let es : Syntax.TSepArray `nanollvm_typed_exp "," := es
    match asBool? packed with
    | some false => `([llvm-exp| { $es,* }])
    | some true  => `([llvm-exp| <{ $es,* }>])
    | none => throw ()
  | _ => throw ()

@[app_unexpander Exp.vector]
def unexpandExpVector : Unexpander
  | `($_ [$elems,*]) => do
    if elems.getElems.isEmpty then throw ()
    let es ← elems.getElems.mapM asTypedExp?
    let es : Syntax.TSepArray `nanollvm_typed_exp "," := es
    `([llvm-exp| <$es,*>])
  | _ => throw ()

@[app_unexpander Exp.splat]
def unexpandExpSplat : Unexpander
  | `($_ $te) => do
    let te ← asTypedExp? te
    `([llvm-exp| splat ($te:nanollvm_typed_exp)])
  | _ => throw ()

@[app_unexpander Exp.gepConst]
def unexpandExpGepConst : Unexpander
  | `($_ $flags $baseTy $ptr [$idxs,*]) => do
    let gFlags ← unexpandGEPFlags flags
    match asType? baseTy with
    | some baseTy =>
      let ptrTe ← asTypedExp? ptr
      let idxArr ← idxs.getElems.mapM asTypedExp?
      `([llvm-exp| getelementptr $gFlags:nanollvm_gep_flag* ($baseTy:nanollvm_type, $ptrTe:nanollvm_typed_exp $[, $idxArr:nanollvm_typed_exp]*)])
    | none => throw ()
  | _ => throw ()

@[app_unexpander Exp.convConst]
def unexpandExpConvConst : Unexpander
  | `($_ $op $fromTy $v $toTy) =>
    match asConversionOp? op, asType? fromTy, asExp? v, asType? toTy with
    | some op, some fromTy, some v, some toTy =>
      `([llvm-exp| $op:nanollvm_conversion_op ($fromTy:nanollvm_type $v:nanollvm_exp to $toTy:nanollvm_type)])
    | _, _, _, _ => throw ()
  | _ => throw ()

@[app_unexpander Exp.binConst]
def unexpandExpBinConst : Unexpander
  | `($_ $op $ty $v1 $v2) =>
    match asIntBinOp? op, asType? ty, asExp? v1, asExp? v2 with
    | some op, some ty, some v1, some v2 =>
      `([llvm-exp| $op:nanollvm_int_bin_op ($ty:nanollvm_type $v1:nanollvm_exp, $ty:nanollvm_type $v2:nanollvm_exp)])
    | _, _, _, _ => throw ()
  | _ => throw ()

@[app_unexpander Exp.insertElemConst]
def unexpandExpInsertElemConst : Unexpander
  | `($_ $vecTy $vec $valTy $val $idxTy $idx) => do
    match asType? vecTy, asExp? vec, asType? valTy, asExp? val, asType? idxTy, asExp? idx with
    | some vecTy, some vec, some valTy, some val, some idxTy, some idx =>
      let vTe ← `(nanollvm_typed_exp| $vecTy:nanollvm_type $vec:nanollvm_exp)
      let eTe ← `(nanollvm_typed_exp| $valTy:nanollvm_type $val:nanollvm_exp)
      let iTe ← `(nanollvm_typed_exp| $idxTy:nanollvm_type $idx:nanollvm_exp)
      `([llvm-exp| insertelement ($vTe:nanollvm_typed_exp, $eTe:nanollvm_typed_exp, $iTe:nanollvm_typed_exp)])
    | _, _, _, _, _, _ => throw ()
  | _ => throw ()

@[app_unexpander Exp.extractElemConst]
def unexpandExpExtractElemConst : Unexpander
  | `($_ $vecTy $vec $idxTy $idx) => do
    match asType? vecTy, asExp? vec, asType? idxTy, asExp? idx with
    | some vecTy, some vec, some idxTy, some idx =>
      let vTe ← `(nanollvm_typed_exp| $vecTy:nanollvm_type $vec:nanollvm_exp)
      let iTe ← `(nanollvm_typed_exp| $idxTy:nanollvm_type $idx:nanollvm_exp)
      `([llvm-exp| extractelement ($vTe:nanollvm_typed_exp, $iTe:nanollvm_typed_exp)])
    | _, _, _, _ => throw ()
  | _ => throw ()

def unexpandShuffleMaskElems (mask : Syntax.TSepArray `term ",") :
    UnexpandM (Syntax.TSepArray `nanollvm_shuffle_elem ",") := do
  if mask.getElems.isEmpty then throw ()
  let i32Id := mkIdent `i32
  let elems ← mask.getElems.mapM fun el =>
    match stripParens el with
    | `(some $n:num) | `(Option.some $n:num) => `(nanollvm_shuffle_elem| $i32Id:ident $n:num)
    | `(none) | `(Option.none) => `(nanollvm_shuffle_elem| $i32Id:ident poison)
    | _ => throw ()
  pure elems

@[app_unexpander Exp.shuffleVecConst]
def unexpandExpShuffleVecConst : Unexpander
  | `($_ $vecTy $v1 $v2 [$mask,*]) => do
    let elemsSep ← unexpandShuffleMaskElems mask
    let lenLit := Syntax.mkNumLit (toString mask.getElems.size)
    match asType? vecTy, asExp? v1, asExp? v2 with
    | some vecTy, some v1, some v2 =>
      let v1Te ← `(nanollvm_typed_exp| $vecTy:nanollvm_type $v1:nanollvm_exp)
      let v2Te ← `(nanollvm_typed_exp| $vecTy:nanollvm_type $v2:nanollvm_exp)
      `([llvm-exp| shufflevector ($v1Te:nanollvm_typed_exp, $v2Te:nanollvm_typed_exp, <$lenLit:num x i32> <$elemsSep,*>)])
    | _, _, _ => throw ()
  | _ => throw ()

end LeanNanoLlvm.AST
