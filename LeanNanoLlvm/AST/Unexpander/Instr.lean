import LeanNanoLlvm.AST.Unexpander.TypesAndOps

/-! # AST Unexpander: Instructions and Terminators -/

namespace LeanNanoLlvm.AST

open Lean PrettyPrinter PrettyPrinter.Delaborator SubExpr
open scoped LeanNanoLlvm.AST.Syntax

/-! ### Instructions -/

@[app_unexpander Instruction.intBinaryOp]
def unexpandInstructionIntBinaryOp : Unexpander
  | `($_ $op $ty $v1 $v2) =>
    match asIntBinOp? op, asType? ty, asExp? v1, asExp? v2 with
    | some op, some ty, some v1, some v2 =>
      `([llvm-instruction| $op:nanollvm_int_bin_op $ty:nanollvm_type $v1:nanollvm_exp, $v2:nanollvm_exp])
    | _, _, _, _ => throw ()
  | _ => throw ()

@[app_unexpander Instruction.floatUnaryOp]
def unexpandInstructionFloatUnaryOp : Unexpander
  | `($_ $op $ty $v) => do
    let flags ← match stripParens op with
      | `($f:ident $fmf) =>
        match f.getId.eraseMacroScopes with
        | ``FloatUnaryOp.fneg | `FloatUnaryOp.fneg | `fneg => unexpandFMFFlags fmf
        | _ => throw ()
      | `($f:ident) =>
        match f.getId.eraseMacroScopes with
        | ``FloatUnaryOp.fneg | `FloatUnaryOp.fneg | `fneg => pure #[]
        | _ => throw ()
      | _ => throw ()
    match asType? ty, asExp? v with
    | some ty, some v => `([llvm-instruction| fneg $flags:nanollvm_fmf_flag* $ty:nanollvm_type $v:nanollvm_exp])
    | _, _ => throw ()
  | _ => throw ()

@[app_unexpander Instruction.floatBinaryOp]
def unexpandInstructionFloatBinaryOp : Unexpander
  | `($_ $opStx $ty $v1 $v2) => do
    let (opNm, flags) ← match stripParens opStx with
      | `($op:ident $fmf) => pure (op.getId.eraseMacroScopes, ← unexpandFMFFlags fmf)
      | `($op:ident) => pure (op.getId.eraseMacroScopes, #[])
      | _ => throw ()
    match asType? ty, asExp? v1, asExp? v2 with
    | some ty, some v1, some v2 =>
      let fpOp : TSyntax `nanollvm_fp_bin_op ← match opNm with
        | ``FloatBinaryOp.fadd | `FloatBinaryOp.fadd | `fadd => `(nanollvm_fp_bin_op| fadd $flags:nanollvm_fmf_flag*)
        | ``FloatBinaryOp.fsub | `FloatBinaryOp.fsub | `fsub => `(nanollvm_fp_bin_op| fsub $flags:nanollvm_fmf_flag*)
        | ``FloatBinaryOp.fmul | `FloatBinaryOp.fmul | `fmul => `(nanollvm_fp_bin_op| fmul $flags:nanollvm_fmf_flag*)
        | ``FloatBinaryOp.fdiv | `FloatBinaryOp.fdiv | `fdiv => `(nanollvm_fp_bin_op| fdiv $flags:nanollvm_fmf_flag*)
        | ``FloatBinaryOp.frem | `FloatBinaryOp.frem | `frem => `(nanollvm_fp_bin_op| frem $flags:nanollvm_fmf_flag*)
        | _ => throw ()
      `([llvm-instruction| $fpOp:nanollvm_fp_bin_op $ty:nanollvm_type $v1:nanollvm_exp, $v2:nanollvm_exp])
    | _, _, _ => throw ()
  | _ => throw ()

@[app_unexpander Instruction.icmp]
def unexpandInstructionICmp : Unexpander
  | `($_ $ss $pred $ty $v1 $v2) => do
    let predId ← unexpandICmpPred pred
    match asBool? ss, asType? ty, asExp? v1, asExp? v2 with
    | some true, some ty, some v1, some v2 =>
      `([llvm-instruction| icmp samesign $predId:ident $ty:nanollvm_type $v1:nanollvm_exp, $v2:nanollvm_exp])
    | some false, some ty, some v1, some v2 =>
      `([llvm-instruction| icmp $predId:ident $ty:nanollvm_type $v1:nanollvm_exp, $v2:nanollvm_exp])
    | _, _, _, _ => throw ()
  | _ => throw ()

@[app_unexpander Instruction.fcmp]
def unexpandInstructionFCmp : Unexpander
  | `($_ $fmf $pred $ty $v1 $v2) => do
    let flags ← unexpandFMFFlags fmf
    let predId ← unexpandFCmpPred pred
    match asType? ty, asExp? v1, asExp? v2 with
    | some ty, some v1, some v2 =>
      `([llvm-instruction| fcmp $flags:nanollvm_fmf_flag* $predId:ident $ty:nanollvm_type $v1:nanollvm_exp, $v2:nanollvm_exp])
    | _, _, _ => throw ()
  | _ => throw ()

@[app_unexpander Instruction.conversionOp]
def unexpandInstructionConversionOp : Unexpander
  | `($_ $op $fromTy $v $toTy) =>
    match asConversionOp? op, asType? fromTy, asExp? v, asType? toTy with
    | some op, some fromTy, some v, some toTy =>
      `([llvm-instruction| $op:nanollvm_conversion_op $fromTy:nanollvm_type $v:nanollvm_exp to $toTy:nanollvm_type])
    | _, _, _, _ => throw ()
  | _ => throw ()

@[app_unexpander Instruction.select]
def unexpandInstructionSelect : Unexpander
  | `($_ $fmf $cTy $c $vTy $tv $fv) => do
    let flags ← unexpandFMFFlags fmf
    match asType? cTy, asExp? c, asType? vTy, asExp? tv, asExp? fv with
    | some cTy, some c, some vTy, some tv, some fv =>
      `([llvm-instruction| select $flags:nanollvm_fmf_flag* $cTy:nanollvm_type $c:nanollvm_exp, $vTy:nanollvm_type $tv:nanollvm_exp, $vTy:nanollvm_type $fv:nanollvm_exp])
    | _, _, _, _, _ => throw ()
  | _ => throw ()

private def unexpandPhiCore (ty fmf : Syntax) (incs : Syntax.TSepArray `term ",") (mds : Array (TSyntax `nanollvm_value_attr)) :
    UnexpandM (TSyntax `term) := do
  if incs.getElems.isEmpty then throw ()
  let flags ← unexpandFMFFlags fmf
  match asType? ty with
  | none => throw ()
  | some ty =>
    let incArr ← incs.getElems.mapM fun inc =>
      match stripParens inc with
      | `(($e, $lbl)) | `(⟨$e, $lbl⟩) =>
        match asExp? e, asRawId? lbl with
        | some e, some lbl => `(nanollvm_phi_incoming| [$e:nanollvm_exp, %$lbl:nanollvm_rawid])
        | _, _ => throw ()
      | _ => throw ()
    let inc0 := incArr[0]!
    let incRest := incArr.extract 1 incArr.size
    `([llvm-instruction| phi $flags:nanollvm_fmf_flag* $ty:nanollvm_type $inc0:nanollvm_phi_incoming $[, $incRest:nanollvm_phi_incoming]* $[, !$mds:nanollvm_value_attr]*])

@[app_unexpander Instruction.phi]
def unexpandInstructionPhi : Unexpander
  | `($_ $ty $fmf [$incs,*] $md) => do
    let mds ← unexpandValueAttrList md
    unexpandPhiCore ty fmf incs mds
  | `($_ $ty $fmf [$incs,*]) =>
    unexpandPhiCore ty fmf incs #[]
  | _ => throw ()

@[app_unexpander Instruction.alloca]
def unexpandInstructionAlloca : Unexpander
  | `($_ $ty $numEl $al $as) => do
    match asType? ty with
    | none => throw ()
    | some ty =>
      let mut opts : Array (TSyntax `nanollvm_alloca_opt) := #[]
      match stripParens numEl with
      | `(none) | `(Option.none) => pure ()
      | `(some $te) | `(Option.some $te) =>
        let te ← asTypedExp? te
        opts := opts.push (← `(nanollvm_alloca_opt| $te:nanollvm_typed_exp))
      | _ => throw ()
      match stripParens al with
      | `(none) | `(Option.none) => pure ()
      | `(some $n:num) | `(Option.some $n:num) =>
        opts := opts.push (← `(nanollvm_alloca_opt| align $n:num))
      | _ => throw ()
      match stripParens as with
      | `(0) => pure ()
      | `($n:num) => opts := opts.push (← `(nanollvm_alloca_opt| addrspace($n:num)))
      | _ => throw ()
      `([llvm-instruction| alloca $ty:nanollvm_type $[, $opts:nanollvm_alloca_opt]*])
  | `($_ $ty $numEl $al) => do
    match asType? ty with
    | none => throw ()
    | some ty =>
      let mut opts : Array (TSyntax `nanollvm_alloca_opt) := #[]
      match stripParens numEl with
      | `(none) | `(Option.none) => pure ()
      | `(some $te) | `(Option.some $te) =>
        let te ← asTypedExp? te
        opts := opts.push (← `(nanollvm_alloca_opt| $te:nanollvm_typed_exp))
      | _ => throw ()
      match stripParens al with
      | `(none) | `(Option.none) => pure ()
      | `(some $n:num) | `(Option.some $n:num) =>
        opts := opts.push (← `(nanollvm_alloca_opt| align $n:num))
      | _ => throw ()
      `([llvm-instruction| alloca $ty:nanollvm_type $[, $opts:nanollvm_alloca_opt]*])
  | _ => throw ()

private def unexpandLoadCore (ty pTy ptr al : Syntax) (isVol nu : Bool) (mds : Array (TSyntax `nanollvm_value_attr)) :
    UnexpandM (TSyntax `term) := do
  match asType? ty, asType? pTy, asExp? ptr with
  | some ty, some pTy, some ptr =>
    let mut opts : Array (TSyntax `nanollvm_load_opt) := #[]
    match stripParens al with
    | `(none) | `(Option.none) => pure ()
    | `(some $n:num) | `(Option.some $n:num) =>
      opts := opts.push (← `(nanollvm_load_opt| align $n:num))
    | _ => throw ()
    if nu then opts := opts.push (← `(nanollvm_load_opt| !noundef))
    for md in mds do
      opts := opts.push (← `(nanollvm_load_opt| !$md:nanollvm_value_attr))
    if isVol then
      `([llvm-instruction| load volatile $ty:nanollvm_type, $pTy:nanollvm_type $ptr:nanollvm_exp $[, $opts:nanollvm_load_opt]*])
    else
      `([llvm-instruction| load $ty:nanollvm_type, $pTy:nanollvm_type $ptr:nanollvm_exp $[, $opts:nanollvm_load_opt]*])
  | _, _, _ => throw ()

@[app_unexpander Instruction.load]
def unexpandInstructionLoad : Unexpander
  | `($_ $ty $pTy $ptr $al $isVol $nu $md) => do
    match asBool? isVol, asBool? nu with
    | some isVol, some nu =>
      let mds ← unexpandValueAttrList md
      unexpandLoadCore ty pTy ptr al isVol nu mds
    | _, _ => throw ()
  | `($_ $ty $pTy $ptr $al $isVol $nu) => do
    match asBool? isVol, asBool? nu with
    | some isVol, some nu => unexpandLoadCore ty pTy ptr al isVol nu #[]
    | _, _ => throw ()
  | `($_ $ty $pTy $ptr $al $isVol) => do
    match asBool? isVol with
    | some isVol => unexpandLoadCore ty pTy ptr al isVol false #[]
    | none => throw ()
  | `($_ $ty $pTy $ptr $al) =>
    unexpandLoadCore ty pTy ptr al false false #[]
  | _ => throw ()

@[app_unexpander Instruction.store]
def unexpandInstructionStore : Unexpander
  | `($_ $vTy $v $pTy $ptr $al $isVol) => do
    match asType? vTy, asExp? v, asType? pTy, asExp? ptr, asBool? isVol with
    | some vTy, some v, some pTy, some ptr, some isVol =>
      match stripParens al with
      | `(none) | `(Option.none) =>
        if isVol then `([llvm-instruction| store volatile $vTy:nanollvm_type $v:nanollvm_exp, $pTy:nanollvm_type $ptr:nanollvm_exp])
        else `([llvm-instruction| store $vTy:nanollvm_type $v:nanollvm_exp, $pTy:nanollvm_type $ptr:nanollvm_exp])
      | `(some $n:num) | `(Option.some $n:num) =>
        if isVol then `([llvm-instruction| store volatile $vTy:nanollvm_type $v:nanollvm_exp, $pTy:nanollvm_type $ptr:nanollvm_exp, align $n:num])
        else `([llvm-instruction| store $vTy:nanollvm_type $v:nanollvm_exp, $pTy:nanollvm_type $ptr:nanollvm_exp, align $n:num])
      | _ => throw ()
    | _, _, _, _, _ => throw ()
  | `($_ $vTy $v $pTy $ptr $al) => do
    match asType? vTy, asExp? v, asType? pTy, asExp? ptr with
    | some vTy, some v, some pTy, some ptr =>
      match stripParens al with
      | `(none) | `(Option.none) =>
        `([llvm-instruction| store $vTy:nanollvm_type $v:nanollvm_exp, $pTy:nanollvm_type $ptr:nanollvm_exp])
      | `(some $n:num) | `(Option.some $n:num) =>
        `([llvm-instruction| store $vTy:nanollvm_type $v:nanollvm_exp, $pTy:nanollvm_type $ptr:nanollvm_exp, align $n:num])
      | _ => throw ()
    | _, _, _, _ => throw ()
  | _ => throw ()

@[app_unexpander Instruction.getelementptr]
def unexpandInstructionGEP : Unexpander
  | `($_ $flags $baseTy $pTy $ptr [$idxs,*]) => do
    let gFlags ← unexpandGEPFlags flags
    match asType? baseTy, asType? pTy, asExp? ptr with
    | some baseTy, some pTy, some ptr =>
      let idxArr ← idxs.getElems.mapM asTypedExp?
      `([llvm-instruction| getelementptr $gFlags:nanollvm_gep_flag* $baseTy:nanollvm_type, $pTy:nanollvm_type $ptr:nanollvm_exp $[, $idxArr:nanollvm_typed_exp]*])
    | _, _, _ => throw ()
  | _ => throw ()

@[app_unexpander Instruction.extractvalue]
def unexpandInstructionExtractValue : Unexpander
  | `($_ $aggTy $agg [$idxs,*]) => do
    if idxs.getElems.isEmpty then throw ()
    match asType? aggTy, asExp? agg with
    | some aggTy, some agg =>
      let ns ← idxs.getElems.mapM fun x =>
        match x with
        | `($n:num) => pure n
        | _ => throw ()
      let ns : Syntax.TSepArray `num "," := ns
      `([llvm-instruction| extractvalue $aggTy:nanollvm_type $agg:nanollvm_exp, $ns,*])
    | _, _ => throw ()
  | _ => throw ()

@[app_unexpander Instruction.insertvalue]
def unexpandInstructionInsertValue : Unexpander
  | `($_ $aggTy $agg $valTy $val [$idxs,*]) => do
    if idxs.getElems.isEmpty then throw ()
    match asType? aggTy, asExp? agg, asType? valTy, asExp? val with
    | some aggTy, some agg, some valTy, some val =>
      let ns ← idxs.getElems.mapM fun x =>
        match x with
        | `($n:num) => pure n
        | _ => throw ()
      let ns : Syntax.TSepArray `num "," := ns
      `([llvm-instruction| insertvalue $aggTy:nanollvm_type $agg:nanollvm_exp, $valTy:nanollvm_type $val:nanollvm_exp, $ns,*])
    | _, _, _, _ => throw ()
  | _ => throw ()

@[app_unexpander Instruction.extractelement]
def unexpandInstructionExtractElement : Unexpander
  | `($_ $vecTy $vec $idxTy $idx) =>
    match asType? vecTy, asExp? vec, asType? idxTy, asExp? idx with
    | some vecTy, some vec, some idxTy, some idx =>
      `([llvm-instruction| extractelement $vecTy:nanollvm_type $vec:nanollvm_exp, $idxTy:nanollvm_type $idx:nanollvm_exp])
    | _, _, _, _ => throw ()
  | _ => throw ()

@[app_unexpander Instruction.insertelement]
def unexpandInstructionInsertElement : Unexpander
  | `($_ $vecTy $vec $valTy $val $idxTy $idx) =>
    match asType? vecTy, asExp? vec, asType? valTy, asExp? val, asType? idxTy, asExp? idx with
    | some vecTy, some vec, some valTy, some val, some idxTy, some idx =>
      `([llvm-instruction| insertelement $vecTy:nanollvm_type $vec:nanollvm_exp, $valTy:nanollvm_type $val:nanollvm_exp, $idxTy:nanollvm_type $idx:nanollvm_exp])
    | _, _, _, _, _, _ => throw ()
  | _ => throw ()

@[app_unexpander Instruction.shufflevector]
def unexpandInstructionShuffleVector : Unexpander
  | `($_ $vecTy $v1 $v2 [$mask,*]) => do
    let elemsSep ← unexpandShuffleMaskElems mask
    let lenLit := Syntax.mkNumLit (toString mask.getElems.size)
    match asType? vecTy, asExp? v1, asExp? v2 with
    | some vecTy, some v1, some v2 =>
      `([llvm-instruction| shufflevector $vecTy:nanollvm_type $v1:nanollvm_exp, $vecTy:nanollvm_type $v2:nanollvm_exp, <$lenLit:num x i32> <$elemsSep,*>])
    | _, _, _ => throw ()
  | _ => throw ()

private def unexpandCallArgs (args : Syntax.TSepArray `term ",") :
    UnexpandM (Syntax.TSepArray `nanollvm_call_arg ",") := do
  let callArgs ← args.getElems.mapM fun a =>
    match stripParens a with
    | `(($t, $e, $attrs)) | `(⟨$t, $e, $attrs⟩) => do
      let as ← unexpandValueAttrList attrs
      match asType? t, asExp? e with
      | some t, some e => `(nanollvm_call_arg| $t:nanollvm_type $as:nanollvm_value_attr* $e:nanollvm_exp)
      | _, _ => throw ()
    | _ => throw ()
  pure callArgs

private def unexpandOpBundles (stx : Syntax) : UnexpandM (Option (Syntax.TSepArray `nanollvm_op_bundle ",")) := do
  match stripParens stx with
  | `([]) => pure none
  | `([$bs,*]) =>
    if bs.getElems.isEmpty then return none
    let arr ← bs.getElems.mapM fun b =>
      match stripParens b with
      | `(($tag:str, [$tes,*])) | `(⟨$tag:str, [$tes,*]⟩) => do
        let teArr ← tes.getElems.mapM asTypedExp?
        let teSep : Syntax.TSepArray `nanollvm_typed_exp "," := teArr
        `(nanollvm_op_bundle| $tag:str ($teSep,*))
      | _ => throw ()
    let sep : Syntax.TSepArray `nanollvm_op_bundle "," := arr
    pure (some sep)
  | _ => throw ()

private def unexpandCallCore (retTy fmf callee : Syntax) (args : Syntax.TSepArray `term ",")
    (rAttrs : Array (TSyntax `nanollvm_value_attr))
    (bundlesOpt : Option (Syntax.TSepArray `nanollvm_op_bundle ","))
    (isNoReturn isTail : Bool) (ccStr : String) : UnexpandM (TSyntax `term) := do
  let flags ← unexpandFMFFlags fmf
  let callArgsSep ← unexpandCallArgs args
  match asType? retTy, asExp? callee with
  | some retTy, some callee =>
    let ccOpt : Option (TSyntax `str) := if ccStr.isEmpty then none else some (Syntax.mkStrLit ccStr)
    match isTail, isNoReturn, bundlesOpt with
    | false, false, none =>
      `([llvm-instruction| call $flags:nanollvm_fmf_flag* $[cc $ccOpt:str]? $rAttrs:nanollvm_value_attr* $retTy:nanollvm_type $callee:nanollvm_exp($callArgsSep,*)])
    | true, false, none =>
      `([llvm-instruction| tail call $flags:nanollvm_fmf_flag* $[cc $ccOpt:str]? $rAttrs:nanollvm_value_attr* $retTy:nanollvm_type $callee:nanollvm_exp($callArgsSep,*)])
    | false, true, none =>
      `([llvm-instruction| call $flags:nanollvm_fmf_flag* $[cc $ccOpt:str]? $rAttrs:nanollvm_value_attr* $retTy:nanollvm_type $callee:nanollvm_exp($callArgsSep,*) noreturn])
    | true, true, none =>
      `([llvm-instruction| tail call $flags:nanollvm_fmf_flag* $[cc $ccOpt:str]? $rAttrs:nanollvm_value_attr* $retTy:nanollvm_type $callee:nanollvm_exp($callArgsSep,*) noreturn])
    | false, false, some bs =>
      `([llvm-instruction| call $flags:nanollvm_fmf_flag* $[cc $ccOpt:str]? $rAttrs:nanollvm_value_attr* $retTy:nanollvm_type $callee:nanollvm_exp($callArgsSep,*) [$bs,*]])
    | true, false, some bs =>
      `([llvm-instruction| tail call $flags:nanollvm_fmf_flag* $[cc $ccOpt:str]? $rAttrs:nanollvm_value_attr* $retTy:nanollvm_type $callee:nanollvm_exp($callArgsSep,*) [$bs,*]])
    | false, true, some bs =>
      `([llvm-instruction| call $flags:nanollvm_fmf_flag* $[cc $ccOpt:str]? $rAttrs:nanollvm_value_attr* $retTy:nanollvm_type $callee:nanollvm_exp($callArgsSep,*) [$bs,*] noreturn])
    | true, true, some bs =>
      `([llvm-instruction| tail call $flags:nanollvm_fmf_flag* $[cc $ccOpt:str]? $rAttrs:nanollvm_value_attr* $retTy:nanollvm_type $callee:nanollvm_exp($callArgsSep,*) [$bs,*] noreturn])
  | _, _ => throw ()

@[app_unexpander Instruction.call]
def unexpandInstructionCall : Unexpander
  | `($_ $retTy $fmf $callee [$args,*] $retAttrs $bundles $isNoRet $site) => do
    let rAttrs ← unexpandValueAttrList retAttrs
    let bundlesOpt ← unexpandOpBundles bundles
    match asBool? isNoRet with
    | some isNoRet =>
      let (isTail, ccStr, explicitTy) ← unexpandCallSiteInfo site
      -- a variadic call type is written in place of the return type
      let retTy : Syntax ← match explicitTy with
        | some t => do pure (← `([llvm-type| $t:nanollvm_type])).raw
        | none => pure retTy
      unexpandCallCore retTy fmf callee args rAttrs bundlesOpt isNoRet isTail ccStr
    | none => throw ()
  | `($_ $retTy $fmf $callee [$args,*] $retAttrs $bundles $isNoRet) => do
    let rAttrs ← unexpandValueAttrList retAttrs
    let bundlesOpt ← unexpandOpBundles bundles
    match asBool? isNoRet with
    | some isNoRet =>
      unexpandCallCore retTy fmf callee args rAttrs bundlesOpt isNoRet false ""
    | none => throw ()
  | `($_ $retTy $fmf $callee [$args,*] $retAttrs $bundles) => do
    let rAttrs ← unexpandValueAttrList retAttrs
    let bundlesOpt ← unexpandOpBundles bundles
    unexpandCallCore retTy fmf callee args rAttrs bundlesOpt false false ""
  | `($_ $retTy $fmf $callee [$args,*] $retAttrs) => do
    let rAttrs ← unexpandValueAttrList retAttrs
    unexpandCallCore retTy fmf callee args rAttrs none false false ""
  | `($_ $retTy $fmf $callee [$args,*]) =>
    unexpandCallCore retTy fmf callee args #[] none false false ""
  | _ => throw ()

@[app_unexpander Instruction.freeze]
def unexpandInstructionFreeze : Unexpander
  | `($_ $tv) =>
    match stripParens tv with
    | `(⟨$ty, $v⟩) | `(($ty, $v)) =>
      match asType? ty, asExp? v with
      | some ty, some v => `([llvm-instruction| freeze $ty:nanollvm_type $v:nanollvm_exp])
      | _, _ => throw ()
    | _ => throw ()
  | _ => throw ()

@[app_unexpander Instruction.bitinsert]
def unexpandInstructionBitinsert : Unexpander
  | `($_ $bTy $b $vTy $v $oTy $o) =>
    match asType? bTy, asExp? b, asType? vTy, asExp? v, asType? oTy, asExp? o with
    | some bTy, some b, some vTy, some v, some oTy, some o =>
      `([llvm-instruction| bitinsert $bTy:nanollvm_type $b:nanollvm_exp, $vTy:nanollvm_type $v:nanollvm_exp, $oTy:nanollvm_type $o:nanollvm_exp])
    | _, _, _, _, _, _ => throw ()
  | _ => throw ()

@[app_unexpander Instruction.bitextract]
def unexpandInstructionBitextract : Unexpander
  | `($_ $rTy $sTy $s $oTy $o) =>
    match asType? rTy, asType? sTy, asExp? s, asType? oTy, asExp? o with
    | some rTy, some sTy, some s, some oTy, some o =>
      `([llvm-instruction| bitextract $rTy:nanollvm_type, $sTy:nanollvm_type $s:nanollvm_exp, $oTy:nanollvm_type $o:nanollvm_exp])
    | _, _, _, _, _ => throw ()
  | _ => throw ()

/-! ### Terminators -/

@[app_unexpander Terminator.retVoid]
def unexpandTerminatorRetVoid : Unexpander
  | `($_) => `([llvm-terminator| ret void])

@[app_unexpander Terminator.ret]
def unexpandTerminatorRet : Unexpander
  | `($_ $tv) =>
    match stripParens tv with
    | `(($ty, $v)) | `(⟨$ty, $v⟩) =>
      match asType? ty, asExp? v with
      | some ty, some v => `([llvm-terminator| ret $ty:nanollvm_type $v:nanollvm_exp])
      | _, _ => throw ()
    | _ => throw ()
  | _ => throw ()

@[app_unexpander Terminator.br]
def unexpandTerminatorBr : Unexpander
  | `($_ $dest) =>
    match asRawId? dest with
    | some dest => `([llvm-terminator| br label %$dest:nanollvm_rawid])
    | none => throw ()
  | _ => throw ()

@[app_unexpander Terminator.condBr]
def unexpandTerminatorCondBr : Unexpander
  | `($_ $cond $tDest $fDest) =>
    match asExp? cond, asRawId? tDest, asRawId? fDest with
    | some cond, some tDest, some fDest =>
      `([llvm-terminator| br i1 $cond:nanollvm_exp, label %$tDest:nanollvm_rawid, label %$fDest:nanollvm_rawid])
    | _, _, _ => throw ()
  | _ => throw ()

@[app_unexpander Terminator.switch]
def unexpandTerminatorSwitch : Unexpander
  | `($_ $ty $cond $defDest [$cases,*]) => do
    match asType? ty, asExp? cond, asRawId? defDest with
    | some ty, some cond, some defDest =>
      let caseArr ← cases.getElems.mapM fun c =>
        match stripParens c with
        | `(($v, $lbl)) | `(⟨$v, $lbl⟩) => do
          let vS ← asSignedInt? v
          match asRawId? lbl with
          | some lbl => `(nanollvm_switch_case| $ty:nanollvm_type $vS:nanollvm_signed_int, label %$lbl:nanollvm_rawid)
          | none => throw ()
        | _ => throw ()
      `([llvm-terminator| switch $ty:nanollvm_type $cond:nanollvm_exp, label %$defDest:nanollvm_rawid [ $caseArr:nanollvm_switch_case* ]])
    | _, _, _ => throw ()
  | _ => throw ()

@[app_unexpander Terminator.indirectBr]
def unexpandTerminatorIndirectBr : Unexpander
  | `($_ $addr [$dests,*]) => do
    match asExp? addr with
    | some addr =>
      let destArr ← dests.getElems.mapM fun d =>
        match asRawId? d with
        | some lbl => `(nanollvm_indirectbr_dest| label %$lbl:nanollvm_rawid)
        | none => throw ()
      let destSep : Syntax.TSepArray `nanollvm_indirectbr_dest "," := destArr
      `([llvm-terminator| indirectbr ptr $addr:nanollvm_exp, [$destSep,*]])
    | none => throw ()
  | _ => throw ()

@[app_unexpander Terminator.unreachable]
def unexpandTerminatorUnreachable : Unexpander
  | `($_) => `([llvm-terminator| unreachable])

end LeanNanoLlvm.AST
