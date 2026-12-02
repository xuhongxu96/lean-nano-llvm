import LeanNanoLlvm.AST.Unexpander.Instr

/-! # AST Unexpander: Declarations, Blocks, Definitions, Globals, and Modules -/

namespace LeanNanoLlvm.AST

open Lean PrettyPrinter PrettyPrinter.Delaborator SubExpr
open scoped LeanNanoLlvm.AST.Syntax

/-! ### Declarations, Blocks, Definitions, Globals, Modules -/

private def unexpandDeclarationCore (name ty : Syntax)
    (aAttrsList : Array (Array (TSyntax `nanollvm_value_attr)))
    (rAttrs : Array (TSyntax `nanollvm_value_attr))
    (isNoRet isNoBuiltin : Bool)
    (denormOpt : Option (TSyntax `nanollvm_fn_attr))
    (ccStr : String) : UnexpandM (TSyntax `term) := do
  match asRawId? name, asType? ty with
  | some name, some ty =>
    match ty with
    | `(nanollvm_type| $retTy($params,*)) =>
      let retTy : TSyntax `nanollvm_type := ⟨retTy⟩
      let mut dArgs : Array (TSyntax `nanollvm_decl_arg) := #[]
      for i in [:params.getElems.size] do
        match params.getElems[i]!.raw with
        | `(nanollvm_fn_param| ...) =>
          dArgs := dArgs.push (← `(nanollvm_decl_arg| ...))
        | `(nanollvm_fn_param| $t:nanollvm_type) =>
          let as := aAttrsList.getD i #[]
          dArgs := dArgs.push (← `(nanollvm_decl_arg| $t:nanollvm_type $as:nanollvm_value_attr*))
        | _ => throw ()
      let dArgsSep : Syntax.TSepArray `nanollvm_decl_arg "," := dArgs
      let mut fnAttrs : Array (TSyntax `nanollvm_fn_attr) := #[]
      if isNoRet then fnAttrs := fnAttrs.push (← `(nanollvm_fn_attr| noreturn))
      if isNoBuiltin then fnAttrs := fnAttrs.push (← `(nanollvm_fn_attr| nobuiltin))
      if let some d := denormOpt then fnAttrs := fnAttrs.push d
      let ccOpt : Option (TSyntax `str) := if ccStr.isEmpty then none else some (Syntax.mkStrLit ccStr)
      `([llvm-declaration| declare $[cc $ccOpt:str]? $rAttrs:nanollvm_value_attr* $retTy:nanollvm_type @$name:nanollvm_rawid($dArgsSep,*) $fnAttrs:nanollvm_fn_attr*])
    | _ => throw ()
  | _, _ => throw ()

private def unexpandArgAttrLists (argAttrs : Syntax) :
    UnexpandM (Array (Array (TSyntax `nanollvm_value_attr))) :=
  match stripParens argAttrs with
  | `([]) => pure #[]
  | `([$xs,*]) => xs.getElems.mapM unexpandValueAttrList
  | _ => throw ()

private def unexpandDenormOpt (denorm : Syntax) : UnexpandM (Option (TSyntax `nanollvm_fn_attr)) := do
  match stripParens denorm with
  | `(none) | `(Option.none) => pure none
  | `(some $d) | `(Option.some $d) => pure (some (← unexpandDenormalMode d))
  | _ => throw ()

@[app_unexpander Declaration.mk]
def unexpandDeclarationMk : Unexpander
  | `($_ $name $ty $argAttrs $retAttrs $isNoRet $isNoBuiltin $denorm $ccVal $denormF32 $pers $vsr $hasSc $nw) => do
    -- the `float:` override, the personality, `vscale_range` and scalable types have no surface
    -- syntax in `[llvm-definition| ...]`
    let isNone (s : Syntax) : Bool := match stripParens s with
      | `(none) | `(Option.none) => true
      | _ => false
    unless isNone denormF32 && isNone pers && isNone vsr && asBool? hasSc == some false &&
      asBool? nw == some false do throw ()
    let rAttrs ← unexpandValueAttrList retAttrs
    let aAttrsList ← unexpandArgAttrLists argAttrs
    let denormOpt ← unexpandDenormOpt denorm
    match asBool? isNoRet, asBool? isNoBuiltin, asStr? ccVal with
    | some isNoRet, some isNoBuiltin, some ccStr =>
      unexpandDeclarationCore name ty aAttrsList rAttrs isNoRet isNoBuiltin denormOpt ccStr
    | _, _, _ => throw ()
  | `($_ $name $ty $argAttrs $retAttrs $isNoRet $isNoBuiltin $denorm $ccVal $denormF32 $pers) => do
    -- the `float:` override and the personality have no surface syntax in `[llvm-definition| ...]`
    match stripParens denormF32, stripParens pers with
    | `(none), `(none) | `(Option.none), `(none) | `(none), `(Option.none) | `(Option.none), `(Option.none) => pure ()
    | _, _ => throw ()
    let rAttrs ← unexpandValueAttrList retAttrs
    let aAttrsList ← unexpandArgAttrLists argAttrs
    let denormOpt ← unexpandDenormOpt denorm
    match asBool? isNoRet, asBool? isNoBuiltin, asStr? ccVal with
    | some isNoRet, some isNoBuiltin, some ccStr =>
      unexpandDeclarationCore name ty aAttrsList rAttrs isNoRet isNoBuiltin denormOpt ccStr
    | _, _, _ => throw ()
  | `($_ $name $ty $argAttrs $retAttrs $isNoRet $isNoBuiltin $denorm $ccVal) => do
    let rAttrs ← unexpandValueAttrList retAttrs
    let aAttrsList ← unexpandArgAttrLists argAttrs
    let denormOpt ← unexpandDenormOpt denorm
    match asBool? isNoRet, asBool? isNoBuiltin, asStr? ccVal with
    | some isNoRet, some isNoBuiltin, some ccStr =>
      unexpandDeclarationCore name ty aAttrsList rAttrs isNoRet isNoBuiltin denormOpt ccStr
    | _, _, _ => throw ()
  | `($_ $name $ty $argAttrs $retAttrs $isNoRet $isNoBuiltin $denorm) => do
    let rAttrs ← unexpandValueAttrList retAttrs
    let aAttrsList ← unexpandArgAttrLists argAttrs
    let denormOpt ← unexpandDenormOpt denorm
    match asBool? isNoRet, asBool? isNoBuiltin with
    | some isNoRet, some isNoBuiltin =>
      unexpandDeclarationCore name ty aAttrsList rAttrs isNoRet isNoBuiltin denormOpt ""
    | _, _ => throw ()
  | `($_ $name $ty $argAttrs $retAttrs $isNoRet $isNoBuiltin) => do
    let rAttrs ← unexpandValueAttrList retAttrs
    let aAttrsList ← unexpandArgAttrLists argAttrs
    match asBool? isNoRet, asBool? isNoBuiltin with
    | some isNoRet, some isNoBuiltin =>
      unexpandDeclarationCore name ty aAttrsList rAttrs isNoRet isNoBuiltin none ""
    | _, _ => throw ()
  | `($_ $name $ty $argAttrs $retAttrs $isNoRet) => do
    let rAttrs ← unexpandValueAttrList retAttrs
    let aAttrsList ← unexpandArgAttrLists argAttrs
    match asBool? isNoRet with
    | some isNoRet =>
      unexpandDeclarationCore name ty aAttrsList rAttrs isNoRet false none ""
    | none => throw ()
  | `($_ $name $ty $argAttrs $retAttrs) => do
    let rAttrs ← unexpandValueAttrList retAttrs
    let aAttrsList ← unexpandArgAttrLists argAttrs
    unexpandDeclarationCore name ty aAttrsList rAttrs false false none ""
  | `($_ $name $ty $argAttrs) => do
    let aAttrsList ← unexpandArgAttrLists argAttrs
    unexpandDeclarationCore name ty aAttrsList #[] false false none ""
  | `($_ $name $ty) =>
    unexpandDeclarationCore name ty #[] #[] false false none ""
  | _ => throw ()

@[app_unexpander Prod.mk]
def unexpandProdMk : Unexpander
  | `($_ $id $instr) =>
    match asInstructionId? id, asInstruction? instr with
    | some id, some instr =>
      match id with
      | `(nanollvm_instruction_id| %$id:nanollvm_rawid) =>
        `(nanollvm_codeline| %$id:nanollvm_rawid = $instr:nanollvm_instruction)
      | `(nanollvm_instruction_id| void ($_:num)) =>
        `(nanollvm_codeline| $instr:nanollvm_instruction)
      | _ => throw ()
    | _, _ => throw ()
  | _ => throw ()

@[app_unexpander List.cons]
def unexpandCodeListCons : Unexpander
  | `($(_) $x $rest) => do
    let x : TSyntax `nanollvm_codeline ← asCodeline x
    let xs : Array (TSyntax `nanollvm_codeline) ←
      match rest with
      | `([llvm-code| $xs:nanollvm_codeline*]) => xs.mapM asCodeline
      | `([]) => pure #[]
      | `([$xs,*]) => xs.getElems.mapM asCodeline
      | _ => throw ()
    let code : Syntax.TSepArray `nanollvm_codeline "\n" := #[x] ++ xs
    `([llvm-code| $code:nanollvm_codeline*])
  | _ => throw ()

@[app_unexpander Block.mk]
def unexpandBlockMk : Unexpander
  | `($_ $id $code $term) => do
    let id ← match asRawId? id with
      | some id => pure id
      | none => throw ()
    let code : TSyntax `nanollvm_code ← match asCode? code with
      | some code => pure code
      | none =>
        match code with
        | `([]) => `(nanollvm_code| )
        | _ => throw ()
    let term : TSyntax `nanollvm_terminator ← match stripParens term with
      | `(($_, $term)) | `(⟨$_, $term⟩) =>
        match asTerminator? term with
        | some term => pure term
        | none => throw ()
      | _ => throw ()
    `([llvm-block| $id:nanollvm_rawid:
$code:nanollvm_code
$term:nanollvm_terminator])
  | _ => throw ()

@[app_unexpander Definition.mk]
def unexpandDefinitionMk : Unexpander
  | `($_ $proto [$argVals,*] [$blks,*]) => do
    match asDeclaration? proto with
    | some proto =>
      match proto with
      | `(nanollvm_declaration| declare $[cc $ccName:str]? $rAttrs:nanollvm_value_attr* $retTy:nanollvm_type @$name:nanollvm_rawid($dArgs,*) $fnAttrs:nanollvm_fn_attr*) =>
        let argVals : Option (Array (TSyntax `nanollvm_rawid)) := argVals.getElems.mapM asRawId?
        let blksOpt : Option (Array (TSyntax `nanollvm_block)) := blks.getElems.mapM asBlock?
        match argVals, blksOpt with
        | some argVals, some blksArr =>
          if blksArr.isEmpty then throw ()
          let mut args : Array (TSyntax `nanollvm_arg) := #[]
          let mut idx := 0
          for da in dArgs.getElems do
            match da.raw with
            | `(nanollvm_decl_arg| ...) =>
              args := args.push (← `(nanollvm_arg| ...))
            | `(nanollvm_decl_arg| $t:nanollvm_type $as:nanollvm_value_attr*) =>
              match argVals[idx]? with
              | some v =>
                idx := idx + 1
                args := args.push (← `(nanollvm_arg| $t:nanollvm_type $as:nanollvm_value_attr* %$v:nanollvm_rawid))
              | none => throw ()
            | _ => throw ()
          if idx != argVals.size then throw ()
          let argsSep : Syntax.TSepArray `nanollvm_arg "," := args
          `([llvm-definition| define $[cc $ccName:str]? $rAttrs:nanollvm_value_attr* $retTy:nanollvm_type @$name:nanollvm_rawid($argsSep,*) $fnAttrs:nanollvm_fn_attr* {
            $[$blksArr]*
          }])
        | _, _ => throw ()
      | _ => throw ()
    | _ => throw ()
  | _ => throw ()

@[app_unexpander GlobalVariable.mk]
def unexpandGlobalVariableMk : Unexpander
  | `($_ $name $ty $isConst $init $al $as) => do
    match asRawId? name, asType? ty, asBool? isConst with
    | some name, some ty, some isConst =>
      let initOpt : Option (TSyntax `nanollvm_exp) ← match stripParens init with
        | `(none) | `(Option.none) => pure none
        | `(some $e) | `(Option.some $e) =>
          match asExp? e with
          | some e => pure (some e)
          | none => throw ()
        | _ => throw ()
      let alignOpt : Option (TSyntax `num) ← match stripParens al with
        | `(none) | `(Option.none) => pure none
        | `(some $n:num) | `(Option.some $n:num) => pure (some n)
        | _ => throw ()
      let asOpt : Option (TSyntax `num) ← match stripParens as with
        | `(0) => pure none
        | `($n:num) => pure (some n)
        | _ => throw ()
      if isConst then
        `([llvm-global| @$name:nanollvm_rawid = $[addrspace($asOpt:num)]? constant $ty:nanollvm_type $[$initOpt:nanollvm_exp]? $[, align $alignOpt:num]?])
      else
        `([llvm-global| @$name:nanollvm_rawid = $[addrspace($asOpt:num)]? global $ty:nanollvm_type $[$initOpt:nanollvm_exp]? $[, align $alignOpt:num]?])
    | _, _, _ => throw ()
  | _ => throw ()

@[app_unexpander TopLevelEntity.typeDef]
def unexpandTopLevelEntityTypeDef : Unexpander
  | `($_ $nm $ty) =>
    match asRawId? nm, asType? ty with
    | some nm, some ty => `([llvm-entity| %$nm:nanollvm_rawid = type $ty:nanollvm_type])
    | _, _ => throw ()
  | _ => throw ()

@[app_unexpander TopLevelEntity.global]
def unexpandTopLevelEntityGlobal : Unexpander
  | `($_ $gv) =>
    match asGlobal? gv with
    | some gv => `([llvm-entity| $gv:nanollvm_global])
    | none => throw ()
  | _ => throw ()

@[app_unexpander TopLevelEntity.declaration]
def unexpandTopLevelEntityDeclaration : Unexpander
  | `($_ $decl) =>
    match asDeclaration? decl with
    | some decl => `([llvm-entity| $decl:nanollvm_declaration])
    | none => throw ()
  | _ => throw ()

@[app_unexpander TopLevelEntity.definition]
def unexpandTopLevelEntityDefinition : Unexpander
  | `($_ $defn) =>
    match asDefinition? defn with
    | some defn => `([llvm-entity| $defn:nanollvm_definition])
    | none => throw ()
  | _ => throw ()

@[app_unexpander TopLevel.mk]
def unexpandTopLevelMk : Unexpander
  | `($_ [$els,*]) => do
    let els : Array (TSyntax `nanollvm_entity) ← els.getElems.mapM fun h =>
      match asEntity? h with
      | some e => pure e
      | none => throw ()
    `([llvm|
$[$els]*])
  | _ => throw ()

end LeanNanoLlvm.AST
