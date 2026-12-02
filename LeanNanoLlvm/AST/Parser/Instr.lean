import LeanNanoLlvm.AST.Parser.Expr

/-! # LLVM IR Parser: Instructions, Terminators, and Basic Blocks -/

namespace LeanNanoLlvm.AST.Parser

/-! ### Instructions -/

/-- Named calling conventions and their `cc <N>` numbers (`llvm::CallingConv`). -/
private def callingConvNames : List (String × Nat) :=
  [("ccc", 0), ("fastcc", 8), ("coldcc", 9), ("ghccc", 10), ("webkit_jscc", 12), ("anyregcc", 13),
   ("preserve_mostcc", 14), ("preserve_allcc", 15), ("swiftcc", 16), ("cxx_fast_tlscc", 17),
   ("tailcc", 18), ("cfguard_checkcc", 19), ("swifttailcc", 20), ("preserve_nonecc", 21),
   ("x86_stdcallcc", 64), ("x86_fastcallcc", 65), ("arm_apcscc", 66), ("arm_aapcscc", 67),
   ("arm_aapcs_vfpcc", 68), ("x86_thiscallcc", 70), ("ptx_kernel", 71), ("ptx_device", 72),
   ("spir_func", 75), ("spir_kernel", 76), ("intel_ocl_bicc", 77), ("x86_64_sysvcc", 78),
   ("win64cc", 79), ("x86_vectorcallcc", 80), ("x86_intrcc", 83), ("avr_intrcc", 84),
   ("avr_signalcc", 85), ("amdgpu_vs", 87), ("amdgpu_gs", 88), ("amdgpu_ps", 89),
   ("amdgpu_cs", 90), ("amdgpu_kernel", 91), ("x86_regcallcc", 92), ("amdgpu_hs", 93),
   ("aarch64_vector_pcs", 97), ("aarch64_sve_vector_pcs", 98), ("riscv_vector_cc", 110)]

/-- Parse an optional calling convention, normalized to its name (`""` for `ccc`; `cc <N>` with an
unnamed `N` stays `cc <N>`). -/
def parseCallingConv : ParseM String := do
  match ← peek with
  | .ident "cc" =>
    match ← peekAt 1 with
    | .intLit n =>
      let _ ← bump; let _ ← bump
      match callingConvNames.find? (·.2 == n.toNat) with
      | some (nm, _) => return (if nm == "ccc" then "" else nm)
      | none => return s!"cc {n}"
    | _ => return ""
  | .ident s =>
    if (callingConvNames.lookup s).isSome then
      let _ ← bump
      return (if s == "ccc" then "" else s)
    else return ""
  | _ => return ""

/-- Parse a type and, if it contains scalable vectors, also LLVM's alignment for it: the alignment
of its known-minimum layout (`vscale = 1`), which LLVM's parser records on `alloca`/`load`/`store`
without an explicit `align`. -/
private def parseTypeScalableAlign (fuel : Nat) (pref : Bool := false) :
    ParseM (LlvmType × Option Nat) := do
  let ty ← parseType fuel
  let defs := (← get).typeDefs
  let resolve (defs : List (LocalId × LlvmType)) (t : LlvmType) :=
    (resolveType defs 8 t).toOption.getD t
  let tyFull := resolve (defs.map fun (n, f, _) => (n, f)) ty
  let tyMin := tyFull.atVScale 1
  if decide (tyMin = tyFull) then return (ty, none)
  else return (ty, some (if pref then DataLayout.default64LE.typePrefAlign tyMin
    else DataLayout.default64LE.typeABIAlign tyMin))

/-- `T v1, v2` (with trailing metadata skipped): the operands of a binary operator or compare. -/
private def parseBinaryOperands (fuel : Nat) : ParseM (LlvmType × Exp × Exp) := do
  let ty ← parseType fuel
  let v1 ← parseExp fuel
  expect .comma "binary operator"
  let v2 ← parseExp fuel
  skipTrailingMetadata fuel
  return (ty, v1, v2)

/-- `T v to T'` (with trailing metadata skipped): the operands of a cast. -/
private def parseCastOperands (fuel : Nat) : ParseM (LlvmType × Exp × LlvmType) := do
  let fromTy ← parseType fuel
  let v ← parseExp fuel
  expectIdent "to" "cast"
  let toTy ← parseType fuel
  skipTrailingMetadata fuel
  return (fromTy, v, toTy)

/-- For an integer binary opcode, the parser of its flags (`nuw`/`nsw`, `exact`, `disjoint`). -/
private def intBinaryOpParser? : String → Option (ParseM IntBinaryOp)
  | "add" => some do let (nuw, nsw) ← parseWrapFlags; return .add nuw nsw
  | "sub" => some do let (nuw, nsw) ← parseWrapFlags; return .sub nuw nsw
  | "mul" => some do let (nuw, nsw) ← parseWrapFlags; return .mul nuw nsw
  | "shl" => some do let (nuw, nsw) ← parseWrapFlags; return .shl nuw nsw
  | "udiv" => some do return .udiv (← tryEatIdent "exact")
  | "sdiv" => some do return .sdiv (← tryEatIdent "exact")
  | "lshr" => some do return .lshr (← tryEatIdent "exact")
  | "ashr" => some do return .ashr (← tryEatIdent "exact")
  | "or" => some do return .or (← tryEatIdent "disjoint")
  | "urem" => some (pure .urem)
  | "srem" => some (pure .srem)
  | "and" => some (pure .and)
  | "xor" => some (pure .xor)
  | _ => none

/-- For a floating-point binary opcode, the parser of its fast-math flags. -/
private def floatBinaryOpParser? : String → Option (ParseM FloatBinaryOp)
  | "fadd" => some do return .fadd (← parseFMF)
  | "fsub" => some do return .fsub (← parseFMF)
  | "fmul" => some do return .fmul (← parseFMF)
  | "fdiv" => some do return .fdiv (← parseFMF)
  | "frem" => some do return .frem (← parseFMF)
  | _ => none

/-- For a cast opcode, the parser of its flags. -/
private def conversionOpParser? : String → Option (ParseM ConversionOp)
  | "trunc" => some do let (nuw, nsw) ← parseWrapFlags; return .trunc nuw nsw
  | "zext" => some do return .zext (← tryEatIdent "nneg")
  | "uitofp" => some do
    let nneg ← tryEatIdent "nneg"
    return .uitofp nneg (← parseFMF)
  | "fptrunc" => some do return .fptrunc (← parseFMF)
  | "fpext" => some do return .fpext (← parseFMF)
  | "sitofp" => some do return .sitofp (← parseFMF)
  | "sext" => some (pure .sext)
  | "fptoui" => some (pure .fptoui)
  | "fptosi" => some (pure .fptosi)
  | "ptrtoint" => some (pure .ptrtoint)
  | "ptrtoaddr" => some (pure .ptrtoaddr)
  | "inttoptr" => some (pure .inttoptr)
  | "bitcast" => some (pure .bitcast)
  | "addrspacecast" => some (pure .addrspacecast)
  | _ => none

/-- Parse an instruction other than a binary operator or a cast, after its opcode `opTok`. -/
private def parseOtherInstruction (fuel : Nat) (isTail : Bool) (opTok : Tok) : ParseM Instruction := do
  match opTok with
  | .ident "fneg" =>
    let fmf ← parseFMF
    let ty ← parseType fuel
    let v ← parseExp fuel
    skipTrailingMetadata fuel
    return .floatUnaryOp (.fneg fmf) ty v
  | .ident "icmp" =>
    let samesign ← tryEatIdent "samesign"
    let pred ← parseICmpPred "icmp"
    let (ty, v1, v2) ← parseBinaryOperands fuel
    return .icmp samesign pred ty v1 v2
  | .ident "fcmp" =>
    let fmf ← parseFMF
    let pred ← parseFCmpPred "fcmp"
    let (ty, v1, v2) ← parseBinaryOperands fuel
    return .fcmp fmf pred ty v1 v2
  | .ident "select" =>
    let fmf ← parseFMF
    let cty ← parseType fuel
    let cond ← parseExp fuel
    expect .comma "select"
    let vty ← parseType fuel
    let tv ← parseExp fuel
    expect .comma "select"
    let _ ← parseType fuel
    let fv ← parseExp fuel
    skipTrailingMetadata fuel
    return .select fmf cty cond vty tv fv
  | .ident "phi" =>
    let fmf ← parseFMF
    let ty ← parseType fuel
    let mut incoming : List (Exp × BlockId) := []
    let mut go := true
    let mut guard := fuel
    while go && guard > 0 do
      guard := guard - 1
      expect .lbrack "phi"
      let val ← parseExp fuel
      expect .comma "phi"
      let blk ← parseRawLocalId "phi block"
      expect .rbrack "phi"
      incoming := (val, blk) :: incoming
      if !(← tryEat .comma) then go := false
      else
        match ← peek with
        | .metaId _ =>
          modify fun st => { st with pos := st.pos - 1 }
          go := false
        | _ => pure ()
    let md ← parseTrailingValueAttrs fuel
    return .phi ty fmf incoming.reverse md
  | .ident "freeze" =>
    let ty ← parseType fuel
    let e ← parseExp fuel
    skipTrailingMetadata fuel
    return .freeze (ty, e)
  | .ident "bitinsert" =>
    let baseTy ← parseType fuel
    let base ← parseExp fuel
    expect .comma "bitinsert"
    let valTy ← parseType fuel
    let val ← parseExp fuel
    expect .comma "bitinsert"
    let offTy ← parseType fuel
    let off ← parseExp fuel
    skipTrailingMetadata fuel
    return .bitinsert baseTy base valTy val offTy off
  | .ident "bitextract" =>
    let retTy ← parseType fuel
    expect .comma "bitextract"
    let srcTy ← parseType fuel
    let src ← parseExp fuel
    expect .comma "bitextract"
    let offTy ← parseType fuel
    let off ← parseExp fuel
    skipTrailingMetadata fuel
    return .bitextract retTy srcTy src offTy off
  | .ident "alloca" =>
    let _ ← tryEatIdent "inalloca"
    let (allocTy, scalableAlign?) ← parseTypeScalableAlign fuel (pref := true)
    let mut numElem : Option (LlvmType × Exp) := none
    let mut align? : Option Nat := none
    let mut addrSpace : Nat := 0
    let mut guard := 8
    while (← tryEat .comma) && guard > 0 do
      guard := guard - 1
      match ← peek with
      | .ident "align" =>
        let _ ← bump
        align? := some (← parseNatTok "alloca align")
      | .ident "addrspace" =>
        let _ ← bump
        expect .lparen "alloca addrspace"
        addrSpace ← parseNatTok "alloca addrspace"
        expect .rparen "alloca addrspace"
      | .metaId _ =>
        -- Rewind comma for skipTrailingMetadata
        modify fun st => { st with pos := st.pos - 1 }
        guard := 0
      | _ =>
        let cty ← parseType fuel
        let cexp ← parseExp fuel
        numElem := some (cty, cexp)
    skipTrailingMetadata fuel
    return .alloca allocTy numElem (align?.orElse fun _ => scalableAlign?) addrSpace
  | .ident "load" =>
    let _ ← tryEatIdent "atomic"
    let isVol ← tryEatIdent "volatile"
    let (ty, scalableAlign?) ← parseTypeScalableAlign fuel
    expect .comma "load"
    let ptrTy ← parseType fuel
    let ptrExp ← parseExp fuel
    let mut align? : Option Nat := none
    let mut noundef : Bool := false
    let mut md : List ValueAttr := []
    let mut guard := 16
    while (← tryEat .comma) && guard > 0 do
      guard := guard - 1
      match ← peek with
      | .ident "align" =>
        let _ ← bump
        align? := some (← parseNatTok "load align")
      | .metaId tag =>
        let _ ← bump
        if let some attr ← parseSingleMetaAttr fuel tag then
          if attr == .noundef then noundef := true
          else md := attr :: md
      | _ => guard := 0
    return .load ty ptrTy ptrExp (align?.orElse fun _ => scalableAlign?) isVol noundef md.reverse
  | .ident "store" =>
    let _ ← tryEatIdent "atomic"
    let isVol ← tryEatIdent "volatile"
    let (valTy, scalableAlign?) ← parseTypeScalableAlign fuel
    let valExp ← parseExp fuel
    expect .comma "store"
    let ptrTy ← parseType fuel
    let ptrExp ← parseExp fuel
    let mut align? : Option Nat := none
    if (← peek) == .comma && (← peekAt 1) == .ident "align" then
      let _ ← bump
      let _ ← bump
      align? := some (← parseNatTok "store align")
    skipTrailingMetadata fuel
    return .store valTy valExp ptrTy ptrExp (align?.orElse fun _ => scalableAlign?) isVol
  | .ident "getelementptr" =>
    let flags ← parseGEPFlags
    let baseTy ← parseType fuel
    expect .comma "gep"
    let ptrTy ← parseType fuel
    let ptrExp ← parseExp fuel
    let mut idxs : List (LlvmType × Exp) := []
    let mut guard := fuel
    while (← peek) == .comma && guard > 0 do
      guard := guard - 1
      match ← peekAt 1 with
      | .metaId _ => guard := 0
      | _ =>
        let _ ← bump
        let _ ← tryEatIdent "inrange"
        let ity ← parseType fuel
        let iexp ← parseExp fuel
        idxs := (ity, iexp) :: idxs
    skipTrailingMetadata fuel
    return .getelementptr flags baseTy ptrTy ptrExp idxs.reverse
  | .ident "extractvalue" =>
    let aggTy ← parseType fuel
    let agg ← parseExp fuel
    let mut idxs : List Nat := []
    let mut guard := 16
    while (← peek) == .comma && guard > 0 do
      guard := guard - 1
      match ← peekAt 1 with
      | .metaId _ => guard := 0
      | _ =>
        let _ ← bump
        idxs := (← parseNatTok "extractvalue idx") :: idxs
    skipTrailingMetadata fuel
    return .extractvalue aggTy agg idxs.reverse
  | .ident "insertvalue" =>
    let aggTy ← parseType fuel
    let agg ← parseExp fuel
    expect .comma "insertvalue"
    let valTy ← parseType fuel
    let val ← parseExp fuel
    let mut idxs : List Nat := []
    let mut guard := 16
    while (← peek) == .comma && guard > 0 do
      guard := guard - 1
      match ← peekAt 1 with
      | .metaId _ => guard := 0
      | _ =>
        let _ ← bump
        idxs := (← parseNatTok "insertvalue idx") :: idxs
    skipTrailingMetadata fuel
    return .insertvalue aggTy agg valTy val idxs.reverse
  | .ident "extractelement" =>
    let vecTy ← parseType fuel
    let vec ← parseExp fuel
    expect .comma "extractelement"
    let idxTy ← parseType fuel
    let idx ← parseExp fuel
    skipTrailingMetadata fuel
    return .extractelement vecTy vec idxTy idx
  | .ident "insertelement" =>
    let vecTy ← parseType fuel
    let vec ← parseExp fuel
    expect .comma "insertelement"
    let valTy ← parseType fuel
    let val ← parseExp fuel
    expect .comma "insertelement"
    let idxTy ← parseType fuel
    let idx ← parseExp fuel
    skipTrailingMetadata fuel
    return .insertelement vecTy vec valTy val idxTy idx
  | .ident "shufflevector" =>
    let vecTy ← parseType fuel
    let v1 ← parseExp fuel
    expect .comma "shufflevector"
    let _ ← parseType fuel
    let v2 ← parseExp fuel
    expect .comma "shufflevector"
    let maskTy ← parseType fuel -- mask vector type `<M x i32>`
    -- a scalable mask is stored for the known minimum (instantiation repeats it)
    let maskLen : Nat := match maskTy with | .vector m _ | .scalableVector m _ => m | _ => 0
    let maskExp ← parseExp fuel
    skipTrailingMetadata fuel
    let mask : List (Option Nat) := match maskExp with
      | .vector elems => elems.map fun (_, e) => match e with
        | .int n => if n ≥ 0 then some n.toNat else none
        | _ => none
      | .zeroinitializer => List.replicate maskLen (some 0)
      | .splat (_, .int n) => List.replicate maskLen (if n ≥ 0 then some n.toNat else none)
      | .splat (_, .poison) | .poison => List.replicate maskLen none
      | _ => []
    return .shufflevector vecTy v1 v2 mask
  | .ident "call" =>
    let fmf ← parseFMF
    -- Optional calling convention
    let cc ← parseCallingConv
    let retAttrs ← parseValueAttrs fuel
    let retTy ← parseRetType fuel
    -- Optional explicit function type `(argTys[, ...])` before `@callee` (the call's type must
    -- equal the callee's, LangRef `call`)
    let explicitTy? : Option (List LlvmType × Bool) ← do
      if ← tryEat .lparen then
        let mut tys : List LlvmType := []
        let mut va := false
        let mut g := fuel
        while !(← tryEat .rparen) && g > 0 do
          g := g - 1
          if ← tryEat .ellipsis then va := true
          else
            let t ← parseType fuel
            tys := t :: tys
          let _ ← tryEat .comma
        pure (some (tys.reverse, va))
      else pure none
    let callee ← parseExp fuel
    expect .lparen "call args"
    let mut args : List (LlvmType × Exp × List ValueAttr) := []
    if !(← tryEat .rparen) then
      let mut go := true
      let mut guard := fuel
      while go && guard > 0 do
        guard := guard - 1
        let ty ← parseType fuel
        let attrs ← parseValueAttrs fuel
        let e ← parseExp fuel
        args := (ty, e, attrs) :: args
        if ← tryEat .comma then go := true
        else expect .rparen "call args"; go := false
    -- Optional operand bundles `[ "tag"(ty1 e1, ...), ... ]`
    let mut bundles : List (String × List (LlvmType × Exp)) := []
    if ← tryEat .lbrack then
      if !(← tryEat .rbrack) then
        let mut goB := true
        let mut gB := fuel
        while goB && gB > 0 do
          gB := gB - 1
          let tag ← match ← bump with
            | .strLit s => pure s
            | t => throw s!"parse error (operand bundle): expected string tag, got {repr t}"
          expect .lparen "operand bundle args"
          let mut bargs : List (LlvmType × Exp) := []
          if !(← tryEat .rparen) then
            let mut goBA := true
            let mut gBA := fuel
            while goBA && gBA > 0 do
              gBA := gBA - 1
              let bty ← parseType fuel
              let be ← parseExp fuel
              bargs := (bty, be) :: bargs
              if ← tryEat .comma then goBA := true
              else expect .rparen "operand bundle args"; goBA := false
          bundles := (tag, bargs.reverse) :: bundles
          if ← tryEat .comma then goB := true
          else expect .rbrack "operand bundles"; goB := false
    -- Optional trailing call-site function attributes (`#0`, `nounwind`, `noreturn`, etc.)
    let mut isNoRet := false
    let mut noWrites := false
    let mut g2 := 16
    while g2 > 0 do
      g2 := g2 - 1
      match ← peek with
      | .attrGrp n =>
        let _ ← bump
        let st ← get
        if st.noReturnGrps.contains n then isNoRet := true
        if st.noWriteGrps.contains n then noWrites := true
      | .ident "noreturn" =>
        let _ ← bump
        isNoRet := true
      | .ident "readonly" | .ident "readnone" =>
        let _ ← bump; noWrites := true
      | .ident "memory" =>
        let _ ← bump
        if memoryEffectsNoWrite (← parenGroupToks fuel) then noWrites := true
      | .ident "nounwind" | .ident "willreturn"
      | .ident "convergent" | .ident "cold" | .ident "nobuiltin" | .ident "strictfp" =>
        let _ ← bump; skipParenGroup fuel
      | _ => g2 := 0
    let callMd ← parseTrailingValueAttrs fuel
    return .call retTy fmf callee args.reverse (retAttrs ++ callMd) bundles.reverse isNoRet
      { isTail := isTail, callingConv := cc, noWrites := noWrites,
        fnTy? := some (match explicitTy? with
          | some (tys, va) => .function retTy tys va
          | none => .function retTy (args.reverse.map (·.1)) false) }
  | tok => throw s!"parse error: unsupported instruction opcode {repr tok}"

/-- Parse a single non-terminator LLVM instruction. -/
def parseInstruction (fuel : Nat) : ParseM Instruction := do
  -- Handle optional `tail` / `musttail` / `notail` prefix on `call`
  let isTail1 ← tryEatIdent "tail"
  let isTail2 ← tryEatIdent "musttail"
  let _ ← tryEatIdent "notail"
  let isTail := isTail1 || isTail2
  let opTok ← bump
  match opTok with
  | .ident op =>
    if let some parseOp := intBinaryOpParser? op then
      let op ← parseOp
      let (ty, v1, v2) ← parseBinaryOperands fuel
      return .intBinaryOp op ty v1 v2
    else if let some parseOp := floatBinaryOpParser? op then
      let op ← parseOp
      let (ty, v1, v2) ← parseBinaryOperands fuel
      return .floatBinaryOp op ty v1 v2
    else if let some parseOp := conversionOpParser? op then
      let op ← parseOp
      let (fromTy, v, toTy) ← parseCastOperands fuel
      return .conversionOp op fromTy v toTy
    else parseOtherInstruction fuel isTail opTok
  | _ => parseOtherInstruction fuel isTail opTok

/-! ### Terminators and basic blocks -/

private def isTerminatorStart : Tok → Bool
  | .ident "ret" | .ident "br" | .ident "switch" | .ident "indirectbr"
  | .ident "unreachable" | .ident "resume" => true
  | _ => false

/-- Parse a block terminator. -/
def parseTerminator (fuel : Nat) : ParseM Terminator := do
  match ← bump with
  | .ident "ret" =>
    if ← tryEatIdent "void" then
      skipTrailingMetadata fuel
      return .retVoid
    else
      let ty ← parseType fuel
      let e ← parseExp fuel
      skipTrailingMetadata fuel
      return .ret (ty, e)
  | .ident "br" =>
    if ← tryEatIdent "label" then
      let dest ← parseRawLocalId "br label"
      skipTrailingMetadata fuel
      return .br dest
    else
      let _ ← parseType fuel -- `i1`
      let cond ← parseExp fuel
      expect .comma "condBr"
      expectIdent "label" "condBr true"
      let tDest ← parseRawLocalId "condBr true"
      expect .comma "condBr"
      expectIdent "label" "condBr false"
      let fDest ← parseRawLocalId "condBr false"
      skipTrailingMetadata fuel
      return .condBr cond tDest fDest
  | .ident "switch" =>
    let ty ← parseType fuel
    let cond ← parseExp fuel
    expect .comma "switch"
    expectIdent "label" "switch default"
    let dflt ← parseRawLocalId "switch default"
    expect .lbrack "switch cases"
    let mut cases : List (Int × BlockId) := []
    let mut guard := fuel
    while !(← tryEat .rbrack) && guard > 0 do
      guard := guard - 1
      let _ ← parseType fuel
      let v ← parseIntTok "switch case val"
      expect .comma "switch case"
      expectIdent "label" "switch case label"
      let lbl ← parseRawLocalId "switch case label"
      cases := (v, lbl) :: cases
    skipTrailingMetadata fuel
    return .switch ty cond dflt cases.reverse
  | .ident "indirectbr" =>
    let _ ← parseType fuel -- `ptr`
    let addr ← parseExp fuel
    expect .comma "indirectbr"
    expect .lbrack "indirectbr dests"
    let mut dests : List BlockId := []
    if !(← tryEat .rbrack) then
      let mut go := true
      let mut guard := fuel
      while go && guard > 0 do
        guard := guard - 1
        expectIdent "label" "indirectbr label"
        let lbl ← parseRawLocalId "indirectbr label"
        dests := lbl :: dests
        if ← tryEat .comma then go := true
        else expect .rbrack "indirectbr dests"; go := false
    skipTrailingMetadata fuel
    return .indirectBr addr dests.reverse
  | .ident "resume" =>
    let _ ← parseType fuel
    let _ ← parseExp fuel
    skipTrailingMetadata fuel
    return .unreachable
  | .ident "unreachable" =>
    skipTrailingMetadata fuel
    return .unreachable
  | tok => throw s!"parse error: expected terminator, got {repr tok}"

/-- Check whether the current position starts a basic block label (`name:` or `0:`). -/
private def isBlockLabelStart : ParseM Bool := do
  match (← peek), (← peekAt 1) with
  | .ident _, .colon => return true
  | .intLit _, .colon => return true
  | _, _ => return false

private def parseBlockLabel : ParseM BlockId := do
  let t ← bump
  expect .colon "block label"
  match t with
  | .ident s => return .name s
  | .intLit n => return .anonymous n.toNat
  | _ => throw s!"parse error: invalid block label {repr t}"

/-- Parse an `invoke` or `callbr` terminator, desugaring into a `call` instruction + `br label %normal`. -/
private def parseInvoke (fuel : Nat) (iid? : Option InstructionId) :
    ParseM ((InstructionId × Instruction) × Terminator) := do
  let isCallBr ← tryEatIdent "callbr"
  if !isCallBr then expectIdent "invoke" "invoke"
  let fmf ← parseFMF
  let cc ← parseCallingConv
  let retAttrs ← parseValueAttrs fuel
  let retTy ← parseRetType fuel
  -- optional explicit function type, as for `call` (`CallSiteInfo.fnTy?`)
  let explicitTy? : Option (List LlvmType × Bool) ← do
    if ← tryEat .lparen then
      let mut tys : List LlvmType := []
      let mut va := false
      let mut g := fuel
      while !(← tryEat .rparen) && g > 0 do
        g := g - 1
        if ← tryEat .ellipsis then va := true
        else
          let t ← parseType fuel
          tys := t :: tys
        let _ ← tryEat .comma
      pure (some (tys.reverse, va))
    else pure none
  let callee ← parseExp fuel
  expect .lparen "invoke args"
  let mut args : List (LlvmType × Exp × List ValueAttr) := []
  if !(← tryEat .rparen) then
    let mut go := true
    let mut guard := fuel
    while go && guard > 0 do
      guard := guard - 1
      let ty ← parseType fuel
      let attrs ← parseValueAttrs fuel
      let e ← parseExp fuel
      args := (ty, e, attrs) :: args
      if ← tryEat .comma then go := true
      else expect .rparen "invoke args"; go := false
  let mut isNoRet := false
  let mut gA := 16
  while gA > 0 do
    gA := gA - 1
    match ← peek with
    | .attrGrp n =>
      let _ ← bump
      let st ← get
      if st.noReturnGrps.contains n then isNoRet := true
    | .ident "noreturn" => let _ ← bump; isNoRet := true
    | .ident "nounwind" | .ident "readonly" | .ident "readnone" | .ident "willreturn" | .ident "nobuiltin"
    | .ident "memory" | .ident "convergent" | .ident "cold" | .ident "strictfp" => let _ ← bump; skipParenGroup fuel
    | _ => gA := 0
  expectIdent "to" "invoke to"
  expectIdent "label" "invoke normal label"
  let normalLbl ← parseRawLocalId "invoke normal label"
  if isCallBr then
    -- `callbr ... to label %normal [label %indirect1, ...]`
    if ← tryEat .lbrack then
      let mut gCB := fuel
      while !(← tryEat .rbrack) && gCB > 0 do
        gCB := gCB - 1
        let _ ← bump
  else
    expectIdent "unwind" "invoke unwind"
    expectIdent "label" "invoke unwind label"
    let _ ← parseRawLocalId "invoke unwind label"
  skipTrailingMetadata fuel
  let iid ← match iid? with
    | some id => pure id
    | none => match retTy with | .void => freshVoidId | .ret _ => pure (InstructionId.id (← freshAnonId))
  let fnTy := match explicitTy? with
    | some (tys, va) => LlvmType.function retTy tys va
    | none => .function retTy (args.reverse.map (·.1)) false
  return ((iid, .call retTy fmf callee args.reverse retAttrs [] isNoRet
    { callingConv := cc, fnTy? := some fnTy }), .br normalLbl)

/-- Parse a single basic block (with explicit or implicit label). -/
def parseBlock (fuel : Nat) (isFirst : Bool) : ParseM Block := do
  let bid ←
    if ← isBlockLabelStart then parseBlockLabel
    else if isFirst then
      -- LLVM gives an unlabeled entry block the next unnamed slot number (%0, or %N after N
      -- unnamed parameters), and `phi`/`br` refer to it by that number.
      freshAnonId
    else throw s!"parse error: expected block label, got {repr (← peek)}"
  let mut code : List (InstructionId × Instruction) := []
  let mut term? : Option (InstructionId × Terminator) := none
  let mut guard := fuel
  while term?.isNone && guard > 0 do
    guard := guard - 1
    let p0 := (← get).pos
    let n0 := code.length
    let t0 ← peek
    if isTerminatorStart t0 then
      let term ← parseTerminator fuel
      let vid ← freshVoidId
      term? := some (vid, term)
    else if t0 == .ident "invoke" || t0 == .ident "callbr" then
      let (callPair, brTerm) ← parseInvoke fuel none
      code := callPair :: code
      let vid ← freshVoidId
      term? := some (vid, brTerm)
    else if t0 == .ident "landingpad" then
      let _ ← bump
      let lpTy ← parseType fuel
      let mut gLP := 16
      while gLP > 0 do
        gLP := gLP - 1
        match ← peek with
        | .ident "cleanup" => let _ ← bump
        | .ident "catch" | .ident "filter" =>
          let _ ← bump; let _ ← parseType fuel; let _ ← parseExp fuel
        | _ => gLP := 0
      let iid ← pure (InstructionId.id (← freshAnonId))
      code := (iid, .freeze (lpTy, .poison)) :: code
    else
      match t0, (← peekAt 1) with
      | .localId id, .eq =>
        let _ ← bump -- `%id`
        let _ ← bump -- `=`
        if (← peek) == .ident "invoke" || (← peek) == .ident "callbr" then
          let (callPair, brTerm) ← parseInvoke fuel (some (.id id))
          code := callPair :: code
          let vid ← freshVoidId
          term? := some (vid, brTerm)
        else if (← peek) == .ident "landingpad" then
          let _ ← bump
          let lpTy ← parseType fuel
          -- Skip `cleanup` / `catch <ty> <val>` / `filter <ty> <val>` clauses
          let mut gLP := 16
          while gLP > 0 do
            gLP := gLP - 1
            match ← peek with
            | .ident "cleanup" => let _ ← bump
            | .ident "catch" | .ident "filter" =>
              let _ ← bump; let _ ← parseType fuel; let _ ← parseExp fuel
            | _ => gLP := 0
          code := (.id id, .freeze (lpTy, .poison)) :: code
        else
          let instr ← parseInstruction fuel
          code := (.id id, instr) :: code
      | _, _ =>
        let instr ← parseInstruction fuel
        let iid ← match instr with
          | .store .. | .call .void .. => freshVoidId
          | _ => pure (.id (← freshAnonId))
        code := (iid, instr) :: code
    let p1 := (← get).pos
    let line := (← get).lines.getD p0 0
    if code.length != n0 then
      match code with
      | (iid, _) :: _ =>
        modify fun st => { st with curSrc := st.curSrc.push { iid, startTok := p0, endTok := p1, line } }
      | [] => pure ()
    match term? with
    | some (tid, _) =>
      modify fun st => { st with curSrc := st.curSrc.push { iid := tid, startTok := p0, endTok := p1, line } }
    | none => pure ()
  match term? with
  | some term => return { id := bid, code := code.reverse, terminator := term }
  | none => throw s!"parse error: block '{bid.toString}' missing terminator"

end LeanNanoLlvm.AST.Parser
