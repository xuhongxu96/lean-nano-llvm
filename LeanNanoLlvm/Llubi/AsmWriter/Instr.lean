import LeanNanoLlvm.Llubi.AsmWriter.Parse

/-! # Llubi AsmWriter: Instruction Printing -/

namespace LeanNanoLlvm.Llubi

open LeanNanoLlvm.AST
open LeanNanoLlvm.AST.Parser

/-! ### Instruction printing -/

/-- Implicit information (from the resolved AST) needed to print an instruction. -/
structure InstrHints where
  /-- Alignment to print when the source omits `align` (for `alloca`/`load`/`store`). -/
  defaultAlign? : Option Nat := none

private def joinSp (xs : List String) : String := " ".intercalate (xs.filter (!·.isEmpty))

/-- Find the next top-level comma (or `stop`) from `i`. -/
private def skipToCommaF (fuel : Nat) (c : WCtx) (i stop : Nat) (depth : Nat := 0) : Nat :=
  match fuel with
  | 0 => stop
  | fuel + 1 =>
    if i ≥ stop then stop
    else match c.tok i with
      | .comma => if depth == 0 then i else skipToCommaF fuel c (i + 1) stop depth
      | .lparen | .lbrack | .lbrace | .lpacked | .langle => skipToCommaF fuel c (i + 1) stop (depth + 1)
      | .rparen | .rbrack | .rbrace | .rpacked | .rangle =>
        skipToCommaF fuel c (i + 1) stop (if depth == 0 then 0 else depth - 1)
      | _ => skipToCommaF fuel c (i + 1) stop depth

/-- `skipToCommaF` with the full recursion budget `c.fuel`. -/
private def skipToComma (c : WCtx) (i stop : Nat) (depth : Nat := 0) : Nat :=
  skipToCommaF c.fuel c i stop (depth := depth)

/-- Metadata kind ordering (`LLVMContext` fixed kind IDs) used to sort attachments. -/
def mdKindOrder (nm : String) : Nat :=
  let kinds := ["dbg", "tbaa", "prof", "fpmath", "range", "tbaa.struct", "invariant.load",
    "alias.scope", "noalias", "nontemporal", "llvm.mem.parallel_loop_access", "nonnull",
    "dereferenceable", "dereferenceable_or_null", "make.implicit", "unpredictable",
    "invariant.group", "align", "llvm.loop", "type", "section_prefix", "absolute_symbol",
    "associated", "callees", "irr_loop", "llvm.access.group", "callback",
    "llvm.preserve.access.index", "vcall_visibility", "noundef", "annotation", "nosanitize",
    "func_sanitize", "exclude", "memprof", "callsite", "kcfi_type", "pcsections", "DIAssignID",
    "coro.outside.frame", "mmra", "noalias.addrspace"]
  match kinds.idxOf? nm with
  | some k => k
  | none => 1000

/-- Parse trailing `, !kind !N` attachments from `i` (up to `stop`). -/
def parseAttachmentsF (fuel : Nat) (c : WCtx) (i stop : Nat) (acc : List (String × String) := []) : List (String × String) × Nat :=
  match fuel with
  | 0 => (acc, i)
  | fuel + 1 =>
    if i + 1 < stop && c.tok i == .comma then
      match c.tok (i + 1) with
      | .metaId kind =>
        let (r, j) := mdRefAt c (i + 2)
        parseAttachmentsF fuel c j stop (acc ++ [(kind, r)])
      | _ => (acc, i)
    else (acc, i)

/-- `parseAttachmentsF` with the full recursion budget `c.fuel`. -/
def parseAttachments (c : WCtx) (i stop : Nat) (acc : List (String × String) := []) : List (String × String) × Nat :=
  parseAttachmentsF c.fuel c i stop (acc := acc)

/-- Print sorted metadata attachments (excluding `!dbg`, which LLVM prints last anyway). -/
def printAttachments (atts : List (String × String)) : String :=
  let sorted := atts.mergeSort (fun a b => mdKindOrder a.1 ≤ mdKindOrder b.1)
  String.join (sorted.map fun (k, r) => s!", !{k} {r}")

mutual
/-- Generic operand-list printer: prints `T v` pairs, untyped values (using the last type),
labels, keywords and punctuation until `stop`. -/
def printGenericF (fuel : Nat) (c : WCtx) (i stop : Nat) (cur : PTy) (rawInts : Bool) (acc : String) : String × Nat :=
  match fuel with
  | 0 => (acc, i)
  | fuel + 1 =>
    if i ≥ stop then (acc, i) else
    match c.tok i with
    | .comma =>
      match c.tok (i + 1) with
      | .metaId _ => (acc, i) -- metadata attachments
      | _ => printGenericF fuel c (i + 1) stop cur rawInts (acc ++ ",")
    | .ident "to" =>
      match parseTyAt c (i + 1) with
      | some (t, j) => printGenericF fuel c j stop t rawInts (acc ++ " to " ++ t.print)
      | none => printGenericF fuel c (i + 1) stop cur rawInts (acc ++ " to")
    | .ident "align" =>
      match c.tok (i + 1) with
      | .intLit n => printGenericF fuel c (i + 2) stop cur rawInts (acc ++ s!" align {n}")
      | _ => printGenericF fuel c (i + 1) stop cur rawInts (acc ++ " align")
    | .ident "label" =>
      match c.tok (i + 1) with
      | .localId b => printGenericF fuel c (i + 2) stop cur rawInts (acc ++ " label " ++ c.loc b)
      | _ => printGenericF fuel c (i + 1) stop cur rawInts (acc ++ " label")
    | .lbrack =>
      if (parseTyAt c i).isSome then printTypedF fuel c i stop cur rawInts acc else
      -- phi incoming `[ v, %bb ]`
      match parseValAt c cur (i + 1) with
      | some (v, j) =>
        if c.tok j == .comma then
          match c.tok (j + 1), c.tok (j + 2) with
          | .localId b, .rbrack =>
            printGenericF fuel c (j + 3) stop cur rawInts
              (acc ++ s!" [ {printConst c cur (canon c cur v)}, {c.loc b} ]")
          | _, _ => printGenericF fuel c (i + 1) stop cur rawInts (acc ++ " [")
        else printGenericF fuel c (i + 1) stop cur rawInts (acc ++ " [")
      | none => printGenericF fuel c (i + 1) stop cur rawInts (acc ++ " [")
    | _ => printTypedF fuel c i stop cur rawInts acc

/-- Helper of `printGeneric`: a `T v` pair, a bare type, or an untyped value. -/
def printTypedF (fuel : Nat) (c : WCtx) (i stop : Nat) (cur : PTy) (rawInts : Bool) (acc : String) : String × Nat :=
  match fuel with
  | 0 => (acc, i)
  | fuel + 1 =>
      match parseTyAt c i with
      | some (t, j) =>
        -- `T v` (or a bare type such as `alloca T`)
        let (attrs, j2) := collectAttrs c j
        if startsValue c j2 then
          match parseValAt c t j2 with
          | some (v, k) =>
            printGenericF fuel c k stop t rawInts
              (acc ++ " " ++ joinSp ([t.print] ++ attrs ++ [printConst c t (canon c t v)]))
          | none => printGenericF fuel c j stop t rawInts (acc ++ " " ++ t.print)
        else printGenericF fuel c j2 stop t rawInts (acc ++ " " ++ joinSp ([t.print] ++ attrs))
      | none =>
        if rawInts then
          match c.tok i with
          | .intLit n => printGenericF fuel c (i + 1) stop cur rawInts (acc ++ s!" {n}")
          | _ =>
            match parseValAt c cur i with
            | some (v, k) => printGenericF fuel c k stop cur rawInts (acc ++ " " ++ printConst c cur (canon c cur v))
            | none => printGenericF fuel c (i + 1) stop cur rawInts acc
        else
          match parseValAt c cur i with
          | some (v, k) => printGenericF fuel c k stop cur rawInts (acc ++ " " ++ printConst c cur (canon c cur v))
          | none =>
            match c.tok i with
            | .ident s => printGenericF fuel c (i + 1) stop cur rawInts (acc ++ " " ++ s)
            | .intLit n => printGenericF fuel c (i + 1) stop cur rawInts (acc ++ s!" {n}")
            | .lparen => printGenericF fuel c (i + 1) stop cur rawInts (acc ++ " (")
            | .rparen => printGenericF fuel c (i + 1) stop cur rawInts (acc ++ ")")
            | .rbrack => printGenericF fuel c (i + 1) stop cur rawInts (acc ++ " ]")
            | _ => printGenericF fuel c (i + 1) stop cur rawInts acc
end

/-- Generic operand-list printer (see `printGenericF`). -/
def printGeneric (c : WCtx) (i stop : Nat) (cur : PTy) (rawInts : Bool) (acc : String) :
    String × Nat :=
  printGenericF c.fuel c i stop cur rawInts acc

/-- `Intrinsic::getMangledTypeStr`. -/
def mangleTy (c : WCtx) : PTy → String
  | .int w => s!"i{w}"
  | .byte w => s!"b{w}"
  | .float .half => "f16"
  | .float .bfloat => "bf16"
  | .float .float => "f32"
  | .float .double => "f64"
  | .float .fp128 => "f128"
  | .float .x86_fp80 => "f80"
  | .float .ppc_fp128 => "ppcf128"
  | .ptr as => s!"p{as}"
  | .vec sc n e => (if sc then "nxv" else "v") ++ toString n ++ mangleTy c e
  | .arr n e => s!"a{n}" ++ mangleTy c e
  | .struct _ fs => "sl_" ++ String.join (fs.map (mangleTy c)) ++ "s"
  | .named nm => "s_" ++ nm.toString
  | .void => "isVoid"
  | t => t.print

/-- Overloaded-type positions of intrinsics (`-1` = return type, `k` = argument `k`), used to
re-mangle intrinsic names as LLVM's IR parser does. -/
def intrinsicOverloads : List (String × List Int) :=
  [("llvm.expect.with.probability", [-1]), ("llvm.expect", [-1]),
   ("llvm.experimental.vector.match", [0, 1]),
   ("llvm.experimental.vp.strided.load", [-1, 0, 1]),
   ("llvm.experimental.vp.strided.store", [0, 1, 2]),
   ("llvm.get.active.lane.mask", [-1, 0]),
   ("llvm.mask.beforefirst", [-1]),
   ("llvm.masked.compressstore", [0, 1]), ("llvm.masked.expandload", [-1, 0]),
   ("llvm.masked.gather", [-1, 0]), ("llvm.masked.scatter", [0, 1]),
   ("llvm.masked.load", [-1, 0]), ("llvm.masked.store", [0, 1]),
   ("llvm.matrix.column.major.store", [0, 2]), ("llvm.matrix.column.major.load", [-1, 1]),
   ("llvm.memcpy.inline", [0, 1, 2]), ("llvm.memcpy", [0, 1, 2]), ("llvm.memmove", [0, 1, 2]),
   ("llvm.memset.inline", [0, 2]), ("llvm.memset", [0, 2]),
   ("llvm.scmp", [-1, 0]), ("llvm.ucmp", [-1, 0]),
   ("llvm.speculative.load", [-1, 0]), ("llvm.ssa.copy", [-1]), ("llvm.stepvector", [-1]),
   ("llvm.umin", [-1]), ("llvm.umax", [-1]), ("llvm.smin", [-1]), ("llvm.smax", [-1]),
   ("llvm.vector.interleave2", [-1]), ("llvm.vector.interleave3", [-1]),
   ("llvm.vector.interleave4", [-1]), ("llvm.vector.interleave5", [-1]),
   ("llvm.vector.interleave6", [-1]), ("llvm.vector.interleave7", [-1]),
   ("llvm.vector.interleave8", [-1]),
   ("llvm.vector.deinterleave2", [0]), ("llvm.vector.deinterleave3", [0]),
   ("llvm.vector.deinterleave4", [0]),
   ("llvm.vector.reverse", [-1]),
   ("llvm.vp.gather", [-1, 0]), ("llvm.vp.scatter", [0, 1]), ("llvm.vp.load", [-1, 0]),
   ("llvm.vp.store", [0, 1]), ("llvm.vp.merge", [-1]), ("llvm.vp.select", [-1])]

/-- Re-mangle an intrinsic callee name (`@llvm.vp.load` → `@llvm.vp.load.v4i32.p0`). -/
def remangleIntrinsic (c : WCtx) (callee : String) (ret : PTy) (args : List PTy) : String :=
  if !callee.startsWith "@llvm." then callee else
  let nm := (callee.drop 1).toString
  let cands := intrinsicOverloads.filter fun (base, _) => nm == base || nm.startsWith (base ++ ".")
  -- choose the longest matching base
  match cands.foldl (fun (acc : Option (String × List Int)) cand =>
      match acc with
      | some a => if cand.1.length > a.1.length then some cand else acc
      | none => some cand) none with
  | none => callee
  | some (base, pos) =>
    let tys := pos.map fun k => if k < 0 then ret else args.getD k.toNat .void
    "@" ++ base ++ String.join (tys.map fun t => "." ++ mangleTy c t)

/-- Print the arguments of a call `(...)` starting after `(`; returns text and position after `)`. -/
def printCallArgs (c : WCtx) (i : Nat) (callee : String) : String × List PTy × Nat :=
  let isFPClass := callee.startsWith "@llvm.is.fpclass"
  let rec go (fuel : Nat) (j : Nat) (idx : Nat) (acc : List String) (tys : List PTy) : List String × List PTy × Nat :=
    match fuel with
    | 0 => (acc, tys, j)
    | fuel + 1 =>
      if c.tok j == .rparen then (acc, tys, j + 1)
      else if c.tok j == .eof then (acc, tys, j)
      else
        match parseTyAt c j with
        | some (t, k) =>
          let (attrs, k2) := collectAttrs c k
          match parseValAt c t k2 with
          | some (v, l) =>
            let cv := canon c t v
            let comment :=
              if isFPClass && idx == 1 then
                match cv with
                | CVal.int m => s!"/* {fpClassTestString m.toNat} */ "
                | _ => ""
              else ""
            let item := comment ++ joinSp ([t.print] ++ attrs ++ [printConst c t cv])
            let next := if c.tok l == .comma then l + 1 else l
            go fuel next (idx + 1) (acc ++ [item]) (tys ++ [t])
          | none => (acc, tys, k2)
        | none => (acc, tys, j + 1)
  let (items, tys, j) := go c.fuel i 0 [] []
  (", ".intercalate items, tys, j)

/-- Print operand bundles `[ "tag"(T v, ...), ... ]` starting at `[`. -/
def printBundles (c : WCtx) (i : Nat) : String × Nat :=
  let rec goBundle (fuel : Nat) (j : Nat) (acc : List String) : List String × Nat :=
    match fuel with
    | 0 => (acc, j)
    | fuel + 1 =>
      match c.tok j with
      | .strLit tag =>
        if c.tok (j + 1) == .lparen then
          let rec goOps (fuel : Nat) (k : Nat) (ops : List String) : List String × Nat :=
            match fuel with
            | 0 => (ops, k)
            | fuel + 1 =>
              if c.tok k == .rparen then (ops, k + 1)
              else
                match parseTyAt c k with
                | some (t, l) =>
                  match parseValAt c t l with
                  | some (v, m) =>
                    let next := if c.tok m == .comma then m + 1 else m
                    goOps fuel next (ops ++ [printTypedOperand c t v])
                  | none => (ops, l)
                | none => (ops, k + 1)
          let (ops, k) := goOps c.fuel (j + 2) []
          let b := s!"\"{tag}\"({", ".intercalate ops})"
          if c.tok k == .comma then goBundle fuel (k + 1) (acc ++ [b]) else (acc ++ [b], k)
        else (acc, j + 1)
      | _ => (acc, j)
  let (bs, j) := goBundle c.fuel (i + 1) []
  let j' := if c.tok j == .rbrack then j + 1 else j
  (s!"[ {", ".intercalate bs} ]", j')

/-- Print a `call` (after an optional `%x = ` prefix) from token `i`. -/
def printCall (c : WCtx) (i stop : Nat) : String :=
  -- prefix keywords: tail markers, `call`, FMF, calling convention, return attributes
  let rec pre (fuel : Nat) (j : Nat) (acc : List String) : List String × Nat :=
    match fuel with
    | 0 => (acc, j)
    | fuel + 1 =>
      match c.tok j with
      | .ident s =>
        if s ∈ ["tail", "musttail", "notail", "call", "invoke", "callbr"] then pre fuel (j + 1) (acc ++ [s])
        else if flagWords.contains s then
          let (fs, k) := collectFlags c j
          pre fuel k (acc ++ canonFlags fs)
        else if s.endsWith "cc" && !(parseTyAt c j).isSome then pre fuel (j + 1) (acc ++ [s])
        else if s == "cc" then
          match c.tok (j + 1) with
          | .intLit n => pre fuel (j + 2) (acc ++ [s!"cc {n}"])
          | _ => pre fuel (j + 1) (acc ++ [s])
        else (acc, j)
      | _ => (acc, j)
  let (preWords, j0) := pre c.fuel i []
  let (retAttrs, j1) := collectAttrs c j0
  match parseTyAt c j1 with
  | none => joinSp preWords
  | some (retTy, j2) =>
    -- optional explicit function type
    let (fnTy?, j3) : Option PTy × Nat :=
      if c.tok j2 == .lparen then
        let rec goP (fuel : Nat) (k : Nat) (ps : List PTy) : List PTy × Bool × Nat :=
          match fuel with
          | 0 => (ps, false, k)
          | fuel + 1 =>
            match c.tok k with
            | .rparen => (ps, false, k + 1)
            | .ellipsis => (ps, true, if c.tok (k + 1) == .rparen then k + 2 else k + 1)
            | .comma => goP fuel (k + 1) ps
            | _ =>
              match parseTyAt c k with
              | some (t, l) => goP fuel l (ps ++ [t])
              | none => (ps, false, k + 1)
        let (ps, va, k) := goP c.fuel (j2 + 1) []
        (some (.fn retTy ps va), k)
      else (none, j2)
    let (calleeStr, j4) :=
      if c.tok j3 == .ident "asm" then
        -- inline asm: `asm [sideeffect] [alignstack] [inteldialect] [unwind] "code", "constraints"`
        let rec goAsm (fuel : Nat) (k : Nat) (acc : List String) : List String × Nat :=
          match fuel with
          | 0 => (acc, k)
          | fuel + 1 =>
            match c.tok k with
            | .ident w => if w ∈ ["sideeffect", "alignstack", "inteldialect", "unwind"] then goAsm fuel (k + 1) (acc ++ [w]) else (acc, k)
            | _ => (acc, k)
        let (flags, k1) := goAsm c.fuel (j3 + 1) []
        match c.tok k1, c.tok (k1 + 1), c.tok (k1 + 2) with
        | .strLit code, .comma, .strLit cons =>
          (joinSp (["asm"] ++ flags ++ [s!"\"{code}\", \"{cons}\""]), k1 + 3)
        | _, _, _ => ("asm", k1)
      else
      match parseValAt c (.ptr 0) j3 with
      | some (v, k) => (printConst c (.ptr 0) v, k)
      | none => ("", j3 + 1)
    let declVarArg := match c.fnTypes.find? (fun (n, _) => "@" ++ n == calleeStr ||
        printLLVMName "@" n == calleeStr) with
      | some (_, .function _ _ va) => va
      | _ => false
    let tyStr := match fnTy? with
      | some ft@(.fn _ _ true) => ft.print
      | some ft@(.fn _ _ _) => if calleeStr.startsWith "asm" then ft.print else retTy.print
      -- without an explicit type the call's type is the non-variadic type of its arguments,
      -- whatever the callee's; LLVM prints only `ret` then
      | _ => let _ := declVarArg; retTy.print
    let (argStr, argTys, j5) :=
      if c.tok j4 == .lparen then printCallArgs c (j4 + 1) calleeStr else ("", [], j4)
    let calleeStr := remangleIntrinsic c calleeStr retTy argTys
    let (fnAttrs0, j6) := collectAttrs c j5
    -- call-site function attributes print as an attribute group `#N`, numbered by the slot
    -- tracker; mark them with their canonical key, resolved to a number by the caller
    let fnAttrs := if fnAttrs0.isEmpty then [] else ["#⟦" ++ attrSetKey c fnAttrs0 ++ "⟧"]
    let (bundleStr, j7) := if c.tok j6 == .lbrack then printBundles c j6 else ("", j6)
    let (atts, _) := parseAttachments c j7 stop
    joinSp (preWords ++ retAttrs ++ [tyStr, s!"{calleeStr}({argStr})"] ++ fnAttrs ++ [bundleStr])
      ++ printAttachments atts

/-- Print the instruction whose tokens are `[start, stop)` (LLVM `Instruction::print` text,
including the two-space indentation). -/
def printInstruction (c0 : WCtx) (start stop : Nat) (hints : InstrHints := {})
    (iid? : Option InstructionId := none) : String :=
  let c := { c0 with limit := stop }
  let (namePrefix, i0) : String × Nat :=
    match c.tok start, c.tok (start + 1) with
    | .localId id, .eq => (c.loc id ++ " = ", start + 2)
    | _, _ =>
      match iid? with
      | some (.id rid) => (c.loc rid ++ " = ", start)
      | _ => ("", start)
  let body : String :=
    match c.tok i0 with
    | .ident op =>
      if op ∈ ["call", "tail", "musttail", "notail"] then printCall c i0 stop
      else if op == "callbr" then
        -- `callbr T callee(args) to label %d [label %a, ...]`
        let rec findToCb (fuel : Nat) (k : Nat) : Nat :=
          match fuel with
          | 0 => stop
          | fuel + 1 =>
            if k ≥ stop then stop else if c.tok k == .ident "to" then k else findToCb fuel (k + 1)
        let toPos := findToCb c.fuel i0
        let callText := printCall { c with limit := toPos } i0 toPos
        let dflt := match c.tok (toPos + 1), c.tok (toPos + 2) with
          | .ident "label", .localId b => c.loc b
          | _, _ => ""
        let rec labelsCb (fuel : Nat) (m : Nat) (acc : List String) : List String :=
          match fuel with
          | 0 => acc
          | fuel + 1 =>
            match c.tok m, c.tok (m + 1) with
            | .ident "label", .localId b =>
              let acc' := acc ++ [s!"label {c.loc b}"]
              if c.tok (m + 2) == .comma then labelsCb fuel (m + 3) acc' else acc'
            | _, _ => acc
        let ind := labelsCb c.fuel (toPos + 4) []
        callText ++ "\n          to label " ++ dflt ++ " [" ++ ", ".intercalate ind ++ "]"
      else if op == "invoke" then
        -- `invoke T callee(args) to label %n unwind label %u`
        let rec findTo (fuel : Nat) (k : Nat) : Nat :=
          match fuel with
          | 0 => stop
          | fuel + 1 =>
            if k ≥ stop then stop else if c.tok k == .ident "to" then k else findTo fuel (k + 1)
        let toPos := findTo c.fuel i0
        let callText := printCall { c with limit := toPos } i0 toPos
        let callText := if callText.startsWith "invoke" then callText else callText
        let (rest, _) := printGeneric c toPos stop .void false ""
        callText ++ "\n         " ++ rest
      else if op == "switch" then
        -- switch T v, label %d [ T v, label %x ... ]
        match parseTyAt c (i0 + 1) with
        | some (t, j) =>
          match parseValAt c t j with
          | some (v, k) =>
            let (dflt, k2) : String × Nat :=
              match c.tok (k + 1), c.tok (k + 2) with
              | .ident "label", .localId b => (c.loc b, k + 3)
              | _, _ => ("", k + 1)
            let rec cases (fuel : Nat) (m : Nat) (acc : List String) : List String × Nat :=
              match fuel with
              | 0 => (acc, m)
              | fuel + 1 =>
                match parseTyAt c m with
                | some (ct, m1) =>
                  match parseValAt c ct m1 with
                  | some (cv, m2) =>
                    match c.tok (m2 + 1), c.tok (m2 + 2) with
                    | .ident "label", .localId b =>
                      cases fuel (m2 + 3) (acc ++ [s!"    {printTypedOperand c ct cv}, label {c.loc b}\n"])
                    | _, _ => (acc, m)
                  | none => (acc, m)
                | none => (acc, m)
            let (cs, mEnd) := cases c.fuel (k2 + 1) []
            -- metadata attachments after the closing `]` (`!prof`, `!make.implicit`, ...)
            let (atts, _) := if c.tok mEnd == .rbrack then parseAttachments c (mEnd + 1) stop else ([], mEnd)
            s!"switch {printTypedOperand c t v}, label {dflt} [\n" ++ String.join cs ++ "  ]" ++ printAttachments atts
          | none => "switch"
        | none => "switch"
      else if op == "indirectbr" then
        match parseTyAt c (i0 + 1) with
        | some (t, j) =>
          match parseValAt c t j with
          | some (v, k) =>
            let rec labels (fuel : Nat) (m : Nat) (acc : List String) : List String :=
              match fuel with
              | 0 => acc
              | fuel + 1 =>
                match c.tok m, c.tok (m + 1) with
                | .ident "label", .localId b =>
                  let acc' := acc ++ [s!"label {c.loc b}"]
                  if c.tok (m + 2) == .comma then labels fuel (m + 3) acc' else acc'
                | _, _ => acc
            s!"indirectbr {printTypedOperand c t v}, [{", ".intercalate (labels c.fuel (k + 2) [])}]"
          | none => "indirectbr"
        | none => "indirectbr"
      else if op == "shufflevector" then
        -- two typed vector operands then the mask (printed via `printShuffleMask`)
        let (s1, j1) := printGeneric c (i0 + 1) (skipToComma c (i0 + 1) stop) .void false ""
        let j1' := j1 + 1
        let e2 := skipToComma c j1' stop
        let (s2, _) := printGeneric c j1' e2 .void false ""
        let maskStr :=
          match parseTyAt c (e2 + 1) with
          | some (mt, k) =>
            match parseValAt c mt k with
            | some (mv, _) =>
              let elems : List (Option Int) := match mv with
                | .agg es => es.map fun (p : PTy × CVal) => match p.2 with | CVal.int n => some n | _ => none
                | .zero => List.replicate (match mt with | .vec _ n _ => n | _ => 0) (some 0)
                | .poison | .undef => List.replicate (match mt with | .vec _ n _ => n | _ => 0) none
                | .splat _ (CVal.int n) => List.replicate (match mt with | .vec _ n _ => n | _ => 0) (some n)
                | _ => []
              let body :=
                if elems.all (· == some 0) then "zeroinitializer"
                else if elems.all (·.isNone) then "poison"
                else "<" ++ ", ".intercalate (elems.map fun (o : Option Int) => match o with
                  | some n => s!"i32 {n}" | _ => "i32 poison") ++ ">"
              s!"{mt.print} {body}"
            | none => ""
          | none => ""
        s!"shufflevector{s1},{s2}, {maskStr}"
      else
        let (flags, j) := collectFlags c (i0 + 1)
        let isVol := c.tok j == .ident "volatile"
        let j' := if isVol then j + 1 else j
        let opWords := [op] ++ canonFlags flags ++ (if isVol then ["volatile"] else [])
        let rawInts := op == "extractvalue" || op == "insertvalue"
        -- operands end at metadata attachments
        let rec findAttach (fuel : Nat) (k : Nat) : Nat :=
          match fuel with
          | 0 => stop
          | fuel + 1 =>
            if k ≥ stop then stop
            else if c.tok k == .comma && (match c.tok (k + 1) with | .metaId _ => true | _ => false)
              then k else findAttach fuel (k + 1)
        let opEnd := findAttach c.fuel j'
        -- predicates for icmp/fcmp
        let (predWords, j2) : List String × Nat :=
          if op == "icmp" || op == "fcmp" then
            match c.tok j' with
            | .ident p => ([p], j' + 1)
            | _ => ([], j')
          else ([], j')
        let (operands0, _) := printGeneric c j2 opEnd .void rawInts ""
        -- `alloca T, i32 1` prints as `alloca T`
        let operands :=
          if op == "alloca" then
            match operands0.splitOn ", i32 1" with
            | [a, b] => if b.isEmpty || b.startsWith "," then a ++ b else operands0
            | _ => operands0
          else operands0
        let hasAlign := (List.range (opEnd - j2)).any fun d => c.tok (j2 + d) == .ident "align"
        let alignStr :=
          if !hasAlign && (op == "load" || op == "store" || op == "alloca") then
            match hints.defaultAlign? with
            | some a => s!", align {a}"
            | none => ""
          else ""
        -- the source tokens of `addrspace(N)` are re-joined with spaces
        let operands := if op == "alloca" then
            "addrspace(".intercalate (operands.splitOn "addrspace ( ") else operands
        -- `alloca` prints `addrspace(N)` after `align`; reorder if needed
        let operands' :=
          if op == "alloca" && alignStr != "" then
            match operands.splitOn ", addrspace" with
            | [a, b] => a ++ alignStr ++ ", addrspace" ++ b
            | _ => operands ++ alignStr
          else operands ++ alignStr
        let (atts, _) := parseAttachments c opEnd stop
        joinSp (opWords ++ predWords) ++ operands' ++ printAttachments atts
    | _ => "<unknown>"
  "  " ++ namePrefix ++ body

/-- Print the formal parameters of a function definition as LLVM's `Argument::print` would. -/
def printParams (c0 : WCtx) (start stop : Nat) : List String :=
  let c := { c0 with limit := stop }
  let rec go (fuel : Nat) (j : Nat) (acc : List String) (anon : Nat) : List String :=
    match fuel with
    | 0 => acc
    | fuel + 1 =>
      if j ≥ stop then acc
      else if c.tok j == .ellipsis then acc
      else
        match parseTyAt c j with
        | some (t, k) =>
          let (attrs, k2) := collectAttrs c k
          let (nm, k3, anon') := match c.tok k2 with
            | .localId id => (c.loc id, k2 + 1, anon)
            | _ => (s!"%{anon}", k2, anon + 1)
          let _ := attrs
          let item := joinSp [t.print, nm]
          let next := if c.tok k3 == .comma then k3 + 1 else k3
          go fuel next (acc ++ [item]) anon'
        | none => acc
  go c.fuel start [] 0

end LeanNanoLlvm.Llubi
