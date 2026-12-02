import LeanNanoLlvm.Llubi.AsmWriter.Core

/-! # Llubi AsmWriter: Token-Level Value/Type/ConstExpr Parsing and Parameter Attributes -/

namespace LeanNanoLlvm.Llubi

open LeanNanoLlvm.AST
open LeanNanoLlvm.AST.Parser

/-! ### Token-level parsing for printing -/

private def isFloatName : String → Option FloatType
  | "half" => some .half
  | "bfloat" => some .bfloat
  | "float" => some .float
  | "double" => some .double
  | "x86_fp80" => some .x86_fp80
  | "fp128" => some .fp128
  | "ppc_fp128" => some .ppc_fp128
  | _ => none

private def widthOf? (pfx : Char) (s : String) : Option Nat :=
  if s.length ≥ 2 && s.front == pfx then (s.drop 1).toString.toNat? else none

mutual

/-- Parse a type starting at token `i` (no function-type suffix). -/
def parseTyAtF (fuel : Nat) (c : WCtx) (i : Nat) : Option (PTy × Nat) :=
  match fuel with
  | 0 => none
  | fuel + 1 =>
    match c.tok i with
    | .ident s =>
      if let some ft := isFloatName s then some (.float ft, i + 1)
      else if let some w := widthOf? 'i' s then some (.int w, i + 1)
      else if let some w := widthOf? 'b' s then some (.byte w, i + 1)
      else match s with
        | "ptr" =>
          if c.tok (i + 1) == .ident "addrspace" && c.tok (i + 2) == .lparen then
            match c.tok (i + 3) with
            | .intLit n => some (.ptr n.toNat, i + 5)
            | _ => some (.ptr 0, i + 1)
          else some (.ptr 0, i + 1)
        | "void" => some (.void, i + 1)
        | "label" => some (.label, i + 1)
        | "metadata" => some (.metadata, i + 1)
        | "token" => some (.token, i + 1)
        | "opaque" => some (.opaque, i + 1)
        | "x86_amx" => some (.other "x86_amx", i + 1)
        | _ => none
    | .localId nm =>
      if c.typeDefs.any (·.1 == nm) then some (.named nm, i + 1) else none
    | .langle =>
      match c.tok (i + 1), c.tok (i + 2) with
      | .ident "vscale", .ident "x" =>
        match c.tok (i + 3), c.tok (i + 4) with
        | .intLit n, .ident "x" =>
          match parseTyAtF fuel c (i + 5) with
          | some (e, j) => if c.tok j == .rangle then some (.vec true n.toNat e, j + 1) else none
          | none => none
        | _, _ => none
      | .intLit n, .ident "x" =>
        match parseTyAtF fuel c (i + 3) with
        | some (e, j) => if c.tok j == .rangle then some (.vec false n.toNat e, j + 1) else none
        | none => none
      | _, _ => none
    | .lbrack =>
      match c.tok (i + 1), c.tok (i + 2) with
      | .intLit n, .ident "x" =>
        match parseTyAtF fuel c (i + 3) with
        | some (e, j) => if c.tok j == .rbrack then some (.arr n.toNat e, j + 1) else none
        | none => none
      | _, _ => none
    | .lbrace => parseStructTyF fuel c (i + 1) false
    | .lpacked => parseStructTyF fuel c (i + 1) true
    | _ => none

/-- Parse `T, T, ... }` (or `}>` when packed); fails if a value follows a field type. -/
def parseStructTyF (fuel : Nat) (c : WCtx) (i : Nat) (packed : Bool) : Option (PTy × Nat) :=
  match fuel with
  | 0 => none
  | fuel + 1 =>
    let close := if packed then Tok.rpacked else Tok.rbrace
    if c.tok i == close then some (.struct packed [], i + 1)
    else
      let rec go (fuel : Nat) (j : Nat) (acc : List PTy) : Option (PTy × Nat) :=
        match fuel with
        | 0 => none
        | fuel + 1 =>
          match parseTyAtF fuel c j with
          | some (t, k) =>
            if c.tok k == .comma then go fuel (k + 1) (t :: acc)
            else if c.tok k == close then some (.struct packed (t :: acc).reverse, k + 1)
            else none
          | none => none
      go fuel i []

end

/-- Parse a type starting at token `i` (no function-type suffix). -/
def parseTyAt (c : WCtx) (i : Nat) : Option (PTy × Nat) := parseTyAtF c.fuel c i

/-- Does token `i` start a value (operand / constant)? -/
def startsValue (c : WCtx) (i : Nat) : Bool :=
  match c.tok i with
  | .intLit _ | .fltLit .. | .hexLit .. | .localId _ | .globalId _ | .langle | .lbrack
  | .lbrace | .lpacked | .strLit _ => true
  | .bang | .metaId _ => true
  | .ident s =>
    s.startsWith "u0x" || s.startsWith "s0x" ||
    s ∈ ["true", "false", "null", "undef", "poison", "zeroinitializer", "none", "splat", "c",
         "blockaddress", "dso_local_equivalent", "no_cfi", "getelementptr", "ptrtoint",
         "inttoptr", "bitcast", "addrspacecast", "ptrtoaddr", "trunc", "add", "sub", "mul",
         "xor", "shl", "extractelement", "insertelement", "shufflevector", "+inf", "-inf",
         "+qnan", "-qnan", "+nan", "-nan", "+snan", "-snan", "inf", "qnan", "nan", "snan"]
  | _ => false

private def constExprOps : List String :=
  ["getelementptr", "ptrtoint", "inttoptr", "bitcast", "addrspacecast", "ptrtoaddr", "trunc",
   "add", "sub", "mul", "xor", "shl", "extractelement", "insertelement", "shufflevector"]

def flagWords : List String :=
  ["nuw", "nsw", "exact", "disjoint", "inbounds", "nusw", "samesign", "nneg", "inrange",
   "fast", "nnan", "ninf", "nsz", "arcp", "contract", "afn", "reassoc"]

/-- Canonical order of instruction flags (as LLVM's `writeOptimizationInfo`). -/
def canonFlags (fs : List String) : List String :=
  let has (f : String) := fs.contains f
  let fmfAll := ["reassoc", "nnan", "ninf", "nsz", "arcp", "contract", "afn"]
  let fmf :=
    if has "fast" || fmfAll.all has then ["fast"]
    else fmfAll.filter has
  let wrap := (if has "disjoint" then ["disjoint"] else []) ++
    (if has "exact" then ["exact"] else []) ++
    (if has "inbounds" then ["inbounds"] else if has "nusw" then ["nusw"] else []) ++
    (if has "nuw" then ["nuw"] else []) ++ (if has "nsw" then ["nsw"] else []) ++
    (if has "nneg" then ["nneg"] else []) ++ (if has "samesign" then ["samesign"] else [])
  wrap ++ fmf

/-- Collect flag words starting at `i`. -/
def collectFlagsF (fuel : Nat) (c : WCtx) (i : Nat) (acc : List String := []) : List String × Nat :=
  match fuel with
  | 0 => (acc, i)
  | fuel + 1 =>
    match c.tok i with
    | .ident s => if flagWords.contains s then collectFlagsF fuel c (i + 1) (acc ++ [s]) else (acc, i)
    | _ => (acc, i)

/-- `collectFlagsF` with the full recursion budget `c.fuel`. -/
def collectFlags (c : WCtx) (i : Nat) (acc : List String := []) : List String × Nat :=
  collectFlagsF c.fuel c i (acc := acc)

/-- Canonical metadata reference text for `!name` / inline `!{...}` at token `i`. -/
def mdRefAt (c : WCtx) (i : Nat) : String × Nat :=
  match c.tok i with
  | .metaId nm =>
    let key := (c.mdDefs.find? (·.1 == nm)).map (·.2) |>.getD ("!" ++ nm)
    match c.mdSlots.find? (·.1 == key) with
    | some (_, n) => (s!"!{n}", i + 1)
    | none => ("!" ++ nm, i + 1)
  | .bang =>
    -- inline node `!{ ... }`
    let rec skip (fuel : Nat) (j : Nat) (depth : Nat) (acc : String) : String × Nat :=
      match fuel with
      | 0 => (acc, j)
      | fuel + 1 =>
        match c.tok j with
        | .lbrace => skip fuel (j + 1) (depth + 1) (acc ++ "{")
        | .rbrace => if depth ≤ 1 then (acc ++ "}", j + 1) else skip fuel (j + 1) (depth - 1) (acc ++ "}")
        | .eof => (acc, j)
        | t => skip fuel (j + 1) depth (acc ++ reprStr t)
    let (key, j) := skip c.fuel (i + 1) 0 "!"
    match c.mdSlots.find? (·.1 == key) with
    | some (_, n) => (s!"!{n}", j)
    | none => (key, j)
  | _ => ("", i + 1)
where
  -- the node's content, as the key that uniques it (every token kind kept: `!{float 5.0}` and
  -- `!{float 2.5}` are different nodes)
  reprStr : Tok → String
    | .intLit n => s!" {n}"
    | .ident s => s!" {s}"
    | .comma => ","
    | .strLit s => s!" \"{s}\""
    | .metaId m => s!" !{m}"
    | .fltLit neg m e => s!" {if neg then "-" else ""}{m}e{e}"
    | .hexLit tag v => s!" 0x{tag}{v}"
    | .localId id => s!" %{id.toString}"
    | .globalId id => s!" @{id.toString}"
    | .attrGrp n => s!" #{n}"
    | .lbrack => " [" | .rbrack => " ]" | .langle => " <" | .rangle => " >"
    | .lparen => " (" | .rparen => " )" | .bang => " !" | .colon => ":"
    | .eq => " =" | .star => " *" | .ellipsis => " ..." | .lpacked => " <{" | .rpacked => " }>"
    | _ => " ?"

/-- Decode the raw (escape-preserving) contents of a `c"..."` literal into bytes. -/
def decodeCStr (s : String) : List Nat :=
  let rec go : List Char → List Nat
    | [] => []
    | '\\' :: a :: b :: rest =>
      let hv (ch : Char) : Option Nat :=
        if ch.isDigit then some (ch.toNat - '0'.toNat)
        else if 'a' ≤ ch && ch ≤ 'f' then some (ch.toNat - 'a'.toNat + 10)
        else if 'A' ≤ ch && ch ≤ 'F' then some (ch.toNat - 'A'.toNat + 10)
        else none
      match hv a, hv b with
      | some x, some y => (x * 16 + y) :: go rest
      | _, _ => if a == '\\' then 92 :: go (b :: rest) else a.toNat :: go (b :: rest)
    | '\\' :: '\\' :: rest => 92 :: go rest
    | ch :: rest =>
      -- UTF-8 encode
      let n := ch.toNat
      if n < 0x80 then n :: go rest
      else if n < 0x800 then (0xC0 ||| (n >>> 6)) :: (0x80 ||| (n &&& 0x3F)) :: go rest
      else if n < 0x10000 then
        (0xE0 ||| (n >>> 12)) :: (0x80 ||| ((n >>> 6) &&& 0x3F)) :: (0x80 ||| (n &&& 0x3F)) :: go rest
      else
        (0xF0 ||| (n >>> 18)) :: (0x80 ||| ((n >>> 12) &&& 0x3F)) ::
          (0x80 ||| ((n >>> 6) &&& 0x3F)) :: (0x80 ||| (n &&& 0x3F)) :: go rest
  termination_by l => l.length
  go s.toList

/-- The elements of a fixed vector constant `v : <n x et>`, if it is in a foldable form. -/
def vecElems (c : WCtx) (vt : PTy) (n : Nat) (et : PTy) (v : CVal) :
    Option (List (PTy × CVal)) :=
  let nullOf : CVal := match c.resolve et with
    | .int _ | .byte _ => .int 0
    | .float _ => .fpBits 0
    | .ptr _ => .null
    | _ => .zero
  match canon c vt v with
  | .agg es => some es
  | .zero => some (List.replicate n (et, nullOf))
  | .poison => some (List.replicate n (et, .poison))
  | .undef => some (List.replicate n (et, .undef))
  | .splat t v => some (List.replicate n (t, v))
  | _ => none

mutual

/-- Parse a value of type `t` at token `i`. -/
def parseValAtF (fuel : Nat) (c : WCtx) (t : PTy) (i : Nat) : Option (CVal × Nat) :=
  match fuel with
  | 0 => none
  | fuel + 1 =>
    let rt := c.resolve t
    match c.tok i with
    | .intLit n =>
      match rt with
      | .float _ => some (.int n, i + 1)
      | _ => some (.int n, i + 1)
    | .fltLit neg m e => some (.fpDec neg m e, i + 1)
    | .hexLit tag v =>
      match rt with
      | .float ft => some (.fpBits (decodeHexFloat ft tag v), i + 1)
      | _ => some (.int v, i + 1)
    | .localId id => some (.raw (c.loc id), i + 1)
    | .globalId id => some (.raw (printRawId "@" id), i + 1)
    | .metaId _ | .bang =>
      let (s, j) := mdRefAt c i
      some (.raw s, j)
    | .ident s =>
      match s with
      | "true" => some (.bool true, i + 1)
      | "false" => some (.bool false, i + 1)
      | "null" => some (.null, i + 1)
      | "undef" => some (.undef, i + 1)
      | "poison" => some (.poison, i + 1)
      | "zeroinitializer" => some (.zero, i + 1)
      | "none" => some (.none, i + 1)
      | "c" =>
        match c.tok (i + 1) with
        | .strLit str => some (.str (decodeCStr str), i + 2)
        | _ => none
      | "splat" =>
        if c.tok (i + 1) == .lparen then
          match parseTyAt c (i + 2) with
          | some (et, j) =>
            match parseValAtF fuel c et j with
            | some (ev, k) => if c.tok k == .rparen then some (.splat et ev, k + 1) else none
            | none => none
          | none => none
        else none
      | "blockaddress" =>
        match c.tok (i + 1), c.tok (i + 2), c.tok (i + 3), c.tok (i + 4), c.tok (i + 5) with
        | .lparen, .globalId f, .comma, .localId b, .rparen =>
          some (.raw s!"blockaddress({printRawId "@" f}, {c.loc b})", i + 6)
        | _, _, _, _, _ => none
      | "dso_local_equivalent" | "no_cfi" =>
        match c.tok (i + 1) with
        | .globalId f => some (.raw s!"{s} {printRawId "@" f}", i + 2)
        | _ => none
      | "+inf" | "inf" => some (.fpSpec false true false 0, i + 1)
      | "-inf" => some (.fpSpec true true false 0, i + 1)
      | "+qnan" | "qnan" => some (.fpSpec false false true 0, i + 1)
      | "-qnan" => some (.fpSpec true false true 0, i + 1)
      | "+nan" | "nan" | "-nan" | "+snan" | "snan" | "-snan" =>
        let neg := s.startsWith "-"
        let quiet := !(s.endsWith "snan")
        match c.tok (i + 1), c.tok (i + 2), c.tok (i + 3) with
        | .lparen, .hexLit _ p, .rparen => some (.fpSpec neg false quiet p, i + 4)
        | .lparen, .intLit p, .rparen => some (.fpSpec neg false quiet p.toNat, i + 4)
        | _, _, _ => some (.fpSpec neg false quiet 0, i + 1)
      | _ =>
        if (s.startsWith "u0x" || s.startsWith "s0x") && s.length > 3 then
          let hex := (s.drop 3).toString
          let v := hex.foldl (fun acc ch =>
            let d := if ch.isDigit then ch.toNat - '0'.toNat
              else if 'a' ≤ ch && ch ≤ 'f' then ch.toNat - 'a'.toNat + 10
              else if 'A' ≤ ch && ch ≤ 'F' then ch.toNat - 'A'.toNat + 10 else 0
            acc * 16 + d) 0
          some (.int v, i + 1)
        else if s == "insertelement" && (foldInsertElementF fuel c (i + 1)).isSome then
          foldInsertElementF fuel c (i + 1)
        else if s == "shufflevector" && (foldShuffleVectorF fuel c (i + 1)).isSome then
          foldShuffleVectorF fuel c (i + 1)
        else if constExprOps.contains s then
          match printConstExprF fuel c s (i + 1) with
          | some (str, j) => some (.expr str, j)
          | none => none
        else none
    | .langle =>
      match parseTypedListF fuel c (i + 1) .rangle with
      | some (es, j) => some (.agg es, j)
      | none => none
    | .lbrack =>
      match parseTypedListF fuel c (i + 1) .rbrack with
      | some (es, j) => some (.agg es, j)
      | none => none
    | .lbrace =>
      match parseTypedListF fuel c (i + 1) .rbrace with
      | some (es, j) => some (.agg es, j)
      | none => none
    | .lpacked =>
      match parseTypedListF fuel c (i + 1) .rpacked with
      | some (es, j) => some (.agg es, j)
      | none => none
    | _ => none

/-- `insertelement (<N x T> vec, T elt, Ti k)` of a constant vector at a constant index folds to a
vector constant (LLVM's constant folder); `none` if not foldable. -/
def foldInsertElementF (fuel : Nat) (c : WCtx) (i : Nat) : Option (CVal × Nat) :=
  match fuel with
  | 0 => none
  | fuel + 1 =>
    if c.tok i != .lparen then none else
    match parseTyAt c (i + 1) with
    | some (vt@(.vec false n et), j) =>
      match parseValAtF fuel c vt j with
      | some (vv, j2) =>
        if c.tok j2 != .comma then none else
        match parseTyAt c (j2 + 1) with
        | some (et', j3) =>
          match parseValAtF fuel c et' j3 with
          | some (ev, j4) =>
            if c.tok j4 != .comma then none else
            match parseTyAt c (j4 + 1) with
            | some (it, j5) =>
              match parseValAtF fuel c it j5 with
              | some (CVal.int k, j6) =>
                if c.tok j6 != .rparen then none else
                let nullOf : CVal := match c.resolve et with
                  | .int _ | .byte _ => .int 0
                  | .float _ => .fpBits 0
                  | .ptr _ => .null
                  | _ => .zero
                let elems? : Option (List (PTy × CVal)) := match canon c vt vv with
                  | .agg es => some es
                  | .zero => some (List.replicate n (et, nullOf))
                  | .poison => some (List.replicate n (et, .poison))
                  | .undef => some (List.replicate n (et, .undef))
                  | .splat t v => some (List.replicate n (t, v))
                  | _ => none
                match elems? with
                | some es =>
                  if k < 0 || k.toNat ≥ n then some (.poison, j6 + 1)
                  else some (.agg (es.set k.toNat (et, ev)), j6 + 1)
                | none => none
              | _ => none
            | none => none
          | none => none
        | none => none
      | none => none
    | _ => none

/-- `shufflevector (<N x T> v1, <N x T> v2, <M x i32> mask)` of fixed vectors folds to a vector
of per-element `extractelement`s (LLVM's constant folder); `none` if not foldable. -/
def foldShuffleVectorF (fuel : Nat) (c : WCtx) (i : Nat) : Option (CVal × Nat) :=
  match fuel with
  | 0 => none
  | fuel + 1 =>
    if c.tok i != .lparen then none else
    match parseTyAt c (i + 1) with
    | some (vt@(.vec false n et), j) =>
      match parseValAtF fuel c vt j with
      | some (v1, j2) =>
        if c.tok j2 != .comma then none else
        match parseTyAt c (j2 + 1) with
        | some (vt2, j3) =>
          match parseValAtF fuel c vt2 j3 with
          | some (v2, j4) =>
            if c.tok j4 != .comma then none else
            match parseTyAt c (j4 + 1) with
            | some (mt@(.vec false m mEt), j5) =>
              match parseValAtF fuel c mt j5 with
              | some (mv, j6) =>
                if c.tok j6 != .rparen then none else
                match vecElems c mt m mEt mv with
                | some mask =>
                  let pick (src : CVal) (k : Nat) : CVal :=
                    match vecElems c vt n et src with
                    | some es => (es.getD k (et, .poison)).2
                    | none => .expr s!"extractelement ({vt.print} {printConst c vt (canon c vt src)}, i32 {k})"
                  let elems := mask.map fun (_, mk) =>
                    match mk with
                    | .int k =>
                      if k < 0 then (et, CVal.poison)
                      else if k.toNat < n then (et, pick v1 k.toNat)
                      else if k.toNat < 2 * n then (et, pick v2 (k.toNat - n))
                      else (et, .poison)
                    | _ => (et, .poison)
                  some (.agg elems, j6 + 1)
                | none => none
              | none => none
            | _ => none
          | none => none
        | none => none
      | none => none
    | _ => none

/-- Parse `T v, T v, ... <close>`. -/
def parseTypedListF (fuel : Nat) (c : WCtx) (i : Nat) (close : Tok) : Option (List (PTy × CVal) × Nat) :=
  match fuel with
  | 0 => none
  | fuel + 1 =>
    if c.tok i == close then some ([], i + 1)
    else
      let rec go (fuel : Nat) (j : Nat) (acc : List (PTy × CVal)) : Option (List (PTy × CVal) × Nat) :=
        match fuel with
        | 0 => none
        | fuel + 1 =>
          match parseTyAt c j with
          | some (t, k) =>
            match parseValAtF fuel c t k with
            | some (v, l) =>
              if c.tok l == .comma then go fuel (l + 1) ((t, v) :: acc)
              else if c.tok l == close then some (((t, v) :: acc).reverse, l + 1)
              else none
            | none => none
          | none => none
      go fuel i []

/-- Print a constant expression `op [flags] (operands [to T])` starting after the opcode. -/
def printConstExprF (fuel : Nat) (c : WCtx) (op : String) (i : Nat) : Option (String × Nat) :=
  match fuel with
  | 0 => none
  | fuel + 1 =>
    let (flags, j0) := collectFlags c i
    let flagStr := String.join ((canonFlags flags).map (" " ++ ·))
    if c.tok j0 != .lparen then none
    else
      -- GEP source element type
      let (pre, j1) : String × Nat :=
        if op == "getelementptr" then
          match parseTyAt c (j0 + 1) with
          | some (st, k) => (st.print ++ ", ", if c.tok k == .comma then k + 1 else k)
          | none => ("", j0 + 1)
        else ("", j0 + 1)
      let rec go (fuel : Nat) (j : Nat) (acc : List (PTy × CVal)) : Option (List (PTy × CVal) × Nat) :=
        match fuel with
        | 0 => none
        | fuel + 1 =>
          match parseTyAt c j with
          | some (t, k) =>
            match parseValAtF fuel c t k with
            | some (v, l) =>
              if c.tok l == .comma then go fuel (l + 1) ((t, canon c t v) :: acc)
              else some (((t, canon c t v) :: acc).reverse, l)
            | none => none
          | none => none
      match go fuel j1 [] with
      | some (ops0, k) =>
        -- A vector GEP splats its scalar indices (LLParser).
        let vecLen? : Option Nat := ops0.findSome? fun (t, _) =>
          match c.resolve t with | .vec false n _ => some n | _ => none
        let ops := match op, vecLen?, ops0 with
          | "getelementptr", some n, base :: idxs =>
            base :: idxs.map fun (t, v) => match c.resolve t with
              | it@(.int _) => (PTy.vec false n it, canon c (.vec false n it) (.splat it v))
              | _ => (t, v)
          | _, _, _ => ops0
        let items := ops.map fun (t, v) => s!"{t.print} {printConst c t v}"
        let (toTy?, k2) : Option PTy × Nat :=
          if c.tok k == .ident "to" then
            match parseTyAt c (k + 1) with
            | some (tt, k3) => (some tt, k3)
            | none => (none, k + 1)
          else (none, k)
        let toStr := match toTy? with | some tt => s!" to {tt.print}" | none => ""
        if c.tok k2 != .rparen then none
        else
          -- LLVM folds a binary operator on fixed vectors into a vector of element operations.
          let binOps := ["add", "sub", "mul", "xor", "shl"]
          let foldBin? : Option (List (PTy × CVal)) :=
            match ops with
            | [(vt@(.vec false n et), a), (_, b)] =>
              if !binOps.contains op || toTy?.isSome then none else
              match vecElems c vt n et a, vecElems c vt n et b with
              | some as, some bs =>
                some ((as.zip bs).map fun ((_, x), (_, y)) =>
                  match x, y, c.resolve et with
                  | .int xi, .int yi, .int w =>
                    if !flags.isEmpty && !(op == "xor") then
                      (et, .expr s!"{op}{flagStr} ({et.print} {printConst c et x}, {et.print} {printConst c et y})")
                    else
                      let m : Int := 2 ^ w
                      let r : Int := match op with
                        | "add" => xi + yi | "sub" => xi - yi | "mul" => xi * yi
                        | "xor" => Int.ofNat ((xi % m).toNat ^^^ (yi % m).toNat)
                        | _ => if yi.toNat < w then xi * 2 ^ yi.toNat else 0
                      let u := r % m
                      (et, .int (if u ≥ m / 2 then u - m else u))
                  | .poison, _, _ | _, .poison, _ => (et, .poison)
                  | _, _, _ =>
                    (et, .expr s!"{op}{flagStr} ({et.print} {printConst c et x}, {et.print} {printConst c et y})"))
              | _, _ => none
            | _ => none
          match foldBin? with
          | some es => some (printConst c (ops.head!.1) (canon c (ops.head!.1) (.agg es)), k2 + 1)
          | none =>
          -- LLVM folds a (non-bitcast) cast of a fixed vector into a vector of element casts
          match toTy?, ops with
          | some (.vec false n dstElem), [(srcTy@(.vec false _ srcElem), v)] =>
            if op == "bitcast" then some (s!"{op}{flagStr} ({pre}{", ".intercalate items}{toStr})", k2 + 1)
            else
              let elems := (List.range n).map fun idx =>
                let srcElemStr := match v with
                  | .agg es => match es[idx]? with
                    | some (et, ev) => s!"{et.print} {printConst c et ev}"
                    | none => s!"{srcElem.print} poison"
                  | _ => s!"{srcElem.print} extractelement ({srcTy.print} {printConst c srcTy v}, i32 {idx})"
                s!"{dstElem.print} {op}{flagStr} ({srcElemStr} to {dstElem.print})"
              some ("<" ++ ", ".intercalate elems ++ ">", k2 + 1)
          | _, _ => some (s!"{op}{flagStr} ({pre}{", ".intercalate items}{toStr})", k2 + 1)
      | none => none

end

/-- Parse a value of type `t` at token `i`. -/
def parseValAt (c : WCtx) (t : PTy) (i : Nat) : Option (CVal × Nat) := parseValAtF c.fuel c t i

/-- Print `T v` canonically. -/
def printTypedOperand (c : WCtx) (t : PTy) (v : CVal) : String :=
  s!"{t.print} {printConst c t (canon c t v)}"

/-- `operator<<(raw_ostream&, FPClassTest)`. -/
def fpClassTestString (mask : Nat) : String :=
  let names : List (Nat × String) :=
    [(1023, "all"), (3, "nan"), (1, "snan"), (2, "qnan"), (516, "inf"), (4, "ninf"), (512, "pinf"),
     (96, "zero"), (32, "nzero"), (64, "pzero"), (144, "sub"), (16, "nsub"), (128, "psub"),
     (264, "norm"), (8, "nnorm"), (256, "pnorm")]
  if mask == 0 then "(none)"
  else
    let (_, parts) := names.foldl (fun (m, acc) (bit, nm) =>
      if m &&& bit == bit then (m - bit, acc ++ [nm]) else (m, acc)) (mask, [])
    "(" ++ " ".intercalate parts ++ ")"

/-! ### Parameter attributes -/

/-- Print one parameter/return attribute starting at token `i`; `none` if `i` is not an attribute. -/
def parseAttrAt (c : WCtx) (i : Nat) : Option (String × Nat) :=
  match c.tok i with
  | .ident s =>
    if startsValue c i then none
    -- top-level keywords end a declaration's attribute list (tokens carry no line breaks)
    else if ["define", "declare", "attributes", "target", "source_filename", "module",
        "uselistorder", "uselistorder_bb"].contains s then none
    else if parseTyAt c i |>.isSome then none
    else if s == "align" then
      match c.tok (i + 1) with
      | .intLit n => some (s!"align {n}", i + 2)
      | .lparen =>
        match c.tok (i + 2) with
        | .intLit n => some (s!"align {n}", i + 4)
        | _ => some ("align", i + 1)
      | _ => some ("align", i + 1)
    else if c.tok (i + 1) == .lparen then
      -- attribute with argument: byval(T), dereferenceable(N), range(T a, b), nofpclass(...)
      match s with
      | "byval" | "sret" | "byref" | "preallocated" | "inalloca" | "elementtype" =>
        match parseTyAt c (i + 2) with
        | some (t, j) => some (s!"{s}({t.print})", j + 1)
        | none => some (s, i + 1)
      | "range" =>
        match parseTyAt c (i + 2) with
        | some (t, j) =>
          let rec goRange (fuel : Nat) (k : Nat) (acc : List String) : List String × Nat :=
            match fuel with
            | 0 => (acc, k)
            | fuel + 1 =>
              match c.tok k with
              | .intLit n =>
                let acc' := acc ++ [toString (match t with | .int w => signedOfWidth w n | _ => n)]
                if c.tok (k + 1) == .comma then goRange fuel (k + 2) acc' else (acc', k + 1)
              | _ => (acc, k)
          let (vals, k) := goRange c.fuel j []
          some (s!"range({t.print} {", ".intercalate vals})", k + 1)
        | none => some (s, i + 1)
      | "nofpclass" =>
        -- argument is a list of class names; re-encode canonically
        let rec goFpc (fuel : Nat) (k : Nat) (mask : Nat) : Nat × Nat :=
          match fuel with
          | 0 => (mask, k)
          | fuel + 1 =>
            match c.tok k with
            | .ident nm =>
              let bit := match nm with
                | "all" => 1023 | "nan" => 3 | "snan" => 1 | "qnan" => 2 | "inf" => 516
                | "ninf" => 4 | "pinf" => 512 | "zero" => 96 | "nzero" => 32 | "pzero" => 64
                | "sub" => 144 | "nsub" => 16 | "psub" => 128 | "norm" => 264 | "nnorm" => 8
                | "pnorm" => 256 | _ => 0
              goFpc fuel (k + 1) (mask ||| bit)
            | .intLit n => goFpc fuel (k + 1) (mask ||| n.toNat)
            | .rparen => (mask, k + 1)
            | .eof => (mask, k)
            | _ => goFpc fuel (k + 1) mask
        let (mask, k) := goFpc c.fuel (i + 2) 0
        some (s!"nofpclass{fpClassTestString mask}", k)
      | _ =>
        let rec goOther (fuel : Nat) (k : Nat) (depth : Nat) (acc : String) : String × Nat :=
          match fuel with
          | 0 => (acc, k)
          | fuel + 1 =>
            match c.tok k with
            | .lparen => goOther fuel (k + 1) (depth + 1) acc
            | .rparen => if depth ≤ 1 then (acc, k + 1) else goOther fuel (k + 1) (depth - 1) acc
            | .intLit n => goOther fuel (k + 1) depth (if acc.isEmpty then toString n else acc ++ ", " ++ toString n)
            -- named components, e.g. `captures(ret: address, provenance)`
            | .ident nm =>
              goOther fuel (k + 1) depth
                (if acc.isEmpty || acc.endsWith ": " then acc ++ nm else acc ++ ", " ++ nm)
            | .colon => goOther fuel (k + 1) depth (acc ++ ": ")
            | .eof => (acc, k)
            | _ => goOther fuel (k + 1) depth acc
        let (inner, k) := goOther c.fuel (i + 1) 0 ""
        some (s!"{s}({inner})", k)
    else some (s, i + 1)
  | .attrGrp n => some (s!"#{n}", i + 1)
  | _ => none

/-- Sort key of an attribute as `AttributeSet` orders them: enum attributes, then integer
attributes, then type attributes, then constant-range attributes (each alphabetically), then
string attributes and attribute-group references. (TableGen emits enum, type, int, then
constant-range attribute kinds.) -/
def attrSortKey (a : String) : Nat × String :=
  let nm := (a.splitOn "(").head!.splitOn " " |>.head!
  -- TableGen record names (`Attributes.td`), whose ASCII order defines the enum order
  let recordNames : List (String × String) :=
    [("noundef", "NoUndef"), ("nonnull", "NonNull"), ("noalias", "NoAlias"),
     ("nocapture", "NoCapture"), ("readonly", "ReadOnly"), ("readnone", "ReadNone"),
     ("writeonly", "WriteOnly"), ("signext", "SExt"), ("zeroext", "ZExt"), ("inreg", "InReg"),
     ("returned", "Returned"), ("nofree", "NoFree"), ("nosync", "NoSync"),
     ("nounwind", "NoUnwind"), ("willreturn", "WillReturn"), ("immarg", "ImmArg"),
     ("noreturn", "NoReturn"), ("nest", "Nest"), ("swiftself", "SwiftSelf"),
     ("align", "Alignment"), ("dereferenceable", "Dereferenceable"),
     ("dereferenceable_or_null", "DereferenceableOrNull"), ("nofpclass", "NoFPClass"),
     ("byval", "ByVal"), ("sret", "StructRet"), ("byref", "ByRef"),
     ("elementtype", "ElementType"), ("inalloca", "InAlloca"), ("preallocated", "Preallocated"),
     ("range", "Range"), ("memory", "Memory"), ("captures", "Captures")]
  let rec' := (recordNames.find? (·.1 == nm)).map (·.2) |>.getD
    (String.ofList (nm.toList.mapIdx fun i ch => if i == 0 then ch.toUpper else ch))
  let intAttrs := ["align", "alignstack", "allockind", "allocsize", "captures", "dereferenceable",
    "dereferenceable_or_null", "memory", "nofpclass", "uwtable", "vscale_range"]
  let typeAttrs := ["byref", "byval", "elementtype", "inalloca", "preallocated", "sret"]
  let cls := if a.startsWith "#" then 5 else if a.startsWith "\"" then 4
    else if nm == "range" then 3 else if intAttrs.contains nm then 2
    else if typeAttrs.contains nm then 1 else 0
  (cls, rec')

/-- Collect attributes starting at `i` (returned in LLVM's canonical order). -/
def collectAttrsF (fuel : Nat) (c : WCtx) (i : Nat) (acc : List String := []) : List String × Nat :=
  match fuel with
  | 0 => (acc, i)
  | fuel + 1 =>
    match parseAttrAt c i with
    | some (a, j) => collectAttrsF fuel c j (acc ++ [a])
    | none =>
      (acc.mergeSort (fun a b =>
        let ka := attrSortKey a
        let kb := attrSortKey b
        ka.1 < kb.1 || (ka.1 == kb.1 && ka.2 ≤ kb.2)), i)

/-- `collectAttrsF` with the full recursion budget `c.fuel`. -/
def collectAttrs (c : WCtx) (i : Nat) (acc : List String := []) : List String × Nat :=
  collectAttrsF c.fuel c i (acc := acc)

/-- Canonical key of an attribute set (attribute-group references expanded). -/
def attrSetKey (c : WCtx) (attrs : List String) : String :=
  let expanded := attrs.foldl (fun acc a =>
    if a.startsWith "#" then
      match (a.drop 1).toString.toNat? with
      | some n => match c.attrGroupDefs.find? (·.1 == n) with
        | some (_, as) => acc ++ as
        | none => acc ++ [a]
      | none => acc ++ [a]
    else acc ++ [a]) []
  let sorted := expanded.mergeSort (fun a b =>
    let ka := attrSortKey a
    let kb := attrSortKey b
    ka.1 < kb.1 || (ka.1 == kb.1 && ka.2 ≤ kb.2))
  " ".intercalate sorted

end LeanNanoLlvm.Llubi
