import LeanNanoLlvm.AST.Parser
import LeanNanoLlvm.AST.Print
import LeanNanoLlvm.AST.FloatLiteral

/-! # Llubi AsmWriter Core: Identifiers, Printable Types, Writer Context, and Constants -/

namespace LeanNanoLlvm.Llubi

open LeanNanoLlvm.AST
open LeanNanoLlvm.AST.Parser

/-! ### Identifiers -/

private def isNameChar (c : Char) : Bool :=
  c.isAlphanum || c == '-' || c == '$' || c == '.' || c == '_'

/-- `PrintLLVMName`: print `name` with prefix `sigil`, quoting it when necessary. -/
def printLLVMName (sigil : String) (name : String) : String :=
  let needsQuote :=
    name.isEmpty || !(name.all isNameChar) || (name.front.isDigit && !(name.all Char.isDigit))
  if needsQuote then
    let esc := name.foldl (fun acc c =>
      if c == '"' || c == '\\' || c.toNat < 32 || c.toNat > 126 then
        acc ++ "\\" ++ Hex.upperPadded 2 (c.toNat % 256)
      else acc.push c) ""
    sigil ++ "\"" ++ esc ++ "\""
  else sigil ++ name

def printRawId (sigil : String) : RawId → String
  | .anonymous n => sigil ++ toString n
  | .name s => printLLVMName sigil s

/-! ### Printable types -/

/-- Type as written in the source (keeps scalable vectors, named types and `label`). -/
inductive PTy where
  | int (w : Nat)
  | byte (w : Nat)
  | float (ft : FloatType)
  | ptr (addrSpace : Nat)
  | void | label | metadata | token | opaque
  | vec (scalable : Bool) (n : Nat) (elem : PTy)
  | arr (n : Nat) (elem : PTy)
  | struct (packed : Bool) (fields : List PTy)
  | named (nm : RawId)
  | fn (ret : PTy) (params : List PTy) (isVarArg : Bool)
  | other (s : String)
deriving Inhabited, BEq, Repr

def PTy.print : PTy → String
  | .int w => s!"i{w}"
  | .byte w => s!"b{w}"
  | .float ft => ft.print
  | .ptr 0 => "ptr"
  | .ptr as => s!"ptr addrspace({as})"
  | .void => "void"
  | .label => "label"
  | .metadata => "metadata"
  | .token => "token"
  | .opaque => "opaque"
  | .vec sc n e => if sc then s!"<vscale x {n} x {e.print}>" else s!"<{n} x {e.print}>"
  | .arr n e => s!"[{n} x {e.print}]"
  | .struct false [] => "{}"
  | .struct true [] => "<{}>"
  | .struct false fs => "{ " ++ ", ".intercalate (fs.map PTy.print) ++ " }"
  | .struct true fs => "<{ " ++ ", ".intercalate (fs.map PTy.print) ++ " }>"
  | .named nm => printRawId "%" nm
  | .fn r ps va =>
    let args := ps.map PTy.print ++ (if va then ["..."] else [])
    s!"{r.print} ({", ".intercalate args})"
  | .other s => s

def PTy.ofLlvmType : LlvmType → PTy
  | .int w => .int w
  | .byte w => .byte w
  | .float ft => .float ft
  | .ptr as => .ptr as
  | .vector n e => .vec false n (PTy.ofLlvmType e)
  | .scalableVector n e => .vec true n (PTy.ofLlvmType e)
  | .array n e => .arr n (PTy.ofLlvmType e)
  | .struct p fs => .struct p (fs.map PTy.ofLlvmType)
  | .named nm => .named nm
  | .function r ps va =>
    .fn (match r with | .void => .void | .ret t => PTy.ofLlvmType t) (ps.map PTy.ofLlvmType) va

/-! ### Writer context -/

/-- Static context for printing instructions of one module. -/
structure WCtx where
  toks      : Array Tok
  dl        : DataLayout
  /-- Named struct definitions (as written). -/
  typeDefs  : List (RawId × PTy)
  /-- Metadata definitions `!N = ...`: name ↦ canonical content key. -/
  mdDefs    : List (String × String)
  /-- LLVM slot numbers for metadata nodes, keyed by canonical content. -/
  mdSlots   : List (String × Nat)
  /-- Declared/defined function types (for variadic call printing). -/
  fnTypes   : List (String × LlvmType)
  vscale    : Nat := 4
  /-- Tokens at or beyond `limit` read as `eof` (0 = unbounded). -/
  limit     : Nat := 0
  /-- Slot renumbering of anonymous local values/blocks of the current function (`%N`). -/
  localSlots : List (Nat × Nat) := []
  /-- Attribute groups `attributes #N = { ... }` (canonically ordered attribute strings). -/
  attrGroupDefs : List (Nat × List String) := []

def WCtx.tok (c : WCtx) (i : Nat) : Tok :=
  if c.limit != 0 && i ≥ c.limit then .eof else c.toks.getD i .eof

/-- Print a local identifier, renumbering anonymous values as LLVM's slot tracker does. -/
def WCtx.loc (c : WCtx) : RawId → String
  | .anonymous n => "%" ++ toString ((c.localSlots.find? (·.1 == n)).map (·.2) |>.getD n)
  | id => printRawId "%" id

/-- Recursion budget of the token-level printers below. Each recursive call spends one unit, and
every chain of calls consumes a source token at least every few calls, so the budget is never the
limiting factor on real input; it only makes termination structural (no `partial`). -/
def WCtx.fuel (c : WCtx) : Nat := 4 * (c.toks.size + 1)

/-- Resolve named types to their structural definition (bounded depth). -/
def WCtx.resolve (c : WCtx) (t : PTy) (depth : Nat := 16) : PTy :=
  match t, depth with
  | .named _, 0 => t
  | .named nm, depth + 1 =>
    match c.typeDefs.find? (·.1 == nm) with
    | some (_, d) => c.resolve d depth
    | none => t
  | _, _ => t

/-! ### Constant values -/

/-- A parsed operand / constant, prior to canonical printing. -/
inductive CVal where
  | raw     (s : String)                 -- identifiers and anything printed verbatim
  | int     (v : Int)
  | fpBits  (bits : Nat)                 -- `IEEEFloat` bits in the semantic format of the type
  | fpDec   (neg : Bool) (m : Nat) (e : Int)
  | fpSpec  (neg isInf quiet : Bool) (payload : Nat)
  | bool    (b : Bool)
  | null | zero | undef | poison | none
  | str     (bytes : List Nat)
  | agg     (elems : List (PTy × CVal))  -- array / vector / struct elements
  | splat   (ty : PTy) (v : CVal)
  | expr    (s : String)                 -- constant expression (already printed)
deriving Inhabited, BEq, Repr

private def fpOf (ft : FloatType) : CVal → Option (IEEEFloat ft.format)
  | .fpBits b => some (IEEEFloat.ofNatBits b).readEncoding
  | .fpDec n m e =>
    match ft with
    -- a decimal `ppc_fp128` constant is the double-double nearest to it
    | .ppc_fp128 => some (IEEEFloat.quadToDoubleDouble .RNE (IEEEFloat.ofDecimal .fp128 .RNE n m e))
    | ft' => some (IEEEFloat.ofDecimal ft'.format .RNE n m e)
  | .fpSpec n isInf q p =>
    some (if isInf then IEEEFloat.inf ft.format n
          else if q then IEEEFloat.qNaN ft.format n p
          else IEEEFloat.sNaN ft.format n (if p == 0 then 1 else p))
  | .int v => some (IEEEFloat.ofDecimal ft.format .RNE (v < 0) v.natAbs 0)
  | _ => none

/-- Decode a hexadecimal float literal of tag `tag` for type `ft` into semantic `IEEEFloat` bits. -/
def decodeHexFloat (ft : FloatType) (tag : Char) (val : Nat) : Nat :=
  match ft, tag with
  | .float, 'd' | .half, 'd' | .bfloat, 'd' =>
    -- exact conversion; NaNs keep their signaling bit and top payload (`IEEEFloat.narrowFromDoubleHex`)
    (IEEEFloat.narrowFromDoubleHex ft.format val).bits.toNat
  | _, 'f' =>
    -- `f0x<bits>`: the type's APInt bit pattern, which is our representation for every type
    val
  | .x86_fp80, 'K' =>
    -- the x87 encoding itself (our representation keeps the explicit integer bit)
    val &&& ((1 <<< 80) - 1)
  | .fp128, 'L' =>
    let first := val >>> 64
    let second := val &&& ((1 <<< 64) - 1)
    (second <<< 64) ||| first
  | .ppc_fp128, 'M' =>
    let hi := val >>> 64
    let lo := val &&& ((1 <<< 64) - 1)
    (lo <<< 64) ||| hi
  | _, _ => val

/-- An element of an aggregate constant is smaller than the aggregate (termination measure for the
structural recursions below, which recurse through `List.map`/`List.all`). -/
theorem CVal.sizeOf_lt_agg {p : PTy × CVal} {es : List (PTy × CVal)} (h : p ∈ es) :
    sizeOf p.2 < sizeOf (CVal.agg es) := by
  have := List.sizeOf_lt_of_mem h
  cases p; simp_all; omega

namespace CVal

/-- `Constant::isNullValue` for a value of type `t`. -/
def isNull (c : WCtx) (t : PTy) : CVal → Bool
  | .zero | .null => true
  | .bool b => !b
  | .int v =>
    match c.resolve t with
    | .float ft => match fpOf ft (.int v) with | some f => f.bits.toNat == 0 | _ => false
    | _ => v == 0
  | .fpBits b => b == 0
  | v@(.fpDec ..) =>
    match c.resolve t with
    | .float ft => match fpOf ft v with | some f => f.bits.toNat == 0 | _ => false
    | _ => false
  | .str bs => bs.all (· == 0)
  | .agg es => es.attach.all fun ⟨p, _⟩ => p.2.isNull c p.1
  | .splat et v => v.isNull c et
  | _ => false
termination_by v => v
decreasing_by
  · exact CVal.sizeOf_lt_agg ‹_›
  · simp_wf; omega

def isPoison : CVal → Bool
  | .poison => true
  | _ => false

/-- Element is a simple `ConstantInt` / `ConstantFP` / `ConstantByte`. -/
def isSimple : CVal → Bool
  | .int _ | .fpBits _ | .fpDec .. | .fpSpec .. | .bool _ => true
  | _ => false

end CVal

private def elemOf (c : WCtx) (t : PTy) (i : Nat) : PTy :=
  match c.resolve t with
  | .vec _ _ e | .arr _ e => e
  | .struct _ fs => fs.getD i .void
  | _ => .void

/-- Canonicalize a constant the way `llvm::Constant` uniquing does. -/
def canon (c : WCtx) (t : PTy) (v : CVal) : CVal :=
  match v with
  | .agg es0 =>
    let es := es0.attach.map fun ⟨p, _⟩ => (p.1, canon c p.1 p.2)
    let rt := c.resolve t
    match rt with
    | .struct _ _ =>
      if es.isEmpty then .zero
      else if es.all (fun (et, ev) => ev.isNull c et) then .zero
      else if es.all (fun (_, ev) => ev.isPoison) then .poison
      else if es.all (fun (_, ev) => ev == .undef) then .undef
      else .agg es
    | _ =>
      match es with
      | [] => .zero
      | (_, first) :: _ =>
        let allSame := es.all (fun (_, ev) => ev == first)
        if allSame && first.isPoison then .poison
        else if allSame && first == .undef then .undef
        else if allSame && first.isNull c (elemOf c t 0) then
          (match rt with
           | .vec _ _ (.ptr as) => .splat (.ptr as) .null
           | _ => .zero)
        else
          match rt with
          | .arr _ (.int 8) =>
            if es.all (fun (_, ev) => match ev with | .int _ => true | _ => false) then
              .str (es.map fun (_, ev) => match ev with | .int i => (i % 256).toNat | _ => 0)
            else .agg es
          | .vec _ _ e =>
            if allSame && first.isSimple then .splat e first else .agg es
          | _ => .agg es
  | .zero =>
    match c.resolve t with
    | .vec _ _ (.ptr as) => .splat (.ptr as) .null
    | _ => .zero
  | .str bs =>
    if bs.all (· == 0) then .zero else .str bs
  | .splat et ev =>
    let ev' := canon c et ev
    if ev'.isPoison then .poison
    else if ev' == .undef then .undef
    else if ev'.isNull c et then
      (match et with
       | .ptr _ => .splat et .null
       | _ => .zero)
    else if ev'.isSimple then .splat et ev'
    else
      match c.resolve t with
      | .vec false n _ => .agg (List.replicate n (et, ev'))
      | _ => .splat et ev'
  | other => other
termination_by v
decreasing_by all_goals first | exact CVal.sizeOf_lt_agg ‹_› | (simp_wf; omega)

/-- `printEscapedString`. -/
def escapeCString (bytes : List Nat) : String :=
  bytes.foldl (fun acc b =>
    let ch := Char.ofNat b
    if b ≥ 32 && b < 127 && b != 92 && b != 34 then acc.push ch
    else acc ++ "\\" ++ Hex.upperPadded 2 b) ""

/-- Print an integer `v` as a signed value of width `w` (`APInt` printing). -/
def signedOfWidth (w : Nat) (v : Int) : Int :=
  if w == 0 then v else
  let m := v.toNat % (2 ^ w)
  let mn : Int := (v % (2 ^ w : Int))
  let u := if mn < 0 then mn + 2 ^ w else mn
  let _ := m
  if u ≥ 2 ^ (w - 1) then u - 2 ^ w else u

/-- Print a (canonicalized) constant value of type `t` (without the type). -/
def printConst (c : WCtx) (t : PTy) (v : CVal) : String :=
  match v with
  | .raw s => s
  | .expr s => s
  | .null => "null"
  | .zero => "zeroinitializer"
  | .undef => "undef"
  | .poison => "poison"
  | .none => "none"
  | .bool b =>
    match c.resolve t with
    | .int 1 => if b then "true" else "false"
    | .int w => toString (if b then signedOfWidth w 1 else 0)
    | _ => if b then "true" else "false"
  | .int i =>
    match c.resolve t with
    | .int 1 => if i % 2 != 0 then "true" else "false"
    | .int w | .byte w => toString (signedOfWidth w i)
    | .float ft =>
      match fpOf ft (.int i) with
      | some f => FloatLiteral.asmString ft f
      | none => toString i
    | _ => toString i
  | .fpBits _ | .fpDec .. | .fpSpec .. =>
    match c.resolve t with
    | .float ft =>
      match fpOf ft v with
      | some f => FloatLiteral.asmString ft f
      | none => "<float>"
    | _ => "<float>"
  | .str bs => "c\"" ++ escapeCString bs ++ "\""
  | .splat et ev =>
    let evStr := printConst c et ev
    match c.resolve t, ev with
    | .vec true n _, .raw _ | .vec true n _, .expr _ =>
      -- LLVM prints a scalable splat of a non-arithmetic constant as a `shufflevector` expression
      let vt := PTy.vec true n et
      let mt := PTy.vec true n (.int 32)
      s!"shufflevector ({vt.print} insertelement ({vt.print} poison, {et.print} {evStr}, i64 0), {vt.print} poison, {mt.print} zeroinitializer)"
    | _, _ => s!"splat ({et.print} {evStr})"
  | .agg es =>
    let items := es.attach.map fun ⟨p, _⟩ => s!"{p.1.print} {printConst c p.1 p.2}"
    match c.resolve t with
    | .vec .. => "<" ++ ", ".intercalate items ++ ">"
    | .arr .. => "[" ++ ", ".intercalate items ++ "]"
    | .struct true _ => "<{ " ++ ", ".intercalate items ++ " }>"
    | _ => "{ " ++ ", ".intercalate items ++ " }"
termination_by v
decreasing_by all_goals first | exact CVal.sizeOf_lt_agg ‹_› | (simp_wf; omega)

end LeanNanoLlvm.Llubi
