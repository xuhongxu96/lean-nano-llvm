import LeanNanoLlvm.Util.Config
import LeanNanoLlvm.Util.Oracle
import LeanNanoLlvm.Util.AssocMap
import LeanNanoLlvm.AST.AST
import LeanNanoLlvm.AST.DataLayout
import LeanNanoLlvm.AST.Print
import LeanNanoLlvm.Semantics.IntOps
import LeanNanoLlvm.Semantics.FloatOps
import LeanNanoLlvm.Semantics.Memory
import LeanNanoLlvm.Util.Hex

/-!
# Runtime values

`RegisterValue`, the value of an SSA register (mirroring `llubi::AnyValue`), its decidable
equality, and basic queries.
-/

namespace LeanNanoLlvm.Semantics

open AST

/--
Runtime SSA value representation covering all first-class LLVM IR types
(mirrors `llubi::AnyValue`).
-/
inductive RegisterValue : Type where
  | bv     (w : Nat) (val : IntW w)
  | byte   (w : Nat) (bits : List MemBit)
  | float  (ft : FloatType) (val : FloatW ft)
  | ptr    (addrSpace : Nat) (val : PoisonOr Pointer)
  | vector (elemTy : LlvmType) (elems : List RegisterValue)
  | array  (elemTy : LlvmType) (elems : List RegisterValue)
  | struct (packed : Bool) (fieldTys : List LlvmType) (fields : List RegisterValue)
  | void

namespace RegisterValue

/-- Debug rendering of a value: its type and payload, with integers in decimal and floats and
pointers as hexadecimal bit patterns (e.g. `i32 5`, `<i8 1, poison>`, `ptr(as=0) 0x8`). This is
the format of `lean-nano-llvm run` and of internal error messages; `llubiString` (`Display.lean`)
is `llubi`'s format. -/
def toString : RegisterValue → String
  | .void => "void"
  | .bv w pv => s!"i{w} {poisonOr pv fun bv => ToString.toString bv.toNat}"
  | .byte w bits => s!"b{w} {String.ofList (bits.reverse.map bitChar)}"
  | .float ft pv =>
    s!"{ft.print} {poisonOr pv fun f => "0x" ++ Hex.lowerPadded ((ft.bitWidth + 3) / 4) f.bits.toNat}"
  | .ptr as pv => s!"ptr(as={as}) {poisonOr pv fun p => "0x" ++ Hex.lower p.addr.toNat}"
  | .vector _ elems => "<" ++ list elems ++ ">"
  | .array _ elems => "[" ++ list elems ++ "]"
  | .struct packed _ fields => if packed then "<{ " ++ list fields ++ " }>" else "{ " ++ list fields ++ " }"
where
  poisonOr {α : Type} (pv : PoisonOr α) (f : α → String) : String :=
    match pv with
    | .poison => "poison"
    | .value v => f v
  bitChar : MemBit → Char
    | .concrete true _ => '1'
    | .concrete false _ => '0'
    | _ => '!'
  list : List RegisterValue → String
    | [] => ""
    | [v] => toString v
    | v :: vs => toString v ++ ", " ++ list vs

instance : ToString RegisterValue := ⟨toString⟩


mutual
def beq : RegisterValue → RegisterValue → Bool
  | .bv w1 v1, .bv w2 v2 =>
      if h : w1 = w2 then (h ▸ v1) == v2 else false
  | .byte w1 b1, .byte w2 b2 =>
      w1 == w2 && b1 == b2
  | .float ft1 v1, .float ft2 v2 =>
      if h : ft1 = ft2 then (h ▸ v1) == v2 else false
  | .ptr as1 v1, .ptr as2 v2 =>
      as1 == as2 && v1 == v2
  | .vector t1 es1, .vector t2 es2 =>
      t1 == t2 && beqList es1 es2
  | .array t1 es1, .array t2 es2 =>
      t1 == t2 && beqList es1 es2
  | .struct p1 ts1 fs1, .struct p2 ts2 fs2 =>
      p1 == p2 && ts1.length == ts2.length &&
      (ts1.zip ts2).all (fun (a, b) => a == b) && beqList fs1 fs2
  | .void, .void => true
  | _, _ => false

def beqList : List RegisterValue → List RegisterValue → Bool
  | [], [] => true
  | x :: xs, y :: ys => beq x y && beqList xs ys
  | _, _ => false
end

instance : BEq RegisterValue := ⟨beq⟩

mutual
def decEq : (a b : RegisterValue) → Decidable (a = b)
  | .bv w1 v1, .bv w2 v2 =>
    if hw : w1 = w2 then by
      subst hw
      exact if hv : v1 = v2 then isTrue (by rw [hv]) else isFalse (by intro h; cases h; exact hv rfl)
    else isFalse (by intro h; cases h; exact hw rfl)
  | .byte w1 b1, .byte w2 b2 =>
    if hw : w1 = w2 then
      if hb : b1 = b2 then isTrue (by rw [hw, hb]) else isFalse (by intro h; cases h; exact hb rfl)
    else isFalse (by intro h; cases h; exact hw rfl)
  | .float ft1 v1, .float ft2 v2 =>
    if hft : ft1 = ft2 then by
      subst hft
      exact if hv : v1 = v2 then isTrue (by rw [hv]) else isFalse (by intro h; cases h; exact hv rfl)
    else isFalse (by intro h; cases h; exact hft rfl)
  | .ptr as1 v1, .ptr as2 v2 =>
    if has : as1 = as2 then
      if hv : v1 = v2 then isTrue (by rw [has, hv]) else isFalse (by intro h; cases h; exact hv rfl)
    else isFalse (by intro h; cases h; exact has rfl)
  | .vector t1 es1, .vector t2 es2 =>
    if ht : t1 = t2 then
      match decEqList es1 es2 with
      | isTrue hes => isTrue (by rw [ht, hes])
      | isFalse hes => isFalse (by intro h; cases h; exact hes rfl)
    else isFalse (by intro h; cases h; exact ht rfl)
  | .array t1 es1, .array t2 es2 =>
    if ht : t1 = t2 then
      match decEqList es1 es2 with
      | isTrue hes => isTrue (by rw [ht, hes])
      | isFalse hes => isFalse (by intro h; cases h; exact hes rfl)
    else isFalse (by intro h; cases h; exact ht rfl)
  | .struct p1 ts1 fs1, .struct p2 ts2 fs2 =>
    if hp : p1 = p2 then
      if hts : ts1 = ts2 then
        match decEqList fs1 fs2 with
        | isTrue hfs => isTrue (by rw [hp, hts, hfs])
        | isFalse hfs => isFalse (by intro h; cases h; exact hfs rfl)
      else isFalse (by intro h; cases h; exact hts rfl)
    else isFalse (by intro h; cases h; exact hp rfl)
  | .void, .void => isTrue rfl
  | .bv _ _, .byte _ _ | .bv _ _, .float _ _ | .bv _ _, .ptr _ _ | .bv _ _, .vector _ _ | .bv _ _, .array _ _ | .bv _ _, .struct _ _ _ | .bv _ _, .void
  | .byte _ _, .bv _ _ | .byte _ _, .float _ _ | .byte _ _, .ptr _ _ | .byte _ _, .vector _ _ | .byte _ _, .array _ _ | .byte _ _, .struct _ _ _ | .byte _ _, .void
  | .float _ _, .bv _ _ | .float _ _, .byte _ _ | .float _ _, .ptr _ _ | .float _ _, .vector _ _ | .float _ _, .array _ _ | .float _ _, .struct _ _ _ | .float _ _, .void
  | .ptr _ _, .bv _ _ | .ptr _ _, .byte _ _ | .ptr _ _, .float _ _ | .ptr _ _, .vector _ _ | .ptr _ _, .array _ _ | .ptr _ _, .struct _ _ _ | .ptr _ _, .void
  | .vector _ _, .bv _ _ | .vector _ _, .byte _ _ | .vector _ _, .float _ _ | .vector _ _, .ptr _ _ | .vector _ _, .array _ _ | .vector _ _, .struct _ _ _ | .vector _ _, .void
  | .array _ _, .bv _ _ | .array _ _, .byte _ _ | .array _ _, .float _ _ | .array _ _, .ptr _ _ | .array _ _, .vector _ _ | .array _ _, .struct _ _ _ | .array _ _, .void
  | .struct _ _ _, .bv _ _ | .struct _ _ _, .byte _ _ | .struct _ _ _, .float _ _ | .struct _ _ _, .ptr _ _ | .struct _ _ _, .vector _ _ | .struct _ _ _, .array _ _ | .struct _ _ _, .void
  | .void, .bv _ _ | .void, .byte _ _ | .void, .float _ _ | .void, .ptr _ _ | .void, .vector _ _ | .void, .array _ _ | .void, .struct _ _ _ =>
    isFalse (by intro h; cases h)

def decEqList : (a b : List RegisterValue) → Decidable (a = b)
  | [], [] => isTrue rfl
  | x :: xs, y :: ys =>
    match decEq x y, decEqList xs ys with
    | isTrue hx, isTrue hxs => isTrue (by rw [hx, hxs])
    | isFalse hx, _ => isFalse (by intro h; cases h; exact hx rfl)
    | _, isFalse hxs => isFalse (by intro h; cases h; exact hxs rfl)
  | [], _ :: _ | _ :: _, [] => isFalse (by intro h; cases h)
end

instance : DecidableEq RegisterValue := decEq
instance : Inhabited RegisterValue := ⟨.void⟩

/- Produce the canonical `poison` value of LLVM type `ty`. -/
mutual
def poisonOf : LlvmType → RegisterValue
  | .int w => .bv w .poison
  | .byte w => .byte w (List.replicate w .poison)
  | .float ft => .float ft .poison
  | .ptr as => .ptr as .poison
  | .vector n elem => .vector elem (List.replicate n (poisonOf elem))
  | .array n elem => .array elem (List.replicate n (poisonOf elem))
  | .struct packed fields => .struct packed fields (poisonOfList fields)
  -- a scalable vector has no value before it is instantiated (`LlvmType.atVScale`)
  | .function .. | .named _ | .scalableVector .. => .void

def poisonOfList : List LlvmType → List RegisterValue
  | [] => []
  | t :: ts => poisonOf t :: poisonOfList ts
end

/- Produce the canonical zero / null value of LLVM type `ty`. -/
mutual
def nullOf (dl : DataLayout) : LlvmType → RegisterValue
  | .int w => .bv w (.value (BitVec.ofNat w 0))
  | .byte w => .byte w (List.replicate w (.concrete false none))
  | .float ft => .float ft (.value (IEEEFloat.zero ft.format false))
  | .ptr as => .ptr as (.value (Pointer.null dl as))
  | .vector n elem => .vector elem (List.replicate n (nullOf dl elem))
  | .array n elem => .array elem (List.replicate n (nullOf dl elem))
  | .struct packed fields => .struct packed fields (nullOfList dl fields)
  | .function .. | .named _ | .scalableVector .. => .void

def nullOfList (dl : DataLayout) : List LlvmType → List RegisterValue
  | [] => []
  | t :: ts => nullOf dl t :: nullOfList dl ts
end

/- Check whether `v` contains any poison scalar element (for `noundef` attribute checks). -/
mutual
def containsPoison : RegisterValue → Bool
  | .bv _ .poison => true
  | .byte _ bits => bits.any (fun b => !b.isConcrete)
  | .float _ .poison => true
  | .ptr _ .poison => true
  | .vector _ elems => containsPoisonList elems
  | .array _ elems => containsPoisonList elems
  | .struct _ _ fields => containsPoisonList fields
  | _ => false

def containsPoisonList : List RegisterValue → Bool
  | [] => false
  | v :: vs => containsPoison v || containsPoisonList vs
end

@[simp]
def isScalarPoison : RegisterValue → Bool
  | .bv _ .poison => true
  | .byte _ bits => !bits.isEmpty && bits.all (fun b => b.isPoison)
  | .float _ .poison => true
  | .ptr _ .poison => true
  | _ => false

/-- Convert an integer `BitVec w` into a concrete `RegisterValue.byte w` (LSB-first, no provenance). -/
def byteOfBitVec {w : Nat} (bv : BitVec w) : RegisterValue :=
  .byte w ((List.range w).map fun i => .concrete (bv.getLsbD i) none)

end RegisterValue

end LeanNanoLlvm.Semantics
