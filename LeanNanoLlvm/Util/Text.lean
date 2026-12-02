import Lean

/-!
# Kernel-reducible name tests

The semantics compares intrinsic and library-function names against fixed prefixes and names,
and certificates evaluate those comparisons in the kernel. The kernel handles a `String` literal
slowly: it is decoded or encoded character by character every time it is used (`String.toUTF8`
of a 30-character literal takes a large fraction of a second). So a name test never touches a
literal string at run time: `strHasPrefix s "llvm.memcpy"` and `strEq s "malloc"` are notations
that expand, at elaboration time, to a comparison of `nameBytes s` (the UTF-8 bytes of `s`, as
numerals) with the literal's bytes, written out as their count and one base-256 numeral. `nameBytes s` is the same
expression in every test of a dispatch, so the kernel computes it once; comparing numerals is
cheap.
-/

namespace LeanNanoLlvm

/-- The UTF-8 bytes of a string, as natural numbers. -/
def nameBytes (s : String) : List Nat := s.toUTF8.data.toList.map UInt8.toNat

/-- The first `len` bytes of `nb` are the base-256 digits of `code`, least significant first. -/
def bytesMatchCode : List Nat → Nat → Nat → Bool
  | _, 0, _ => true
  | [], _ + 1, _ => false
  | b :: bs, n + 1, code => b == code % 256 && bytesMatchCode bs n (code / 256)

/-- The base-256 code of a byte list (least significant first). -/
def bytesCode : List Nat → Nat
  | [] => 0
  | b :: bs => b + 256 * bytesCode bs

/-- `nb` starts with the bytes of the literal `_lit`, given as their count and code. The literal
itself is not used (the kernel never decodes it); it keeps goals readable. -/
def hasPfxC (nb : List Nat) (_lit : String) (len code : Nat) : Bool := bytesMatchCode nb len code

/-- `nb` is exactly the bytes of the literal `_lit` (their count and code). -/
def eqC (nb : List Nat) (_lit : String) (len code : Nat) : Bool :=
  nb.length == len && bytesMatchCode nb len code

/-- `strHasPrefix s "p"`: `s` starts with the literal `p` (byte-wise). -/
syntax:max (name := strHasPrefixStx) "strHasPrefix " term:max str : term
macro_rules (kind := strHasPrefixStx)
  | `(strHasPrefix $s $p:str) => do
    let bs := p.getString.toUTF8.data.toList.map UInt8.toNat
    `(hasPfxC (nameBytes $s) $p $(Lean.quote bs.length) $(Lean.quote (bytesCode bs)))

/-- `strEq s "t"`: `s` is the literal `t` (byte-wise). -/
syntax:max (name := strEqStx) "strEq " term:max str : term
macro_rules (kind := strEqStx)
  | `(strEq $s $t:str) => do
    let bs := t.getString.toUTF8.data.toList.map UInt8.toNat
    `(eqC (nameBytes $s) $t $(Lean.quote bs.length) $(Lean.quote (bytesCode bs)))

theorem bytesMatchCode_self : ∀ (bs : List Nat), (∀ b ∈ bs, b < 256) →
    bytesMatchCode bs bs.length (bytesCode bs) = true
  | [], _ => rfl
  | b :: bs, h => by
    have hb : b < 256 := h b (List.mem_cons_self ..)
    simp only [List.length_cons, bytesMatchCode, bytesCode, Bool.and_eq_true, beq_iff_eq]
    refine ⟨by omega, ?_⟩
    have : (b + 256 * bytesCode bs) / 256 = bytesCode bs := by omega
    rw [this]
    exact bytesMatchCode_self bs (fun x hx => h x (List.mem_cons_of_mem _ hx))

theorem eq_of_bytesMatchCode : ∀ (xs ys : List Nat), xs.length = ys.length → (∀ b ∈ ys, b < 256) →
    bytesMatchCode xs ys.length (bytesCode ys) = true → xs = ys
  | [], [], _, _, _ => rfl
  | x :: xs, y :: ys, hl, hy, h => by
    have hb : y < 256 := hy y (List.mem_cons_self ..)
    simp only [List.length_cons, bytesMatchCode, bytesCode, Bool.and_eq_true, beq_iff_eq] at h hl
    have h1 : x = y := by omega
    have : (y + 256 * bytesCode ys) / 256 = bytesCode ys := by omega
    rw [this] at h
    rw [h1, eq_of_bytesMatchCode xs ys (by omega) (fun b hb => hy b (List.mem_cons_of_mem _ hb)) h.2]
  | [], _ :: _, hl, _, _ | _ :: _, [], hl, _, _ => by simp at hl

theorem nameBytes_lt (s : String) : ∀ b ∈ nameBytes s, b < 256 := by
  intro b hb
  simp only [nameBytes, List.mem_map] at hb
  obtain ⟨u, -, rfl⟩ := hb
  exact u.toNat_lt

theorem nameBytes_inj {s t : String} (h : nameBytes s = nameBytes t) : s = t := by
  apply String.toByteArray_inj.mp
  apply ByteArray.ext
  apply Array.ext
  · have := congrArg List.length h
    simpa [nameBytes] using this
  · intro i h1 h2
    have := congrArg (fun l => l[i]?) h
    simp only [nameBytes, List.getElem?_map, Array.getElem?_toList] at this
    have e1 : s.toUTF8.data[i]? = some s.toByteArray.data[i] := Array.getElem?_eq_getElem h1
    have e2 : t.toUTF8.data[i]? = some t.toByteArray.data[i] := Array.getElem?_eq_getElem h2
    rw [e1, e2] at this
    simp only [Option.map_some, Option.some.injEq] at this
    exact UInt8.toNat_inj.mp this

/-- A byte-wise name equality is an equality of names: `strEq name "t"` is
`eqC (nameBytes name) "t" len code` with `len`, `code` those of `nameBytes "t"`. -/
theorem eq_of_strEq {s t : String}
    (h : eqC (nameBytes s) t (nameBytes t).length (bytesCode (nameBytes t)) = true) : s = t := by
  simp only [eqC, Bool.and_eq_true, beq_iff_eq] at h
  exact nameBytes_inj (eq_of_bytesMatchCode _ _ h.1 (nameBytes_lt t) h.2)

end LeanNanoLlvm
