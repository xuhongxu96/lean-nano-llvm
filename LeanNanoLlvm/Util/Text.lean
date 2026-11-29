/-!
# Kernel-reducible string helpers

The semantics compares intrinsic and library-function names (`strHasPrefix`, `strEq`), and
certificates evaluate those comparisons in the kernel. The kernel decodes a `String`'s UTF-8 bytes
to characters slowly (`String.toList` of a 30-character literal takes about a second), so both
helpers compare the bytes (`String.toUTF8`) directly, which is about ten times cheaper.
-/

namespace LeanNanoLlvm

/-- The `n` bytes of `b` from position `i` are those of `a`. -/
def bytesAgreeFrom (a b : ByteArray) : Nat → Nat → Bool
  | 0, _ => true
  | n + 1, i => a.get! i == b.get! i && bytesAgreeFrom a b n (i + 1)

/-- `p` is a prefix of `s`, byte-wise (for UTF-8 strings, the same as character-wise when `p` is
a whole string). -/
def strHasPrefix (s p : String) : Bool :=
  p.toUTF8.size ≤ s.toUTF8.size && bytesAgreeFrom s.toUTF8 p.toUTF8 p.toUTF8.size 0

/-- String equality, byte-wise. -/
def strEq (s t : String) : Bool :=
  s.toUTF8.size == t.toUTF8.size && strHasPrefix s t

theorem bytesAgreeFrom_spec {a b : ByteArray} :
    ∀ {n i}, bytesAgreeFrom a b n i = true → ∀ j, i ≤ j → j < i + n → a.get! j = b.get! j
  | 0, _, _, j, h1, h2 => by omega
  | n + 1, i, h, j, h1, h2 => by
    simp only [bytesAgreeFrom, Bool.and_eq_true, beq_iff_eq] at h
    by_cases hj : j = i
    · subst hj; exact h.1
    · exact bytesAgreeFrom_spec h.2 j (by omega) (by omega)

theorem eq_of_strEq {s t : String} (h : strEq s t = true) : s = t := by
  simp only [strEq, strHasPrefix, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
  obtain ⟨hsz, -, hag⟩ := h
  apply String.toByteArray_inj.mp
  apply ByteArray.ext
  apply Array.ext
  · exact hsz
  · intro i h1 h2
    have := bytesAgreeFrom_spec hag i (Nat.zero_le _) (by rw [Nat.zero_add]; exact h2)
    have e1 : s.toByteArray.data[i]! = s.toByteArray.data[i] := getElem!_pos s.toByteArray.data i h1
    have e2 : t.toByteArray.data[i]! = t.toByteArray.data[i] := getElem!_pos t.toByteArray.data i h2
    rw [← e1, ← e2]
    exact this

end LeanNanoLlvm
