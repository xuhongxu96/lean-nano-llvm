import LeanNanoLlvm.Refinement.Tactic
import LeanNanoLlvm.Refinement.LlText

/-!
# Alive2 issue #1251: getelementptr nuw appears not limited to index bits

<https://github.com/AliveToolkit/alive2/issues/1251>: gep nuw with a 32-bit index width.
-/

namespace LeanNanoLlvm.Tests.Alive2Issues

open LeanNanoLlvm Semantics Refinement

/-- `@tgt` refines `@src`, as the issue says: with a 32-bit index, `getelementptr nuw` adds the
offset to the low 32 bits of `%p` without unsigned overflow (else poison), so `%p2`'s low 32 bits
are at least `%p`'s. (The pointer is 64 bits wide: arguments' pointers have the data layout's
width, `RegisterValue.ptrWidthsOkListB`.) -/
theorem alive2_1251 :
    ll_refines% "target datalayout = \"p:64:64:64:32\"
define i1 @src(ptr %p, i32 %offset) {
  %p2 = getelementptr nuw i8, ptr %p, i32 %offset
  %p.addr = ptrtoint ptr %p to i32
  %p2.addr = ptrtoint ptr %p2 to i32
  %cmp = icmp uge i32 %p2.addr, %p.addr
  ret i1 %cmp
}

define i1 @tgt(ptr %p, i32 %offset) {
  ret i1 true
}
" := by
  llvm_refine
  -- what remains: `p2`'s low 32 bits are `p`'s plus the offset, without unsigned overflow
  have hw : arg0.addrWidth = 64 := by
    simpa [RegisterValue.ptrWidthsOkListB, RegisterValue.ptrWidthsOkB] using hptrw
  have hov := h_ite_sym_1
  obtain ⟨prov, w, a⟩ := arg0
  simp only at hw hov ⊢
  subst hw
  simp only [BitVec.uaddOverflow, decide_eq_true_eq, BitVec.toNat_setWidth, Nat.not_le] at hov
  rw [BitVec.le_def, BitVec.toNat_or, BitVec.toNat_setWidth, BitVec.toNat_setWidth,
    BitVec.toNat_setWidth, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
  have h1 : a.toNat >>> 32 <<< 32 % 2 ^ 64 % 2 ^ 32 = 0 := by
    rw [Nat.shiftLeft_eq, Nat.mod_mod_of_dvd _ (by decide : 2 ^ 32 ∣ 2 ^ 64)]
    exact Nat.mul_mod_left _ _
  rw [h1, Nat.zero_or]
  have ha := a.isLt
  have hb := arg1.isLt
  omega

end LeanNanoLlvm.Tests.Alive2Issues
