import LeanNanoLlvm.Refinement.Tactic
import LeanNanoLlvm.Refinement.Disprove.Lemmas
import LeanNanoLlvm.Refinement.LlText

/-!
# Alive2 issue #810: False negative with compare of GEPs

<https://github.com/AliveToolkit/alive2/issues/810>: gep beyond the object compared with its end.
-/

namespace LeanNanoLlvm.Tests.Alive2Issues

open LeanNanoLlvm Semantics Refinement

/-- A memory with an object at the top of the address space (`[2^64 - 5, 2^64 - 1)`). -/
def topMem : MemoryState where
  nextAllocId := 2
  nextAddr := 2 ^ 64
  usedMem := 4
  objects := (∅ : AssocMap AllocId MemoryObject).insert 1
    { allocId := 1, baseAddr := 2 ^ 64 - 5, size := 4, align := 1, addrSpace := 0, name := "top",
      state := .alive, allocKind := .heap, bytes := Array.replicate 4 MemByte.poison }

theorem topMem_wf : topMem.WellFormed := by
  refine ⟨by decide, by decide, fun id mo h => ?_⟩
  simp only [topMem, AssocMap.get?_insert] at h
  split at h
  · rename_i hid; cases h; have hid' := beq_iff_eq.mp hid; subst hid'
    exact ⟨rfl, by decide, by decide, by decide⟩
  · simp at h

/-- `@tgt` does not refine `@src` in our relation, which quantifies over every initial memory: in
`topMem`, an object occupies the top of the address space, so `%arr` is placed where `%arr + 4`
does not wrap, `%c` is `true`, and `@tgt`'s `false` is none of `@src`'s results, as the issue says (a false
negative of Alive2, which places `%arr` at the top, where `%gep.2` wraps to 0). -/
theorem alive2_810 : ¬ ll_refines% "define i1 @src() {
entry:
  %arr = alloca [3 x i8]
  %upper = getelementptr inbounds [3 x i8], ptr %arr, i64 0, i64 3
  %gep.2 = getelementptr [3 x i8], ptr %arr, i64 1, i64 1
  %c = icmp ugt ptr %gep.2, %upper
  ret i1 %c
}

define i1 @tgt() {
entry:
  ret i1 false
}
" := by
  refine Definition.IsRefinedByIn.not_of_witness (initMem := topMem) (ext := {})
    topMem_wf [] (by llvm_wf) ExtEnv.default_monotone rfl (by decide +kernel) ?_
  apply Config.IsRefinedBy.not_of_avoids (trY := []) (vY := .bv 1 (.value 0#1))
  case hY =>
    exact (Terminates.of_runCfgO default 4
      (initCallConfig_wf topMem_wf _ _ _ _ _ _ _) rfl rfl).choose_spec
  simp only [initCallConfig, mkEntryFrameWithMem, mkEntryFrame, bindFrameArgs, bindFrameArgs.go,
    applyByValCopies, applyByValCopies.go, splitPhis, AST.Definition.atVScale_of_hasScalable_false,
    List.length_nil, ↓reduceIte, Bool.false_eq_true]
  apply Config.Avoids.of_alloca rfl rfl
  case hsize => rfl
  case hmem =>
    rintro (⟨_, h⟩ | h)
    · revert h; decide
    · exact h 8 ((MemoryState.placementOkB_iff _ _ _ _ _ _).mp (by decide))
  case h =>
    intro obj mem' hspec
    obtain ⟨hsz, hbud, hid, hsize, hal, has, hnm, hk, hc, hst, hby, hpos, haligned, hspace, hdisj, hmem'⟩ := hspec
    obtain ⟨id, b, sz, al, as, nm, stt, ak, ic, bs⟩ := obj
    simp only at hid hsize hal has hnm hk hc hst hby hpos haligned hspace hdisj
    subst hmem' hid has hnm hk hc hsize hal
    -- the top object leaves room above `%arr`: `b + 4 < 2^64`
    have htop := hdisj 1 _ (by simp [topMem, AssocMap.get?_insert]; rfl)
    simp only at htop hspace
    have hb4 : b + 4 < 2 ^ 64 := by
      simp only [reduceGetAddressSizeInBits, Nat.one_shiftLeft] at hspace
      simp (config := { decide := true }) at hspace htop
      omega
    simp only [finishRegInstr, CallFrame.advance, MachineState.withFramesAndMemory]
    refine Config.Avoids.of_gep (res := ?res) rfl rfl rfl
      (EvalExpList.cons_leaf_eq rfl (EvalExpList.cons_leaf_eq rfl EvalExpList.nil_eq)) ?hres ?cont
    case hres =>
      simp (config := { decide := true }) [evalGEPValuesPure, evalGEPValuesPure.stepIdxs,
        computeScaledPtrAdd, computePtrAddStep, canonicalizeGEPIndex,
        AST.DataLayout.getIndexSizeInBits, AST.DataLayout.getPointerLayout,
        AST.LlvmType.scalarType, MemoryState.resolveObject?, MemoryState.derivePointer,
        AssocMap.get?_insert, topMem]
      rfl
    case cont =>
      simp only [finishRegInstr, CallFrame.advance, MachineState.withFramesAndMemory]
      llvm_symexec
      have hb : b < 2 ^ 64 := by omega
      have hb3 : b + 3 < 2 ^ 64 := by omega
      have hb4' : b + 3 + 1 < 2 ^ 64 := by omega
      have hno : ¬ b + 3 < b := by omega
      split
      next v heq =>
        simp (config := { decide := true }) [liftBinaryPure, MemoryState.derivePointer,
          AST.DataLayout.getPointerLayout, MemoryObject.inBounds, Nat.mod_eq_of_lt hb,
          Nat.mod_eq_of_lt hb3, BitVec.lt_def, BitVec.toNat_add, BitVec.toNat_ofNat,
          Nat.shiftRight_eq_zero _ _ hb, Nat.shiftRight_eq_zero _ _ hb3, Nat.mod_eq_of_lt hb4', hno,
          Nat.zero_shiftLeft, Nat.zero_mod, Nat.zero_or, evalICmpScalarPure] at heq
        subst heq
        apply Config.Avoids.of_exec_det rfl (fun _ => rfl) rfl
        refine Config.Avoids.of_halted ?_
        have hlt : BitVec.ofNat 64 (b + 3) < BitVec.ofNat 64 (b + 3 + 1) := by
          rw [BitVec.lt_def, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hb3,
            Nat.mod_eq_of_lt hb4']
          omega
        simp [notRefinesB, icmp, evalICmpPred, BitVec.ult_iff_lt, hlt]
      next err heq =>
        simp (config := { decide := true }) [liftBinaryPure, MemoryState.derivePointer,
          AST.DataLayout.getPointerLayout, MemoryObject.inBounds, Nat.mod_eq_of_lt hb,
          Nat.mod_eq_of_lt hb3, BitVec.lt_def, BitVec.toNat_add, BitVec.toNat_ofNat,
          Nat.shiftRight_eq_zero _ _ hb, Nat.shiftRight_eq_zero _ _ hb3, Nat.mod_eq_of_lt hb4', hno,
          Nat.zero_shiftLeft, Nat.zero_mod, Nat.zero_or, evalICmpScalarPure] at heq

end LeanNanoLlvm.Tests.Alive2Issues
