import LeanNanoLlvm.Refinement.Tactic
import LeanNanoLlvm.Refinement.Disprove.Reloc
import LeanNanoLlvm.Refinement.LlText

/-!
# Alive2 issue #1113: Comparison of escaped pointers too non-deterministic

<https://github.com/AliveToolkit/alive2/issues/1113>: allocas may be adjacent.
-/

namespace LeanNanoLlvm.Tests.Alive2Issues

open LeanNanoLlvm Semantics Refinement

/-- A memory whose only free space is `[8, 20)`: an 8-byte object fits at 8 only, and a 4-byte one
after it at 16 only. -/
def gapMem : MemoryState where
  nextAllocId := 3
  nextAddr := 2 ^ 64
  usedMem := 8
  objects := ((∅ : AssocMap AllocId MemoryObject).insert 1
    { allocId := 1, baseAddr := 1, size := 7, align := 1, addrSpace := 0, name := "lo",
      state := .alive, allocKind := .heap, bytes := Array.replicate 7 MemByte.poison }).insert 2
    { allocId := 2, baseAddr := 20, size := 2 ^ 64 - 21, align := 1, addrSpace := 0, name := "hi",
      state := .alive, allocKind := .heap, bytes := #[] }

theorem gapMem_wf : gapMem.WellFormed := by
  refine ⟨by decide, by decide, fun id mo h => ?_⟩
  simp only [gapMem, AssocMap.get?_insert] at h
  split at h
  · rename_i hid; cases h; have hid' := beq_iff_eq.mp hid; subst hid'
    exact ⟨rfl, by decide, by decide, by decide⟩
  · split at h
    · rename_i hid; cases h; have hid' := beq_iff_eq.mp hid; subst hid'
      exact ⟨rfl, by decide, by decide, by decide⟩
    · simp at h

/-- `@tgt` does not refine `@src`, as the issue says. In `gapMem`, the only free space is `[8, 20)`,
so `%a` is placed at 8 and `%a2` at 16, right after it: `%gep` equals `%a2`, the call to `@escape`
emits the same event in both functions, and `@src` returns `true` where `@tgt` returns `false`. -/
theorem alive2_1113 : ¬ ll_refines% "define i1 @src() {
    %a = alloca i64
    %a2 = alloca i32
    %gep = getelementptr i8, ptr %a, i64 8
    %cmp = icmp eq ptr %gep, %a2
    call void @escape(ptr %a, ptr %a2)
    ret i1 %cmp
}

define i1 @tgt() {
    %a = alloca i64
    %a2 = alloca i32
    %gep = getelementptr i8, ptr %a, i64 8
    %cmp = icmp eq ptr %gep, %a2
    call void @escape(ptr %a, ptr %a2)
    ret i1 false
}

declare void @escape(ptr, ptr)
" := by
  refine Definition.IsRefinedByIn.not_of_witness (initMem := gapMem) (ext := {})
    gapMem_wf [] (by llvm_wf) ExtEnv.default_monotone rfl (by decide +kernel) ?_
  refine Config.IsRefinedBy.not_of_avoids
    (Terminates.of_runCfgO_halted default 40 (initCallConfig_wf gapMem_wf _ _ _ _ _ _ _) rfl) ?_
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
    have h1 := hdisj 1 _ (by simp [gapMem, AssocMap.get?_insert]; rfl)
    have h2 := hdisj 2 _ (by simp [gapMem, AssocMap.get?_insert]; rfl)
    simp only [reduceTypeAllocSize, reduceGetAddressSizeInBits,
      Option.getD_none, Nat.one_shiftLeft] at haligned h1 h2 hspace
    simp (config := { decide := true }) at haligned h1 h2 hspace
    have hb : b = 8 := by omega
    subst hb
    clear haligned h1 h2 hspace hdisj hpos
    clear hbud hsz
    simp only [finishRegInstr, CallFrame.advance, MachineState.withFramesAndMemory]
    apply Config.Avoids.of_alloca rfl rfl
    case hsize =>
      simp (config := { decide := true }) [MemoryState.exceedsMaxObjectSize, reduceTypeAllocSize]
    case hmem =>
      rintro (⟨_, h⟩ | h)
      · revert h; simp [gapMem]; decide
      · refine h 16 ⟨by decide, ?_, ?_, fun id mo hget => ?_⟩
        · simp (config := { decide := true })
        · simp (config := { decide := true }) [reduceTypeAllocSize]
        · simp only [gapMem, AssocMap.get?_insert] at hget
          simp only [reduceTypeAllocSize]
          split at hget
          · cases hget; simp
          · split at hget
            · cases hget; decide
            · split at hget
              · cases hget; decide
              · simp at hget
    case h =>
      intro obj mem' hspec
      obtain ⟨hsz, hbud, hid, hsize, hal, has, hnm, hk, hc, hst', hby', hpos, haligned, hspace, hdisj, hmem'⟩ := hspec
      obtain ⟨id, b, sz, al, as, nm, stt', ak, ic, bs'⟩ := obj
      simp only at hid hsize hal has hnm hk hc hst' hby' hpos haligned hspace hdisj
      subst hmem' hid has hnm hk hc hsize hal
      have h1 := hdisj 1 _ (by simp [gapMem, AssocMap.get?_insert]; rfl)
      have h2 := hdisj 2 _ (by simp [gapMem, AssocMap.get?_insert]; rfl)
      have h3 := hdisj 3 _ (by simp [gapMem, AssocMap.get?_insert]; rfl)
      simp only [reduceTypeAllocSize, reduceGetAddressSizeInBits,
        Option.getD_none, Nat.one_shiftLeft] at haligned h1 h2 h3 hspace
      simp (config := { decide := true }) at haligned h1 h2 h3 hspace
      have hb : b = 16 := by omega
      subst hb
      clear haligned h1 h2 h3 hspace hdisj hpos
      simp only [finishRegInstr, CallFrame.advance, MachineState.withFramesAndMemory]
      refine Config.Avoids.of_gep (res := ?res) rfl rfl rfl
        (EvalExpList.cons_leaf_eq rfl EvalExpList.nil_eq) ?hres ?cont
      case hres =>
        simp (config := { decide := true }) [evalGEPValuesPure, evalGEPValuesPure.stepIdxs,
          computeScaledPtrAdd, computePtrAddStep, canonicalizeGEPIndex,
          AST.DataLayout.getIndexSizeInBits, AST.DataLayout.getPointerLayout,
          AST.LlvmType.scalarType, MemoryState.derivePointer,
          gapMem]
        rfl
      case cont =>
        simp only [finishRegInstr, CallFrame.advance, MachineState.withFramesAndMemory]
        llvm_symexec
        simp only [MemoryState.derivePointer, gapMem]
        decide
end LeanNanoLlvm.Tests.Alive2Issues
