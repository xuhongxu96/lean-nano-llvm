import LeanNanoLlvm.Refinement.Tactic
import LeanNanoLlvm.Refinement.Disprove.Reloc
import LeanNanoLlvm.Refinement.LlText

/-!
# Alive2 issue #1086: False positive with nocapture

<https://github.com/AliveToolkit/alive2/issues/1086>: memcpy to a local then read-only nocapture call.
-/

namespace LeanNanoLlvm.Tests.Alive2Issues

open LeanNanoLlvm Semantics Refinement

/-- The caller's `%val` is a 4-byte object at 4, and the only other free space is `[1, 4)` and
`[8, 12)`: a 4-byte, 4-aligned `alloca` fits at 8 only. -/
def valMem : MemoryState where
  nextAllocId := 3
  nextAddr := 2 ^ 64
  usedMem := 8
  objects := ((∅ : AssocMap AllocId MemoryObject).insert 1
    { allocId := 1, baseAddr := 4, size := 4, align := 4, addrSpace := 0, name := "val",
      state := .alive, allocKind := .heap, bytes := Array.replicate 4 MemByte.poison }).insert 2
    { allocId := 2, baseAddr := 12, size := 2 ^ 64 - 13, align := 1, addrSpace := 0, name := "hi",
      state := .alive, allocKind := .heap, bytes := #[] }

theorem valMem_wf : valMem.WellFormed := by
  refine ⟨by decide, by decide, fun id mo h => ?_⟩
  simp only [valMem, AssocMap.get?_insert] at h
  split at h
  · rename_i hid; cases h; have hid' := beq_iff_eq.mp hid; subst hid'
    exact ⟨rfl, by decide, by decide, by decide⟩
  · split at h
    · rename_i hid; cases h; have hid' := beq_iff_eq.mp hid; subst hid'
      exact ⟨rfl, by decide, by decide, by decide⟩
    · simp at h

/-- The pointer to the caller's `%val`. -/
abbrev valPtr : RegisterValue := .ptr 0 (.value { prov := .concrete 1, addrWidth := 64, addr := 4#64 })

/-- Refuted under our semantics, against the issue's claim (M9): `nocapture` is not modelled, so
the external call observes its pointer argument. With `%val` at 4 and the only free slot for
`%val1` at 8, `@src` calls `@f` with address 8 where `@tgt` passes 4, and no event of `@src`
is refined by `@tgt`'s. -/
theorem alive2_1086 : ¬ ll_refines% "define void @src(ptr align 4 %val) {
  %val1 = alloca i32, align 4
  call void @llvm.memcpy.p0.p0.i64(ptr align 4 %val1, ptr align 4 %val, i64 4, i1 false)
  call void @f(ptr align 4 nocapture readonly %val1) memory(argmem: read)
  ret void
}

define void @tgt(ptr align 4 %val) {
  call void @f(ptr align 4 nocapture readonly %val) memory(argmem: read)
  ret void
}

declare void @f(ptr)

declare void @llvm.memcpy.p0.p0.i64(ptr, ptr, i64, i1)
" := by
  refine Definition.IsRefinedByIn.not_of_witness (initMem := valMem) (ext := {})
    valMem_wf [valPtr] (by llvm_wf) ExtEnv.default_monotone rfl (by decide +kernel) ?_
  refine Config.IsRefinedBy.not_of_avoids
    (Terminates.of_runCfgO_halted default 40 (initCallConfig_wf valMem_wf _ _ _ _ _ _ _) rfl) ?_
  simp only [initCallConfig, mkEntryFrameWithMem, mkEntryFrame, bindFrameArgs, bindFrameArgs.go,
    applyByValCopies, applyByValCopies.go, splitPhis, AST.Definition.atVScale_of_hasScalable_false,
    List.length_nil, List.length_cons, ↓reduceIte, Bool.false_eq_true]
  llvm_symexec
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
    simp only at hid hsize hal has hnm hk hc hpos haligned hspace hdisj
    have hst2 : stt = .alive := hst.trans rfl
    have hby2 : bs = Array.replicate 4 (MemByte.uninitFor SemanticsConfig.alive2) := hby.trans rfl
    clear hst hby
    subst hmem' hid has hnm hk hc hsize hal hst2 hby2
    have h1 := hdisj 1 _ (by simp [valMem, AssocMap.get?_insert]; rfl)
    have h2 := hdisj 2 _ (by simp [valMem, AssocMap.get?_insert]; rfl)
    simp only [reduceTypeAllocSize, reduceGetAddressSizeInBits, Option.getD_some, Nat.one_shiftLeft] at haligned h1 h2 hspace
    simp (config := { decide := true }) at haligned h1 h2 hspace
    have hb : b = 8 := by omega
    subst hb
    clear haligned h1 h2 hspace hdisj hpos hbud hsz
    simp only [finishRegInstr, CallFrame.advance, MachineState.withFramesAndMemory]
    llvm_symexec
    -- the `memcpy` (by the interpreter; `llvm_symexec` does not take this step here)
    refine Config.Avoids.of_exec_det ?hcf ?hdet ?hev ?k
    case hcf => decide
    case hdet => intro o; rfl
    case hev => rfl
    case k =>
      llvm_symexec
      exfalso
      obtain ⟨⟨hw, ha⟩, -⟩ := h_ev_match.1
      simp [MemoryState.derivePointer, AST.DataLayout.getPointerLayout] at hw ha

end LeanNanoLlvm.Tests.Alive2Issues
