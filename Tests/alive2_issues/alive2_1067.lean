import LeanNanoLlvm.Refinement.Tactic
import LeanNanoLlvm.Refinement.Disprove.Lemmas
import LeanNanoLlvm.Refinement.LlText

/-!
# Alive2 issue #1067: Uninitialized memory treated as poison

<https://github.com/AliveToolkit/alive2/issues/1067>: uninitialized memory is not poison (LLVM).
-/

namespace LeanNanoLlvm.Tests.Alive2Issues

open LeanNanoLlvm Semantics Refinement

/-- `@tgt` does not refine `@src`, as the issue says: with `undef` (`llubi`'s model), `%a`'s fresh
byte is `undef`, so `@src` returns a value (never `poison`) wherever `%a` is placed, and `@tgt`'s
`poison` is none of them. Witness: the empty initial memory (where the allocation cannot fail). -/
theorem alive2_1067 : ¬ (ll_def% "define i8 @src() {
  %a = alloca i8, align 1
  %v = load i8, ptr %a, align 1
  ret i8 %v
}

define i8 @tgt() {
  ret i8 poison
}
" "src" ⊒[SemanticsConfig.withUndef] ll_def% "define i8 @src() {
  %a = alloca i8, align 1
  %v = load i8, ptr %a, align 1
  ret i8 %v
}

define i8 @tgt() {
  ret i8 poison
}
" "tgt") := by
  refine Definition.IsRefinedByIn.not_of_witness (initMem := {}) (ext := {})
    MemoryState.empty_wf [] (by llvm_wf) ExtEnv.default_monotone rfl rfl ?_
  apply Config.IsRefinedBy.not_of_avoids (trY := []) (vY := .bv 8 .poison)
  case hY =>
    exact (Terminates.of_runCfgO default 4
      (initCallConfig_wf MemoryState.empty_wf _ _ _ _ _ _ _) rfl rfl).choose_spec
  simp only [initCallConfig, mkEntryFrameWithMem, mkEntryFrame, bindFrameArgs, bindFrameArgs.go,
    applyByValCopies, applyByValCopies.go, splitPhis, AST.Definition.atVScale_of_hasScalable_false,
    List.length_nil, ↓reduceIte, Bool.false_eq_true]
  apply Config.Avoids.of_alloca rfl rfl
  case hsize => rfl
  case hmem =>
    rintro (⟨_, h⟩ | h)
    · revert h; decide
    · exact h 8 ((MemoryState.placementOkB_iff _ _ _ _ _ _).mp rfl)
  case h =>
    intro obj mem' hspec
    simp only [finishRegInstr, CallFrame.advance, MachineState.withFramesAndMemory]
    refine Config.Avoids.of_load rfl rfl rfl
      (MemoryState.AllocSpec.verifyMemAccess_self hspec ?_ ?_ ?_ ?_) ?_
    · decide
    · dsimp only; decide
    · dsimp only; decide
    · dsimp only; decide
    intro raw hasU hrel
    obtain ⟨o, o', h⟩ := hrel
    generalize hB : MemoryState.readObjectBytes obj 0 _ = B at h
    have hstate := hspec.state_eq
    have hbytes := hspec.bytes_eq
    simp only [allocaInitKind] at hstate hbytes
    simp (config := { decide := true }) [MemByte.uninitFor] at hstate hbytes
    have hBv : B = #[MemByte.undef] := by
      rw [← hB]; simp only [MemoryState.readObjectBytes, hstate, hbytes]; decide
    subst hBv
    obtain ⟨x, hx⟩ := readScalarBits_int_value AST.DataLayout.default64LE SemanticsConfig.withUndef
      #[MemByte.undef] 8 o rfl (by decide) (by decide) (by decide)
    have hraw : raw = RegisterValue.bv 8 (PoisonOr.value x) := by
      rw [← hx]; exact (congrArg Prod.fst h).symm
    subst hraw
    refine ⟨_, by simp [loadValueChecks, applyValueAttrsSeq, applyValueAttrsPure]; rfl, ?_⟩
    simp only [finishRegInstr, CallFrame.advance, MachineState.withFramesAndMemory]
    apply Config.Avoids.of_exec_det rfl
    · intro o; rfl
    · rfl
    · exact Config.Avoids.of_halted (by simp [notRefinesB])

end LeanNanoLlvm.Tests.Alive2Issues
