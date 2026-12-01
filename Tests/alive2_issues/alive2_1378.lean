import LeanNanoLlvm.Refinement.Tactic
import LeanNanoLlvm.Refinement.Disprove.Lemmas
import LeanNanoLlvm.Refinement.LlText

/-!
# Alive2 issue #1378: Correct transformation related to dead_on_return reported as incorrect

<https://github.com/AliveToolkit/alive2/issues/1378>: load after a dead_on_return call is poison.
-/

namespace LeanNanoLlvm.Tests.Alive2Issues

open LeanNanoLlvm Semantics Refinement

/-- `@tgt` refines `@src`, as the issue says: with `dead_on_return` (on in the `alive2` preset,
M8), the object `%p` points to is `poison` after the call, so `@src` loads and returns `poison`
too. Both sides run in lock step through the allocation, the store and the call (whatever the
caller's memory and the environment's writes), and the source's load reads the `poison`. -/
theorem alive2_1378 : ll_refines% "declare void @foo(ptr dead_on_return)

define i8 @src() {
  %p = alloca i8
  store i8 0, ptr %p
  call void @foo(ptr dead_on_return %p)
  %x = load i8, ptr %p
  ret i8 %x
}

define i8 @tgt() {
  %p = alloca i8
  store i8 0, ptr %p
  call void @foo(ptr dead_on_return %p)
  ret i8 poison
}
" := by
  llvm_refine
  refine Config.IsRefinedBy.of_alloca_both rfl rfl rfl rfl rfl rfl rfl rfl rfl ?_
  intro obj mem' hspec
  simp only [finishRegInstr, CallFrame.advance, MachineState.withFramesAndMemory]
  refine Config.IsRefinedBy.of_store_both rfl rfl rfl rfl rfl rfl rfl rfl ?_
  intro val m1 as p m2 mo offset hv hp ha
  cases (EvalExp.leaf_iff rfl _).mp hv
  cases (EvalExp.leaf_iff rfl _).mp hp
  rw [hspec.verifyMemAccess_self (by decide) (by dsimp only; decide) (by dsimp only; decide)
    (by dsimp only; decide)] at ha
  cases ha
  simp only [finishVoidInstr, CallFrame.advance, MachineState.withFramesAndMemory]
  apply Config.IsRefinedBy.of_extcall_both' (fid := .name "foo")
  case hfY => rfl
  case hcY => rfl
  case hX => rfl
  case hcallee => exact EvalCallee.global_eq
  case hlib => rfl
  case hintr => intro _ _ _; rfl
  case hintrX => intro _ _ _; rfl
  case hfun => rfl
  case hspec => intro _ _; rfl
  case h =>
    intro argVals m1 ha
    cases (EvalCallArgs.leaf_iff rfl _).mp ha
    simp only [externalCallStep, externalCallEvent]
    llvm_defeq_norm
    simp only [ite_true, Option.map_some, Option.getD_some, finishVoidInstr, CallFrame.advance,
      MachineState.withFramesAndMemory]
    simp only [MemoryState.bindWildcard_concrete, MemoryState.derivePointer, tailHidden,
      MemoryState.hide_nil] at *
    -- the new object, up to its bytes, through every write
    have hK0 : MemoryState.ObjKept mem' obj.allocId obj := by
      refine ⟨obj.bytes, ?_, rfl, hspec.not_mem_inaccessible⟩
      rw [hspec.mem'_eq]; simp [AssocMap.get?_insert]
    have hK : ∀ (bs : Array MemByte) (W : List (AllocId × Nat × Array MemByte)),
        MemoryState.ObjKept (List.foldl
          (fun (m : MemoryState) (w : AllocId × Nat × Array MemByte) => m.writeObjectBytes w.1 w.2.1 w.2.2)
        (mem'.writeObjectBytes obj.allocId 0 bs) W) obj.allocId obj :=
      fun bs W => MemoryState.ObjKept.foldl W (hK0.write _ _ _)
    have hres : ∀ (bs : Array MemByte) (W : List (AllocId × Nat × Array MemByte)) (w : Nat)
        (a : BitVec w), ∃ mo, (List.foldl
          (fun (m : MemoryState) (w : AllocId × Nat × Array MemByte) => m.writeObjectBytes w.1 w.2.1 w.2.2)
          (mem'.writeObjectBytes obj.allocId 0 bs) W).resolveObject?
            { prov := .concrete obj.allocId, addrWidth := w, addr := a } = some mo ∧
          mo.allocId = obj.allocId ∧ mo.size = obj.size := by
      intro bs W w a
      obtain ⟨b, hg, -, -⟩ := hK bs W
      exact ⟨{ obj with bytes := b }, by simp only [MemoryState.resolveObject?]; exact hg, rfl, rfl⟩
    simp only [MachineState.extSeen] at *
    rw [MemoryState.deadOnReturnWrites_single' rfl (hres _ _ _ _)]
    simp only [List.foldl_cons, List.foldl_nil]
    generalize hW : ext.writes _ = W
    generalize hbs : valueToBytes _ _ _ _ = bs0
    have hK1 := hK bs0 W
    generalize hM1 : List.foldl _ (mem'.writeObjectBytes obj.allocId 0 bs0) W = M1 at hK1 ⊢
    -- the source's load reads the `poison` that `dead_on_return` left
    obtain ⟨b1, hg1, hs1, hi1⟩ := hK1
    have hsz : obj.size = 1 := hspec.size_eq
    have hbsz : obj.bytes.size = 1 := by rw [hspec.bytes_eq]; simp
    have hgo : MemoryState.writeObjectBytes.go 0 (Array.replicate obj.size MemByte.poison) 0
        (Array.replicate obj.size MemByte.poison).size b1 = #[MemByte.poison] := by
      rw [hsz]
      rcases b1 with ⟨_ | ⟨x, _ | ⟨y, l⟩⟩⟩
      · simp [hbsz] at hs1
      · rfl
      · simp [hbsz] at hs1
    have hg2 : (M1.writeObjectBytes obj.allocId 0 (Array.replicate obj.size MemByte.poison)).objects.get?
        obj.allocId = some { obj with bytes := #[MemByte.poison] } := by
      rw [objects_get?_writeObjectBytes_self, hg1, Option.map_some, hgo]
    have hbase : obj.baseAddr < 2 ^ 64 := by
      have h := hspec.addr_in_space
      simp only [reduceGetAddressSizeInBits, reduceTypeAllocSize, Nat.one_shiftLeft] at h
      omega
    apply Config.IsRefinedBy.of_load_left
    case hf => rfl
    case hc => rfl
    case hptr => rfl
    case hv =>
      refine MemoryState.verifyMemAccess_load_of_get? hg2 rfl (by simpa using hi1) rfl ?_ ?_ ?_ ?_
      · show obj.state = _; rw [hspec.state_eq]; rfl
      · show (BitVec.ofNat _ obj.baseAddr).toNat = obj.baseAddr
        rw [BitVec.toNat_ofNat, hspec.as_eq]; exact Nat.mod_eq_of_lt hbase
      · simp only [reduceTypeABIAlign, Option.getD_none]; simp [Nat.mod_one]
      · simp only [reduceTypeStoreSize, hsz]; exact Nat.le_refl _
    case hb =>
      simp only [reduceTypeStoreSize, MemoryState.readObjectBytes]
      have hrd : (if (obj.state == MemoryObjectState.dead) = true then Array.replicate 1 MemByte.poison
          else Array.ofFn fun i : Fin 1 => #[MemByte.poison].getD (0 + ↑i) MemByte.poison) =
          #[MemByte.poison] := by split <;> rfl
      rw [hrd]
      exact ⟨default, _, rfl⟩
    case hchk => rfl
    case h =>
      simp only [finishRegInstr, CallFrame.advance, MachineState.withFramesAndMemory,
        MemoryState.bindWildcard_concrete]
      llvm_symexec
      exact RegisterValue.IsRefinedBy.refl _

end LeanNanoLlvm.Tests.Alive2Issues
