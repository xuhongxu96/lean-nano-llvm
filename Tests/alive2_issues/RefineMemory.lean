import LeanNanoLlvm.Tactic.Refine
import LeanNanoLlvm.Refinement.LlText
import LeanNanoLlvm.Refinement.Refutation.Lemmas
import LeanNanoLlvm.Refinement.Refutation.ExecStep

namespace LeanNanoLlvm.Tests.Alive2Issues

open LeanNanoLlvm Semantics Refinement
/-!
# Alive2 issue #326: Alive2 assumes an input can be fully undef only

<https://github.com/AliveToolkit/alive2/issues/326>: an input may be partially undef (outside our model: the claim is reversed, see below).
-/



/-- The issue's counterexample needs an argument that is partly `undef` (`%b` with only its low bit
defined). Arguments in our relation are values or `poison` (as in Alive2 with
`--disable-undef-input`), and there `@tgt` refines `@src`: where `%a` is `poison`, `@src` passes
`poison` to `@foo` and `@tgt` a frozen value, which a callee (a monotone environment,
`ExtEnv.Monotone`) cannot tell apart from it; otherwise `a - sdiv a b * b = srem a b`
(`BitVec.sub_sdiv_mul_eq_srem`), and `@tgt`'s overflow (`%a.fr = INT_MIN`, `%b = -1`) is
`@src`'s too (a `poison` dividend with `-1` is UB). -/
theorem alive2_326 :
    ll_refines% "define void @src(i8 %a, i8 %b) {
  %rem = srem i8 %a, %b
  %div = sdiv i8 %a, %b
  call void @foo(i8 %rem, i8 %div)
  ret void
}

define void @tgt(i8 %a, i8 %b) {
  %a.fr = freeze i8 %a
  %div = sdiv i8 %a.fr, %b
  %1 = mul i8 %div, %b
  %2 = sub i8 %a.fr, %1
  call void @foo(i8 %2, i8 %div)
  ret void
}
declare void @foo(i8, i8)
" := by
  llvm_refine

/-!
# Alive2 issue #1067: Uninitialized memory treated as poison

<https://github.com/AliveToolkit/alive2/issues/1067>: uninitialized memory is not poison (LLVM).
-/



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

/-!
# Alive2 issue #1251: getelementptr nuw appears not limited to index bits

<https://github.com/AliveToolkit/alive2/issues/1251>: gep nuw with a 32-bit index width.
-/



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
  llvm_bv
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

/-!
# Alive2 issue #1294: FnCall::toSMT asserts when allocsize(0) is used with aggregate return type

<https://github.com/AliveToolkit/alive2/issues/1294>: identical calls.
-/



set_option maxHeartbeats 1000000 in
/-- `@tgt` refines `@src`, as the issue says. -/
theorem alive2_1294 :
    ll_refines% "define void @src() {
  %call3 = call {ptr, i64} @__size_returning_new(i64 10) #0
  ret void
}

define void @tgt() {
  %call3 = call {ptr, i64} @__size_returning_new(i64 10) #0
  ret void
}

declare { ptr, i64 } @__size_returning_new(i64)

attributes #0 = { allocsize(0)  }
" := by
  llvm_refine

/-!
# Alive2 issue #1378: Correct transformation related to dead_on_return reported as incorrect

<https://github.com/AliveToolkit/alive2/issues/1378>: load after a dead_on_return call is poison.
-/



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
  llvm_bv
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
    llvm_norm_nocapture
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
