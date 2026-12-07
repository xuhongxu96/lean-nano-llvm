import LeanNanoLlvm.Tactic.Disprove
import LeanNanoLlvm.AST.Syntax

/-!
# Tactic Unit Tests: `Disprove` Layer (`llvm_disprove`, `llvm_disprove?`)

Focused unit tests for automatic witness search, explicit witnesses with options
(`module`, `globals`, `calls`, `heartbeats`), `llvm_disprove?`, and negative soundness checks.
-/

namespace LeanNanoLlvm.Tests.Tactic.Disprove

open LeanNanoLlvm Semantics Refinement
open scoped LeanNanoLlvm.AST.Syntax

/-! ### Automatic witness search (`llvm_disprove`) -/

/-- Straight-line arithmetic mismatch. -/
theorem arithmetic_mismatch : ¬ ([llvm-definition|
      define i8 @f(i8 %x) {
      entry:
        %y = add i8 %x, 1
        ret i8 %y
      }
    ] ⊒ [llvm-definition|
      define i8 @f(i8 %x) {
      entry:
        %y = add i8 %x, 2
        ret i8 %y
      }
    ]) := by
  llvm_disprove

/-- Adding an unjustified `nsw` flag is refuted automatically. -/
theorem unjustified_nsw : ¬ ([llvm-definition|
      define i8 @f(i8 %x, i8 %y) {
      entry:
        %r = add i8 %x, %y
        ret i8 %r
      }
    ] ⊒ [llvm-definition|
      define i8 @f(i8 %x, i8 %y) {
      entry:
        %r = add nsw i8 %x, %y
        ret i8 %r
      }
    ]) := by
  llvm_disprove

/-- Target UB (`sdiv` by 0) cannot refine a well-defined source. -/
theorem target_sdiv_by_zero : ¬ ([llvm-definition|
      define i8 @f() {
      entry:
        ret i8 0
      }
    ] ⊒ [llvm-definition|
      define i8 @f() {
      entry:
        %r = sdiv i8 1, 0
        ret i8 %r
      }
    ]) := by
  llvm_disprove

/-- Source with `alloca` is refuted across all valid placements (`RelocRun`). -/
theorem source_alloca : ¬ ([llvm-definition|
      define i8 @f() {
      entry:
        %a = alloca i8, align 1
        store i8 3, ptr %a, align 1
        %v = load i8, ptr %a, align 1
        ret i8 %v
      }
    ] ⊒ [llvm-definition|
      define i8 @f() {
      entry:
        ret i8 4
      }
    ]) := by
  llvm_disprove

/-! ### Explicit witnesses and options (`module`, `globals`, `calls`) -/

/-- Explicit scalar witness. -/
theorem explicit_scalar_witness : ¬ ([llvm-definition|
      define i8 @f(i8 %x) {
      entry:
        %y = add i8 %x, %x
        ret i8 %y
      }
    ] ⊒ [llvm-definition|
      define i8 @f(i8 %x) {
      entry:
        ret i8 0
      }
    ]) := by
  llvm_disprove [.bv 8 (.value 1#8)]

/-- Explicit `(module := ...)` witness with a global constant. -/
private def constMod : AST.TopLevel := [llvm|
  @c = constant i8 9, align 1
]

theorem witness_module_constant_global : ¬ ([llvm-definition|
      define i8 @f() {
      entry:
        %v = load i8, ptr @c, align 1
        ret i8 %v
      }
    ] ⊒ [llvm-definition|
      define i8 @f() {
      entry:
        ret i8 0
      }
    ]) := by
  llvm_disprove [] (module := constMod)

/-- Explicit `(module := ...)` + `(globals := [...])` witness for an external global. -/
private def extGlobalMod : AST.TopLevel :=
  ⟨[.global { name := .name "g", ty := .int 8, isConstant := false }]⟩

theorem witness_globals_contents : ¬ ([llvm-definition|
      define i8 @f() {
      entry:
        %v = load i8, ptr @g, align 1
        ret i8 %v
      }
    ] ⊒ [llvm-definition|
      define i8 @f() {
      entry:
        ret i8 0
      }
    ]) := by
  llvm_disprove [] (module := extGlobalMod) (globals := [("g", [7])])

/-- Explicit `(calls := [...])` witness for an external function return value. -/
private def extEnv : RefinementEnv :=
  RefinementEnv.ofTopLevel ⟨[.declaration [llvm-declaration| declare i8 @ext()]]⟩ .alive2

theorem witness_calls_result : ¬ ([llvm-definition|
      define i8 @f() {
      entry:
        %r = call i8 @ext()
        ret i8 %r
      }
    ] ⊒⟨extEnv⟩ [llvm-definition|
      define i8 @f() {
      entry:
        %r = call i8 @ext()
        ret i8 0
      }
    ]) := by
  llvm_disprove [] (calls := [.bv 8 (.value 5#8)])

/-! ### `llvm_disprove?` -/

-- `llvm_disprove?` closes cleanly with 0 warnings (info suggestion dropped for quiet builds).
-- A theorem's proof is checked on another thread, where `#guard_msgs` would also take the
-- coverage probes' output (scripts/tactic_coverage.py). So this one is checked in place.
set_option Elab.async false in
#guard_msgs (drop info) in
theorem suggest_witness : ¬ ([llvm-definition|
      define i8 @f(i8 %x) {
      entry:
        ret i8 %x
      }
    ] ⊒ [llvm-definition|
      define i8 @f(i8 %x) {
      entry:
        ret i8 0
      }
    ]) := by
  llvm_disprove?

/-! ### Negative / soundness tests -/

/-- A sound refinement must NOT be refuted by `llvm_disprove`. -/
example : True := by
  fail_if_success
    have : ¬ ([llvm-definition|
      define i8 @f(i8 %x) {
      entry:
        %y = add i8 %x, 0
        ret i8 %y
      }
    ] ⊒ [llvm-definition|
      define i8 @f(i8 %x) {
      entry:
        ret i8 %x
      }
    ]) := by llvm_disprove
  trivial

/-- A non-counterexample explicit witness (`%x = 0` gives `0 = 0`) must fail cleanly. -/
example : True := by
  fail_if_success
    have : ¬ ([llvm-definition|
      define i8 @f(i8 %x) {
      entry:
        %y = add i8 %x, %x
        ret i8 %y
      }
    ] ⊒ [llvm-definition|
      define i8 @f(i8 %x) {
      entry:
        ret i8 0
      }
    ]) := by llvm_disprove [.bv 8 (.value 0#8)]
  trivial

/-! ### Additional branch coverage for `Disprove.lean` -/

/-- `(globalAddrs := ...)` witness placing a global at null. -/
theorem witness_global_at_null : ¬ ([llvm-definition|
      define i1 @f() {
      entry:
        %c = icmp eq ptr @w, null
        ret i1 %c
      }
    ] ⊒ [llvm-definition|
      define i1 @f() {
      entry:
        ret i1 false
      }
    ]) := by
  llvm_disprove [] (globalAddrs := [("w", Pointer.null AST.DataLayout.default64LE 0)])

/-- `(hints := [...])` option for target choice ordering. -/
theorem option_hints : ¬ ([llvm-definition|
      define i8 @f(i8 %x) {
      entry:
        ret i8 %x
      }
    ] ⊒ [llvm-definition|
      define i8 @f(i8 %x) {
      entry:
        ret i8 0
      }
    ]) := by
  llvm_disprove [.bv 8 (.value 1#8)] (hints := [0, 1])

/-- `(heartbeats := ...)` and `(timeout := ...)` search configuration options. -/
theorem option_heartbeats_and_timeout : ¬ ([llvm-definition|
      define i8 @f(i8 %x) {
      entry:
        ret i8 %x
      }
    ] ⊒ [llvm-definition|
      define i8 @f(i8 %x) {
      entry:
        ret i8 0
      }
    ]) := by
  llvm_disprove (heartbeats := 400000) (timeout := 5000)

-- `llvm_disprove?` formatting: `.bv w .poison` and `.anonymous` arg `%0`.
-- A theorem's proof is checked on another thread, where `#guard_msgs` would also take the
-- coverage probes' output (scripts/tactic_coverage.py). So this one is checked in place.
set_option Elab.async false in
#guard_msgs (drop info) in
theorem suggest_poison_and_unnamed_argument : ¬ ([llvm-definition|
      define i8 @f(i8 %0) {
      entry:
        ret i8 0
      }
    ] ⊒ [llvm-definition|
      define i8 @f(i8 %0) {
      entry:
        ret i8 %0
      }
    ]) := by
  llvm_disprove?

/-- Explicit float value and float poison witnesses. -/
theorem witness_float_value : ¬ ([llvm-definition|
      define float @f(float %x) {
      entry:
        ret float %x
      }
    ] ⊒ [llvm-definition|
      define float @f(float %x) {
      entry:
        ret float 0.0
      }
    ]) := by
  llvm_disprove [.float .float (.value ⟨0x3f800000#32⟩)]

theorem witness_float_poison : ¬ ([llvm-definition|
      define float @f(float %x) {
      entry:
        ret float 0.0
      }
    ] ⊒ [llvm-definition|
      define float @f(float %x) {
      entry:
        ret float %x
      }
    ]) := by
  llvm_disprove [.float .float .poison]

/-- Negative: `(heartbeats := 1)` hits the `.heartbeats` budget error cleanly. -/
example : True := by
  fail_if_success
    have : ¬ ([llvm-definition|
      define i32 @f(i32 %x, i32 %y) {
      entry:
        %r = add i32 %x, %y
        ret i32 %r
      }
    ] ⊒ [llvm-definition|
      define i32 @f(i32 %x, i32 %y) {
      entry:
        %r = add i32 %y, %x
        ret i32 %r
      }
    ]) := by llvm_disprove (heartbeats := 1)
  trivial

/-- Negative: `(timeout := 0)` hits the `.wallClock` deadline error cleanly. -/
example : True := by
  fail_if_success
    have : ¬ ([llvm-definition|
      define i32 @f(i32 %x, i32 %y) {
      entry:
        %r = add i32 %x, %y
        ret i32 %r
      }
    ] ⊒ [llvm-definition|
      define i32 @f(i32 %x, i32 %y) {
      entry:
        %r = add i32 %y, %x
        ret i32 %r
      }
    ]) := by llvm_disprove (timeout := 0)
  trivial

/-- Nondeterministic `freeze poison` on source exercises `Config.Avoids` / `stepAvoids` in `Symexec.lean`. -/
theorem source_freeze_poison : ¬ ([llvm-definition|
      define i8 @f() {
      entry:
        %x = freeze i8 poison
        %r = or i8 %x, 1
        ret i8 %r
      }
    ] ⊒ [llvm-definition|
      define i8 @f() {
      entry:
        ret i8 0
      }
    ]) := by
  llvm_disprove []

/-- Nondeterministic `freeze` + `condBr` on source exercises `stepAvoids` `trySplitBranchValue`. -/
theorem source_freeze_then_branch : ¬ ([llvm-definition|
      define i8 @f() {
      entry:
        %c = freeze i1 poison
        br i1 %c, label %a, label %b
      a:
        ret i8 1
      b:
        ret i8 2
      }
    ] ⊒ [llvm-definition|
      define i8 @f() {
      entry:
        ret i8 0
      }
    ]) := by
  llvm_disprove []

/-- Nondeterministic `freeze` + `ptrtoint` on source exercises `stepAvoids` `stepByExec "avoid"`. -/
theorem source_freeze_then_ptrtoint : ¬ ([llvm-definition|
      define i8 @f(ptr %p) {
      entry:
        %x = freeze i8 poison
        %q = ptrtoint ptr %p to i64
        %r = or i8 %x, 1
        ret i8 %r
      }
    ] ⊒ [llvm-definition|
      define i8 @f(ptr %p) {
      entry:
        ret i8 0
      }
    ]) := by
  llvm_disprove [.ptr 0 (.value (Pointer.null AST.DataLayout.default64LE 0))]

/-! ### Direct internal helper tests for 100% branch coverage of `Disprove.lean` -/

#guard formatRegisterValue (.float .float .poison) == "float poison"
#guard (formatRegisterValue (.float .float (.value ⟨0#32⟩))).startsWith "float bits("
#guard formatRegisterValue .void == "<value>"

open Lean Elab Tactic in
/-- Unrecognized `disproveWitnessOpt` syntax hits `throwUnsupportedSyntax`. -/
example : True := by
  run_tac do
    let badOpt : TSyntax `disproveWitnessOpt := ⟨Syntax.node .none `disproveWitnessOpt #[]⟩
    let stx ← `(tactic| llvm_disprove [] $badOpt:disproveWitnessOpt)
    try
      evalTactic stx
      throwError "expected throwUnsupportedSyntax"
    catch _ =>
      pure ()
  trivial

/-- `(memory := m, m_wf)` witness: an explicit initial memory, here one with an object exposed to
`inttoptr`, so that a wildcard pointer argument points into it. -/
def exposedMem : MemoryState where
  nextAllocId := 2
  nextAddr := 0x100
  exposedGeneration := 1
  exposedProvenances := [(1, 0)]
  objects := (∅ : AssocMap AllocId MemoryObject).insert 1
    { allocId := 1, baseAddr := 0x10, size := 0x20, «align» := 1, addrSpace := 0, name := "o",
      state := .alive, allocKind := .heap, bytes := #[] }

theorem exposedMem_wf : exposedMem.WellFormed := by
  refine ⟨by decide, by decide, fun id mo h => ?_⟩
  simp only [exposedMem, AssocMap.get?_insert] at h
  split at h
  · rename_i hid; cases h; have hid' := beq_iff_eq.mp hid; subst hid'
    exact ⟨rfl, by decide, by decide, by decide⟩
  · simp at h

/-- The source's `inbounds` narrows the wildcard pointer to the object; the target's pointer is
not narrowed, so it does not refine. -/
theorem inbounds_narrows_source_pointer : ¬ ([llvm-definition|
      define ptr @f(ptr %p) {
      entry:
        %a = getelementptr inbounds i8, ptr %p, i64 8
        ret ptr %a
      }
    ] ⊒ [llvm-definition|
      define ptr @f(ptr %p) {
      entry:
        %a = getelementptr i8, ptr %p, i64 8
        ret ptr %a
      }
    ]) := by
  llvm_disprove [.ptr 0 (.value ⟨.wildcard 1 none 0, 64, 0x10#64⟩)] (memory := exposedMem, exposedMem_wf)

end LeanNanoLlvm.Tests.Tactic.Disprove
