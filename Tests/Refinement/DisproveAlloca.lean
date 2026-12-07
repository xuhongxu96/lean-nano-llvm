import LeanNanoLlvm.Tactic.Disprove
import LeanNanoLlvm.AST.Syntax

/-!
# `llvm_disprove` Allocation & Relocation Regressions (`difftest/BUGS.md`)

Refuting sources that allocate (`alloca`) across every valid placement of their objects
(`RelocRun`).
-/

namespace LeanNanoLlvm.Tests.Refinement.DisproveAlloca

open LeanNanoLlvm Semantics Refinement
open scoped LeanNanoLlvm.AST.Syntax

/-! ### Sources that allocate: refuted for every placement of their objects

An `alloca` may be placed at any valid address, so a source that allocates has one run per
placement. `llvm_disprove` certifies them all at once (`Disprove/Reloc.lean`): every run is the
interpreter's run with the objects moved, as long as no step observes where they are. -/

/-- An unused `alloca`. -/
theorem alloca_unused : ¬ ([llvm-definition|
      define i32 @f() {
      entry:
        %a = alloca i32
        ret i32 0
      }
    ] ⊒ [llvm-definition|
      define i32 @f() {
      entry:
        ret i32 1
      }
    ]) := by llvm_disprove

/-- Two objects, stores and loads through both. -/
theorem alloca_two_objects : ¬ ([llvm-definition|
      define i32 @f(i32 %x) {
      entry:
        %a = alloca i32
        %b = alloca i64, align 8
        store i32 %x, ptr %a, align 4
        store i64 5, ptr %b
        %v = load i32, ptr %a, align 4
        %w = load i64, ptr %b
        %t = trunc i64 %w to i32
        %s = add i32 %v, %t
        ret i32 %s
      }
    ] ⊒ [llvm-definition|
      define i32 @f(i32 %x) {
      entry:
        %y = add i32 %x, 6
        ret i32 %y
      }
    ]) := by llvm_disprove [.bv 32 (.value 1#32)]

/-- `getelementptr` into an array object, an `alloca` with a count operand, and pointer comparisons
that no placement changes (against null, and within one object). -/
theorem alloca_gep_array_and_compares : ¬ ([llvm-definition|
      define i32 @f(i32 %n, i32 %x) {
      entry:
        %a = alloca [4 x i32], align 4
        %b = alloca i32, i32 %n, align 4
        %p = getelementptr inbounds [4 x i32], ptr %a, i64 0, i64 2
        store i32 %x, ptr %p, align 4
        %q = getelementptr i32, ptr %b, i64 1
        store i32 1, ptr %q, align 4
        %c = icmp eq ptr %a, null
        %d = icmp ult ptr %a, %p
        %v = load i32, ptr %p, align 4
        %w = load i32, ptr %q, align 4
        %s = add i32 %v, %w
        %r = select i1 %d, i32 %s, i32 0
        ret i32 %r
      }
    ] ⊒ [llvm-definition|
      define i32 @f(i32 %n, i32 %x) {
      entry:
        %y = add i32 %x, 2
        ret i32 %y
      }
    ]) := by llvm_disprove [.bv 32 (.value 3#32), .bv 32 (.value 5#32)]

/-- Comparing the end of one object with the start of another depends on the placement (they may
be adjacent), so the interpreter's run (where they are not) refutes nothing. -/
example : True := by
  fail_if_success
    have : ¬ ([llvm-definition|
      define i1 @f() {
      entry:
        %a = alloca i8
        %b = alloca i8
        %p = getelementptr i8, ptr %a, i64 1
        %c = icmp eq ptr %p, %b
        ret i1 %c
      }
    ] ⊒ [llvm-definition|
      define i1 @f() {
      entry:
        ret i1 1
      }
    ]) := by llvm_disprove
  trivial

/-- Out-of-bounds pointers into two objects (case `0c69d8363a0481ea`): `a - 3` and `b - 2` meet
only if `b` starts one byte before `a`, which disjoint objects cannot (`icmpFar`), so `ne` holds on
every placement. -/
theorem alloca_out_of_bounds_pointers_never_meet : ¬ ([llvm-definition|
      define i1 @f() {
      entry:
        %a = alloca i8, i32 4, align 1
        %b = alloca i8, i32 4, align 1
        %a.off = getelementptr i8, ptr %a, i64 -3
        %b.off = getelementptr i8, ptr %b, i64 -2
        %res = icmp ne ptr %a.off, %b.off
        ret i1 %res
      }
    ] ⊒ [llvm-definition|
      define i1 @f() {
      entry:
        ret i1 0
      }
    ]) := by llvm_disprove

/-- But `a + 3` and `b - 1` meet when `b` directly follows `a`: not refuted. -/
example : True := by
  fail_if_success
    have : ¬ ([llvm-definition|
      define i1 @f() {
      entry:
        %a = alloca i8, i32 4, align 1
        %b = alloca i8, i32 4, align 1
        %a.off = getelementptr i8, ptr %a, i64 3
        %b.off = getelementptr i8, ptr %b, i64 -1
        %res = icmp ne ptr %a.off, %b.off
        ret i1 %res
      }
    ] ⊒ [llvm-definition|
      define i1 @f() {
      entry:
        ret i1 1
      }
    ]) := by llvm_disprove
  trivial

/-- A longer certified run over an `alloca` (case `2937c0cac4f083ce`): certification is not bounded
by the witness search's heartbeat budget, and the closing step does not unfold the configurations
(both used to time out). -/
theorem alloca_long_run : ¬ ([llvm-definition|
      define i32 @f() {
      entry:
        %r = alloca i32, align 4
        store i32 0, ptr %r, align 4
        br label %cond
      cond:
        %i = phi i32 [ 0, %entry ], [ %i1, %body ]
        %c = icmp slt i32 %i, 6
        br i1 %c, label %body, label %done
      body:
        %v = load i32, ptr %r, align 4
        %v1 = add i32 %v, 1
        store i32 %v1, ptr %r, align 4
        %i1 = add i32 %i, 1
        br label %cond
      done:
        %w = load i32, ptr %r, align 4
        ret i32 %w
      }
    ] ⊒ [llvm-definition|
      define i32 @f() {
      entry:
        ret i32 0
      }
    ]) := by llvm_disprove

/-- A source that observes its object's address is not refuted by its interpreter run: the
interpreter places `%a` at 8 and returns 1, but other placements return 0, as the target does, so
this is a refinement. -/
example : True := by
  fail_if_success
    have : ¬ ([llvm-definition|
      define i1 @f() {
      entry:
        %a = alloca i8
        %i = ptrtoint ptr %a to i64
        %c = icmp eq i64 %i, 8
        ret i1 %c
      }
    ] ⊒ [llvm-definition|
      define i1 @f() {
      entry:
        ret i1 0
      }
    ]) := by llvm_disprove
  trivial

end LeanNanoLlvm.Tests.Refinement.DisproveAlloca
