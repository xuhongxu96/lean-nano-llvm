import LeanNanoLlvm.Refinement.Tactic
import LeanNanoLlvm.Refinement.Disprove
import LeanNanoLlvm.AST.Syntax

/-!
# Regressions from the differential campaign (`difftest/BUGS.md`)

Lean-level counterparts of the `Tests/ll` reproducers, for bugs that affect the refinement
relation and the proof tactics rather than (only) the interpreter.
-/

namespace LeanNanoLlvm.Tests.Refinement.Difftest

open LeanNanoLlvm Semantics Refinement
open scoped LeanNanoLlvm.AST.Syntax

/-- B1: poison-generating attributes apply before `noundef`, whatever their order. A value made
poison by `range` on a `noundef` parameter is immediate UB (it used to pass `noundef` first). -/
example : (match applyValueAttrsPure .default64LE {} (.int 8) (.bv 8 (.value 5#8))
    [.noundef, .range 0 2] with
    | .error (.immediateUB _) => true
    | _ => false) = true := by decide

/-- B1 at the refinement level: Alive2 test pair `ef0c2671893037dc` (`select` on a `trunc nuw`
that is always poison for in-range inputs) is a correct transformation; the witness `%x = 0`
violates `range` on a `noundef` parameter, which is UB, so it must not refute it. -/
example : True := by
  fail_if_success
    have : ¬ ([llvm-definition|
      define i1 @f(i1 %c, i8 noundef range(-32, -16) %x) {
      entry:
        %t = trunc nuw nsw i8 %x to i4
        %s = select i1 %c, i4 3, i4 %t
        %r = trunc i4 %s to i1
        ret i1 %r
      }
    ] ⊒ [llvm-definition|
      define i1 @f(i1 %c, i8 noundef range(-32, -16) %x) {
      entry:
        %t = trunc i8 %x to i1
        %r = or i1 %c, %t
        ret i1 %r
      }
    ]) := by llvm_disprove
  trivial

/-- T1: the witness search runs candidates with constant stack. A data-dependent loop with a large
trip count used to abort Lean ("deep recursion was detected at 'interpreter'"); now the search
simply finds no counterexample (the pair is correct). -/
example : True := by
  fail_if_success
    have : ¬ ([llvm-definition|
      define i32 @f(i32 %n) {
      entry:
        br label %body
      body:
        %i = phi i32 [0, %entry], [%i.next, %body]
        %a = phi i32 [0, %entry], [%a.next, %body]
        %a.next = add i32 %a, 2
        %i.next = add i32 %i, 1
        %cmp = icmp eq i32 %i.next, %n
        br i1 %cmp, label %exit, label %body
      exit:
        ret i32 %a.next
      }
    ] ⊒ [llvm-definition|
      define i32 @f(i32 %n) {
      entry:
        br label %body
      body:
        %i = phi i32 [0, %entry], [%i.next, %body]
        %a = phi i32 [0, %entry], [%a.next, %body]
        %a.next = add i32 %a, 2
        %i.next = add i32 %i, 1
        %cmp = icmp eq i32 %i.next, %n
        br i1 %cmp, label %exit, label %body
      exit:
        ret i32 %a.next
      }
    ]) := by llvm_disprove
  trivial


/-- T2: the witness search is bounded by heartbeats, not wall-clock time, so its outcome does not
depend on the machine's load. A budget of one thousand heartbeats is too small for this
three-argument search (it fails, deterministically); the default budget finds the witness. -/
example : True := by
  fail_if_success
    have : ¬ ([llvm-definition|
      define i32 @f(i32 %x, i32 %y, i32 %z) {
      entry:
        %a = mul i32 %x, %y
        %b = mul i32 %a, %z
        ret i32 %b
      }
    ] ⊒ [llvm-definition|
      define i32 @f(i32 %x, i32 %y, i32 %z) {
      entry:
        %a = mul i32 %x, %z
        %b = mul i32 %a, %x
        ret i32 %b
      }
    ]) := by llvm_disprove (heartbeats := 1)
  trivial

example : ¬ ([llvm-definition|
      define i32 @f(i32 %x, i32 %y, i32 %z) {
      entry:
        %a = mul i32 %x, %y
        %b = mul i32 %a, %z
        ret i32 %b
      }
    ] ⊒ [llvm-definition|
      define i32 @f(i32 %x, i32 %y, i32 %z) {
      entry:
        %a = mul i32 %x, %z
        %b = mul i32 %a, %x
        ret i32 %b
      }
    ]) := by llvm_disprove

/-- T3: the certifier used to step both programs with deterministic-step lemmas for a fixed set of
instructions, so a valid witness through a loop, an intrinsic call or `ret void` could not be
certified ("could not close refutation goal"). The target's behaviour is now certified by
running the executable interpreter in the kernel (`runSteps_sound`), and the source side has
lemmas for intrinsic calls, `extractvalue`, `fcmp` and `ret void`. Pair `0076a63f65e69b99`
(InstCombine, an `assume` on the exit count; `%n = 3` makes the target's `assume` false). -/
example : ¬ ([llvm-definition|
      define void @f(i32 %n) {
      entry:
        br label %loop
      loop:
        %i = phi i32 [0, %entry], [%i.next, %loop]
        %i.next = add i32 %i, 1
        %cond_i = icmp ult i32 %i, %n
        %cond_i2 = icmp ult i32 %i, 2
        %cond = select i1 %cond_i, i1 %cond_i2, i1 false
        br i1 %cond, label %loop, label %exit
      exit:
        ret void
      }
    ] ⊒ [llvm-definition|
      define void @f(i32 %n) {
      entry:
        br label %loop
      loop:
        %i = phi i32 [0, %entry], [%i.next, %loop]
        %i.next = add i32 %i, 1
        %cond_i = icmp ult i32 %i, %n
        %cond_i2 = icmp ult i32 %i, -1
        %cond = select i1 %cond_i, i1 %cond_i2, i1 false
        br i1 %cond, label %loop, label %exit
      exit:
        %n_m_min = call i32 @llvm.umin.i32(i32 %n, i32 2)
        %ExactNotTaken = icmp eq i32 %i, %n_m_min
        call void @llvm.assume(i1 %ExactNotTaken)
        ret void
      }
    ]) := by llvm_disprove [.bv 32 (.value 3#32)]

/-- T3, source side: an intrinsic call (`llvm.umax`) on the source, a different result on the
target. -/
example : ¬ ([llvm-definition|
      define i8 @f(i8 %x) {
      entry:
        %m = call i8 @llvm.umax.i8(i8 %x, i8 10)
        ret i8 %m
      }
    ] ⊒ [llvm-definition|
      define i8 @f(i8 %x) {
      entry:
        ret i8 %x
      }
    ]) := by llvm_disprove


/-- Parameter attributes in `llvm_refine`: `noundef` and `range` on parameters are evaluated at
function entry (`applySingleAttrPure_*` in the symbolic executor's simp set). These pairs, which
Alive2 proves, used to leave `applySingleAttrPure` unreduced. -/
example : [llvm-definition|
      define i8 @f(i8 noundef %x) {
      entry:
        %r = add i8 %x, 0
        ret i8 %r
      }
    ] ⊒ [llvm-definition|
      define i8 @f(i8 noundef %x) {
      entry:
        ret i8 %x
      }
    ] := by llvm_refine

example : [llvm-definition|
      define i1 @f(i8 range(0, 10) %x) {
      entry:
        %c = icmp ult i8 %x, 10
        ret i1 %c
      }
    ] ⊒ [llvm-definition|
      define i1 @f(i8 range(0, 10) %x) {
      entry:
        ret i1 true
      }
    ] := by llvm_refine

example : [llvm-definition|
      define i8 @f(i8 noundef range(0, 10) %x) {
      entry:
        %c = icmp ult i8 %x, 10
        %r = select i1 %c, i8 %x, i8 0
        ret i8 %r
      }
    ] ⊒ [llvm-definition|
      define i8 @f(i8 noundef range(0, 10) %x) {
      entry:
        ret i8 %x
      }
    ] := by llvm_refine


/-- T3 (complete): the source is certified by execution as well. Every step of a source whose run
takes no choice is its only step (`Step.det_of_exec`: the relational semantics is the
interpreter's on choice-free steps), so a kernel-checked run (`DetRun`) stands for all of the
source's behaviours, whatever its instructions: here `fcmp` on a converted float, `fsub` on
`half`, and a loop through an intrinsic call, none of which the deterministic-step lemmas cover. -/
example : ¬ ([llvm-definition|
      define i1 @f(i32 %x) {
      entry:
        %y = sitofp i32 %x to float
        %c = fcmp olt float %y, 1.0
        ret i1 %c
      }
    ] ⊒ [llvm-definition|
      define i1 @f(i32 %x) {
      entry:
        ret i1 1
      }
    ]) := by llvm_disprove [.bv 32 (.value 5#32)]

example : ¬ ([llvm-definition|
      define half @f(half %x) {
      entry:
        %y = fsub half %x, 1.0
        ret half %y
      }
    ] ⊒ [llvm-definition|
      define half @f(half %x) {
      entry:
        ret half 0.0
      }
    ]) := by llvm_disprove [.float .half (.value (IEEEFloat.ofNatBits 0x4200))]

example : ¬ ([llvm-definition|
      define i32 @f(i32 %n) {
      entry:
        br label %loop
      loop:
        %i = phi i32 [0, %entry], [%i.next, %loop]
        %s = phi i32 [0, %entry], [%s.next, %loop]
        %s.next = add i32 %s, %i
        %i.next = add i32 %i, 1
        %c = icmp ult i32 %i.next, %n
        br i1 %c, label %loop, label %exit
      exit:
        %m = call i32 @llvm.umax.i32(i32 %s.next, i32 7)
        ret i32 %m
      }
    ] ⊒ [llvm-definition|
      define i32 @f(i32 %n) {
      entry:
        ret i32 7
      }
    ]) := by llvm_disprove [.bv 32 (.value 20#32)]

/-! ### Sources that allocate: refuted for every placement of their objects

An `alloca` may be placed at any valid address, so a source that allocates has one run per
placement. `llvm_disprove` certifies them all at once (`Disprove/Reloc.lean`): every run is the
interpreter's run with the objects moved, as long as no step observes where they are. -/

/-- An unused `alloca`. -/
example : ¬ ([llvm-definition|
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
example : ¬ ([llvm-definition|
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
example : ¬ ([llvm-definition|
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
example : ¬ ([llvm-definition|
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
example : ¬ ([llvm-definition|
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

/-! ### `undef`, other oracles, any return type

`⊒[SemanticsConfig.withUndef]` makes `undef` a nondeterministic value (Alive2's model; the campaign
uses it for pairs that mention `undef`). A target choice is existential: the refutation runs the
target with whichever candidate oracle (`searchOracle`) exhibits a behaviour the source lacks. -/

/-- Case `0019f0c0dcdd22da`: with the default oracle the target's `undef` is 0 and the target
returns what the source does; with another oracle it returns 1, which the source cannot. -/
example : ¬ ([llvm-definition|
      define i1 @f(i4 %x) {
      entry:
        %s = ashr exact i4 %x, 1
        %c = icmp slt i4 %s, 0
        ret i1 %c
      }
    ] ⊒[SemanticsConfig.withUndef] [llvm-definition|
      define i1 @f(i4 %x) {
      entry:
        %s = ashr exact i4 %x, 1
        %c = icmp slt i4 %s, undef
        ret i1 %c
      }
    ]) := by llvm_disprove [.bv 4 (.value 0#4)]

/-- Case `002c816abcfcbb47`: `fcmp` of a denormal under the default (`ieee`) denormal mode makes no
choice (the input is never flushed), so the source is certified by execution. -/
example : ¬ ([llvm-definition|
      define i1 @f(float %x) {
      entry:
        %cmp1 = fcmp olt float %x, 0x3800000000000000
        %cmp2 = fcmp ogt float %x, 0xB800000000000000
        %cond = and i1 %cmp1, %cmp2
        ret i1 %cond
      }
    ] ⊒ [llvm-definition|
      define i1 @f(float %x) {
      entry:
        ret i1 poison
      }
    ]) := by llvm_disprove [.float .float (.value (IEEEFloat.ofNatBits 3))]

/-- A vector result (compared by `notRefinesB`, no quoting). -/
example : ¬ ([llvm-definition|
      define <2 x i8> @f(<2 x i8> %x) {
      entry:
        %y = add <2 x i8> %x, <i8 1, i8 1>
        ret <2 x i8> %y
      }
    ] ⊒ [llvm-definition|
      define <2 x i8> @f(<2 x i8> %x) {
      entry:
        %y = add <2 x i8> %x, <i8 1, i8 2>
        ret <2 x i8> %y
      }
    ]) := by llvm_disprove [.vector (.int 8) [.bv 8 (.value 0#8), .bv 8 (.value 0#8)]]

/-! ### Calls of external functions (`SemanticsConfig.extCalls`)

A call of a declared-only function is an event, and its result comes from the environment, so a
target must make the source's calls, in order and with refined arguments. The refutations hold in
the default environment (every call returns zero). -/

def extEnv : RefinementEnv :=
  RefinementEnv.ofTopLevel ⟨[.declaration [llvm-declaration| declare i32 @ext(i32)]]⟩ .alive2

/-- A dropped call: the values agree (zero), the events do not. -/
example : ¬ ([llvm-definition|
    define i32 @f(i32 %x) {
    entry:
      %r = call i32 @ext(i32 %x)
      ret i32 %r
    }
    ] ⊒⟨extEnv⟩ [llvm-definition|
    define i32 @f(i32 %x) {
    entry:
      ret i32 0
    }
    ]) := by llvm_disprove [.bv 32 (.value 7#32)]

/-- An added call (the target's run has events, the source's none). -/
example : ¬ ([llvm-definition|
    define i32 @f(i32 %x) {
    entry:
      ret i32 0
    }
    ] ⊒⟨extEnv⟩ [llvm-definition|
    define i32 @f(i32 %x) {
    entry:
      %r = call i32 @ext(i32 %x)
      ret i32 0
    }
    ]) := by llvm_disprove [.bv 32 (.value 7#32)]

/-- A call with a different argument (both runs have events). -/
example : ¬ ([llvm-definition|
    define i32 @f(i32 %x) {
    entry:
      %r = call i32 @ext(i32 %x)
      ret i32 %r
    }
    ] ⊒⟨extEnv⟩ [llvm-definition|
    define i32 @f(i32 %x) {
    entry:
      %y = add i32 %x, 1
      %r = call i32 @ext(i32 %y)
      ret i32 %r
    }
    ]) := by llvm_disprove [.bv 32 (.value 7#32)]

/-- The same calls, different values afterwards. -/
example : ¬ ([llvm-definition|
    define i32 @f(i32 %x) {
    entry:
      %r = call i32 @ext(i32 %x)
      ret i32 %x
    }
    ] ⊒⟨extEnv⟩ [llvm-definition|
    define i32 @f(i32 %x) {
    entry:
      %r = call i32 @ext(i32 %x)
      ret i32 %r
    }
    ]) := by llvm_disprove [.bv 32 (.value 7#32)]

/-- A call and an allocation: the relocated run with events. -/
example : ¬ ([llvm-definition|
    define i32 @f(i32 %x) {
    entry:
      %p = alloca i32
      store i32 %x, ptr %p
      %v = load i32, ptr %p
      %r = call i32 @ext(i32 %v)
      ret i32 %r
    }
    ] ⊒⟨extEnv⟩ [llvm-definition|
    define i32 @f(i32 %x) {
    entry:
      ret i32 0
    }
    ]) := by llvm_disprove [.bv 32 (.value 7#32)]

/-- Case `00494d183fab9b47`: the sides differ only when the two calls return different values,
so the default environment (both zero) cannot tell them apart; Alive2's report gives the calls'
results (`%x = 0`, `%y = 2`), the environment of the refutation. -/
def gen4Env : RefinementEnv :=
  RefinementEnv.ofTopLevel ⟨[.declaration [llvm-declaration| declare i4 @gen4()]]⟩ .alive2

example : ¬ ([llvm-definition|
    define i4 @f(i4 %m) {
    entry:
      %im = xor i4 %m, 15
      %x = call i4 @gen4()
      %y = call i4 @gen4()
      %n0 = xor i4 %y, %x
      %n1 = and i4 %n0, %im
      %r = xor i4 %x, %n1
      ret i4 %r
    }
    ] ⊒⟨gen4Env⟩ [llvm-definition|
    define i4 @f(i4 %m) {
    entry:
      %im = sub i4 %m, 15
      %x = call i4 @gen4()
      %y = call i4 @gen4()
      %n0 = xor i4 %y, %x
      %n1 = and i4 %n0, %im
      %r = xor i4 %x, %n1
      ret i4 %r
    }
    ]) := by llvm_disprove [.bv 4 (.value 0#4)] (calls := [.bv 4 (.value 0#4), .bv 4 (.value 2#4)])

/-- The same pair in the default environment: not refutable with this witness. -/
example : True := by
  fail_if_success
    have : ¬ ([llvm-definition|
      define i4 @f(i4 %m) {
      entry:
        %im = xor i4 %m, 15
        %x = call i4 @gen4()
        %y = call i4 @gen4()
        %n0 = xor i4 %y, %x
        %n1 = and i4 %n0, %im
        %r = xor i4 %x, %n1
        ret i4 %r
      }
      ] ⊒⟨gen4Env⟩ [llvm-definition|
      define i4 @f(i4 %m) {
      entry:
        %im = sub i4 %m, 15
        %x = call i4 @gen4()
        %y = call i4 @gen4()
        %n0 = xor i4 %y, %x
        %n1 = and i4 %n0, %im
        %r = xor i4 %x, %n1
        ret i4 %r
      }
      ]) := by llvm_disprove [.bv 4 (.value 0#4)]
  trivial

/-! ### Globals: the witness's initial memory is the module's (`moduleMem`) -/

def globalModule : AST.TopLevel := [llvm|
  @g = constant i32 5, align 4
]

/-- On empty memory `@g` is unknown (a static error on both sides); in the module's memory it
holds 5, which the target does not return. -/
example : ¬ ([llvm-definition|
    define i32 @f() {
    entry:
      %v = load i32, ptr @g, align 4
      ret i32 %v
    }
    ] ⊒ [llvm-definition|
    define i32 @f() {
    entry:
      ret i32 6
    }
    ]) := by llvm_disprove [] (module := globalModule)

/-! ### Sources that take choices: every run, for every oracle (`OracleRun`) -/

/-- The source's `fsub` of a NaN chooses the result's payload and sign (`nanPropagate`), so its
runs differ; every one returns a NaN, which poison does not refine. Certified with the oracle
sequence a free variable (`Config.IsRefinedBy.not_of_oracleRun`). -/
example : ¬ ([llvm-definition|
    define half @f(half %x) {
    entry:
      %a = fsub half 0.0, %x
      ret half %a
    }
    ] ⊒ [llvm-definition|
    define half @f(half %x) {
    entry:
      ret half poison
    }
    ]) := by llvm_disprove [.float .half (.value (IEEEFloat.ofNatBits 0x7E40))]

set_option maxHeartbeats 0 in
/-- With `nofpclass(snan)` on the return, whether a run returns poison depends on the payload
chosen, so the free-oracle check does not decide; the certificate is rejected, not forged.
(The failed attempts' heartbeats count against the declaration, hence no limit.) -/
example : True := by
  fail_if_success
    have : ¬ ([llvm-definition|
      define nofpclass(1) half @f(half %x) {
      entry:
        %a = fsub half 0.0, %x
        ret half %a
      }
      ] ⊒ [llvm-definition|
      define half @f(half %x) {
      entry:
        ret half poison
      }
      ]) := by llvm_disprove [.float .half (.value (IEEEFloat.ofNatBits 0x7D00))]
  trivial

/-- `@G16 = external constant [10 x i16]` (no initializer). -/
def externalGlobalModule : AST.TopLevel :=
  ⟨[.global { name := .name "G16", ty := .array 10 (.int 16), isConstant := true }]⟩

/-- Case `02c5aaf97308945a`: an external global's initial contents are any; Alive2's counterexample
fills `@G16` with 74 (`i16`, so the bytes `[74, 0]` repeated), where the two comparisons differ. -/
example : ¬ ([llvm-definition|
    define i1 @f(i16 %X) {
    entry:
      %P = getelementptr inbounds [10 x i16], ptr @G16, i32 0, i16 %X
      %Q = load i16, ptr %P, align 2
      %R = icmp sle i16 %Q, 73
      ret i1 %R
    }
    ] ⊒ [llvm-definition|
    define i1 @f(i16 %X) {
    entry:
      %P = getelementptr inbounds [10 x i16], ptr @G16, i32 0, i16 %X
      %Q = load i16, ptr %P, align 2
      %R = icmp sle i16 %Q, 74
      ret i1 %R
    }
    ]) := by
  llvm_disprove [.bv 16 (.value 0#16)] (module := externalGlobalModule) (globals := [("G16", [74, 0])])

/-! ### M1: an abort is UB only from where it happens

The events a source emits before its UB are observable (an unknown function may not return), so a
target must emit a refinement of them first. -/

def extVoidEnv : RefinementEnv :=
  RefinementEnv.ofTopLevel ⟨[.declaration [llvm-declaration| declare void @ext(i32)]]⟩ .alive2

/-- The source calls `@ext` and then has UB; a target that skips the call is not a refinement
(it was, before: a source that can abort was refined by every target). -/
example : ¬ ([llvm-definition|
    define void @f(i32 %x) {
    entry:
      call void @ext(i32 %x)
      unreachable
    }
    ] ⊒⟨extVoidEnv⟩ [llvm-definition|
    define void @f(i32 %x) {
    entry:
      ret void
    }
    ]) := by llvm_disprove [.bv 32 (.value 7#32)]

set_option maxHeartbeats 0 in
/-- A target that makes the call first and only then does anything else refines it. -/
example : True := by
  fail_if_success
    have : ¬ ([llvm-definition|
      define void @f(i32 %x) {
      entry:
        call void @ext(i32 %x)
        unreachable
      }
      ] ⊒⟨extVoidEnv⟩ [llvm-definition|
      define void @f(i32 %x) {
      entry:
        call void @ext(i32 %x)
        ret void
      }
      ]) := by llvm_disprove [.bv 32 (.value 7#32)]
  trivial

set_option maxHeartbeats 1000000 in
/-- Both sides make the same external call (no pointer argument): the calls are stepped together
(`Config.IsRefinedBy.of_event_step_both`, by the interpreter's step on each side), and the
continuations are compared under the environment's answer. -/
example : [llvm-definition|
    define i32 @f(i32 %x) {
    entry:
      %y = add i32 %x, 0
      call void @ext(i32 %y)
      ret i32 %x
    }
    ] ⊒⟨extVoidEnv⟩ [llvm-definition|
    define i32 @f(i32 %x) {
    entry:
      call void @ext(i32 %x)
      ret i32 %x
    }
    ] := by llvm_refine

/-- A source with UB before any event is refined by every target, also one that makes calls. -/
example : [llvm-definition|
    define void @f(i32 %x) {
    entry:
      unreachable
    }
    ] ⊒⟨extVoidEnv⟩ [llvm-definition|
    define void @f(i32 %x) {
    entry:
      call void @ext(i32 %x)
      ret void
    }
    ] := by llvm_refine

/-- Not refutable: the same call and value. -/
example : True := by
  fail_if_success
    have : ¬ ([llvm-definition|
      define i32 @f(i32 %x) {
      entry:
        %y = add i32 %x, 0
        %r = call i32 @ext(i32 %y)
        ret i32 %r
      }
      ] ⊒⟨extEnv⟩ [llvm-definition|
      define i32 @f(i32 %x) {
      entry:
        %r = call i32 @ext(i32 %x)
        ret i32 %r
      }
      ]) := by llvm_disprove [.bv 32 (.value 7#32)]
  trivial

/-- Value choices in the source (`Config.Avoids`): every value of the `freeze` makes `x | 1`,
which is never 0, so the target's `0` refutes the refinement. The source is stepped for every
choice by symbolic execution, and the leaf (`¬ x ||| 1 = 0`) is closed by a standard closer. -/
theorem avoids_freeze_or : ¬ ([llvm-definition|
      define i8 @f(i1 %c) {
      entry:
        %x = freeze i8 poison
        %r = or i8 %x, 1
        ret i8 %r
      }
    ] ⊒ [llvm-definition|
      define i8 @f(i1 %c) {
      entry:
        ret i8 0
      }
    ]) := by llvm_disprove [.bv 1 (.value 1#1)]

end LeanNanoLlvm.Tests.Refinement.Difftest
