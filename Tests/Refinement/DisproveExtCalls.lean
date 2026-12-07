import LeanNanoLlvm.Tactic.Refine
import LeanNanoLlvm.Tactic.Disprove
import LeanNanoLlvm.AST.Syntax

/-!
# `llvm_disprove` External Call & Event Regressions (`difftest/BUGS.md`)

Observable external-function call events (`SemanticsConfig.extCalls`) and abort-after-event
semantics (M1).
-/

namespace LeanNanoLlvm.Tests.Refinement.DisproveExtCalls

open LeanNanoLlvm Semantics Refinement
open scoped LeanNanoLlvm.AST.Syntax

/-! ### Calls of external functions (`SemanticsConfig.extCalls`)

A call of a declared-only function is an event, and its result comes from the environment, so a
target must make the source's calls, in order and with refined arguments. The refutations hold in
the default environment (every call returns zero). -/

def extEnv : RefinementEnv :=
  RefinementEnv.ofTopLevel ⟨[.declaration [llvm-declaration| declare i32 @ext(i32)]]⟩ .alive2

/-- A dropped call: the values agree (zero), the events do not. -/
theorem call_dropped : ¬ ([llvm-definition|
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
theorem call_added : ¬ ([llvm-definition|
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
theorem call_argument_changed : ¬ ([llvm-definition|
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
theorem same_calls_different_values : ¬ ([llvm-definition|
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
theorem call_and_alloca : ¬ ([llvm-definition|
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

theorem call_results_witness : ¬ ([llvm-definition|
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

/-! ### M1: an abort is UB only from where it happens

The events a source emits before its UB are observable (an unknown function may not return), so a
target must emit a refinement of them first. -/

def extVoidEnv : RefinementEnv :=
  RefinementEnv.ofTopLevel ⟨[.declaration [llvm-declaration| declare void @ext(i32)]]⟩ .alive2

/-- The source calls `@ext` and then has UB; a target that skips the call is not a refinement
(it was, before: a source that can abort was refined by every target). -/
theorem call_skipped_before_source_ub : ¬ ([llvm-definition|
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
theorem same_call_both_sides : [llvm-definition|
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
theorem source_ub_before_any_event : [llvm-definition|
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

end LeanNanoLlvm.Tests.Refinement.DisproveExtCalls
