import LeanNanoLlvm.AST
import LeanNanoLlvm.Tactic
import LeanNanoLlvm.Semantics
import LeanNanoLlvm.Refinement.Refinement
import Tests.Semantics.Helpers

/-! Semantics tests: calls to declared-only (external) functions (`SemanticsConfig.extCalls`).

With `extCalls` off (the default, matching llubi) such a call is a static error. With it on, the
call emits an `externalCall` event, and its result comes from the external environment
(`ExtEnv`), which sees the whole history of external calls. -/

open LeanNanoLlvm
open AST.Syntax
open Semantics

section

open scoped LeanNanoLlvm.AST.Syntax

def extTwiceDef : AST.Definition := [llvm-definition|
  define i32 @twice(i32 %x) {
  entry:
    %a = call i32 @ext(i32 %x)
    %b = call i32 @ext(i32 %a)
    ret i32 %b
  }
]

def extModule : AST.TopLevel :=
  ⟨[.declaration [llvm-declaration| declare i32 @ext(i32)], .definition extTwiceDef]⟩

def extRun (cfg : SemanticsConfig) (ext : ExtEnv) (x : BitVec 32) :
    List TraceEvent × Config :=
  let env := Refinement.RefinementEnv.ofTopLevel extModule cfg
  let c := initCallConfig env.cfg env.dl {} env.fns env.decls extTwiceDef [.bv 32 (.value x)] ext
  let r := runSteps 100 default c
  (r.1, r.2.1)

/-- The environment returns the number of earlier calls plus the argument. -/
def countingExt : ExtEnv where
  result h := match h.getLast? with
    | some (_, [.bv 32 (.value a)]) => .bv 32 (.value (a + BitVec.ofNat 32 h.length))
    | _ => .void

/-- Off by default: a call to a declared-only function is a static error. -/
theorem ext_call_off_is_static_error :
    (match (extRun .modern countingExt 5).2 with
     | .staticError _ => true
     | _ => false) = true := by
  decide +kernel

/-- On: both calls are events (with their arguments), and the second call sees the history. -/
theorem ext_call_results_from_environment :
    (extRun .alive2 countingExt 5).1 =
      [.externalCall "ext" [.bv 32 (.value 5)], .externalCall "ext" [.bv 32 (.value 6)]] ∧
    (match (extRun .alive2 countingExt 5).2 with
     | .halted v _ => decide (v = .bv 32 (.value 8))
     | _ => false) = true := by
  decide +kernel

/-- The default environment returns zero (of the call's type) and writes nothing. -/
theorem ext_call_default_environment_returns_zero :
    (match (extRun .alive2 {} 5).2 with
     | .halted v _ => decide (v = .bv 32 (.value 0))
     | _ => false) = true := by
  decide +kernel


/-! The declaration's and the call's return attributes apply to the environment's result. -/

def zeroHalfDef : AST.Definition := [llvm-definition|
  define half @g() {
  entry:
    %z = call half @z()
    ret half %z
  }
]

def zeroHalfRun (declTxt : AST.Declaration) (ext : ExtEnv) : Config :=
  let env := Refinement.RefinementEnv.ofTopLevel ⟨[.declaration declTxt, .definition zeroHalfDef]⟩ .alive2
  (runSteps 100 default (initCallConfig env.cfg env.dl {} env.fns env.decls zeroHalfDef [] ext)).2.1

/-- `nofpclass(zero)` (mask 96) on the declaration: the default environment's `+0.0` becomes poison. -/
theorem ext_call_nofpclass_result_is_poison :
    (match zeroHalfRun [llvm-declaration| declare nofpclass(96) half @z()] {} with
     | .halted v _ => decide (v = .float .half .poison)
     | _ => false) = true := by
  decide +kernel

/-- `noundef` on the declaration: a poison result is immediate UB. -/
theorem ext_call_noundef_poison_result_is_ub :
    (match zeroHalfRun [llvm-declaration| declare noundef half @z()]
        { result := fun _ => .float .half .poison } with
     | .ub _ => true
     | _ => false) = true := by
  decide +kernel

end
