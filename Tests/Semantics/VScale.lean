import LeanNanoLlvm.AST.Parser
import LeanNanoLlvm.Semantics
import Tests.Semantics.Helpers

/-! Scalable vectors: the AST keeps `<vscale x n x T>` as written, and a function runs
instantiated to the machine's `vscale` (`SemanticsConfig.vscale`), so the program's lane counts
and `llvm.vscale` always agree. -/

open LeanNanoLlvm
open AST
open Semantics

-- a scalable type is `n * vscale` lanes on a machine
example : (LlvmType.scalableVector 4 (.int 32)).atVScale 2 = .vector 8 (.int 32) := rfl
example : (LlvmType.struct false [.scalableVector 1 (.int 8), .int 32]).atVScale 4 =
    .struct false [.vector 4 (.int 8), .int 32] := rfl
-- a scalable shuffle's (uniform) mask, stored for the known minimum, is repeated `vscale` times
example : scalableMaskAtVScale 3 (.scalableVector 2 (.int 32)) [some 0, some 0] =
    List.replicate 6 (some 0) := rfl
example : scalableMaskAtVScale 3 (.vector 2 (.int 32)) [some 1, some 0] = [some 1, some 0] := rfl

private def scalableModule : String := "
define i32 @f() {
  %ins = insertelement <vscale x 2 x i32> poison, i32 7, i32 0
  %spl = shufflevector <vscale x 2 x i32> %ins, <vscale x 2 x i32> poison, <vscale x 2 x i32> zeroinitializer
  %r = call i32 @llvm.vector.reduce.add.nxv2i32(<vscale x 2 x i32> %spl)
  ret i32 %r
}
define i32 @g(i32 %x) {
  ret i32 %x
}
declare i32 @llvm.vector.reduce.add.nxv2i32(<vscale x 2 x i32>)
"

private def defOf (name : String) : Option Definition :=
  match Parser.parseLlvmModule scalableModule with
  | .ok pm => pm.topLevel.entities.findSome? fun
    | .definition d => if d.prototype.name == .name name then some d else none
    | _ => none
  | .error _ => none

-- the parser keeps scalable types and records which functions have them
#guard ((defOf "f").map (·.prototype.hasScalable)) == some true
#guard ((defOf "g").map (·.prototype.hasScalable)) == some false

-- a splat of 7 summed: `2 * vscale` lanes on each machine
private def runAt (v : Nat) : Option RegisterValue :=
  (defOf "f").bind fun d => (runDefinitionRet d [] { SemanticsConfig.modern with vscale := v }).toOption

#guard runAt 2 == some (.bv 32 (.value 28))
#guard runAt 4 == some (.bv 32 (.value 56))

-- instantiating a definition without scalable types is the identity
example (d : Definition) (h : d.prototype.hasScalable = false) (v : Nat) : d.atVScale v = d :=
  Definition.atVScale_of_hasScalable_false h
