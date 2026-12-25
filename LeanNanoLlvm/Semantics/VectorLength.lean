import LeanNanoLlvm.Semantics.Value
import LeanNanoLlvm.Util.Text

/-!
# Strip-mined loops

The state behind `llvm.experimental.get.vector.length`: LangRef constrains not only each length it
returns but the sequence of lengths a loop sees, so a frame remembers the loops in progress.
-/

namespace LeanNanoLlvm.Semantics

open AST

/-- A strip-mined loop in progress: `llvm.experimental.get.vector.length` was asked for `cnt`
elements with at most `maxLanes` lanes and returned `len`, so the loop's next iteration will ask
for `remaining = cnt - len`. LangRef requires the lengths of a loop's iterations to be
nonincreasing, so that call may return at most `len`. Recognizing the next iteration by its count
(rather than by its call site) also covers unrolled and nested loops. -/
structure VLChain where
  remaining : Nat
  maxLanes  : Nat
  len       : Nat
deriving Repr, DecidableEq

/-- The operands of a `get.vector.length` call: the element count and the maximal lane count. -/
def vectorLengthArgs? (vscale : Nat) : List RegisterValue → Option (Nat × Nat)
  | [.bv _ (.value cnt), .bv _ (.value vf), .bv 1 (.value scalable)] =>
    some (cnt.toNat, vf.toNat * (if scalable == 1#1 then vscale else 1))
  | _ => none

/-- The chains after a call: a `get.vector.length` call that returned a length replaces the chain
it continued (if elements remain); any other call changes nothing. -/
def updateVLChains (vscale : Nat) (name : String) (argVals : List RegisterValue)
    (ret : RegisterValue) (chains : List VLChain) : List VLChain :=
  if strHasPrefix name "llvm.experimental.get.vector.length" then
    match vectorLengthArgs? vscale argVals, ret with
    | some (cnt, maxLanes), .bv _ (.value len) =>
      let others := chains.filter fun c => !(c.maxLanes == maxLanes &&
        (c.remaining == cnt || c.remaining == cnt - len.toNat))
      if cnt > len.toNat then ⟨cnt - len.toNat, maxLanes, len.toNat⟩ :: others else others
    | _, _ => chains
  else chains

end LeanNanoLlvm.Semantics
