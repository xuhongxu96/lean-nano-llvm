import LeanNanoLlvm.AST.AST

/-!
# Syntactic properties of operands

What an operand expression says before it is evaluated: whether it is `undef` (`Exp.hasUndef`),
and whether it is a manifest compile-time constant (`Exp.manifest?`). Evaluation replaces `undef`
by a value and forgets where a value came from, so uses that depend on either ask the expression.
-/

namespace LeanNanoLlvm.AST

mutual
/-- Whether a constant operand has undefined bits: it is `undef`, an aggregate or splat with an
`undef` element, or a conversion or integer operation on such a constant. (Element accesses of
constant vectors, which LLVM folds when it reads them, count as defined.) -/
def Exp.hasUndef : Exp → Bool
  | .undef => true
  | .array es | .struct _ es | .vector es => Exp.anyUndef es
  | .splat (_, e) => e.hasUndef
  | .convConst _ _ e _ => e.hasUndef
  | .binConst _ _ a b => a.hasUndef || b.hasUndef
  | .gepConst _ _ (_, p) idx => p.hasUndef || Exp.anyUndef idx
  | .identifier _ | .bool _ | .int _ | .floatBits _ | .floatDec .. | .floatSpecial ..
  | .blockAddress .. | .null | .zeroinitializer | .poison | .insertElemConst ..
  | .extractElemConst .. | .shuffleVecConst .. => false

def Exp.anyUndef : List (LlvmType × Exp) → Bool
  | [] => false
  | (_, e) :: r => e.hasUndef || Exp.anyUndef r
end

mutual
/-- Whether an operand is a manifest compile-time constant (`llvm.is.constant`): `some true` for a
literal or an aggregate of literals, `some false` for a constant that is or addresses a global
(known only at link time), `none` if that depends on what optimizations find out (a local value,
or a constant expression that may fold). -/
def Exp.manifest? : Exp → Option Bool
  | .bool _ | .int _ | .floatBits _ | .floatDec .. | .floatSpecial .. | .null | .zeroinitializer
  | .undef | .poison => some true
  | .identifier (.global_id _) | .blockAddress .. | .gepConst .. => some false
  | .array es | .struct _ es | .vector es => Exp.allManifest? es
  | .splat (_, e) => e.manifest?
  | .identifier (.local_id _) | .convConst .. | .binConst .. | .insertElemConst ..
  | .extractElemConst .. | .shuffleVecConst .. => none

def Exp.allManifest? : List (LlvmType × Exp) → Option Bool
  | [] => some true
  | (_, e) :: r =>
    match e.manifest?, Exp.allManifest? r with
    | some a, some b => some (a && b)
    | _, _ => none
end

end LeanNanoLlvm.AST
