import LeanNanoLlvm.AST.AST
import LeanNanoLlvm.Util.Text

/-!
# Scalable vectors at a given `vscale`

A scalable vector type `<vscale x n x T>` (`LlvmType.scalableVector n T`) has `n * vscale` lanes,
where `vscale` is a parameter of the machine (`SemanticsConfig.vscale`). The AST keeps scalable
types as written; execution runs a definition instantiated to the machine's `vscale`
(`Definition.atVScale`), in which every scalable vector is the fixed-length vector it stands
for, so the semantics itself only meets fixed-length vectors. Scalable types cannot be the types
of global variables (LangRef), so only functions are instantiated.

A definition records whether it mentions a scalable type (`Declaration.hasScalable`, set by the
parser); instantiating one that does not is the identity and reduces at once.
-/

namespace LeanNanoLlvm.AST

/-- The mask of a `shufflevector` of scalable vectors at `vscale = v`: the parser stores it for
the known minimum, and LLVM only allows uniform masks on scalable vectors (all `0`, or all
`poison`/`undef`), so it is that mask repeated `v` times. A fixed-length shuffle's is unchanged. -/
def scalableMaskAtVScale (v : Nat) (vecTy : LlvmType) (mask : List (Option Nat)) : List (Option Nat) :=
  match vecTy with
  | .scalableVector .. => (List.replicate v mask).flatten
  | _ => mask

mutual
/-- The type with every scalable vector `<vscale x n x T>` replaced by `<(n * vscale) x T>`. -/
def LlvmType.atVScale (v : Nat) : LlvmType → LlvmType
  | .scalableVector n e => .vector (n * v) (e.atVScale v)
  | .vector n e => .vector n (e.atVScale v)
  | .array n e => .array n (e.atVScale v)
  | .struct p fs => .struct p (LlvmType.atVScaleList v fs)
  | .function r as va => .function (r.atVScale v) (LlvmType.atVScaleList v as) va
  | t@(.int _) | t@(.byte _) | t@(.float _) | t@(.ptr _) | t@(.named _) => t

def LlvmRetType.atVScale (v : Nat) : LlvmRetType → LlvmRetType
  | .void => .void
  | .ret t => .ret (t.atVScale v)

def LlvmType.atVScaleList (v : Nat) : List LlvmType → List LlvmType
  | [] => []
  | t :: ts => t.atVScale v :: LlvmType.atVScaleList v ts
end

mutual
/-- The expression with the types it mentions instantiated (`LlvmType.atVScale`). -/
def Exp.atVScale (v : Nat) : Exp → Exp
  | .array es => .array (Exp.atVScaleTyped v es)
  | .struct p fs => .struct p (Exp.atVScaleTyped v fs)
  | .vector es => .vector (Exp.atVScaleTyped v es)
  | .splat (t, e) => .splat (t.atVScale v, e.atVScale v)
  | .gepConst f bt (pt, pe) idx =>
    .gepConst f (bt.atVScale v) (pt.atVScale v, pe.atVScale v) (Exp.atVScaleTyped v idx)
  | .convConst op ft e tt => .convConst op (ft.atVScale v) (e.atVScale v) (tt.atVScale v)
  | .binConst op t a b => .binConst op (t.atVScale v) (a.atVScale v) (b.atVScale v)
  | .insertElemConst vt ve et ee it ie =>
    .insertElemConst (vt.atVScale v) (ve.atVScale v) (et.atVScale v) (ee.atVScale v)
      (it.atVScale v) (ie.atVScale v)
  | .extractElemConst vt ve it ie =>
    .extractElemConst (vt.atVScale v) (ve.atVScale v) (it.atVScale v) (ie.atVScale v)
  | .shuffleVecConst vt a b m =>
    .shuffleVecConst (vt.atVScale v) (a.atVScale v) (b.atVScale v) (scalableMaskAtVScale v vt m)
  | e@(.identifier _) | e@(.bool _) | e@(.int _) | e@(.floatBits _) | e@(.floatDec ..)
  | e@(.floatSpecial ..) | e@(.blockAddress ..) | e@.null | e@.zeroinitializer | e@.undef
  | e@.poison => e

def Exp.atVScaleTyped (v : Nat) : List (LlvmType × Exp) → List (LlvmType × Exp)
  | [] => []
  | (t, e) :: r => (t.atVScale v, e.atVScale v) :: Exp.atVScaleTyped v r
end

/-- The arguments of a call before instantiation, with the index of `llvm.vector.extract` and
`llvm.vector.insert` scaled: for a scalable subvector (the result of `extract`, the second argument
of `insert`) LangRef multiplies the index, a constant written for the known minimum, by `vscale`. -/
def scalableIndexAtVScale (v : Nat) (retTy : LlvmRetType) (callee : Exp)
    (args : List (LlvmType × Exp × List ValueAttr)) : List (LlvmType × Exp × List ValueAttr) :=
  match callee with
  | .identifier (.global_id fid) =>
    match args, retTy with
    | [vec, (it, .int i, as)], .ret (.scalableVector ..) =>
      if strHasPrefix fid.toString "llvm.vector.extract" then [vec, (it, .int (i * v), as)] else args
    | [vec, sub@(.scalableVector .., _), (it, .int i, as)], _ =>
      if strHasPrefix fid.toString "llvm.vector.insert" then [vec, sub, (it, .int (i * v), as)] else args
    | _, _ => args
  | _ => args

/-- The instruction with the types it mentions instantiated. -/
def Instruction.atVScale (v : Nat) : Instruction → Instruction
  | .intBinaryOp op t a b => .intBinaryOp op (t.atVScale v) (a.atVScale v) (b.atVScale v)
  | .floatUnaryOp op t a => .floatUnaryOp op (t.atVScale v) (a.atVScale v)
  | .floatBinaryOp op t a b => .floatBinaryOp op (t.atVScale v) (a.atVScale v) (b.atVScale v)
  | .icmp ss p t a b => .icmp ss p (t.atVScale v) (a.atVScale v) (b.atVScale v)
  | .fcmp f p t a b => .fcmp f p (t.atVScale v) (a.atVScale v) (b.atVScale v)
  | .conversionOp op ft e tt => .conversionOp op (ft.atVScale v) (e.atVScale v) (tt.atVScale v)
  | .select f ct c vt a b =>
    .select f (ct.atVScale v) (c.atVScale v) (vt.atVScale v) (a.atVScale v) (b.atVScale v)
  | .phi t f inc md => .phi (t.atVScale v) f (inc.map fun (e, b) => (e.atVScale v, b)) md
  | .alloca t n al as => .alloca (t.atVScale v) (n.map fun (nt, ne) => (nt.atVScale v, ne.atVScale v)) al as
  | .load t pt p al vol nu md => .load (t.atVScale v) (pt.atVScale v) (p.atVScale v) al vol nu md
  | .store vt x pt p al vol => .store (vt.atVScale v) (x.atVScale v) (pt.atVScale v) (p.atVScale v) al vol
  | .getelementptr f bt pt p idx =>
    .getelementptr f (bt.atVScale v) (pt.atVScale v) (p.atVScale v) (Exp.atVScaleTyped v idx)
  | .extractvalue t a idx => .extractvalue (t.atVScale v) (a.atVScale v) idx
  | .insertvalue t a vt x idx => .insertvalue (t.atVScale v) (a.atVScale v) (vt.atVScale v) (x.atVScale v) idx
  | .extractelement vt x it i => .extractelement (vt.atVScale v) (x.atVScale v) (it.atVScale v) (i.atVScale v)
  | .insertelement vt x et e it i =>
    .insertelement (vt.atVScale v) (x.atVScale v) (et.atVScale v) (e.atVScale v) (it.atVScale v) (i.atVScale v)
  | .shufflevector t a b m =>
    .shufflevector (t.atVScale v) (a.atVScale v) (b.atVScale v) (scalableMaskAtVScale v t m)
  | .call rt f callee args ra bundles nr site =>
    .call (rt.atVScale v) f (callee.atVScale v)
      ((scalableIndexAtVScale v rt callee args).map fun (t, e, as) => (t.atVScale v, e.atVScale v, as)) ra
      (bundles.map fun (n, ops) => (n, Exp.atVScaleTyped v ops)) nr
      { site with fnTy? := site.fnTy?.map (·.atVScale v) }
  | .freeze (t, e) => .freeze (t.atVScale v, e.atVScale v)
  | .bitinsert bt b vt x ot o =>
    .bitinsert (bt.atVScale v) (b.atVScale v) (vt.atVScale v) (x.atVScale v) (ot.atVScale v) (o.atVScale v)
  | .bitextract rt st s ot o =>
    .bitextract (rt.atVScale v) (st.atVScale v) (s.atVScale v) (ot.atVScale v) (o.atVScale v)

/-- The terminator with the types it mentions instantiated. -/
def Terminator.atVScale (v : Nat) : Terminator → Terminator
  | .ret (t, e) => .ret (t.atVScale v, e.atVScale v)
  | .condBr c a b => .condBr (c.atVScale v) a b
  | .switch t c d cs => .switch (t.atVScale v) (c.atVScale v) d cs
  | .indirectBr a ds => .indirectBr (a.atVScale v) ds
  | t@.retVoid | t@(.br _) | t@.unreachable => t

/-- The block with the types it mentions instantiated. -/
def Block.atVScale (v : Nat) (b : Block) : Block :=
  { b with code := b.code.map (fun (i, ins) => (i, ins.atVScale v)),
           terminator := (b.terminator.1, b.terminator.2.atVScale v) }

/-- The declaration at `vscale = v`: its type instantiated (the identity without scalable types). -/
def Declaration.atVScale (v : Nat) (d : Declaration) : Declaration :=
  if d.hasScalable then { d with type := d.type.atVScale v, hasScalable := false } else d

/-- The definition at `vscale = v`: every scalable vector type in it replaced by the fixed-length
vector it stands for. The identity on a definition without scalable types (`hasScalable`), and
idempotent (the result has none). -/
def Definition.atVScale (v : Nat) (d : Definition) : Definition :=
  if d.prototype.hasScalable then
    { prototype := d.prototype.atVScale v, args := d.args, blocks := d.blocks.map (·.atVScale v) }
  else d

@[simp] theorem Definition.atVScale_of_hasScalable_false {v : Nat} {d : Definition}
    (h : d.prototype.hasScalable = false) : d.atVScale v = d := by
  simp [Definition.atVScale, h]

@[simp] theorem Declaration.atVScale_of_hasScalable_false {v : Nat} {d : Declaration}
    (h : d.hasScalable = false) : d.atVScale v = d := by
  simp [Declaration.atVScale, h]

end LeanNanoLlvm.AST
