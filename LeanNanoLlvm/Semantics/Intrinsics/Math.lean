import LeanNanoLlvm.Semantics.Operations
import LeanNanoLlvm.Util.MathLib
import LeanNanoLlvm.Util.Text

/-!
# libm intrinsics

`llvm.sin`, `llvm.exp`, `llvm.pow`, ... return "the same value as the corresponding libm function"
(LangRef). We model a correctly rounded libm (`LeanNanoLlvm.MathLib`): the exact value rounded in
the function's rounding mode, with the special values of C99 Annex F. Around the value, the
operation is treated as every other floating-point operation is: fast-math flags on the operands
and the result (`nnan`/`ninf` give poison, `nsz` a free zero sign), denormal inputs and outputs per
the function's denormal mode, and NaN results per the NaN-propagation mode. Choices LangRef leaves:

* `afn` ("the result may be approximated using a less accurate calculation", no bound given):
  the result is any value of the type;
* `llvm.powi` ("an unspecified sequence of rounding operations"): the correctly rounded `x^n` or
  compiler-rt's square-and-multiply (`__powidf2`), the two evaluations LLVM uses (constant
  folding through the host's `pow`, and the runtime library);
* `pow(sNaN, ±0)`, `pow(+1, sNaN)`, `powi(sNaN, 0)`: 1 or a NaN (a signaling NaN may act as a quiet
  one);
* `llvm.lrint`/`llvm.lround` of a value out of the result type's range (or a NaN or infinity):
  any value (`freeze poison`).

`llvm.modf`, `llvm.lrint`, `llvm.llrint`, `llvm.lround` and `llvm.llround` are exact.
-/

namespace LeanNanoLlvm.Semantics

open AST

/-- The intrinsics of this file. -/
inductive MathFn where
  | sin | cos | tan | asin | acos | atan | sinh | cosh | tanh
  | exp | exp2 | exp10 | log | log2 | log10
  | pow | atan2 | powi | sincos | sincospi | modf | lrint | llrint | lround | llround
deriving DecidableEq, Repr

/-- The intrinsic of this file `name` names, if any: its name prefix up to the type suffix (the
dot keeps `llvm.exp.` from matching `llvm.exp2.f32`), tested byte-wise (`strHasPrefix`), which
keeps the dispatch cheap when the kernel evaluates it. -/
def mathFn? (name : String) : Option MathFn :=
  if !(strHasPrefix name "llvm.") then none
  else if strHasPrefix name "llvm.sin." then some .sin
  else if strHasPrefix name "llvm.cos." then some .cos
  else if strHasPrefix name "llvm.tan." then some .tan
  else if strHasPrefix name "llvm.asin." then some .asin
  else if strHasPrefix name "llvm.acos." then some .acos
  else if strHasPrefix name "llvm.atan." then some .atan
  else if strHasPrefix name "llvm.sinh." then some .sinh
  else if strHasPrefix name "llvm.cosh." then some .cosh
  else if strHasPrefix name "llvm.tanh." then some .tanh
  else if strHasPrefix name "llvm.exp." then some .exp
  else if strHasPrefix name "llvm.exp2." then some .exp2
  else if strHasPrefix name "llvm.exp10." then some .exp10
  else if strHasPrefix name "llvm.log." then some .log
  else if strHasPrefix name "llvm.log2." then some .log2
  else if strHasPrefix name "llvm.log10." then some .log10
  else if strHasPrefix name "llvm.pow." then some .pow
  else if strHasPrefix name "llvm.atan2." then some .atan2
  else if strHasPrefix name "llvm.powi." then some .powi
  else if strHasPrefix name "llvm.sincos." then some .sincos
  else if strHasPrefix name "llvm.sincospi." then some .sincospi
  else if strHasPrefix name "llvm.modf." then some .modf
  else if strHasPrefix name "llvm.lrint." then some .lrint
  else if strHasPrefix name "llvm.llrint." then some .llrint
  else if strHasPrefix name "llvm.lround." then some .lround
  else if strHasPrefix name "llvm.llround." then some .llround
  else none

/-- The one-operand libm functions. -/
def unaryMathFn? : MathFn →
    Option ((fmt : FloatFormat) → RoundingMode → IEEEFloat fmt → IEEEFloat fmt)
  | .sin => some fun _ => MathLib.sin
  | .cos => some fun _ => MathLib.cos
  | .tan => some fun _ => MathLib.tan
  | .asin => some fun _ => MathLib.asin
  | .acos => some fun _ => MathLib.acos
  | .atan => some fun _ => MathLib.atan
  | .sinh => some fun _ => MathLib.sinh
  | .cosh => some fun _ => MathLib.cosh
  | .tanh => some fun _ => MathLib.tanh
  | .exp => some fun _ => MathLib.exp
  | .exp2 => some fun _ => MathLib.exp2
  | .exp10 => some fun _ => MathLib.exp10
  | .log => some fun _ => MathLib.log
  | .log2 => some fun _ => MathLib.log2
  | .log10 => some fun _ => MathLib.log10
  | _ => none

/-- Whether `name` is one of the intrinsics of this file. -/
def isMathIntrinsic (name : String) : Bool := (mathFn? name).isSome

/-- A float operation's handling around its value, as for the other operations: fast-math flags
on the operands, denormal inputs, the value (`afn`: any), denormal output, fast-math flags on the
result, NaN propagation from the operands. `value` gets the operands after input handling and a
draw, and returns the raw result. -/
def mathFloatOp {ft : FloatType} (cfg : SemanticsConfig) (fmf : FastMathFlags)
    (xs : List (IEEEFloat ft.format))
    (value : List (IEEEFloat ft.format) → OracleState → IEEEFloat ft.format × OracleState)
    (o : OracleState) : FloatW ft × OracleState :=
  let dm := cfg.denormalModeFmt ft.format
  let rec prep : List (IEEEFloat ft.format) → OracleState →
      Option (List (IEEEFloat ft.format)) × OracleState
    | [], o0 => (some [], o0)
    | x :: rest, o0 =>
      match fmfIn fmf x o0 with
      | (.poison, o1) => (none, o1)
      | (.value x', o1) =>
        match denormIn dm.input x' o1 with
        | (fx, o2) =>
          match prep rest o2 with
          | (some fs, o3) => (some (fx :: fs), o3)
          | (none, o3) => (none, o3)
  match prep xs o with
  | (none, o1) => (.poison, o1)
  | (some fxs, o1) =>
    let (raw, o2) :=
      if fmf.afn then
        match o1.nextBitVec ft.format.totalBits with
        | (b, o') => (IEEEFloat.ofBits b, o')
      else value fxs o1
    match handleFMF fmf false false (handleDenormal dm.output false false raw) with
    | .poison => (.poison, o2)
    | .value r =>
      match nanPropagate cfg.nanMode r fxs o2 with
      | (fin, o3) => (.value fin, o3)

/-- Apply a correctly rounded function to the IEEE value a stored float denotes
(`ppc_fp128`: its double pair, computed in binary128 and stored back). -/
def onSemantic {ft : FloatType} (rm : RoundingMode)
    (f : IEEEFloat ft.format → IEEEFloat ft.format) (x : IEEEFloat ft.format) : IEEEFloat ft.format :=
  fromSemantic (ft := ft) rm (f (toSemantic (ft := ft) x))

/-- Element-wise over a vector, or on a scalar. -/
def mathMap (f : RegisterValue → OracleState → Except ExecError (RegisterValue × OracleState))
    (resElemTy : LlvmType) (v : RegisterValue) (o : OracleState) :
    Except ExecError (RegisterValue × OracleState) :=
  match v with
  | .vector _ elems => (mapListOracle f elems o).map fun (rs, o') => (.vector resElemTy rs, o')
  | _ => f v o

def mathMap2 (f : RegisterValue → RegisterValue → OracleState → Except ExecError (RegisterValue × OracleState))
    (resElemTy : LlvmType) (a b : RegisterValue) (o : OracleState) :
    Except ExecError (RegisterValue × OracleState) :=
  match a, b with
  | .vector _ as, .vector _ bs =>
    if as.length == bs.length then
      (mapList2Oracle f as bs o).map fun (rs, o') => (.vector resElemTy rs, o')
    else .error (.staticError "Mismatched vector lengths")
  | .vector _ as, b => (mapListOracle (fun a o0 => f a b o0) as o).map fun (rs, o') => (.vector resElemTy rs, o')
  | _, _ => f a b o

/-- A struct of two results, of scalars or of vectors (`sincos`, `modf`). -/
def mathMapPair (f : RegisterValue → OracleState → Except ExecError ((RegisterValue × RegisterValue) × OracleState))
    (packed : Bool) (t1 t2 : LlvmType) (v : RegisterValue) (o : OracleState) :
    Except ExecError (RegisterValue × OracleState) :=
  match v with
  | .vector _ elems =>
    (mapListOracle (fun e o0 => (f e o0).map fun ((a, b), o') => (.struct false [] [a, b], o')) elems o).map
      fun (rs, o') =>
        let fst : RegisterValue → RegisterValue | .struct _ _ [a, _] => a | other => other
        let snd : RegisterValue → RegisterValue | .struct _ _ [_, b] => b | other => other
        (.struct packed [t1, t2] [.vector t1.scalarType (rs.map fst), .vector t2.scalarType (rs.map snd)], o')
  | _ => (f v o).map fun ((a, b), o') => (.struct packed [t1, t2] [a, b], o')

/-- The libm intrinsics (`isMathIntrinsic name`). -/
def evalMathIntrinsic (cfg : SemanticsConfig) (name : String) (retTy : LlvmRetType)
    (fmf : FastMathFlags) (argVals : List RegisterValue) (o : OracleState) :
    Except ExecError (RegisterValue × OracleState) :=
  let fn? := mathFn? name
  let rm := cfg.roundingMode
  let resElemTy := match retTy with | .ret t => t.scalarType | .void => .f32
  let badArgs : Except ExecError (RegisterValue × OracleState) :=
    .error (.staticError s!"{name}: unexpected operands {argVals}")
  match fn?.bind unaryMathFn?, argVals with
  | some f, [v] =>
    let elem (e : RegisterValue) (o0 : OracleState) : Except ExecError (RegisterValue × OracleState) :=
      match e with
      | .float ft .poison => .ok (.float ft .poison, o0)
      | .float ft (.value x) =>
        let (r, o1) := mathFloatOp cfg fmf [x] (fun fxs o' =>
          (onSemantic rm (f ft.format rm) (fxs.headD x), o')) o0
        .ok (.float ft r, o1)
      | other => .error (.staticError s!"Expected float in {name}, got {other}")
    mathMap elem resElemTy v o
  | some _, _ => badArgs
  | none, _ =>
  match fn?, argVals with
  | some .pow, [v1, v2] | some .atan2, [v1, v2] =>
    let elem (a b : RegisterValue) (o0 : OracleState) : Except ExecError (RegisterValue × OracleState) :=
      match a, b with
      | .float ft .poison, _ | _, .float ft .poison => .ok (.float ft .poison, o0)
      | .float ft1 (.value x), .float ft2 (.value y) =>
        if h : ft1 = ft2 then
          let (r, o1) := mathFloatOp cfg fmf [h ▸ x, y] (fun fxs o' =>
            match fxs with
            | [fx, fy] =>
              let sx := toSemantic (ft := ft2) fx
              let sy := toSemantic (ft := ft2) fy
              if fn? == some .atan2 then (fromSemantic (ft := ft2) rm (MathLib.atan2 rm sx sy), o')
              else
                -- `pow(sNaN, ±0)`, `pow(+1, sNaN)`: 1 or a NaN
                let pick (snanQ : Bool) := fromSemantic (ft := ft2) rm (MathLib.pow rm snanQ sx sy)
                if sx.isSNaN || sy.isSNaN then
                  match o'.nextBool with
                  | (q, o'') => (pick q, o'')
                else (pick true, o')
            | _ => (IEEEFloat.qNaN _, o')) o0
          .ok (.float ft2 r, o1)
        else .error (.staticError s!"{name}: operands of different types")
      | _, _ => .error (.staticError s!"Expected floats in {name}")
    mathMap2 elem resElemTy v1 v2 o
  | some .powi, [v1, v2] =>
    let elem (a b : RegisterValue) (o0 : OracleState) : Except ExecError (RegisterValue × OracleState) :=
      match a, b with
      | .float ft .poison, _ => .ok (.float ft .poison, o0)
      | .float ft _, .bv _ .poison => .ok (.float ft .poison, o0)
      | .float ft (.value x), .bv _ (.value n) =>
        let (r, o1) := mathFloatOp cfg fmf [x] (fun fxs o' =>
          let fx := toSemantic (ft := ft) (fxs.headD x)
          let n := n.toInt
          let snanPick (o2 : OracleState) : Bool × OracleState :=
            if fx.isSNaN && n == 0 then o2.nextBool else (true, o2)
          match snanPick o' with
          | (q, o2) =>
            let cr := MathLib.powi rm q fx n
            let sm := MathLib.powiSquareMultiply rm fx n
            if cr == sm || cr.isNaN then (fromSemantic (ft := ft) rm cr, o2)
            else
              match o2.nextBool with
              | (useCr, o3) => (fromSemantic (ft := ft) rm (if useCr then cr else sm), o3)) o0
        .ok (.float ft r, o1)
      | _, _ => .error (.staticError s!"Expected (float, int) in {name}")
    mathMap2 elem resElemTy v1 v2 o
  | some .sincos, [v] | some .sincospi, [v] =>
    match retTy with
    | .ret (.struct packed [t1, t2]) =>
      let elem (e : RegisterValue) (o0 : OracleState) :
          Except ExecError ((RegisterValue × RegisterValue) × OracleState) :=
        match e with
        | .float ft .poison => .ok ((.float ft .poison, .float ft .poison), o0)
        | .float ft (.value x) =>
          let sc (fx : IEEEFloat ft.format) : IEEEFloat ft.format × IEEEFloat ft.format :=
            let s := toSemantic (ft := ft) fx
            if fn? == some .sincospi then
              let (a, b) := MathLib.sinCosPi rm s
              (fromSemantic (ft := ft) rm a, fromSemantic (ft := ft) rm b)
            else (fromSemantic (ft := ft) rm (MathLib.sin rm s), fromSemantic (ft := ft) rm (MathLib.cos rm s))
          let (rs, o1) := mathFloatOp cfg fmf [x] (fun fxs o' => ((sc (fxs.headD x)).1, o')) o0
          let (rc, o2) := mathFloatOp cfg fmf [x] (fun fxs o' => ((sc (fxs.headD x)).2, o')) o1
          .ok ((.float ft rs, .float ft rc), o2)
        | other => .error (.staticError s!"Expected float in {name}, got {other}")
      mathMapPair elem packed t1 t2 v o
    | _ => .error (.staticError s!"{name} returns a struct of two values")
  | some .modf, [v] =>
    match retTy with
    | .ret (.struct packed [t1, t2]) =>
      let elem (e : RegisterValue) (o0 : OracleState) :
          Except ExecError ((RegisterValue × RegisterValue) × OracleState) :=
        match e with
        | .float ft .poison => .ok ((.float ft .poison, .float ft .poison), o0)
        | .float ft (.value x) =>
          -- exact: `int = trunc x`, `frac = x - int`, both with the sign of `x`
          let parts (fx : IEEEFloat ft.format) : IEEEFloat ft.format × IEEEFloat ft.format :=
            let s := toSemantic (ft := ft) fx
            if s.isNaN then (fx.makeQuiet, fx.makeQuiet)
            else if s.isInf then (fromSemantic (ft := ft) rm (IEEEFloat.zero _ s.sign), fx)
            else
              let ip := s.trunc
              let fp := IEEEFloat.sub rm s ip
              let fp := if fp.isZero then IEEEFloat.zero _ s.sign else fp
              (fromSemantic (ft := ft) rm fp, fromSemantic (ft := ft) rm ip)
          let noAfn : FastMathFlags := { fmf with afn := false }
          let (rf, o1) := mathFloatOp cfg noAfn [x] (fun fxs o' => ((parts (fxs.headD x)).1, o')) o0
          let (ri, o2) := mathFloatOp cfg noAfn [x] (fun fxs o' => ((parts (fxs.headD x)).2, o')) o1
          .ok ((.float ft rf, .float ft ri), o2)
        | other => .error (.staticError s!"Expected float in {name}, got {other}")
      mathMapPair elem packed t1 t2 v o
    | _ => .error (.staticError s!"{name} returns a struct of two values")
  | some .lrint, [v] | some .llrint, [v] | some .lround, [v] | some .llround, [v] =>
    let w := match resElemTy with | .int w => w | _ => 64
    let mode := if fn? == some .lround || fn? == some .llround then RoundingMode.RNA else rm
    let elem (e : RegisterValue) (o0 : OracleState) : Except ExecError (RegisterValue × OracleState) :=
      match e with
      | .float _ .poison => .ok (.bv w .poison, o0)
      | .float ft (.value x) =>
        let s := toSemantic (ft := ft) x
        match (if s.isFinite then (s.roundToIntegral mode).toSignedBitVec? w else none) with
        | some b => .ok (.bv w (.value b), o0)
        | none =>
          -- out of range, NaN or infinite: `freeze poison`
          match o0.nextBitVec w with
          | (b, o1) => .ok (.bv w (.value b), o1)
      | other => .error (.staticError s!"Expected float in {name}, got {other}")
    mathMap elem resElemTy v o
  | _, _ => badArgs

end LeanNanoLlvm.Semantics
