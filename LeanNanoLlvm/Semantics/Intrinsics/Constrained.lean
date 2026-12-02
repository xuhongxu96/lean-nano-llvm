import LeanNanoLlvm.Semantics.Intrinsics.Pure

/-!
# Constrained floating-point intrinsics

`llvm.experimental.constrained.<op>` is `<op>` (the instruction or the intrinsic of that name) with
two metadata operands (LangRef, "Constrained Floating-Point Intrinsics"):

* the rounding mode, for the operations that round: `round.dynamic` uses the dynamic rounding mode
  (`SemanticsConfig.roundingMode`); any other mode is an assumption that it is the dynamic one, and
  "using a specific non-dynamic rounding mode which does not match the actual rounding mode at
  runtime results in undefined behavior". So the operation always rounds in the dynamic mode;
* the exception behaviour (`fpexcept.ignore`/`maytrap`/`strict`), which constrains what an
  optimizer may do with floating-point exceptions. Our semantics has no floating-point status flags
  and runs with exceptions masked (the default environment), so it does not change the value.

`fcmp`/`fcmps` take the predicate as a metadata string instead of a rounding mode; `fcmps` differs
from `fcmp` only in the exceptions it signals. The metadata strings are decoded from their
`ptr` encoding (`AST.metadataStringOf?`).
-/

namespace LeanNanoLlvm.Semantics

open AST

/-- The constrained operations that take a rounding-mode operand (LangRef). -/
def constrainedRounds (op : String) : Bool :=
  ["fadd", "fsub", "fmul", "fdiv", "frem", "fma", "fmuladd", "sqrt", "pow", "powi", "ldexp",
   "sin", "cos", "tan", "asin", "acos", "atan", "atan2", "sinh", "cosh", "tanh", "exp", "exp2",
   "exp10", "log", "log10", "log2", "rint", "nearbyint", "lrint", "llrint", "fptrunc", "uitofp",
   "sitofp"].contains op

/-- A rounding-mode metadata string: `some none` for `round.dynamic`. -/
def roundingModeOfMetadata? : String → Option (Option RoundingMode)
  | "round.dynamic" => some none
  | "round.tonearest" => some (some .RNE)
  | "round.tonearestaway" => some (some .RNA)
  | "round.downward" => some (some .RTN)
  | "round.upward" => some (some .RTP)
  | "round.towardzero" => some (some .RTZ)
  | _ => none

/-- An `fcmp` predicate metadata string. -/
def fcmpPredOfMetadata? : String → Option FCmpPred
  | "oeq" => some .oeq | "ogt" => some .ogt | "oge" => some .oge | "olt" => some .olt
  | "ole" => some .ole | "one" => some .one | "ord" => some .ord | "ueq" => some .ueq
  | "ugt" => some .ugt | "uge" => some .uge | "ult" => some .ult | "ule" => some .ule
  | "une" => some .une | "uno" => some .uno | "true" => some .ftrue | "false" => some .ffalse
  | _ => none

/-- The type of a value (for the source type of a conversion). -/
def constrainedValueType? : RegisterValue → Option LlvmType
  | .bv w _ => some (.int w)
  | .float ft _ => some (.float ft)
  | .vector et es => some (.vector es.length et)
  | _ => none

/-- Evaluate `llvm.experimental.constrained.<op>.<types>`. -/
def evalConstrainedIntrinsic (dl : DataLayout) (cfg : SemanticsConfig) (mem : MemoryState)
    (name : String) (retTy : LlvmRetType) (fmf : FastMathFlags) (argVals : List RegisterValue)
    (o : OracleState) : Except ExecError (RegisterValue × OracleState) :=
  let rest := String.ofList (name.toList.drop "llvm.experimental.constrained.".length)
  let op := String.ofList (rest.toList.takeWhile (· != '.'))
  let suffix := String.ofList (rest.toList.drop op.length)
  let isCmp := op == "fcmp" || op == "fcmps"
  let nMeta := if isCmp || constrainedRounds op then 2 else 1
  let data := argVals.take (argVals.length - nMeta)
  let metas := (argVals.drop (argVals.length - nMeta)).map fun
    | .ptr _ (.value p) => metadataStringOf? p.addr.toNat
    | _ => none
  if argVals.length < nMeta || metas.any Option.isNone then
    .error (.staticError s!"{name}: expected {nMeta} metadata operands")
  else
    let metas := metas.filterMap id
    let exceptOk := match metas.getLast? with
      | some e => strHasPrefix e "fpexcept."
      | none => false
    let roundingOk : Option (Option RoundingMode) :=
      if constrainedRounds op then roundingModeOfMetadata? (metas.headD "") else some none
    match roundingOk, exceptOk with
    | none, _ | _, false => .error (.staticError s!"{name}: bad rounding or exception metadata {metas}")
    | some (some rmStatic), _ =>
      if rmStatic != cfg.roundingMode then
        .error (.immediateUB s!"{name}: the rounding mode {metas.headD ""} is not the dynamic rounding mode")
      else go op suffix isCmp metas data
    | some none, _ => go op suffix isCmp metas data
where
  /-- The operation itself, in the dynamic rounding mode. -/
  go (op suffix : String) (isCmp : Bool) (metas : List String) (data : List RegisterValue) :
      Except ExecError (RegisterValue × OracleState) :=
    let resTy : LlvmType := match retTy with | .ret t => t | .void => .float .float
    let binOp? : Option FloatBinaryOp := match op with
      | "fadd" => some (.fadd fmf) | "fsub" => some (.fsub fmf) | "fmul" => some (.fmul fmf)
      | "fdiv" => some (.fdiv fmf) | "frem" => some (.frem fmf) | _ => none
    let convOp? : Option ConversionOp := match op with
      | "fptoui" => some .fptoui | "fptosi" => some .fptosi
      | "uitofp" => some (.uitofp false fmf) | "sitofp" => some (.sitofp fmf)
      | "fptrunc" => some (.fptrunc fmf) | "fpext" => some (.fpext fmf) | _ => none
    match binOp?, convOp?, data with
    | some bop, _, [a, b] => evalFloatBinaryExec cfg bop resTy a b o
    | some _, _, _ => .error (.staticError s!"{name} expects 2 operands")
    | none, some cop, [v] =>
      match constrainedValueType? v with
      | some fromTy => evalConversionNoMem dl cfg mem cop fromTy v resTy o
      | none => .error (.staticError s!"{name}: unexpected operand {v}")
    | none, some _, _ => .error (.staticError s!"{name} expects 1 operand")
    | none, none, _ =>
      if isCmp then
        match fcmpPredOfMetadata? (metas.headD ""), data with
        | some pred, [a, b] => evalFCmpExec cfg fmf pred a b o
        | _, _ => .error (.staticError s!"{name}: bad predicate or operands")
      else
        match evalPureIntrinsicExec? cfg ("llvm." ++ op ++ suffix) retTy fmf data o with
        | some r => r
        | none => .error (.staticError s!"Unsupported constrained intrinsic {name}")

end LeanNanoLlvm.Semantics
