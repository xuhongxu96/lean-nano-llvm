namespace LeanNanoLlvm

/-- Controls how deprecated `undef` values and uninitialized memory are handled. -/
inductive UndefMode : Type where
  /-- `undef` is disallowed (modern LLVM direction); uninitialized memory/padding is `poison`. -/
  | disabled
  /-- `undef` draws nondeterministically from the execution oracle (legacy LLVM semantics). -/
  | nondet
  /-- `undef` deterministically evaluates to zero (matches `llubi --undef-behavior=zero`). -/
  | zero
deriving Repr, DecidableEq, Inhabited

/-- Controls how `freeze` resolves `poison` values. -/
inductive FreezeMode : Type where
  /-- `freeze poison` draws an arbitrary fixed value from the execution oracle (faithful LLVM). -/
  | nondet
  /-- `freeze poison` deterministically returns zero (matches `llubi --deterministic`). -/
  | zero
deriving Repr, DecidableEq, Inhabited

/-- Controls NaN propagation behavior (mirrors `llubi::NaNPropagationBehavior`). -/
inductive NaNPropagationMode : Type where
  /-- Canonical quiet NaN with zero payload. -/
  | preferred
  /-- Quiet bit set; payload propagated from an input NaN if present. -/
  | quieting
  /-- Payload and quiet bit copied unchanged from an input NaN if present. -/
  | unchanged
  /-- Nondeterministically pick among valid IEEE-754 / LLVM NaN propagation results via oracle. -/
  | nondet
  /-- SPARC target-specific preferred NaN (all-ones significand payload). -/
  | sparcPreferred
  /-- WebAssembly target-specific NaN (canonical qNaN if all inputs canonical, else any qNaN). -/
  | wasm
deriving Repr, DecidableEq, Inhabited

/-- Denormal flushing behavior for FP inputs/outputs (mirrors `llvm::DenormalMode`). -/
inductive DenormalModeKind : Type where
  | ieee
  | preserveSign
  | positiveZero
deriving Repr, DecidableEq, Inhabited

structure DenormalMode : Type where
  input  : DenormalModeKind := .ieee
  output : DenormalModeKind := .ieee
deriving Repr, DecidableEq, Inhabited

/-- IEEE-754 rounding modes. -/
inductive RoundingMode : Type where
  | RNE  -- roundTiesToEven (default)
  | RNA  -- roundTiesToAway
  | RTP  -- roundTowardPositive (+∞)
  | RTN  -- roundTowardNegative (-∞)
  | RTZ  -- roundTowardZero
deriving Repr, DecidableEq, Inhabited

/-- Execution errors, cleanly separating LLVM Immediate UB from static/resource errors. -/
inductive ExecError : Type where
  /-- Genuine LLVM Immediate Undefined Behavior (can be refined by any behavior). -/
  | immediateUB (msg : String)
  /-- Malformed IR, type/width error, uninstantiated symbolic width, or disabled `undef`. -/
  | staticError (msg : String)
  /-- Execution step budget exceeded (non-termination / fuel exhaustion; not UB). -/
  | outOfFuel
  /-- Memory allocation budget exceeded. -/
  | outOfMemory
  /-- Call stack depth limit exceeded. -/
  | stackOverflow
deriving Repr, DecidableEq

instance : ToString ExecError where
  toString
    | .immediateUB msg => s!"Immediate UB: {msg}"
    | .staticError msg => s!"Static error: {msg}"
    | .outOfFuel => "Execution step limit exceeded"
    | .outOfMemory => "Memory limit exceeded"
    | .stackOverflow => "Maximum call stack depth exceeded"

def ExecError.isImmediateUB : ExecError → Bool
  | .immediateUB _ => true
  | _ => false

instance {ε α : Type} [DecidableEq ε] [DecidableEq α] : DecidableEq (Except ε α)
  | .ok a, .ok b =>
    if h : a = b then isTrue (by rw [h]) else isFalse (by intro heq; cases heq; exact h rfl)
  | .error e1, .error e2 =>
    if h : e1 = e2 then isTrue (by rw [h]) else isFalse (by intro heq; cases heq; exact h rfl)
  | .ok _, .error _ => isFalse (by intro h; cases h)
  | .error _, .ok _ => isFalse (by intro h; cases h)

/-- Top-level semantic configuration for interpreting and proving refinement of LLVM IR. -/
structure SemanticsConfig : Type where
  /-- Toggle for deprecated `undef` support (default: disabled). -/
  undefMode     : UndefMode := .disabled
  /-- How `freeze poison` picks a concrete value. -/
  freezeMode    : FreezeMode := .nondet
  /-- How floating-point NaNs propagate. -/
  nanMode       : NaNPropagationMode := .preferred
  /-- Active floating-point rounding mode. -/
  roundingMode  : RoundingMode := .RNE
  /-- Active denormal mode for FP operations. -/
  denormalMode  : DenormalMode := {}
  /-- Override of `denormalMode` for 32-bit `float` (`denormal_fpenv(float: ...)`). -/
  denormalModeF32 : Option DenormalMode := none
  /-- The `vscale_range` of the function being executed (set per frame; see `frameDenormalCfg`). -/
  vscaleRange? : Option (Nat × Nat) := none
  /-- Step budget for multi-block loops and recursive calls (0 = default bounded). -/
  maxSteps      : Nat := 10000
  /-- Maximum call stack depth. -/
  maxStackDepth : Nat := 256
  /-- Maximum allocated bytes across all live objects. -/
  maxMem        : Nat := 1 <<< 28
  /-- The machine's `vscale`: a scalable vector `<vscale x N x T>` has `N * vscale` lanes (functions
  run instantiated to it, `Definition.atVScale`) and `llvm.vscale` returns it (default 4, as in
  `llubi`). -/
  vscale        : Nat := 4
  /-- Whether `llvm.fmuladd` fuses multiply-add (like `fma`) or rounds separately; with
  `fmulAddChoice` only the outcome tried first. -/
  fuseFMulAdd   : Bool := true
  /-- Whether a call to a function the module only declares is executed: it emits an
  `externalCall` event and returns what the external environment (`ExtEnv`) gives. Off (the
  default, and `llubi`'s behaviour): such a call is outside what we execute (a static error). -/
  extCalls      : Bool := false
  /-- Whether uninitialized memory (fresh allocations, globals without an initializer) and the
  padding a store of an aggregate writes read as `poison` even when `undef` is enabled. Off (the
  default, and `llubi`'s behaviour): they are `undef` bytes when `undef` is enabled and `poison`
  otherwise. On: Alive2's model, where `undef` values exist but memory is never `undef`. -/
  uninitPoison  : Bool := false
  /-- Whether the memory a `dead_on_return` argument of an external call points to is dead after
  the call: the object's bytes are `poison` afterwards (LangRef). Off (the default, and `llubi`'s
  behaviour): the attribute has no effect. -/
  deadOnReturn  : Bool := false
  /-- Whether `nocapture` / `captures(none)` on an external call's pointer argument is honoured:
  the environment sees no address or provenance of it (the argument is `poison` in the event),
  only the bytes of its object around the pointer (`Seen.views`), and may write through it
  (`ExtEnv.argWrites`); a call that writes no memory (`memory(argmem: read)`, `readonly`) has no
  writes. Off (the default, and `llubi`'s behaviour): the attribute and memory effects have no
  effect. -/
  capturesNone  : Bool := false
  /-- Whether a `reassoc` `llvm.vector.reduce.fadd`/`fmul` may combine its operands in any order
  (LangRef). Off (`llubi`'s behaviour): always sequentially, one of the allowed orders. -/
  reassocReduce : Bool := true
  /-- Whether `llvm.fmuladd` may be fused or not wherever the two differ (LangRef leaves it to the
  code generator). Off (`llubi`'s behaviour): `fuseFMulAdd` says which. -/
  fmulAddChoice : Bool := true
  /-- Reproduce `llubi` where its own test suite fixes a result that LangRef contradicts
  (`difftest/BUGS.md`, O4): `llvm.vp.merge` with a pivot past the vector length is poison, and the
  column offsets of `llvm.matrix.column.major.store` must not wrap. Only the `llubi` frontend sets
  this. -/
  llubiQuirks   : Bool := false
deriving Repr, DecidableEq

namespace SemanticsConfig

/-- Modern LLVM mode: `undef` disabled (uninit memory is `poison`), nondeterministic `freeze`. -/
def modern : SemanticsConfig := {}

/-- Full legacy-compatible mode with nondeterministic `undef` enabled. -/
def withUndef : SemanticsConfig := { undefMode := .nondet }

/-- The refinement campaign's semantics (Alive2's model): `undef` is a nondeterministic value,
uninitialized memory and padding are `poison` (`uninitPoison`), and calls to declared-only
functions go to the external environment. On programs with neither `undef` nor such calls it
coincides with `modern`. (`withUndef` is `llubi`'s model of `undef`: there uninitialized memory
is `undef` too.) -/
def alive2 : SemanticsConfig :=
  { undefMode := .nondet, extCalls := true, uninitPoison := true, deadOnReturn := true,
    capturesNone := true }

/-- Deterministic execution mode (matches `llubi --deterministic`). -/
def deterministic : SemanticsConfig :=
  { undefMode := .zero, freezeMode := .zero, nanMode := .preferred }

/-- Legacy compatibility preset matching earlier `lean-nano-llvm` tests (`undef` enabled, `freeze poison = 0`). -/
def legacyCompat : SemanticsConfig :=
  { undefMode := .nondet, freezeMode := .zero, nanMode := .preferred }

instance : Inhabited SemanticsConfig := ⟨.modern⟩

@[simp]
def allowUndef (cfg : SemanticsConfig) : Bool :=
  cfg.undefMode != .disabled

end SemanticsConfig

end LeanNanoLlvm
