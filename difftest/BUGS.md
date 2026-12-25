# Bugs Found by Differential Testing

Every entry below was confirmed by hand against the pinned oracle and LLVM LangRef (`llvm-project` `a58c4ab`, `llvm/docs/LangRef.md`).

- **`.ll` reproducers** live in `Tests/ll/` and run in CI via `scripts/run_ll_tests.sh`. `; EXPECT_*` checks `lean-nano-llvm run`, and `; LLUBI-*` (from `scripts/gen_llubi_expect.sh`) checks `llubi --verbose` byte for byte.
- **Refinement & tactic reproducers** live in `Tests/Refinement/Disprove*.lean` (`DisproveCore`, `DisproveAlloca`, `DisproveChoices`, `DisproveExtCalls`), `Tests/alive2_issues/`, and `Tests/Tactic/`.
- **Triage mapping** lives in `dt/triage_rules.py` (`triage_bugs` in `dt report`).

## Status Summary

| Category | Total | Current Status |
|---|---|---|
| Semantic bugs (`B1`–`B38`) | 38 | **38 / 38 Fixed** |
| Output-only differences (`P1`–`P16`) | 16 | **16 / 16 Fixed** |
| Tactic bugs (`T1`–`T10`) | 10 | **10 / 10 Fixed** |
| Harness bugs (`H1`–`H10`) | 10 | **10 / 10 Fixed** |
| Oracle bugs (`O1`–`O4`) | 4 | 3 upstream `llubi` bugs or divergences (`O1`, `O2`, `O4`); 1 `APFloat` artefact (`O3`) |
| Alive2 limitations (`A1`–`A5`) | 5 | 3 Alive2 limits/issues (`A1`–`A3`); 2 modelling/precision differences (`A4`, `A5`) |
| Modelling limitations (`M2`–`M12`) | 11 | 3 handled via `.alive2` config switches (`M5`, `M8`, `M9`); 5 open by design or matching `llubi` (`M2`–`M4`, `M6`, `M7`); 1 open, to fix (`M10`); 2 open (`M11`, `M12`) |

- **All known `B`, `P`, `T`, and `H` bugs are fixed.** For `B1`–`B19` every reproducer was first added as an `XFAIL` test on the unfixed code and now passes in CI.
- **Initial batch fixes:** `B1`–`B9` and `T1` (`451acab`), `P7`–`P9` and `P11`–`P12` (`67a4ec4`), `P1`–`P6` and `P10` (`7a7bd12`), and follow-up instances plus `P13` (`ffab241`).
- **Post-campaign tactic hardening:** fixed a `condBr` context bug (`c9212ea`) and a `stepByExec` panic (`314f23d`), and reached 100.0% raw branch coverage across all 5 core tactic modules (`99ebce7`).
- **Baseline run:** `results-run1-d3ba2af/` ran on the unfixed code and discovered the initial bugs.

ID prefixes: `B` semantic bug, `P` `llubi` output difference only, `T` tactic bug, `H` harness bug, `O` oracle bug, `A` Alive2 limitation, `M` modelling limitation.

## Semantic bugs (B)

| Id | Status | Bug | LangRef | Reproducers |
|---|---|---|---|---|
| B1 | **Fixed** `451acab`, `ffab241` | `noundef` is checked before the poison-generating attributes (`range`, `nofpclass`, `nonnull`, `align`) of the same parameter or return value are applied; call-site and callee parameter attributes are applied in two separate passes. A value made poison by `range` therefore escapes `noundef`, where LangRef (and llubi's `handleAttributes`) makes it immediate UB. Also affects refinement: our `llvm_disprove` kernel-checks a refutation of Alive2 test pair `ef0c2671893037dc`, which Alive2 proves correct. | Parameter Attributes: `noundef`, `range` | `param_noundef_after_range.ll`, `callsite_noundef_callee_range.ll`, `ret_noundef_after_range.ll` |
| B2 | **Fixed** `451acab` | An unlabeled entry block is named `entry` instead of taking the next unnamed slot number (`%0`, or `%N` after unnamed parameters), so `phi [v, %0]` finds no incoming value. | Functions | `phi_unnamed_entry_block.ll`, `phi_unnamed_entry_block_after_arg.ll` |
| B3 | **Fixed** `451acab`, `ffab241`, `d194017` | A call whose function type differs from the callee's signature (parameter types, count) stops with a static error instead of immediate UB; at calls to declarations the signature is not checked at all. | `call`: "If the function signature does not match the function type of the call, the behavior is undefined" | `call_signature_mismatch_arg_ub.ll`, `call_signature_mismatch_count_ub.ll` |
| B4 | **Fixed** `451acab`, `ffab241` | `denormal_fpenv` is ignored when it appears in an attribute group (`attributes #0 = { denormal_fpenv(...) }`, the form LLVM prints), and the `float:` override is applied to every type. With input mode `preservesign`/`positivezero` subnormal inputs must be treated as zero. | `denormal_fpenv` | `denormal_fpenv_attr_group.ll`, `denormal_fpenv_float_override.ll` |
| B5 | **Fixed** `451acab` | A signaling-NaN `float`/`half`/`bfloat` literal written in 64-bit hex is quieted (quiet bit set) when parsed. | Simple Constants (hex floating-point) | `snan_float_literal_double_hex.ll` |
| B6 | **Fixed** `451acab` | A datalayout pointer spec with flags (`pe1:64:64:64:32`) is read as the spec of address space 0. | Data Layout: `p[<flags>][<as>]` | `datalayout_pointer_flags.ll` |
| B7 | **Fixed** `451acab` | `!range` metadata with more than one range is ignored. | `range` metadata | `load_range_list_ub.ll` |
| B8 | **Fixed** `451acab`, `ffab241`, `0689f69` | Conversions into `ppc_fp128` (`fpext`, `sitofp`, `uitofp`) produce an encoding other than LLVM's double-double layout (our `ppc_fp128` arithmetic itself uses the right one). | Floating-Point Types | `ppc_fp128_fpext_layout.ll`, `ppc_fp128_sitofp_layout.ll` |
| B9 | **Fixed** `451acab` | A call to a module-defined `@malloc`/`@calloc` (and `operator new`) is replaced by the builtin allocator instead of executing the definition. | (a defined function is executed as defined) | `defined_allocator_is_called.ll` |
| B10 | **Fixed** `0689f69` | `x86_fp80` (the x87 extended format, not an IEEE interchange format) was 79 bits wide in memory and for `bitcast`, without its explicit integer bit: stores and loads of its bits were wrong and `bitcast` from/to `i80` was rejected. Non-canonical x87 encodings are now decoded as `APFloat` does (unnormals and pseudo-infinities/NaNs are NaN, pseudo-denormals have exponent 1). | Data Layout, Floating-Point Types | `x86_fp80_memory_layout.ll`, `x86_fp80_bitcast.ll`, `x86_fp80_noncanonical_encodings.ll` |
| B11 | **Fixed** `5748e4a` | An `llvm.assume` operand bundle on a pointer other than the modelled ones (`separate_storage`) ignored a poison pointer, which llubi reports as immediate UB ("Assume on poison pointer."). | `llvm.assume` operand bundles | `llubi_assume_separate_storage_poison.ll` |
| B12 | **Fixed** `3202d4b` | `llvm.fabs` and `llvm.copysign` on `ppc_fp128` treated the double pair as one IEEE binary128 value (sign = the low double's sign bit, only that bit changed). A double-double's sign is its high double's, and a sign change negates both doubles (`DoubleAPFloat::changeSign`), so `fabs(-1 + 2^-1074)` was `(1, 2^-1074)`, value `1 + 2^-1074`, instead of `1 - 2^-1074`. From case `6357d1590901c055`. | `llvm.fabs`, `llvm.copysign` | `llubi_ppc_fp128_sign_ops.ll` |
| B13 | **Fixed** `a59737f` | Allocation could fail with out of memory when it need not, so a source program that allocates could always abort, and an aborting source refines every target. The relational `alloca` places an object at any valid address and moves the bump pointer `nextAddr` past it; `alloca_oom` then tested that bump pointer, not whether free space was left. Placing the first of two `alloca`s just below `2^64` made the second fail (kernel-checked). `operator new` could fail unconditionally, and the executable allocator (also used by `Step` for `byval` copies) failed when the bump pointer ran out. Allocation now fails only when the memory budget is exhausted, the size is too large (`new`), or no valid placement exists (`MemoryState.PlacementOk`); the executable allocator falls back to a complete first-fit search (`findPlacement?`, completeness `findPlacement?_none`). Found while designing universal certification of allocating sources. | `alloca`; (refinement: a source that cannot run out of memory must not be allowed to) | `Tests/Semantics/Memory.lean` (`topPlaced_*`) |
| B14 | **Fixed** `c6f0eb0` | `llvm.canonicalize` ignored the function's denormal mode: a denormal input was returned unchanged under `denormal_fpenv(preservesign)` or `(positivezero)`. LangRef makes `canonicalize` flush denormals as the mode says (deterministically, unlike other operations); Alive2 agrees. Found as 14 Alive2-correct `opt` pairs our search refuted, e.g. `0275a01b0e7903f6` (`canonicalize(-denormal)` folded to `-0.0` under `positivezero\|preservesign`). Not supported by the pinned llubi. | `llvm.canonicalize`, `denormal_fpenv` | `canonicalize_denormal_mode.ll` |
| B15 | **Fixed** `c6f0eb0` | The `vscale_range(min, max)` function attribute was not parsed: `llvm.vscale` returned the machine's vscale even outside the range, so folding `llvm.vscale` to the range's value was refuted (`3d9712f1b70b3ef1`, `vscale_range(2,2)`). The attribute is an assumption: executing the function on a machine whose vscale is outside it is UB, observed where `llvm.vscale` is read. The pinned llubi ignores the attribute. | Function Attributes: `vscale_range` | `vscale_range_ub.ll`, `vscale_range_ok.ll` |
| B16 | **Fixed** `c6f0eb0` | Returning from a `noreturn` function was UB only when returning to a caller; from the function a run starts in (the function under test of a refinement) it halted normally. Alive2 test `4481e8dd0f7f28ee` (`ret void` in a `noreturn` `@src` refined by `unreachable`) was refuted. The pinned llubi does not model `noreturn`. | Function Attributes: `noreturn` | `noreturn_top_return_ub.ll` |
| B17 | **Fixed** `d40b309` | An external call could not observe memory: the environment's results depended only on the calls' names and arguments, so passing a pointer to different contents (e.g. a `byval` copy of 1 instead of 2) was a refinement, the unsoundness of Alive2 issue #1295. An external call now observes the objects its pointer arguments point into and those earlier calls could reach (`MachineState.extSeen`); the event carries their contents (`TraceEvent.externalCall … seen`) and refinement compares them. | Memory effects of external calls | `Tests/alive2_issues/DisproveValues.lean` (`alive2_1295`) |
| B18 | **Fixed** `4e31c69` | Introduced with M8 (`9e9f79f`) and fixed before any campaign run used it: the parser mapped every attribute it skips (`nocapture`, `signext`, `writeonly`, `captures(...)`, ...) to `dead_on_return`, so under the `alive2` preset a `nocapture` argument's memory became `poison` after an external call. Only `dead_on_return` parses to `ValueAttr.deadOnReturn` now. | Parameter Attributes | `Tests/AST.lean` (`ValueAttrParsing`) |
| B19 | **Fixed** `ab41a8a` | The refinement relation quantified over caller memories and arguments that hold pointers to *future* allocations (provenance at or above the memory's `nextAllocId`): the callee's next `alloca` takes that id, so a source with an extra unused `alloca` (Alive2 issue #556) could make the new object visible to an external call through the caller's pointer, and was refuted. `Definition.IsRefinedByIn` now assumes `MemoryState.noFutureIdsB initMem args`; `llvm_disprove` raises a witness memory's `nextAllocId` above the ids it names (`MemoryState.coverIds`: such pointers are to dead objects). | Pointer Aliasing Rules (provenance) | `Tests/alive2_issues/RefinePointers.lean` (`alive2_556`) |
| B20 | **Fixed** | `llvm.ptrmask` with a mask narrower than the pointer cleared the address bits above the index width. | `llvm.ptrmask` | `ptrmask_narrow_mask_keeps_high_bits.ll` |
| B21 | **Fixed** | A `getelementptr nuw`/`nusw` whose element size does not fit the index type multiplied the truncated size, so an overflowing offset was not poison. | `getelementptr` | `gep_nuw_stride_overflow_index_width.ll` |
| B22 | **Fixed** | A `getelementptr inbounds` with a non-zero index into a zero-sized type skipped the check that the base is in bounds. | `getelementptr` | `gep_inbounds_zero_offset_checked.ll` |
| B23 | **Fixed** | `llvm.vector.insert`/`extract` of a scalable subvector did not scale the index by `vscale`. | `llvm.vector.insert`, `llvm.vector.extract` | `vector_insert_scalable_index_scaled.ll`, `vector_extract_scalable_index_scaled.ll` |
| B24 | **Fixed** | `llvm.vp.merge` returned poison for a pivot past the vector length, treating it as an explicit vector length. | `llvm.vp.merge` | `vp_merge_pivot_past_length.ll` |
| B25 | **Fixed** | `llvm.experimental.vp.strided.{load,store}` did not compute lane addresses in the index type. | `llvm.experimental.vp.strided.load` | `vp_strided_load_stride_wraps_index_width.ll`, `vp_strided_store_stride_wraps_index_width.ll` |
| B26 | **Fixed** | `llvm.matrix.column.major.store` did not compute column addresses in the index type. | `llvm.matrix.column.major.store` | `matrix_store_stride_wraps_index_width.ll` |
| B27 | **Fixed** | `llvm.experimental.vector.histogram.*` kept lanes apart that reach one address through pointers of different provenance, so an update was lost. | `llvm.experimental.vector.histogram` | `histogram_equal_addresses_grouped.ll` |
| B28 | **Fixed** | `llvm.experimental.get.vector.length` could return more in a later iteration of a loop than in an earlier one. | `llvm.experimental.get.vector.length` | `get_vector_length_nonincreasing.ll` |
| B29 | **Fixed** | `llvm.experimental.cttz.elts` was poison only when the *count* did not fit the result type; the number of elements decides. | `llvm.experimental.cttz.elts` | `cttz_elts_narrow_result_poison.ll` |
| B30 | **Fixed** | `llvm.is.constant` could be false for a literal constant. | `llvm.is.constant` | `is_constant_literal.ll` |
| B31 | **Fixed** | `llvm.objectsize` of a known `null` returned an arbitrary size. | `llvm.objectsize` | `objectsize_null_zero.ll` |
| B32 | **Fixed** | `llvm.is.fpclass` and `nofpclass` classified a `ppc_fp128` as if its 128 bits were an IEEE binary128. | `llvm.is.fpclass`, `nofpclass` | `ppcf128_is_fpclass_normal.ll`, `ppcf128_nofpclass_poison.ll` |
| B33 | **Fixed** | A `noreturn` call to an intrinsic or library function returned normally. | Function Attributes: `noreturn` | `noreturn_intrinsic_returns_ub.ll`, `noreturn_malloc_callsite_ub.ll`, `noreturn_malloc_declaration_ub.ll` |
| B34 | **Fixed** | A literal `undef` as a branch condition, or passed or returned as `noundef`, was replaced by an arbitrary value instead of being immediate UB (see M11 for what remains). | Undefined Values; `noundef` | `undef_branch_ub.ll`, `undef_noundef_argument_ub.ll` |
| B35 | **Fixed** | `llvm.vector.reduce.{fadd,fmul}` with `reassoc` was always sequential. A target that keeps only that order was accepted, and a source had fewer results than LangRef gives it. | `llvm.vector.reduce.fadd` | `reduce_fadd_reassoc_any_order.ll` |
| B36 | **Fixed** | `llvm.fmuladd` was always fused, where LangRef leaves fusing open; both results are possible now (`SemanticsConfig.fmulAddChoice`; `--fuse-fmuladd` and the llubi mode fix the choice). Found in the sweep after B35. | `llvm.fmuladd` | `fmuladd_fused_or_not.ll` |
| B37 | **Fixed** | `ppc_fp128` was also treated as binary128 by rounding, `minnum` and its relatives, FP min/max reductions, `frexp`, `ldexp`, `fpto{s,u}i.sat`, and by `nnan`/`ninf` on `select`, `phi` and `fcmp`. Found in the sweep after B32. | Floating-Point Types | `ppc_fp128_ceil_low_double.ll`, `ppc_fp128_minnum_nan.ll` |
| B38 | **Fixed** | `ppc_fp128`: `nnan`/`ninf` on a call that returns one had no effect; a signaling NaN lost its signaling bit in `minnum`/`maxnum` and their reductions; `llvm.modf` of `-0.0` had fraction `+0.0`. Found by `difftest/bin/langref` itself. | Fast-Math Flags; `llvm.minnum`; `llvm.modf` | `ppc_fp128_call_nnan_poison.ll` |

Follow-up instances (same ids): **B1** a declared callee's parameter attributes also apply to
the arguments (`decl_param_noundef_ub.ll`); **B3** a call without an explicit type has the
non-variadic type of its arguments, so calling a variadic function that way is UB
(`call_signature_mismatch_vararg_ub.ll`; the IR parser now records each call's function type,
`CallSiteInfo.fnTy?`; its first version compared named struct types unresolved, a regression
found by campaign run 2 and fixed with `call_named_struct_type.ll`; the affected run-2 cases are
re-run; `invoke`/`callbr` recorded no type, and the `[llvm| ...]` syntax neither, so their
signatures were not checked: both now record it, and the syntax accepts the explicit form
`call i32 (ptr, ...) @f(...)`, `Tests/Semantics/Traces.lean`); **B4** conversions (`fpext`, `fptrunc`) used the module's configuration
instead of the function's denormal mode (`denormal_fpenv_fpext.ll`); **B8** an exact conversion
leaves a zero low double with the sign of the high double (`ppc_fp128_sitofp_negative.ll`), for
integer conversions only (`llubi_ppc_fp128_zero_low_sign.ll`); decimal and special `ppc_fp128`
literals were IEEE binary128 encodings instead of double-doubles, and `fdiv`/`frem` did not
compute in APFloat's 106-bit legacy format (`llubi_ppc_fp128_div_rem.ll`).

**B10** follow-up: `x86_fp80` values are now represented by their x87 encoding, explicit integer
bit included (`FloatFormat.explicitInt`; the IEEE library classifies x87 encodings as `APFloat`
does). A NaN's integer bit used to be lost (a 79-bit format has no room for it) where `APFloat`
keeps it through `bitcast`, NaN propagation, `fneg`/`fabs`/`copysign`, `select`, `freeze` and
memory; an unnormal read from bits is a NaN with the maximal exponent and a pseudo-denormal has
exponent 1, as `bitcastToAPInt` writes them back (`IEEEFloat.readEncoding`); `undef`/`freeze`
values are drawn over all 80 bits, as llubi draws them (`llubi_x86_fp80_explicit_int_bit.ll`).
Randomized check against llubi (450 runs over every encoding class, 3 seeds): 2,477 -> 3
differing lines, all O3. Corpus cases with `x86_fp80`: 1,097 -> 1,197 of 1,268 runs agree; the
rest are O3 and llubi's unsupported `llvm.canonicalize` and libcalls.

Coverage: `f0x<hex>` floating-point literals (the bit pattern of the type; LLVM's current
printer form) were rejected by our parser, so 3,859 corpus cases were unsupported; they now
parse (`llubi_f0x_literals.ll`), and 7,596 of their 7,718 llubi runs agree.

B8 follow-up: `ppc_fp128` division is computed in LLVM's legacy 106-bit format, whose normal range
ends at 2^-969 (`minExponent = -1022 + 53`); a quotient below 2^-968 is rounded to a multiple of
2^-1074 (`ppcLegacyDiv`; our 11-bit-exponent stand-in rounded it more finely), and llubi's decimal
rendering of such a value round-trips through that format too (`ppcDecimal?`). Randomized check
against llubi: 1,400 `fdiv`/`frem` over the whole exponent range, 0 differences (38 before).

## Output-only differences (P)

Same execution, different text in our llubi-compatible `--verbose` output. Each has a
normalizer in `triage_rules.NORMALIZERS` and a `Tests/ll/llubi_*.ll` reproducer.

| Id | Status | Difference |
|---|---|---|
| P1 | **Fixed** `7a7bd12`, `ffab241`, `d194017` | Metadata nodes numbered differently. llubi prints the IR parser's `MDNode` creation order (a forward reference to a numbered node creates a temporary node that takes a number; inline nodes are uniqued), which we now replay. Reproducer: `llubi_md_slot_*.ll`. |
| P2 | **Fixed** `7a7bd12`, `ffab241`, `d194017` | Attribute groups numbered differently: a declaration without attributes followed by `define` read the keyword as an attribute, adding a spurious attribute set. Reproducer: `llubi_attr_group_*.ll`. |
| P3 | **Fixed** `7a7bd12` | `switch` printed without its metadata attachments. Reproducer: `llubi_switch_metadata.ll`. |
| P4 | **Fixed** `7a7bd12` | `alloca ..., addrspace(N)` printed as `addrspace ( N)`. Reproducer: `llubi_alloca_addrspace_spacing.ll`. |
| P5 | **Fixed** `7a7bd12` | Escapes in quoted names kept verbatim by the parser and re-escaped (`@"\01LC"` printed `@"\5C01LC"`). Reproducer: `llubi_quoted_name_escape.ll`. |
| P6 | **Fixed** `7a7bd12` | `captures(...)` printed without its components. Reproducer: `llubi_captures_components.ll`. |
| P7 | **Fixed** `67a4ec4` | Signed-division-overflow UB message omits `LHS: a, RHS: b`. Reproducer: `llubi_srem_overflow_operands.ll`. |
| P8 | **Fixed** `67a4ec4` | Mismatched-signature UB message ends with an extra `.`. Reproducer: `llubi_signature_mismatch_message.ll`. |
| P9 | **Fixed** `67a4ec4` | llubi prints `Object base:` of memory-intrinsic out-of-bounds reports in lowercase hex. Reproducer: `llubi_oob_object_base_hex_case.ll`. |
| P10 | **Fixed** `7a7bd12` | Immediate UB at the same instruction, reported with a different reason (e.g. llubi checks library-call arguments for poison before reading C-string arguments). Reproducer: `llubi_libcall_poison_argument_reason.ll`. |
| P11 | **Fixed** `67a4ec4` | `dereferenceable` assume-bundle size printed unsigned (llubi: signed). Reproducer: `llubi_assume_dereferenceable_signed_size.ll`. |
| P12 | **Fixed** `67a4ec4` | Alloca-size UB messages end with an extra `.`. Reproducer: `llubi_alloca_size_message.ll`. |
| P13 | **Fixed** `ffab241` | Variadic arguments are not printed on function entry (llubi: `vaarg[i] = <value>`), and a call's function type was printed from the callee instead of the call. Reproducer: `llubi_call_type_b3va*.ll`. |
| P14 | **Fixed** `0689f69`, `6abedf7` | A direct call whose type differs from the callee's takes the callee's address (LLVM calls through it as a pointer) and llubi allocates a function object for it, which shifts later stack addresses. A personality function (`personality ptr @f`) is such a constant use too (`Declaration.personality?`). Reproducer: `llubi_personality_function_object.ll`. |
| P15 | **Fixed** `462c902` | A load that violated both `!noundef` and `!dereferenceable` reported the `!dereferenceable` violation; llubi checks undefined bits, then the poison-generating metadata, then `!noundef`, then `!dereferenceable` (`Semantics.loadValueChecks`). Reproducer: `llubi_load_metadata_order.ll`. |
| P16 | **Fixed** `5748e4a` | A `blockaddress` pointer printed its object's internal name instead of the block label (`[L1]`); a pointer to an unnamed global printed `[@0]` instead of `[@]`; a store to a function object was reported as a write to constant memory instead of an out-of-bounds access (function objects are not constant in llubi). Reproducer: `llubi_blockaddress_label.ll`, `llubi_unnamed_global.ll`, `llubi_store_to_function.ll`. |

Follow-ups: **P1** specialized nodes (`!DIFile(...)`) are MDNodes too; metadata nodes are keyed by all their tokens (nodes differing only in float operands were
uniqued into one); **P2** a function's trailing `align N` is its alignment, not an attribute;
intrinsic declarations carry LLVM's implicit attribute sets, for all 17,094 intrinsics of the pinned
LLVM (`Intrinsic::getFnAttributes`, dumped by `difftest/tools/gen_intrinsic_attrs.py`), found by
base name as `Intrinsic::lookupIntrinsicID` does (the first table covered only the corpus's
intrinsics and guessed others from a neighbour with the same prefix).

## Tactic bugs (T)

| Id | Status | Bug |
|---|---|---|
| T1 | **Fixed** `451acab` | `llvm_disprove`'s witness search evaluates loops in Lean's interpreter without a recursion bound; on a large trip count Lean aborts the whole process ("deep recursion was detected at 'interpreter'", uncaught, exit 134) despite the search's 2000 ms budget. Example: pair `32746c0f44bea3e7`. `Tests/Refinement/DisproveCore.lean`. |
| T2 | **Fixed** `e45ce8d` | `llvm_disprove`'s search was bounded by wall-clock time (2000 ms), so whether a witness was found depended on the machine's load: the result was not reproducible. It is now bounded by heartbeats (Lean's allocation counter, the unit of `maxHeartbeats`; default 20,000 ×1000, `(heartbeats := N)`), identical across runs and loads; `(timeout := ms)` remains as an optional safety net. Calibration: every witness found in run 2 cost under 40 ×1000 heartbeats; 2 s of the old search cost 2,000–43,000. `Tests/Refinement/DisproveCore.lean`. |
| T3 | **Fixed** `e45ce8d` | `llvm_disprove` found a valid witness but could not certify it ("could not close refutation goal", 12,921 obligations in run 2): its certifier stepped both programs with deterministic-step lemmas for a fixed set of instructions. Now both sides are certified by execution. The target: any interpreter run is one of its behaviours (`runSteps_sound`). The source, whose behaviours must all be known: `Step.det_of_exec` (`Semantics/Determinism*.lean`) proves that on a *choice-free* step (operands without `undef` or conversion constants, no allocation, no `freeze` of poison, fast-math-free phis, no `indirectbr`; checked by `Config.nextChoiceFree`) whose interpreter result does not depend on the oracle (kernel-checked with the oracle a free variable), the relational semantics has exactly the interpreter's successor, up to error messages; a kernel-checked run (`DetRun`, `Config.IsRefinedBy.not_of_detRun_left`) then stands for all of the source's behaviours, for every instruction. Sample of 60 such obligations: 0 → 58 certified; the 2 left have sources that allocate (`alloca`/`malloc` addresses are a choice; see the README's limits). Example: pair `0076a63f65e69b99`. `Tests/Refinement/DisproveCore.lean`. |
| T4 | **Fixed** `5f3039e` | `llvm_refine` did not evaluate attributes of parameters: a single attribute (`noundef`, `range`) is applied by `applySingleAttrPure`, which the symbolic executor never reduced, so even `add %x, 0 ⊒ %x` failed with `noundef` on `%x`. It now has equations for scalar integers (`noundef` passes a value and is UB on poison; `range` keeps a value in range and is poison outside, a `PoisonOr` `if` the executor splits on), applied at entry and after splitting an argument or a range condition (`simpValueAttrs`, only when the goal mentions an attribute). Of 18 run-2 `prove` failures with such parameters that Alive2 proves, 3 now prove; 80 sampled previously proved obligations still prove. `Tests/Refinement/DisproveCore.lean`. |
| T5 | **Fixed** `b84d2a2` | `llvm_disprove`'s certificates were checked by the kernel asynchronously (`mkAuxLemma` under Lean's asynchronous elaboration): a rejected certificate was only logged and its theorem added as an axiom, so the tactic "succeeded" instead of falling back to another proof. The obligation itself still failed (the error is reported, and the axiom check would refuse it), so no result was affected. Certificates are now checked synchronously. Found with the negative test of T6 (`Tests/Refinement/DisproveAlloca.lean`). |
| T6 | **Fixed** `b84d2a2` | `llvm_disprove` could not certify a counterexample whose source allocates (`alloca`): the source may place each object at any valid address, so a refutation must cover every placement, and the certifier only knew the interpreter's run. It now proves that every run of the source, for every placement, is the interpreter's run with the objects moved (`Refinement/Refutation/Reloc.lean`, `RelocRun.reach`), as long as no step observes where they are: steps that do not look at a moved address are checked by kernel evaluation with the placement a free variable, and `alloca` (with or without a count), memory accesses, `getelementptr` and pointer comparisons that no placement changes (against null, within one object, and `eq`/`ne` across disjoint objects whenever no disjoint placement inside the address space can make the two addresses meet) by lemmas. Of the 387 run-2 counterexamples with an allocating source, 251 are now certified (none before). A source that observes an address (`ptrtoint`, comparing two objects) is left uncertified, rightly: other placements may behave like the target. `Tests/Refinement/DisproveAlloca.lean`. |
| T7 | **Fixed** `bc8430e` | Certificates through some definitions could not be checked: `nofpclass` and ten lane loops of the vector memory intrinsics (`llvm.masked.load`, gathers, VP accesses, ...) were defined by well-founded recursion, which the kernel cannot unfold, so kernel evaluation got stuck on them. They are structural now, and `Tests/Semantics/KernelEval.lean` fails if any definition of the semantics uses well-founded recursion. |
| T8 | **Fixed** `c6f0eb0` | The `[llvm-definition\| ...]` syntax read `0x<hex>` as an integer literal, where LLVM's text format (and our parser) reads a floating-point constant (a double's bits; hexadecimal integers are `u0x`/`s0x`). A float operand written so was a static error, which made the fcmp/denormal regression test pass for the wrong reason. `Tests/AST.lean`. |
| T9 | **Fixed** `2c7895a` | `llvm_disprove` could not certify a source whose steps take choices the oracle resolves (NaN payloads and signs, `nsz` zero signs, denormal flushing): `DetRun` needs a result independent of the oracle. Such a source now has every run checked at once (`Refinement/Refutation/OracleRun.lean`): on syntactically choice-free steps every relational step is an interpreter step under some oracle (`Step.exec_complete`), so every run is `runOs os` for an oracle sequence `os`, and the kernel decides the refutation for every `os` with `os` a free variable. Rejected (rightly) when a decision depends on a choice, e.g. `nofpclass(snan)` on a returned NaN whose payload is chosen. Not covered: `undef` operands and `freeze` of poison (full-width value choices). `Tests/Refinement/DisproveChoices.lean`. |
| T10 | **Fixed** `f840237` | The refinement relation (`Config.IsRefinedBy`) was insensitive to events in two ways. (1) A source that *can* abort was refined by every target, whatever it emitted before the abort, so a target that skips an external call the source makes before its UB was a "refinement"; LLVM and Alive2 keep such calls (an unknown function may not return). Seen in counterexamples whose source makes 3 calls before UB and the target 2. (2) Divergence had no events: two diverging runs were never compared, so a target looping forever with other calls than the source refined it. The relation now has CompCert-style behaviours: a target behaviour (abort after `t`, termination, silent divergence after `t` — `DivergesAfter` —, or an infinite event stream — `Reacts`, `Semantics/Behaviours.lean`) must be one of the source's up to refinement, or follow an abort of the source after a refinement of a prefix of its events (`Config.AbortsBefore`); refl, trans and the backward-simulation theorem are proved for it. `llvm_disprove` refutes a source that aborts after events (`not_of_relocRunE_aborts`). For event-free programs the relation is unchanged. `Tests/Refinement/DisproveExtCalls.lean` (M1). |

## Harness bugs (H)

Bugs in the campaign harness itself, found by the sanity checks and the triage; all fixed.

| Id | Status | Bug |
|---|---|---|
| H1 | **Fixed** `d3ba2af` | alive-tv checks every function pair of a file; the verdict was "correct" if any pair was (fixed: the section of the pair under test). Made our correct refutation of `34374bb544b3d783` look like a disagreement. |
| H2 | **Fixed** `d3ba2af` | Float counterexamples were emitted as `FloatType.*` instead of `AST.FloatType.*`, so every float witness failed to elaborate. |
| H3 | **Fixed** `d3ba2af` | Lean 4.28 prints `error(<code>):`; such errors were classified `error` instead of `failed`. |
| H4 | **Fixed** `d3ba2af` | The Alive2 sanity check read a test's expected verdict from `; ERROR:` lines only, misreading CHECK-based, unasserted and XFAIL tests. |
| H5 | **Fixed** `c6f0eb0` | Lean obligations ignored the module's `target datalayout` (always LLVM's default 64-bit layout), so a pair whose module sets 32-bit pointers was checked on another machine: 5 Alive2-correct `opt` pairs (`inttoptr i32`/`ptrtoint ... to i32` folds, e.g. `7129ecc1da7d0a5e`) were refuted. The relation now uses the source module's layout (`ll_env%`). |
| H6 | **Fixed** `c6f0eb0` | `ll_def%` took a function from the module without resolving its named types (`%pair = type {...}`), so `getelementptr`/`insertvalue` on them were static errors on both sides. |
| H7 | **Fixed** `c6f0eb0`, `3998f20`, `bc8430e` | Obligations dropped the module context: calls of other functions (declared or defined in the module) and globals were static errors, so such pairs were out of scope. A call of a declared-only function is now an external event (`SemanticsConfig.extCalls`, `ExtEnv`; the relation quantifies over the environment), the modules' declarations and definitions are the environment (`ll_env%`), a witness may give the calls' results (Alive2 reports them; `(calls := ...)`) and start in the module's memory with its globals (`(module := ll_mod% ...)`). |
| H8 | **Fixed** `5d988f6` | The function under test was renamed to `@f` in its module, which captured calls of a declared `@f` (case `04c21e0399ef3d40`, where the call became recursive). It is now `@__dt_fn`. A `poison` call result in Alive2's report also lost its type, so the witness's call returned zero instead. |
| H9 | **Fixed** `c977231` | A counterexample's initial contents of globals were dropped: an external global (no initializer) has any initial contents, and Alive2 reports the ones it picked in its memory state, but the witness always started in memory where they were uninitialized (poison), so both sides read poison. The witness now fills them (`(globals := ...)`, `MemoryState.fillGlobals`, from `oracle_alive2.parse_global_contents`). Case `02c5aaf97308945a`. |
| H10 | **Fixed** `8488ec9`, `9d58079` | Alive2 counterexamples were read value by value with regular expressions, so many could not be turned into a witness and the pair was `not-applicable` (about 72k of 245k Alive2-incorrect pairs in run 6): integers printed with both readings (`#xd4 (212, -44)`), parameter types followed by attributes (`i32 noundef`), unnamed parameters (`%#0`), vectors, arrays, structs, `null`, `fp128`, and functions without parameters (an empty example). Values are now read by type (`oracle_alive2.parse_type`/`parse_value`), against the parameter types of the source function as written in its module (Alive2 prints a struct with its padding as fields, `{ i8, i32 }` as `{i8, i24, i32}`, also in the signature; named types are resolved), and only an example with one value per parameter is a witness (`read_counterexample`). Pointers into objects and scalable vectors remain unread (M2, and pointer arguments). |

## Why the llubi comparison missed B20–B35

An outside reviewer reported B20–B35, after the campaign had reported every known bug fixed. For
each, this is what the pinned llubi does with the program (read from its source,
`llvm/lib/UBAwareInterpreter`), and the rule of `difftest/bin/langref` that now finds it.

* *shared*: llubi gives the same wrong or incomplete answer, so the runs matched.
* *absent*: llubi does not implement the intrinsic, so the cases were never compared.
* *unexercised*: llubi is right; no corpus program or mutant had the narrow index type, scalable
  index, format or attribute that shows the difference.

| Id | llubi | Rule |
|---|---|---|
| B20 | absent | `ptrmask` |
| B21 | shared | `gep_wrap` |
| B22 | shared | `gep_inbounds` |
| B23 | unexercised | `vector_insert`, `vector_extract` |
| B24 | shared | `vp_merge` |
| B25 | unexercised | `mem_strided` |
| B26 | differs (O4) | `mem_matrix_store` |
| B27 | unexercised | `mem_histogram` |
| B28 | shared | `get_vector_length` |
| B29 | unexercised | `cttz_elts` |
| B30 | absent | `is_constant` |
| B31 | absent | `objectsize` |
| B32 | unexercised | `fp_class`, `nofpclass` |
| B33 | unexercised | `noreturn` |
| B34 | shared | `undef_uses` |
| B35 | shared | `fp_reduce_arith` |
| B36 | fixed by an option | `fp_fma` |
| B37 | partly absent | `fp_round`, `fp_minmax`, `fp_reduce_minmax`, `fp_ldexp`, `fp_to_int_sat` |
| B38 | unexercised | `fast_math_poison`, `fp_reduce_minmax`, `fp_split` |

Three lessons are now part of the process (`README.md`, section 9). Agreement with llubi is not
evidence that LangRef is met. Datalayouts, address spaces, `vscale`, formats and attributes must be
varied deliberately, since LLVM's tests mostly use the defaults. A comparison of single runs cannot
show a missing nondeterministic outcome, so outcome *sets* have to be checked.

## Oracle bugs (O)

| Id | Status | Bug |
|---|---|---|
| O1 | llubi bug (not ours); attributed by triage | llubi aborts (assertion failures, e.g. "Cannot get layout of opaque structs") on modules the verifier accepts. |
| O2 | llubi bug (not ours); attributed by triage | llubi ignores a `getelementptr` index whose element type has size 0 (`{}`, `[0 x T]`), even a poison one, and returns the base pointer; LangRef ("Poison Values": most instructions return poison when an argument is poison, with a `getelementptr` example) makes the result poison, as ours is. From case `661f6eb3623f33b9`. |
| O3 | Not a bug | Not a bug, an `APFloat` artefact: converting an `x86_fp80` NaN to a narrower type keeps the x87 integer bit in a significand bit that `bitcastToAPInt` drops but `bitwiseIsEqual` sees, so llubi prints such a NaN as hex (`double 0x7FF8000000000000`) although its bits are those it prints as `NaN`. A `double` has no room for the hidden bit; triage normalizer `x87-nan-hidden-bit`. |
| O4 | llubi differs from LangRef (ours follows LangRef) | Where B21, B22, B24, B28, B34 and B35 are *shared*, llubi still behaves as we did: it truncates the element size in a `getelementptr`, skips the bounds check for a zero offset, makes `vp.merge` poison for a pivot past the length, draws each vector length independently, freezes a literal `undef`, and reduces in order. It also computes `matrix.column.major.store` columns with an `inbounds nuw` GEP, which LangRef does not say (B26). A campaign mismatch in one of these is attributed here after checking it against LangRef. The llubi mode (`SemanticsConfig.llubiQuirks`) reproduces the two results that LLVM's own llubi tests fix, `intr_vp_merge.ll` and `intr_matrix_column_major_store_ub.ll`, and keeps reductions sequential. |

## Alive2 limitations and candidate Alive2 issues (A)

Pairs Alive2 calls correct that `llvm_disprove` refutes with a kernel-checked certificate, after
B14-B16 and H5 (76 in the final run before the fixes, `dt triage`). Our certificates are checked
against LangRef semantics; these are Alive2's.

| Id | Status | Observation | Pairs |
|---|---|---|---|
| A1 | Alive2's (not ours) | Loops: Alive2 explores no loop iteration by default (`--src-unroll`/`--tgt-unroll` 0), so "correct" is a bounded verdict. Rerun with unrolling (8, then 64, then 300 iterations) Alive2 itself finds the counterexample for 46 of the 48 pairs; 2 time out in the solver. | 48 (all mutants of loop tests) |
| A2 | Alive2's (not ours) | Alive2 evaluates `llvm.vscale` as 2 in a function with `vscale_range(4,4)`, so `vscale >u 4` and `vscale >u 3` agree; on any machine the attribute allows they differ. Candidate Alive2 bug. | `0cf29fe57c23ac5d` |
| A3 | Alive2's (not ours) | Alive2 reports "Source function is always UB" for `ptrtoint(getelementptr inbounds (inttoptr i32 %x), %y)` under `p:32:32-p1:32:32-p2:16:16-p3:32:32:32:16`, so any target refines it; with `%x = %y = 0` the GEP is in bounds (offset 0) and nothing is UB (llubi executes the GEP without UB, then stops at `ptrtoint`, which it does not support). Candidate Alive2 issue with non-default layouts. | 4 (`0a1ab49819e3cbe6`, ...) |
| A4 | Not a bug (modelling difference) | Not a bug, a modelling difference: both Alive2 and we check one machine, with `vscale` 2 (Alive2) and 4 (ours, llubi's default); a transformation must hold for every vscale the function allows. | 2 (`0ef4005a7ded6619`, `1ef02082f832c344`) |
| A5 | Not a bug (Alive2 imprecision) | Not a bug in either tool, an Alive2 imprecision: LangRef ("Behavior of Floating-Point NaN values") lets a floating-point operation return an input NaN *unchanged*, signaling bit included ("fmul SNaN, 1.0 may be simplified to SNaN"); Alive2 does not produce that case, so with `nofpclass(snan)` on the result (or `minnum`/`maxnum` of a signaling NaN from a call with `nofpclass(zero sub norm)`) it misses source runs that return poison and refutes pairs that are correct. Our counterexample check finds the source run. | e.g. `01656bc5af5869ec`, `43485f6c4f28edfd` |

## Modelling limitations (M)

| Id | Status | Limitation |
|---|---|---|
| M2 | Open, by design (one vscale) | `vscale` is one machine parameter (`SemanticsConfig.vscale`, 4 by default as in `llubi`), not quantified (A4). Scalable types stay scalable in the AST (`LlvmType.scalableVector`) and a function runs instantiated to the configuration's `vscale` (`Definition.atVScale`), so the parameter is the single source of truth (before, the parser expanded `<vscale x n x T>` with a fixed 4, independent of the configuration). A refutation of Alive2's counterexample runs on its machine (Alive2 prints `<vscale:2 x n x T>`: `vscale := 2` in the relation's configuration). |
| M3 | Open, by design | libm intrinsics (`llvm.sin`, `llvm.exp`, `llvm.pow`, ...) are a correctly rounded libm (`LeanNanoLlvm.MathLib`): one deterministic function, where LangRef says "the libm function" (implementation-defined accuracy) and Alive2 leaves them uninterpreted. A pair Alive2 refutes with arbitrary values of such a call may hold for the correctly rounded functions. `afn` makes the result any value; `llvm.powi` is the correctly rounded value or compiler-rt's square-and-multiply. |
| M4 | Open, by design | The dynamic rounding mode is one environment parameter (`SemanticsConfig.roundingMode`, round to nearest), not quantified, and there is no `fesetround`: a constrained intrinsic with another static rounding mode is UB ("does not match the actual rounding mode", LangRef), where Alive2 assumes the static mode. Floating-point exception flags are not modelled, so `fpexcept.*` does not change a value. |
| M5 | Config switch `uninitPoison` (alive2 preset) | Uninitialized memory and padding with `undef` enabled: `llubi` (and `SemanticsConfig.withUndef`, our default `undef` model) makes them `undef` bytes; Alive2 makes them `poison` while keeping `undef` values (its counterexamples read a struct's padding after a store as `poison`). This is a configuration switch, `SemanticsConfig.uninitPoison`, set in `SemanticsConfig.alive2`, which obligations of pairs with `undef` now use (they used `withUndef`). Case `1682f628bc4638ff`. |
| M6 | Open (as in llubi) | `getelementptr inrange(start, end)` is accepted and has no effect, as in `llubi` (a TODO there); LangRef makes an access outside the range through such a pointer UB. Reproducer: `Tests/alive2_issues/alive2_1396.ll`. |
| M7 | Open (as in llubi) | `allockind`/`allocsize` on a declared function are accepted and have no effect (as in `llubi`, which models only its own allocators): such a function is an external call, so removing an unused allocation through it changes the trace. Reproducer: `Tests/alive2_issues/DisproveMemory.lean` (`alive2_1238`). |
| M8 | Config switch `deadOnReturn` (alive2 preset) | `dead_on_return` on a call argument: `llubi` ignores it; LangRef makes the memory the argument points to dead once the callee returns. With `SemanticsConfig.deadOnReturn` (on in the `alive2` preset) the object becomes `poison` after an external call. Reproducer: `Tests/alive2_issues/RefineMemory.lean` (`alive2_1378`). |
| M9 | Config switch `capturesNone` (alive2 preset) | `nocapture` / `captures(none)` on a call argument: `llubi` ignores it, and so do we by default (an external call observes its pointer arguments, address and provenance included). With `SemanticsConfig.capturesNone` (on in the `alive2` preset) an external call sees such an argument as `poison` plus a view of the bytes of its object around the pointer (`ArgView`; views refine by containment), may write through it (`ExtEnv.argWrites`; a write outside the object is UB), and a call with no write access (`memory(argmem: read)`, `readonly`, `readnone`) writes nothing. Reproducers: `Tests/alive2_issues/RefineAttributes.lean` (`alive2_1086`, `alive2_958`, both now proved refinements under this model). |
| M10 | Open, to fix | Dropping `inbounds` from a `getelementptr` on a wildcard pointer (one made by `inttoptr`) is not a refinement, although LLVM allows it (removing a poison-generating flag). An `inbounds` GEP ties a wildcard pointer to its object (`wildcard g (some id)`, as `llubi` does), and `Provenance.IsRefinedBy` makes the case "source tied, target untied" `False`. It cannot simply be made `True`: `MemoryState.WellFormed` allows objects that touch (one object's end address is the next one's start), and there `resolveObject?` takes the first exposed object whose range, end included, holds the address, so the untied pointer can find the wrong object (B = `[0xff0,0x1000)` exposed before A = `[0x1000,0x1010)`: `gep inbounds p, -4` from `0x1004` is tied to A and loads fine; the untied `gep p, -4` finds B and the load is UB). `llubi` never meets this case: its allocator leaves a one-byte gap after every object (`AllocationBase = AlignedAddr + AllocateSize + 1`, "to make sure getWildcardProvenance resolves to at most one memory object"), its lookup finds the unique object at an address, and its intended semantics is an angelic choice of exposed provenance. Our allocator leaves the same gap, but `WellFormed` does not require it. Fix: (1) require a gap between any two objects (freed ones included) in `WellFormed`; (2) make "source tied, target untied" `True`; (3) revisit "source untied, target tied" (now `True`), or `Provenance.IsRefinedBy.trans` breaks; (4) update the refutation copy (`Refutation/Lemmas.lean`) and re-prove `ExecStep`/`FreshObject`. From a web-playground pair. Reproducer: `Tests/Rewrites/Gep.lean` (`gep_inbounds_merge_wrong`, refuted; the same pair without `inbounds`, `gep_const_merge`, is proved). |
| M11 | Open | `undef` is resolved to an arbitrary value where it is read, except where a literal `undef` operand is immediate UB (B34). `undef` that has passed through an instruction, a register or memory is therefore an ordinary value: `switch (and i32 undef, 255)` or a branch on a loaded `undef` takes an arbitrary edge where LangRef has UB, and two uses of one register agree where LangRef lets them differ. Tracking `undef` per bit would change `PoisonOr` everywhere. |
| M12 | Open | `reassoc`, `contract` and `arcp` widen results only within one operation (`reassoc` reductions, `fmuladd`). Rewrites they allow across several instructions, such as `(a + b) + c` to `a + (b + c)`, are not in the semantics, so such pairs are refuted. |

## Retracted candidates

Kept so that the triage is auditable.

* *llubi ignores the GEP index width.* The test module was invalid (`ptrtoaddr` must produce
  the 32-bit address type); llubi rejected it ("input module is broken").
* *llubi loads a pointer from integer bytes as poison.* It does not (LangRef `bitcast`: a
  pointer with the integer's address and no provenance, which is what both implement); the
  poison in the case came from `!align` (see B1, P10).
