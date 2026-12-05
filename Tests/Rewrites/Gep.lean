import LeanNanoLlvm.Tactic.Refine
import LeanNanoLlvm.Tactic.Disprove
import LeanNanoLlvm.Refinement.LlText

namespace LeanNanoLlvm.Tests.Rewrites

open LeanNanoLlvm Semantics Refinement AST

/-!
# `getelementptr` Rewrites: Merging Constant Offsets

A pointer advanced by a constant, then by one of two constants (a `select`), is the same pointer
advanced by the sums. The pair came from the web playground.

* Without `inbounds` on the first `getelementptr`, `llvm_refine` proves the merge.
* With `inbounds` (the playground's pair), the merge is not a refinement in this model:
  `llvm_disprove` refutes it with a wildcard pointer (the last section).
-/

/-- Two constant offsets merged into one: `p + 8148 + (c ? 55104 : 21304)` is
`p + (c ? 63252 : 29452)`. The `nuw` flag only makes the source more poisonous. -/
theorem gep_const_merge : ll_refines% "define ptr @src(i32 %arg0, ptr %arg1) {
  %v0 = getelementptr nuw i8, ptr %arg1, i64 8148
  %v1 = icmp sgt i32 %arg0, 3
  %v2 = select i1 %v1, i64 55104, i64 21304
  %v3 = getelementptr i8, ptr %v0, i64 %v2
  ret ptr %v3
}" "@src" against "define ptr @tgt(i32 %arg0, ptr %arg1) {
  %v1 = icmp sgt i32 %arg0, 3
  %v2 = select i1 %v1, i64 63252, i64 29452
  %v3 = getelementptr i8, ptr %arg1, i64 %v2
  ret ptr %v3
}" "@tgt" := by
  llvm_refine

/-- One constant offset after another, in a single block. -/
theorem gep_const_merge_simple : ll_refines% "define ptr @src(ptr %p) {
  %a = getelementptr i8, ptr %p, i64 8
  %b = getelementptr i8, ptr %a, i64 4
  ret ptr %b
}" "@src" against "define ptr @tgt(ptr %p) {
  %b = getelementptr i8, ptr %p, i64 12
  ret ptr %b
}" "@tgt" := by
  llvm_refine

/-! ### With `inbounds`: not a refinement in this model

An `inbounds` `getelementptr` on a wildcard pointer (one made by `inttoptr`) narrows its
provenance to the object it points into (`computePtrAddStep`, as `llubi` does). The source's
first `getelementptr` is `inbounds`, the target's is not, so for such an argument the source
returns `wildcard g (some obj)` and the target `wildcard g none`. `Provenance.IsRefinedBy` does
not allow the target to drop the narrowing, so the returned pointers do not refine. -/

/-- A memory with one object at `0x1000`, exposed to `inttoptr` (as by a `ptrtoint` in the
caller). It has no bytes: nothing reads them. -/
def exposedMem : MemoryState where
  nextAllocId := 2
  nextAddr := 0x20000
  exposedGeneration := 1
  exposedProvenances := [(1, 0)]
  objects := (∅ : AssocMap AllocId MemoryObject).insert 1
    { allocId := 1, baseAddr := 0x1000, size := 0x10000, align := 1, addrSpace := 0, name := "o",
      state := .alive, allocKind := .heap, bytes := #[] }

theorem exposedMem_wf : exposedMem.WellFormed := by
  refine ⟨by decide, by decide, fun id mo h => ?_⟩
  simp only [exposedMem, AssocMap.get?_insert] at h
  split at h
  · rename_i hid; cases h; have hid' := beq_iff_eq.mp hid; subst hid'
    exact ⟨rfl, by decide, by decide, by decide⟩
  · simp at h

/-- A wildcard pointer to the start of that object. -/
def wildPtr : Pointer := { prov := .wildcard 1 none, addrWidth := 64, addr := 0x1000#64 }

/-- `inbounds` narrows the wildcard pointer to object 1; without `inbounds` it stays a wildcard. -/
example : (computePtrAddStep exposedMem { inbounds := true, nuw := true } wildPtr 8148#64 (.value 0)).1 =
      .value { prov := .wildcard 1 (some 1), addrWidth := 64, addr := 0x2fd4#64 } ∧
    (computePtrAddStep exposedMem {} wildPtr 8148#64 (.value 0)).1 =
      .value { prov := .wildcard 1 none, addrWidth := 64, addr := 0x2fd4#64 } := by
  decide +kernel

/-- The playground's pair is not a refinement: with `%arg1` the wildcard pointer above, the
source returns a pointer narrowed to object 1 and the target the same address, not narrowed.
`llvm_disprove`'s own search does not find this witness (it starts from an empty memory, where a
wildcard pointer points into nothing), so the witness is given with its memory. -/
theorem gep_inbounds_merge_wrong : ¬ ll_refines% "define ptr @src(i32 %arg0, ptr %arg1) {
  %v0 = getelementptr inbounds nuw i8, ptr %arg1, i64 8148
  %v1 = icmp sgt i32 %arg0, 3
  %v2 = select i1 %v1, i64 55104, i64 21304
  %v3 = getelementptr i8, ptr %v0, i64 %v2
  ret ptr %v3
}" "@src" against "define ptr @tgt(i32 %arg0, ptr %arg1) {
  %v1 = icmp sgt i32 %arg0, 3
  %v2 = select i1 %v1, i64 63252, i64 29452
  %v3 = getelementptr i8, ptr %arg1, i64 %v2
  ret ptr %v3
}" "@tgt" := by
  llvm_disprove [.bv 32 (.value 4#32), .ptr 0 (.value wildPtr)] (memory := exposedMem, exposedMem_wf)

end LeanNanoLlvm.Tests.Rewrites
