import LeanNanoLlvm.AST.AST
import LeanNanoLlvm.AST.DataLayout
import LeanNanoLlvm.Semantics.Operations
import LeanNanoLlvm.Util.Text

/-!
# Vector memory intrinsics

Masked, gather/scatter, expand/compress, VP, strided, matrix, histogram and speculative loads
and stores, element by element as `llubi` performs them.
-/

namespace LeanNanoLlvm.Semantics

open AST
open RegisterValue (poisonOf)

/-- `llubi` diagnostic for `llvm.matrix.column.major.store` with a too-small stride. -/
@[irreducible] def matrixStrideMsg (stride rows : Nat) : String :=
  s!"llvm.matrix.column.major.store with stride {stride} less than the number of rows {rows}."



/-- Add a signed byte offset to a pointer of address space `as`, wrapping at that address space's
index width (as a `getelementptr i8` without flags does). -/
private def ptrAddBytes (dl : DataLayout) (as : Nat) (p : Pointer) (delta : Int) : Pointer :=
  let idxW := dl.getIndexSizeInBits as
  let oldIdx : BitVec idxW := p.addr.truncate idxW
  let newIdx := oldIdx + BitVec.ofInt idxW delta
  let highBits : Nat := (p.addr.toNat >>> idxW) <<< idxW
  { p with addr := BitVec.ofNat p.addrWidth (highBits ||| newIdx.toNat) }

private def getArgAlign? (argAttrs : List (List ValueAttr)) (idx : Nat) : Option Nat :=
  (argAttrs.getD idx []).findSome? fun
    | .align a => some a
    | _ => none

/-- Load a single element of type `elemTy` from pointer `p` with alignment `align`. -/
private def loadElemFromPtr (dl : DataLayout) (cfg : SemanticsConfig) (mem : MemoryState)
    (p : Pointer) (elemTy : LlvmType) (align : Nat) (o : OracleState) :
    Except ExecError (RegisterValue × OracleState) :=
  let sz := dl.typeStoreSize elemTy
  match mem.verifyMemAccess p sz align false with
  | .error e => .error e
  | .ok (mo, off) =>
    let bytes := MemoryState.readObjectBytes mo off sz
    let (v, _, o') := bytesToValue dl cfg bytes elemTy o
    .ok (v, o')

/-- Store a single element of type `elemTy` to pointer `p` with alignment `align`. -/
private def storeElemToPtr (dl : DataLayout) (cfg : SemanticsConfig) (mem : MemoryState)
    (p : Pointer) (elemTy : LlvmType) (val : RegisterValue) (align : Nat) :
    Except ExecError MemoryState :=
  let sz := dl.typeStoreSize elemTy
  match mem.verifyMemAccess p sz align true with
  | .error e => .error e
  | .ok (mo, off) =>
    let bytes := valueToBytes dl cfg val elemTy
    .ok (mem.writeObjectBytes mo.allocId off bytes)

private theorem storeElemToPtr_preserves_wf {dl cfg mem p elemTy val align mem'}
    (hwf : MemoryState.WellFormed mem)
    (h : storeElemToPtr dl cfg mem p elemTy val align = .ok mem') :
    MemoryState.WellFormed mem' := by
  unfold storeElemToPtr at h; dsimp only at h
  cases hv : mem.verifyMemAccess p (dl.typeStoreSize elemTy) align true with
  | error e => rw [hv] at h; cases h
  | ok pair => rw [hv] at h; cases h; exact MemoryState.writeObjectBytes_preserves_wf hwf _ _ _

/-- Sequentially execute a list of `(Pointer, RegisterValue)` element stores. -/
private def execStoreList (dl : DataLayout) (cfg : SemanticsConfig) (elemTy : LlvmType) (align : Nat)
    (mem : MemoryState) : List (Pointer × RegisterValue) → Except ExecError MemoryState
  | [] => .ok mem
  | (p, v) :: rest =>
    match storeElemToPtr dl cfg mem p elemTy v align with
    | .error e => .error e
    | .ok mem' => execStoreList dl cfg elemTy align mem' rest

private theorem execStoreList_preserves_wf {dl cfg elemTy align mem writes mem'}
    (hwf : MemoryState.WellFormed mem)
    (h : execStoreList dl cfg elemTy align mem writes = .ok mem') :
    MemoryState.WellFormed mem' := by
  induction writes generalizing mem with
  | nil => unfold execStoreList at h; cases h; exact hwf
  | cons w rest ih =>
    unfold execStoreList at h
    cases hs : storeElemToPtr dl cfg mem w.1 elemTy w.2 align with
    | error e => rw [hs] at h; cases h
    | ok m1 => rw [hs] at h; exact ih (storeElemToPtr_preserves_wf hwf hs) h

/-- Group the lanes' pointers by address, in first-seen order, counting the lanes of each. Lanes
with the same address update the same bytes, however their pointers were derived: two pointers to
one address that are both valid for the access (`checkHistogramLanes`) point into one object. -/
private def groupHistogramPtrs (ps : List Pointer) : List (Pointer × Nat) :=
  let rec bump (p : Pointer) : List (Pointer × Nat) → List (Pointer × Nat)
    | [] => [(p, 1)]
    | (q, cnt) :: xs =>
      if q.addr.toNat == p.addr.toNat then (q, cnt + 1) :: xs else (q, cnt) :: bump p xs
  ps.foldl (fun acc p => bump p acc) []

/-- Every active lane loads through its own pointer, which must be valid for the access. -/
private def checkHistogramLanes (dl : DataLayout) (w : Nat) (mem : MemoryState) :
    List Pointer → Except ExecError Unit
  | [] => .ok ()
  | p :: rest =>
    match mem.verifyMemAccess p (dl.typeStoreSize (.int w)) 1 false with
    | .error e => .error e
    | .ok _ => checkHistogramLanes dl w mem rest

/-- Load all grouped histogram lanes from `mem` and compute their updated values before any stores. -/
private def prepareHistogramWrites (dl : DataLayout) (cfg : SemanticsConfig) (op : String)
    (w : Nat) (incVal : PoisonOr (BitVec w)) (mem : MemoryState) :
    List (Pointer × Nat) → Except ExecError (List (Pointer × RegisterValue))
  | [] => .ok []
  | (p, cnt) :: rest => do
    let elemTy := LlvmType.int w
    let (curVal, _) ← loadElemFromPtr dl cfg mem p elemTy 1 default
    let newVal : RegisterValue :=
      match curVal, incVal with
      | .bv w1 (.value x), .value inc =>
        if h : w1 = w then
          let x' : BitVec w := h ▸ x
          let r : BitVec w :=
            if op == "add" then x' + inc * BitVec.ofNat w cnt
            else if op == "uadd.sat" then
              let rec satLoop : Nat → BitVec w → BitVec w
                | 0, acc => acc
                | k + 1, acc => satLoop k (bvUAddSat acc inc)
              satLoop cnt x'
            else if op == "umax" then if x'.toNat ≥ inc.toNat then x' else inc
            else if x'.toNat ≤ inc.toNat then x' else inc
          .bv w (.value r)
        else .bv w .poison
      | _, _ => .bv w .poison
    let restWrites ← prepareHistogramWrites dl cfg op w incVal mem rest
    .ok ((p, newVal) :: restWrites)

/-- Execute active lanes of `llvm.experimental.vector.histogram.{add,uadd.sat,umax,umin}`:
    loads all unique lanes first, computes updates with lane multiplicities, then stores in order. -/
private def execHistogramLoop (dl : DataLayout) (cfg : SemanticsConfig) (op : String)
    (w : Nat) (incVal : PoisonOr (BitVec w)) (mem : MemoryState)
    (ptrs : List Pointer) : Except ExecError MemoryState :=
  match checkHistogramLanes dl w mem ptrs with
  | .error e => .error e
  | .ok _ =>
    match prepareHistogramWrites dl cfg op w incVal mem (groupHistogramPtrs ptrs) with
    | .error e => .error e
    | .ok writes => execStoreList dl cfg (.int w) 1 mem writes

private theorem execHistogramLoop_preserves_wf {dl cfg op w incVal mem ptrs mem'}
    (hwf : MemoryState.WellFormed mem)
    (h : execHistogramLoop dl cfg op w incVal mem ptrs = .ok mem') :
    MemoryState.WellFormed mem' := by
  unfold execHistogramLoop at h
  split at h
  · cases h
  cases hp : prepareHistogramWrites dl cfg op w incVal mem (groupHistogramPtrs ptrs) with
  | error e => rw [hp] at h; cases h
  | ok writes => rw [hp] at h; exact execStoreList_preserves_wf hwf h

/-- Read-only vector/masked/VP/speculative memory load intrinsics (never modify `mem`). -/
def evalVecMemRead? (dl : DataLayout) (cfg : SemanticsConfig) (mem : MemoryState)
    (name : String) (retTy : LlvmRetType) (argVals : List RegisterValue) (o : OracleState)
    (argAttrs : List (List ValueAttr) := []) :
    Option (Except ExecError (RegisterValue × OracleState)) :=
  if strHasPrefix name "llvm.objectsize" then
    -- LangRef: the minimum form may return any size up to the bytes left in the object from the
    -- pointer (0 when unknown), the maximum form any size from it on (-1 when unknown): a choice
    -- over that whole range. `null` (address space 0, "null is known") reports 0 bytes; a pointer to
    -- no object leaves the size unconstrained.
    some <| match argVals, retTy with
      | [.ptr _ .poison, _, _, _], .ret (.int w) => .ok (.bv w .poison, o)
      | [.ptr as (.value p), .bv 1 (.value minB), .bv 1 (.value nullUnknown), _], .ret (.int w) =>
        let top := 2 ^ w - 1
        let actual? : Option Nat :=
          match mem.resolveObject? p with
            | some mo =>
              let a := p.addr.toNat
              some (if mo.baseAddr ≤ a && a ≤ mo.baseAddr + mo.size then mo.baseAddr + mo.size - a else 0)
            | none => none
        -- a known null has exactly 0 bytes, in both forms
        if as == 0 && nullUnknown == 0#1 && p.isNull dl as then .ok (.bv w (.value 0), o)
        else match o.nextBitVec w with
        | (x, o') =>
          let v := match actual? with
            | some n =>
              let n := min n top
              if minB == 1#1 then x.toNat % (n + 1) else n + x.toNat % (top - n + 1)
            | none => x.toNat
          .ok (.bv w (.value (BitVec.ofNat w v)), o')
      | _, _ => .error (.staticError "llvm.objectsize expects (ptr, i1, i1, i1) and an integer result")
  else if strHasPrefix name "llvm.masked.load" then
    some <| match argVals, retTy with
      | [ptrVal, .vector _ mask, .vector elemTy passthru], .ret (.vector len _) =>
        if dl.typeSizeInBits elemTy % 8 != 0 then
          .error (.staticError s!"{name} with element type {elemTy.print} is not supported.")
        else
          let stride : Int := Int.ofNat (dl.typeStoreSize elemTy)
          let rec goLoad (fuel : Nat) (i : Nat) (o0 : OracleState) (acc : List RegisterValue) :
              Except ExecError (List RegisterValue × OracleState) :=
            match fuel with
            | 0 => .ok (acc.reverse, o0)
            | fuel + 1 =>
                if i ≥ len then .ok (acc.reverse, o0)
                else match mask.getD i (.bv 1 .poison) with
                  | .bv 1 (.value b) =>
                    if b == 1#1 then
                      match ptrVal with
                      | .ptr as (.value p) =>
                        match loadElemFromPtr dl cfg mem (ptrAddBytes dl as p (Int.ofNat i * stride)) elemTy 1 o0 with
                        | .error e => .error e
                        | .ok (v, o1) => goLoad fuel (i + 1) o1 (v :: acc)
                      | _ => .error (.immediateUB "Invalid memory access with a poison pointer.")
                    else goLoad fuel (i + 1) o0 (passthru.getD i (poisonOf elemTy) :: acc)
                  | _ => .error (.immediateUB "poison mask lane in llvm.masked.load")
          (goLoad len 0 o []).map fun (vs, o') => (.vector elemTy vs, o')
      | _, _ => .error (.staticError "llvm.masked.load expects (ptr, mask, passthru)")
  else if strHasPrefix name "llvm.masked.expandload" then
    some <| match argVals, retTy with
      | [ptrVal, .vector _ mask, .vector elemTy passthru], .ret (.vector len _) =>
        if dl.typeSizeInBits elemTy % 8 != 0 then
          .error (.staticError s!"{name} with element type {elemTy.print} is not supported.")
        else
          let stride : Int := Int.ofNat (dl.typeStoreSize elemTy)
          let rec goExpand (fuel : Nat) (i memIdx : Nat) (o0 : OracleState) (acc : List RegisterValue) :
              Except ExecError (List RegisterValue × OracleState) :=
            match fuel with
            | 0 => .ok (acc.reverse, o0)
            | fuel + 1 =>
                if i ≥ len then .ok (acc.reverse, o0)
                else match mask.getD i (.bv 1 .poison) with
                  | .bv 1 (.value b) =>
                    if b == 1#1 then
                      match ptrVal with
                      | .ptr as (.value p) =>
                        match loadElemFromPtr dl cfg mem (ptrAddBytes dl as p (Int.ofNat memIdx * stride)) elemTy 1 o0 with
                        | .error e => .error e
                        | .ok (v, o1) => goExpand fuel (i + 1) (memIdx + 1) o1 (v :: acc)
                      | _ => .error (.immediateUB "Invalid memory access with a poison pointer.")
                    else goExpand fuel (i + 1) memIdx o0 (passthru.getD i (poisonOf elemTy) :: acc)
                  | _ => .error (.immediateUB "poison mask lane in llvm.masked.expandload")
          (goExpand len 0 0 o []).map fun (vs, o') => (.vector elemTy vs, o')
      | _, _ => .error (.staticError "llvm.masked.expandload expects (ptr, mask, passthru)")
  else if strHasPrefix name "llvm.masked.gather" then
    some <| match argVals, retTy with
      | [.vector _ ptrs, .vector _ mask, .vector elemTy passthru], .ret (.vector len _) =>
        let rec goGather (fuel : Nat) (i : Nat) (o0 : OracleState) (acc : List RegisterValue) :
            Except ExecError (List RegisterValue × OracleState) :=
          match fuel with
          | 0 => .ok (acc.reverse, o0)
          | fuel + 1 =>
              if i ≥ len then .ok (acc.reverse, o0)
              else match mask.getD i (.bv 1 .poison) with
                | .bv 1 (.value b) =>
                  if b == 1#1 then
                    match ptrs.getD i (.ptr 0 .poison) with
                    | .ptr _ (.value p) =>
                      match loadElemFromPtr dl cfg mem p elemTy 1 o0 with
                      | .error e => .error e
                      | .ok (v, o1) => goGather fuel (i + 1) o1 (v :: acc)
                    | _ => .error (.immediateUB "Invalid memory access with a poison pointer.")
                  else goGather fuel (i + 1) o0 (passthru.getD i (poisonOf elemTy) :: acc)
                | _ => .error (.immediateUB "poison mask lane in llvm.masked.gather")
        (goGather len 0 o []).map fun (vs, o') => (.vector elemTy vs, o')
      | _, _ => .error (.staticError "llvm.masked.gather expects (ptrs, mask, passthru)")
  else if strHasPrefix name "llvm.vp.load" then
    some <| match argVals, retTy with
      | [ptrVal, .vector _ mask, .bv _ (.value evlBV)], .ret (.vector len elemTy) =>
        let evl := evlBV.toNat
        if evl > len then .error (.immediateUB "evl exceeds vector length in llvm.vp.load")
        else
          let baseReqAlign := (getArgAlign? argAttrs 0).getD (dl.typeABIAlign (.vector len elemTy))
          let stride : Int := Int.ofNat (dl.typeStoreSize elemTy)
          let rec goVpLoad (fuel : Nat) (i : Nat) (o0 : OracleState) (acc : List RegisterValue) :
              Except ExecError (List RegisterValue × OracleState) :=
            match fuel with
            | 0 => .ok (acc.reverse, o0)
            | fuel + 1 =>
                if i ≥ len then .ok (acc.reverse, o0)
                else if i ≥ evl then goVpLoad fuel (i + 1) o0 (poisonOf elemTy :: acc)
                else match mask.getD i (.bv 1 .poison) with
                  | .bv 1 (.value b) =>
                    if b == 1#1 then
                      match ptrVal with
                      | .ptr as (.value p) =>
                        if baseReqAlign > 1 && p.addr.toNat % baseReqAlign != 0 then
                          .error (.immediateUB "Invalid memory access with a poison pointer.")
                        else
                          match loadElemFromPtr dl cfg mem (ptrAddBytes dl as p (Int.ofNat i * stride)) elemTy 1 o0 with
                          | .error e => .error e
                          | .ok (v, o1) => goVpLoad fuel (i + 1) o1 (v :: acc)
                      | _ => .error (.immediateUB "Invalid memory access with a poison pointer.")
                    else goVpLoad fuel (i + 1) o0 (poisonOf elemTy :: acc)
                  | _ => .error (.immediateUB "poison mask lane in llvm.vp.load")
          (goVpLoad len 0 o []).map fun (vs, o') => (.vector elemTy vs, o')
      | [_, _, .bv _ .poison], _ => .error (.immediateUB "poison evl in llvm.vp.load")
      | _, _ => .error (.staticError "llvm.vp.load expects (ptr, mask, evl)")
  else if strHasPrefix name "llvm.vp.gather" then
    some <| match argVals, retTy with
      | [.vector _ ptrs, .vector _ mask, .bv _ (.value evlBV)], .ret (.vector len elemTy) =>
        let evl := evlBV.toNat
        if evl > len then .error (.immediateUB "evl exceeds vector length in llvm.vp.gather")
        else
          let laneReqAlign := (getArgAlign? argAttrs 0).getD (dl.typeABIAlign elemTy)
          let rec goVpGather (fuel : Nat) (i : Nat) (o0 : OracleState) (acc : List RegisterValue) :
              Except ExecError (List RegisterValue × OracleState) :=
            match fuel with
            | 0 => .ok (acc.reverse, o0)
            | fuel + 1 =>
                if i ≥ len then .ok (acc.reverse, o0)
                else if i ≥ evl then goVpGather fuel (i + 1) o0 (poisonOf elemTy :: acc)
                else match mask.getD i (.bv 1 .poison) with
                  | .bv 1 (.value b) =>
                    if b == 1#1 then
                      match ptrs.getD i (.ptr 0 .poison) with
                      | .ptr _ (.value p) =>
                        match loadElemFromPtr dl cfg mem p elemTy laneReqAlign o0 with
                        | .error e => .error e
                        | .ok (v, o1) => goVpGather fuel (i + 1) o1 (v :: acc)
                      | _ => .error (.immediateUB "Invalid memory access with a poison pointer.")
                    else goVpGather fuel (i + 1) o0 (poisonOf elemTy :: acc)
                  | _ => .error (.immediateUB "poison mask lane in llvm.vp.gather")
          (goVpGather len 0 o []).map fun (vs, o') => (.vector elemTy vs, o')
      | [_, _, .bv _ .poison], _ => .error (.immediateUB "poison evl in llvm.vp.gather")
      | _, _ => .error (.staticError "llvm.vp.gather expects (ptrs, mask, evl)")
  else if strHasPrefix name "llvm.experimental.vp.strided.load" then
    some <| match argVals, retTy with
      | [ptrVal, strideVal, .vector _ mask, .bv _ (.value evlBV)], .ret (.vector len elemTy) =>
        let evl := evlBV.toNat
        if evl > len then .error (.immediateUB "evl exceeds vector length in llvm.experimental.vp.strided.load")
        else
          let baseReqAlign := (getArgAlign? argAttrs 0).getD (dl.typeABIAlign elemTy)
          let strideOpt : Option Int := match strideVal with
            | .bv _ (.value bv) => some bv.toInt
            | _ => none
          let rec goVpStrided (fuel : Nat) (i : Nat) (o0 : OracleState) (acc : List RegisterValue) :
              Except ExecError (List RegisterValue × OracleState) :=
            match fuel with
            | 0 => .ok (acc.reverse, o0)
            | fuel + 1 =>
                if i ≥ len then .ok (acc.reverse, o0)
                else if i ≥ evl then goVpStrided fuel (i + 1) o0 (poisonOf elemTy :: acc)
                else match mask.getD i (.bv 1 .poison) with
                  | .bv 1 (.value b) =>
                    if b == 1#1 then
                      match ptrVal with
                      | .ptr as (.value p) =>
                        if baseReqAlign > 1 && p.addr.toNat % baseReqAlign != 0 then
                          .error (.immediateUB "Invalid memory access with a poison pointer.")
                        else
                          let lanePtr? : Except ExecError Pointer :=
                            if i == 0 then .ok p
                            else match strideOpt with
                              | some stride => .ok (ptrAddBytes dl as p (Int.ofNat i * stride))
                              | none => .error (.immediateUB "poison stride in llvm.experimental.vp.strided.load")
                          match lanePtr? with
                          | .error e => .error e
                          | .ok lp =>
                            match loadElemFromPtr dl cfg mem lp elemTy 1 o0 with
                            | .error e => .error e
                            | .ok (v, o1) => goVpStrided fuel (i + 1) o1 (v :: acc)
                      | _ => .error (.immediateUB "Invalid memory access with a poison pointer.")
                    else goVpStrided fuel (i + 1) o0 (poisonOf elemTy :: acc)
                  | _ => .error (.immediateUB "poison mask lane in llvm.experimental.vp.strided.load")
          (goVpStrided len 0 o []).map fun (vs, o') => (.vector elemTy vs, o')
      | [_, _, _, .bv _ .poison], _ =>
        .error (.immediateUB "poison evl in llvm.experimental.vp.strided.load")
      | _, _ => .error (.staticError "llvm.experimental.vp.strided.load expects (ptr, stride, mask, evl)")
  else if strHasPrefix name "llvm.speculative.load" then
    some <| match argVals, retTy with
      | .ptr as (.value p) :: .bv 1 (.value revBV) :: optBound, .ret ty =>
        let totalSz := dl.typeStoreSize ty
        let isRev := revBV == 1#1
        let boundRes : Except ExecError Nat := match optBound with
          | [] => .ok totalSz
          | .bv _ .poison :: _ => .error (.immediateUB "llvm.speculative.load with poison number of accessible bytes.")
          | .bv _ (.value bBV) :: _ =>
            if bBV.toNat > totalSz then
              .error (.immediateUB s!"llvm.speculative.load number of accessible bytes {bBV.toNat} exceeds the loaded size {totalSz}.")
            else .ok bBV.toNat
          | _ => .error (.immediateUB "invalid bound in llvm.speculative.load")
        match boundRes with
        | .error e => .error e
        | .ok bound =>
          if bound == 0 then
            let bytes := Array.replicate totalSz MemByte.poison
            let (v, _, o') := bytesToValue dl cfg bytes ty o
            .ok (v, o')
          else
            let startOff := if isRev then totalSz - bound else 0
            match mem.verifyMemAccess (ptrAddBytes dl as p (Int.ofNat startOff)) bound 1 false with
            | .error e => .error e
            | .ok (mo, objOff) =>
              let liveBytes := MemoryState.readObjectBytes mo objOff bound
              let bytes := Array.ofFn (n := totalSz) fun i =>
                if isRev then
                  if i.val ≥ startOff then liveBytes.getD (i.val - startOff) MemByte.poison
                  else MemByte.poison
                else
                  if i.val < bound then liveBytes.getD i.val MemByte.poison
                  else MemByte.poison
              let (v, _, o') := bytesToValue dl cfg bytes ty o
              .ok (v, o')
      | .ptr _ .poison :: _, _ | _ :: .bv 1 .poison :: _, _ =>
        .error (.immediateUB "llvm.speculative.load with poison pointer.")
      | _, _ => .error (.staticError "llvm.speculative.load expects (ptr, i1, ...)")
  else
    none

theorem evalVecMemRead?_none_indep {dl cfg mem name retTy argVals o o' argAttrs}
    (h : evalVecMemRead? dl cfg mem name retTy argVals o argAttrs = none) :
    evalVecMemRead? dl cfg mem name retTy argVals o' argAttrs = none := by
  have ite_none : ∀ {α : Type} {c : Prop} [Decidable c] {a : α} {b : Option α},
      (if c then some a else b) = none → ¬ c ∧ b = none := by
    intro α c _ a b h0; by_cases hc : c
    · rw [if_pos hc] at h0; cases h0
    · rw [if_neg hc] at h0; exact ⟨hc, h0⟩
  unfold evalVecMemRead? at h ⊢
  repeat (obtain ⟨hc, h⟩ := ite_none h; rw [if_neg hc])

/-- Collect active `(Pointer, RegisterValue)` writes for masked/VP/strided/matrix stores. -/
private def collectMaskedWrites (dl : DataLayout) (elemTy : LlvmType) (ptrVal : RegisterValue)
    (vals mask : List RegisterValue) (evl : Nat) (stride : Int) (compress : Bool)
    (baseReqAlign : Nat := 1) :
    Except ExecError (List (Pointer × RegisterValue)) :=
  let rec go (fuel : Nat) (i memIdx : Nat) (acc : List (Pointer × RegisterValue)) :
      Except ExecError (List (Pointer × RegisterValue)) :=
    match fuel with
    | 0 => .ok acc.reverse
    | fuel + 1 =>
        if i ≥ evl then .ok acc.reverse
        else match mask.getD i (.bv 1 .poison) with
          | .bv 1 (.value b) =>
            if b == 1#1 then
              match ptrVal with
              | .ptr as (.value p) =>
                if baseReqAlign > 1 && p.addr.toNat % baseReqAlign != 0 then
                  .error (.immediateUB "Invalid memory access with a poison pointer.")
                else
                  let idx := if compress then memIdx else i
                  let p' := ptrAddBytes dl as p (Int.ofNat idx * stride)
                  go fuel (i + 1) (memIdx + 1) ((p', vals.getD i (poisonOf elemTy)) :: acc)
              | _ => .error (.immediateUB "Invalid memory access with a poison pointer.")
            else go fuel (i + 1) memIdx acc
          | _ => .error (.immediateUB "poison mask lane in masked/vp store")
  go evl 0 0 []

/-- Collect active `(Pointer, RegisterValue)` writes for masked/VP scatter. -/
private def collectScatterWrites (elemTy : LlvmType) (vals ptrs mask : List RegisterValue) (evl : Nat) :
    Except ExecError (List (Pointer × RegisterValue)) :=
  let rec go (fuel : Nat) (i : Nat) (acc : List (Pointer × RegisterValue)) :
      Except ExecError (List (Pointer × RegisterValue)) :=
    match fuel with
    | 0 => .ok acc.reverse
    | fuel + 1 =>
        if i ≥ evl then .ok acc.reverse
        else match mask.getD i (.bv 1 .poison) with
          | .bv 1 (.value b) =>
            if b == 1#1 then
              match ptrs.getD i (.ptr 0 .poison) with
              | .ptr _ (.value p) =>
                go fuel (i + 1) ((p, vals.getD i (poisonOf elemTy)) :: acc)
              | _ => .error (.immediateUB "Invalid memory access with a poison pointer.")
            else go fuel (i + 1) acc
          | _ => .error (.immediateUB "poison mask lane in masked/vp scatter")
  go evl 0 []

/-- Vector/masked/VP/matrix/histogram memory store intrinsics (oracle-independent). -/
def evalVecMemWrite? (dl : DataLayout) (cfg : SemanticsConfig) (mem : MemoryState)
    (name : String) (argVals : List RegisterValue)
    (argAttrs : List (List ValueAttr) := []) : Option (Except ExecError MemoryState) :=
  if strHasPrefix name "llvm.masked.store" || strHasPrefix name "llvm.masked.compressstore" then
    some <| match argVals with
      | [.vector elemTy vals, ptrVal, .vector _ mask] =>
        if dl.typeSizeInBits elemTy % 8 != 0 then
          .error (.staticError s!"{name} with element type {elemTy.print} is not supported.")
        else
          let compress := strHasPrefix name "llvm.masked.compressstore"
          let stride : Int := Int.ofNat (dl.typeStoreSize elemTy)
          match collectMaskedWrites dl elemTy ptrVal vals mask vals.length stride compress with
          | .error e => .error e
          | .ok ws => execStoreList dl cfg elemTy 1 mem ws
      | _ => .error (.staticError s!"{name} expects (val, ptr, mask)")
  else if strHasPrefix name "llvm.masked.scatter" then
    some <| match argVals with
      | [.vector elemTy vals, .vector _ ptrs, .vector _ mask] =>
        match collectScatterWrites elemTy vals ptrs mask vals.length with
        | .error e => .error e
        | .ok ws => execStoreList dl cfg elemTy 1 mem ws
      | _ => .error (.staticError "llvm.masked.scatter expects (val, ptrs, mask)")
  else if strHasPrefix name "llvm.vp.store" then
    some <| match argVals with
      | [.vector elemTy vals, ptrVal, .vector _ mask, .bv _ (.value evlBV)] =>
        let evl := evlBV.toNat
        if evl > vals.length then .error (.immediateUB "evl exceeds vector length in llvm.vp.store")
        else
          let baseReqAlign := (getArgAlign? argAttrs 1).getD (dl.typeABIAlign (.vector vals.length elemTy))
          let stride : Int := Int.ofNat (dl.typeStoreSize elemTy)
          match collectMaskedWrites dl elemTy ptrVal vals mask evl stride false baseReqAlign with
          | .error e => .error e
          | .ok ws => execStoreList dl cfg elemTy 1 mem ws
      | [_, _, _, .bv _ .poison] => .error (.immediateUB "poison evl in llvm.vp.store")
      | _ => .error (.staticError "llvm.vp.store expects (val, ptr, mask, evl)")
  else if strHasPrefix name "llvm.vp.scatter" then
    some <| match argVals with
      | [.vector elemTy vals, .vector _ ptrs, .vector _ mask, .bv _ (.value evlBV)] =>
        let evl := evlBV.toNat
        if evl > vals.length then .error (.immediateUB "evl exceeds vector length in llvm.vp.scatter")
        else
          let laneReqAlign := (getArgAlign? argAttrs 1).getD (dl.typeABIAlign elemTy)
          match collectScatterWrites elemTy vals ptrs mask evl with
          | .error e => .error e
          | .ok ws => execStoreList dl cfg elemTy laneReqAlign mem ws
      | [_, _, _, .bv _ .poison] => .error (.immediateUB "poison evl in llvm.vp.scatter")
      | _ => .error (.staticError "llvm.vp.scatter expects (val, ptrs, mask, evl)")
  else if strHasPrefix name "llvm.experimental.vp.strided.store" then
    some <| match argVals with
      | [.vector elemTy vals, ptrVal, strideVal, .vector _ mask, .bv _ (.value evlBV)] =>
        let evl := evlBV.toNat
        if evl > vals.length then .error (.immediateUB "evl exceeds vector length in llvm.experimental.vp.strided.store")
        else
          let baseReqAlign := (getArgAlign? argAttrs 1).getD (dl.typeABIAlign elemTy)
          let strideOpt : Option Int := match strideVal with
            | .bv _ (.value bv) => some bv.toInt
            | _ => none
          let rec collectStrided (fuel : Nat) (i : Nat) (acc : List (Pointer × RegisterValue)) :
              Except ExecError (List (Pointer × RegisterValue)) :=
            match fuel with
            | 0 => .ok acc.reverse
            | fuel + 1 =>
                if i ≥ evl then .ok acc.reverse
                else match mask.getD i (.bv 1 .poison) with
                  | .bv 1 (.value b) =>
                    if b == 1#1 then
                      match ptrVal with
                      | .ptr as (.value p) =>
                        if baseReqAlign > 1 && p.addr.toNat % baseReqAlign != 0 then
                          .error (.immediateUB "Invalid memory access with a poison pointer.")
                        else
                          let lanePtr? : Except ExecError Pointer :=
                            if i == 0 then .ok p
                            else match strideOpt with
                              | some stride => .ok (ptrAddBytes dl as p (Int.ofNat i * stride))
                              | none => .error (.immediateUB "poison stride in llvm.experimental.vp.strided.store")
                          match lanePtr? with
                          | .error e => .error e
                          | .ok lp => collectStrided fuel (i + 1) ((lp, vals.getD i (poisonOf elemTy)) :: acc)
                      | _ => .error (.immediateUB "Invalid memory access with a poison pointer.")
                    else collectStrided fuel (i + 1) acc
                  | _ => .error (.immediateUB "poison mask lane in llvm.experimental.vp.strided.store")
          match collectStrided evl 0 [] with
          | .error e => .error e
          | .ok ws => execStoreList dl cfg elemTy 1 mem ws
      | [_, _, _, _, .bv _ .poison] =>
        .error (.immediateUB "poison evl in llvm.experimental.vp.strided.store")
      | _ => .error (.staticError "llvm.experimental.vp.strided.store expects (val, ptr, stride, mask, evl)")
  else if strHasPrefix name "llvm.matrix.column.major.store" then
    some <| match argVals with
      | [.vector elemTy vals, ptrVal, .bv _ (.value strideBV), .bv 1 (.value _), .bv _ (.value rowsBV), .bv _ (.value colsBV)] =>
        let rows := rowsBV.toNat
        let cols := colsBV.toNat
        let stride := strideBV.toNat
        if stride < rows then .error (.immediateUB (matrixStrideMsg stride rows))
        else if rows * cols == 0 then .ok mem
        else match ptrVal with
          | .ptr as (.value p) =>
            -- column `c` is at `p + c * stride` elements, computed in the pointer's index type: like
            -- a `getelementptr` without flags, the offset wraps (LangRef; the lowering LLVM emits)
            let elemSz := dl.typeAllocSize elemTy
            let colTy := LlvmType.vector rows elemTy
            -- `llubi` uses an `inbounds nuw` GEP instead, poison when the offset or address wraps
            let limit := 2 ^ dl.getIndexSizeInBits as
            let wraps := (List.range cols).any fun c =>
              let off := c * (stride % limit) * elemSz
              off ≥ limit || p.addr.toNat % limit + off ≥ limit
            if cfg.llubiQuirks && wraps then
              .error (.immediateUB "Invalid memory access with a poison pointer.")
            else
            let ws := (List.range cols).map fun c =>
              let colVals := (List.range rows).map fun r =>
                vals.getD (c * rows + r) (poisonOf elemTy)
              (ptrAddBytes dl as p (Int.ofNat (c * stride * elemSz)),
               RegisterValue.vector elemTy colVals)
            execStoreList dl cfg colTy 1 mem ws
          | _ => .error (.immediateUB "Invalid memory access with a poison pointer.")
      | [_, _, .bv _ .poison, _, _, _] | [_, _, _, .bv 1 .poison, _, _] =>
        .error (.immediateUB "poison stride/volatile in llvm.matrix.column.major.store")
      | _ => .error (.staticError "llvm.matrix.column.major.store expects 6 arguments")
  else if strHasPrefix name "llvm.experimental.vector.histogram." then
    some <| match argVals with
      | [.vector _ ptrs, .bv w incVal, .vector _ mask] =>
        let op :=
          if strHasPrefix name "llvm.experimental.vector.histogram.add" then "add"
          else if strHasPrefix name "llvm.experimental.vector.histogram.uadd.sat" then "uadd.sat"
          else if strHasPrefix name "llvm.experimental.vector.histogram.umax" then "umax"
          else "umin"
        let rec collectPtrs (fuel : Nat) (i : Nat) (acc : List Pointer) : Except ExecError (List Pointer) :=
          match fuel with
          | 0 => .ok acc.reverse
          | fuel + 1 =>
              if i ≥ ptrs.length then .ok acc.reverse
              else match mask.getD i (.bv 1 .poison) with
                | .bv 1 (.value b) =>
                  if b == 1#1 then
                    match ptrs.getD i (.ptr 0 .poison) with
                    | .ptr _ (.value p) => collectPtrs fuel (i + 1) (p :: acc)
                    | _ => .error (.immediateUB "Invalid memory access with a poison pointer.")
                  else collectPtrs fuel (i + 1) acc
                | _ => .error (.immediateUB "poison mask lane in vector.histogram")
        match collectPtrs (ptrs.length) 0 [] with
        | .error e => .error e
        | .ok activePtrs => execHistogramLoop dl cfg op w incVal mem activePtrs
      | _ => .error (.staticError s!"{name} expects (ptrs, inc, mask)")
  else
    none

theorem evalVecMemWrite?_preserves_wf {dl cfg mem name argVals argAttrs mem'}
    (hwf : MemoryState.WellFormed mem)
    (h : evalVecMemWrite? dl cfg mem name argVals argAttrs = some (.ok mem')) :
    MemoryState.WellFormed mem' := by
  unfold evalVecMemWrite? at h
  by_cases hc0 : (strHasPrefix name "llvm.masked.store" || strHasPrefix name "llvm.masked.compressstore") = true
  · rw [if_pos hc0] at h; injection h with h; split at h
    · dsimp only at h; split at h
      · cases h
      · cases hc : collectMaskedWrites dl _ _ _ _ _ _ _ _ with
        | error e => rw [hc] at h; cases h
        | ok ws => rw [hc] at h; exact execStoreList_preserves_wf hwf h
    · cases h
  · rw [if_neg hc0] at h
    by_cases hc1 : (strHasPrefix name "llvm.masked.scatter") = true
    · rw [if_pos hc1] at h; injection h with h; split at h
      · cases hc : collectScatterWrites _ _ _ _ _ with
        | error e => rw [hc] at h; cases h
        | ok ws => rw [hc] at h; exact execStoreList_preserves_wf hwf h
      · cases h
    · rw [if_neg hc1] at h
      by_cases hc2 : (strHasPrefix name "llvm.vp.store") = true
      · rw [if_pos hc2] at h; injection h with h; split at h
        · dsimp only at h; split at h
          · cases h
          · cases hc : collectMaskedWrites dl _ _ _ _ _ _ _ _ with
            | error e => rw [hc] at h; cases h
            | ok ws => rw [hc] at h; exact execStoreList_preserves_wf hwf h
        · cases h
        · cases h
      · rw [if_neg hc2] at h
        by_cases hc3 : (strHasPrefix name "llvm.vp.scatter") = true
        · rw [if_pos hc3] at h; injection h with h; split at h
          · dsimp only at h; split at h
            · cases h
            · cases hc : collectScatterWrites _ _ _ _ _ with
              | error e => rw [hc] at h; cases h
              | ok ws => rw [hc] at h; exact execStoreList_preserves_wf hwf h
          · cases h
          · cases h
        · rw [if_neg hc3] at h
          by_cases hc4 : (strHasPrefix name "llvm.experimental.vp.strided.store") = true
          · rw [if_pos hc4] at h; injection h with h; split at h
            · dsimp only at h; split at h
              · cases h
              · split at h
                · cases h
                · exact execStoreList_preserves_wf hwf h
            · cases h
            · cases h
          · rw [if_neg hc4] at h
            by_cases hc5 : (strHasPrefix name "llvm.matrix.column.major.store") = true
            · rw [if_pos hc5] at h; injection h with h; split at h
              · dsimp only at h; split at h
                · cases h
                · split at h
                  · cases h; exact hwf
                  · split at h
                    · split at h
                      · cases h
                      · exact execStoreList_preserves_wf hwf h
                    · cases h
              · cases h
              · cases h
              · cases h
            · rw [if_neg hc5] at h
              by_cases hc6 : (strHasPrefix name "llvm.experimental.vector.histogram.") = true
              · rw [if_pos hc6] at h; injection h with h; split at h
                · dsimp only at h
                  cases hc : evalVecMemWrite?.collectPtrs _ _ _ _ _ with
                  | error e => rw [hc] at h; cases h
                  | ok ps => rw [hc] at h; exact execHistogramLoop_preserves_wf hwf h
                · cases h
              · rw [if_neg hc6] at h; cases h

end LeanNanoLlvm.Semantics
