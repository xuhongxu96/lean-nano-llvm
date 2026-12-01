import LeanNanoLlvm.Semantics.Machine
import LeanNanoLlvm.Refinement.Value

/-!
# Trace, External-Environment, and Memory-Write Refinement

Refinement of observable `TraceEvent`s, `Trace`s, external-call histories (`ExtCall`,
`ExtEnv.Monotone`), and memory-write relations (`MemoryState.WriteRel`) under a
`MemoryInjection`.
-/

namespace LeanNanoLlvm.Semantics

/-- Byte-array refinement under a `MemoryInjection` (equal length, pointwise `MemByte.IsRefinedBy`). -/
def ByteArrayIsRefinedBy (inj : MemoryInjection) (bsX bsY : Array MemByte) : Prop :=
  bsX.size = bsY.size ∧
  ∀ i < bsX.size, MemByte.IsRefinedBy inj (bsX.getD i MemByte.poison) (bsY.getD i MemByte.poison)

theorem ByteArrayIsRefinedBy.refl (bs : Array MemByte) : ByteArrayIsRefinedBy .id bs bs :=
  ⟨rfl, fun _ _ => MemByte.IsRefinedBy.refl _⟩

theorem ByteArrayIsRefinedBy.mono {f g : MemoryInjection} {b1 b2 : Array MemByte}
    (hext : f.Extends g) (h : ByteArrayIsRefinedBy f b1 b2) :
    ByteArrayIsRefinedBy g b1 b2 :=
  ⟨h.1, fun i hi => MemByte.IsRefinedBy.mono hext (h.2 i hi)⟩

theorem ByteArrayIsRefinedBy.trans {f g : MemoryInjection} {b1 b2 b3 : Array MemByte}
    (h12 : ByteArrayIsRefinedBy f b1 b2) (h23 : ByteArrayIsRefinedBy g b2 b3) :
    ByteArrayIsRefinedBy (f.comp g) b1 b3 :=
  ⟨h12.1.trans h23.1, fun i hi => MemByte.IsRefinedBy.trans (h12.2 i hi) (h23.2 i (by rw [← h12.1]; exact hi))⟩

/-- The objects external calls observe, refined pointwise: related objects (`inj`), refined bytes. -/
def SeenObjsIsRefinedBy (inj : MemoryInjection) :
    List (AllocId × Array MemByte) → List (AllocId × Array MemByte) → Prop
  | [], [] => True
  | (aX, bX) :: rX, (aY, bY) :: rY =>
    inj.map aX = some aY ∧ ByteArrayIsRefinedBy inj bX bY ∧ SeenObjsIsRefinedBy inj rX rY
  | _, _ => False

theorem SeenObjsIsRefinedBy.refl : ∀ (s : List (AllocId × Array MemByte)), SeenObjsIsRefinedBy .id s s
  | [] => trivial
  | (_, b) :: r => ⟨rfl, ByteArrayIsRefinedBy.refl b, SeenObjsIsRefinedBy.refl r⟩

theorem SeenObjsIsRefinedBy.mono {f g : MemoryInjection} (hext : f.Extends g) :
    ∀ {s1 s2 : List (AllocId × Array MemByte)}, SeenObjsIsRefinedBy f s1 s2 → SeenObjsIsRefinedBy g s1 s2
  | [], [], _ => trivial
  | (_, _) :: _, (_, _) :: _, h => ⟨hext _ _ h.1, ByteArrayIsRefinedBy.mono hext h.2.1,
      SeenObjsIsRefinedBy.mono hext h.2.2⟩
  | [], _ :: _, h | _ :: _, [], h => False.elim h

theorem SeenObjsIsRefinedBy.trans {f g : MemoryInjection} :
    ∀ {s1 s2 s3 : List (AllocId × Array MemByte)}, SeenObjsIsRefinedBy f s1 s2 → SeenObjsIsRefinedBy g s2 s3 →
      SeenObjsIsRefinedBy (f.comp g) s1 s3
  | [], [], [], _, _ => trivial
  | (_, _) :: _, (_, _) :: _, (_, _) :: _, h12, h23 =>
    ⟨by simp [MemoryInjection.comp, h12.1, h23.1], ByteArrayIsRefinedBy.trans h12.2.1 h23.2.1,
     SeenObjsIsRefinedBy.trans h12.2.2 h23.2.2⟩
  | [], [], _ :: _, _, h | _ :: _, _ :: _, [], _, h => False.elim h
  | [], _ :: _, _, h, _ | _ :: _, [], _, h, _ => False.elim h

/-- A list of bytes refined by a longer one on its positions. -/
def BytesPrefixIsRefinedBy (inj : MemoryInjection) (lX lY : List MemByte) : Prop :=
  lX.length ≤ lY.length ∧
  ∀ i < lX.length, MemByte.IsRefinedBy inj (lX.getD i MemByte.poison) (lY.getD i MemByte.poison)

theorem BytesPrefixIsRefinedBy.refl (l : List MemByte) : BytesPrefixIsRefinedBy .id l l :=
  ⟨Nat.le_refl _, fun _ _ => MemByte.IsRefinedBy.refl _⟩

theorem BytesPrefixIsRefinedBy.mono {f g : MemoryInjection} {l1 l2 : List MemByte}
    (hext : f.Extends g) (h : BytesPrefixIsRefinedBy f l1 l2) : BytesPrefixIsRefinedBy g l1 l2 :=
  ⟨h.1, fun i hi => MemByte.IsRefinedBy.mono hext (h.2 i hi)⟩

theorem BytesPrefixIsRefinedBy.trans {f g : MemoryInjection} {l1 l2 l3 : List MemByte}
    (h12 : BytesPrefixIsRefinedBy f l1 l2) (h23 : BytesPrefixIsRefinedBy g l2 l3) :
    BytesPrefixIsRefinedBy (f.comp g) l1 l3 :=
  ⟨Nat.le_trans h12.1 h23.1, fun i hi =>
    MemByte.IsRefinedBy.trans (h12.2 i hi) (h23.2 i (Nat.lt_of_lt_of_le hi h12.1))⟩

/-- A view refined by a wider one: the target sees at least the source's window around the
pointer (the source's accesses beyond its object would be UB), the bytes there refined. -/
def ArgView.IsRefinedBy (inj : MemoryInjection) (vX vY : ArgView) : Prop :=
  BytesPrefixIsRefinedBy inj vX.before vY.before ∧ BytesPrefixIsRefinedBy inj vX.after vY.after

def OptViewIsRefinedBy (inj : MemoryInjection) : Option ArgView → Option ArgView → Prop
  | none, none => True
  | some vX, some vY => ArgView.IsRefinedBy inj vX vY
  | _, _ => False

def ViewsIsRefinedBy (inj : MemoryInjection) : List (Option ArgView) → List (Option ArgView) → Prop
  | [], [] => True
  | vX :: rX, vY :: rY => OptViewIsRefinedBy inj vX vY ∧ ViewsIsRefinedBy inj rX rY
  | _, _ => False

theorem ViewsIsRefinedBy.refl : ∀ (l : List (Option ArgView)), ViewsIsRefinedBy .id l l
  | [] => trivial
  | none :: r => ⟨trivial, ViewsIsRefinedBy.refl r⟩
  | some _ :: r =>
    ⟨⟨BytesPrefixIsRefinedBy.refl _, BytesPrefixIsRefinedBy.refl _⟩, ViewsIsRefinedBy.refl r⟩

theorem ViewsIsRefinedBy.mono {f g : MemoryInjection} (hext : f.Extends g) :
    ∀ {l1 l2 : List (Option ArgView)}, ViewsIsRefinedBy f l1 l2 → ViewsIsRefinedBy g l1 l2
  | [], [], _ => trivial
  | none :: _, none :: _, h => ⟨trivial, ViewsIsRefinedBy.mono hext h.2⟩
  | some _ :: _, some _ :: _, h =>
    ⟨⟨h.1.1.mono hext, h.1.2.mono hext⟩, ViewsIsRefinedBy.mono hext h.2⟩
  | none :: _, some _ :: _, h | some _ :: _, none :: _, h => False.elim h.1
  | [], _ :: _, h | _ :: _, [], h => False.elim h

theorem ViewsIsRefinedBy.trans {f g : MemoryInjection} :
    ∀ {l1 l2 l3 : List (Option ArgView)}, ViewsIsRefinedBy f l1 l2 → ViewsIsRefinedBy g l2 l3 →
      ViewsIsRefinedBy (f.comp g) l1 l3
  | [], [], [], _, _ => trivial
  | none :: _, none :: _, none :: _, h12, h23 => ⟨trivial, ViewsIsRefinedBy.trans h12.2 h23.2⟩
  | some _ :: _, some _ :: _, some _ :: _, h12, h23 =>
    ⟨⟨h12.1.1.trans h23.1.1, h12.1.2.trans h23.1.2⟩, ViewsIsRefinedBy.trans h12.2 h23.2⟩
  | none :: _, some _ :: _, _ :: _, h, _ | some _ :: _, none :: _, _ :: _, h, _ => False.elim h.1
  | none :: _, none :: _, some _ :: _, _, h | some _ :: _, some _ :: _, none :: _, _, h =>
    False.elim h.1
  | [], [], _ :: _, _, h | _ :: _, _ :: _, [], _, h => False.elim h
  | [], _ :: _, _, h, _ | _ :: _, [], _, h, _ => False.elim h

/-- What external calls observe, refined: the objects pointwise (related by `inj`), the views of
`nocapture` arguments by containment. -/
def SeenIsRefinedBy (inj : MemoryInjection) (sX sY : Seen) : Prop :=
  SeenObjsIsRefinedBy inj sX.objs sY.objs ∧ ViewsIsRefinedBy inj sX.views sY.views

theorem SeenIsRefinedBy.refl (s : Seen) : SeenIsRefinedBy .id s s :=
  ⟨SeenObjsIsRefinedBy.refl _, ViewsIsRefinedBy.refl _⟩

theorem SeenIsRefinedBy.mono {f g : MemoryInjection} (hext : f.Extends g) {s1 s2 : Seen}
    (h : SeenIsRefinedBy f s1 s2) : SeenIsRefinedBy g s1 s2 :=
  ⟨SeenObjsIsRefinedBy.mono hext h.1, ViewsIsRefinedBy.mono hext h.2⟩

theorem SeenIsRefinedBy.trans {f g : MemoryInjection} {s1 s2 s3 : Seen}
    (h12 : SeenIsRefinedBy f s1 s2) (h23 : SeenIsRefinedBy g s2 s3) :
    SeenIsRefinedBy (f.comp g) s1 s3 :=
  ⟨SeenObjsIsRefinedBy.trans h12.1 h23.1, ViewsIsRefinedBy.trans h12.2 h23.2⟩

/-- Observable event refinement under a `MemoryInjection`. -/
def TraceEvent.IsRefinedBy (inj : MemoryInjection) : TraceEvent → TraceEvent → Prop
  | .volatileLoad asX addrX bsX, .volatileLoad asY addrY bsY =>
      asX = asY ∧ addrX = addrY ∧ ByteArrayIsRefinedBy inj bsX bsY
  | .volatileStore asX addrX bsX, .volatileStore asY addrY bsY =>
      asX = asY ∧ addrX = addrY ∧ ByteArrayIsRefinedBy inj bsX bsY
  | .externalCall nX argsX seenX, .externalCall nY argsY seenY =>
      nX = nY ∧ RegisterValue.IsRefinedByList inj argsX argsY ∧ SeenIsRefinedBy inj seenX seenY
  | _, _ => False

theorem TraceEvent.IsRefinedBy.refl : ∀ (e : TraceEvent), TraceEvent.IsRefinedBy .id e e
  | .volatileLoad _ _ bs => ⟨rfl, rfl, ByteArrayIsRefinedBy.refl bs⟩
  | .volatileStore _ _ bs => ⟨rfl, rfl, ByteArrayIsRefinedBy.refl bs⟩
  | .externalCall _ args seen => ⟨rfl, RegisterValue.IsRefinedByList.refl args, SeenIsRefinedBy.refl seen⟩

theorem TraceEvent.IsRefinedBy.mono {f g : MemoryInjection} (hext : f.Extends g) :
    ∀ {e1 e2 : TraceEvent}, TraceEvent.IsRefinedBy f e1 e2 → TraceEvent.IsRefinedBy g e1 e2
  | .volatileLoad _ _ _, .volatileLoad _ _ _, h => ⟨h.1, h.2.1, ByteArrayIsRefinedBy.mono hext h.2.2⟩
  | .volatileStore _ _ _, .volatileStore _ _ _, h => ⟨h.1, h.2.1, ByteArrayIsRefinedBy.mono hext h.2.2⟩
  | .externalCall _ _ _, .externalCall _ _ _, h =>
    ⟨h.1, RegisterValue.IsRefinedByList.mono hext h.2.1, SeenIsRefinedBy.mono hext h.2.2⟩
  | .volatileLoad .., .volatileStore .., h
  | .volatileLoad .., .externalCall .., h
  | .volatileStore .., .volatileLoad .., h
  | .volatileStore .., .externalCall .., h
  | .externalCall .., .volatileLoad .., h
  | .externalCall .., .volatileStore .., h => False.elim h

theorem TraceEvent.IsRefinedBy.trans {f g : MemoryInjection} :
    ∀ {e1 e2 e3 : TraceEvent},
      TraceEvent.IsRefinedBy f e1 e2 → TraceEvent.IsRefinedBy g e2 e3 →
      TraceEvent.IsRefinedBy (f.comp g) e1 e3
  | .volatileLoad _ _ _, .volatileLoad _ _ _, .volatileLoad _ _ _, h12, h23 =>
      ⟨h12.1.trans h23.1, h12.2.1.trans h23.2.1, ByteArrayIsRefinedBy.trans h12.2.2 h23.2.2⟩
  | .volatileStore _ _ _, .volatileStore _ _ _, .volatileStore _ _ _, h12, h23 =>
      ⟨h12.1.trans h23.1, h12.2.1.trans h23.2.1, ByteArrayIsRefinedBy.trans h12.2.2 h23.2.2⟩
  | .externalCall _ _ _, .externalCall _ _ _, .externalCall _ _ _, h12, h23 =>
      ⟨h12.1.trans h23.1, RegisterValue.IsRefinedByList.trans h12.2.1 h23.2.1,
       SeenIsRefinedBy.trans h12.2.2 h23.2.2⟩
  | .volatileLoad .., .volatileStore .., _, h12, _
  | .volatileLoad .., .externalCall .., _, h12, _
  | .volatileStore .., .volatileLoad .., _, h12, _
  | .volatileStore .., .externalCall .., _, h12, _
  | .externalCall .., .volatileLoad .., _, h12, _
  | .externalCall .., .volatileStore .., _, h12, _ => False.elim h12
  | .volatileLoad .., .volatileLoad .., .volatileStore .., _, h23
  | .volatileLoad .., .volatileLoad .., .externalCall .., _, h23
  | .volatileStore .., .volatileStore .., .volatileLoad .., _, h23
  | .volatileStore .., .volatileStore .., .externalCall .., _, h23
  | .externalCall .., .externalCall .., .volatileLoad .., _, h23
  | .externalCall .., .externalCall .., .volatileStore .., _, h23 => False.elim h23

/-- Trace (event-list) refinement under a `MemoryInjection`. -/
def Trace.IsRefinedBy (inj : MemoryInjection) : List TraceEvent → List TraceEvent → Prop
  | [], [] => True
  | eX :: restX, eY :: restY => TraceEvent.IsRefinedBy inj eX eY ∧ Trace.IsRefinedBy inj restX restY
  | _, _ => False

theorem Trace.IsRefinedBy.refl : ∀ (tr : List TraceEvent), Trace.IsRefinedBy .id tr tr
  | [] => trivial
  | e :: rest => ⟨TraceEvent.IsRefinedBy.refl e, Trace.IsRefinedBy.refl rest⟩

theorem Trace.IsRefinedBy.mono {f g : MemoryInjection} (hext : f.Extends g) :
    ∀ {t1 t2 : List TraceEvent}, Trace.IsRefinedBy f t1 t2 → Trace.IsRefinedBy g t1 t2
  | [], [], _ => trivial
  | _ :: _, _ :: _, h => ⟨TraceEvent.IsRefinedBy.mono hext h.1, Trace.IsRefinedBy.mono hext h.2⟩
  | [], _ :: _, h | _ :: _, [], h => False.elim h

theorem Trace.IsRefinedBy.append {inj : MemoryInjection} :
    ∀ {a1 a2 b1 b2 : List TraceEvent},
      Trace.IsRefinedBy inj a1 a2 → Trace.IsRefinedBy inj b1 b2 →
      Trace.IsRefinedBy inj (a1 ++ b1) (a2 ++ b2)
  | [], [], _, _, _, hb => hb
  | _ :: _, _ :: _, _, _, ha, hb => ⟨ha.1, Trace.IsRefinedBy.append ha.2 hb⟩
  | [], _ :: _, _, _, ha, _ | _ :: _, [], _, _, ha, _ => False.elim ha

theorem Trace.IsRefinedBy.trans {f g : MemoryInjection} :
    ∀ {t1 t2 t3 : List TraceEvent},
      Trace.IsRefinedBy f t1 t2 → Trace.IsRefinedBy g t2 t3 → Trace.IsRefinedBy (f.comp g) t1 t3
  | [], [], [], _, _ => trivial
  | _ :: _, _ :: _, _ :: _, h12, h23 =>
      ⟨TraceEvent.IsRefinedBy.trans h12.1 h23.1, Trace.IsRefinedBy.trans h12.2 h23.2⟩
  | [], _ :: _, _, h12, _ | _ :: _, [], _, h12, _ => False.elim h12
  | [], [], _ :: _, _, h23 | _ :: _, _ :: _, [], _, h23 => False.elim h23

/-- A refinement of a concatenation splits into refinements of its parts. -/
theorem Trace.IsRefinedBy.split_left {inj : MemoryInjection} :
    ∀ {a b c : List TraceEvent}, Trace.IsRefinedBy inj (a ++ b) c →
      ∃ c1 c2, c = c1 ++ c2 ∧ Trace.IsRefinedBy inj a c1 ∧ Trace.IsRefinedBy inj b c2
  | [], _, c, h => ⟨[], c, rfl, trivial, h⟩
  | _ :: _, _, [], h => False.elim h
  | _ :: a, b, e :: c, h => by
    obtain ⟨c1, c2, rfl, h1, h2⟩ := Trace.IsRefinedBy.split_left (a := a) (b := b) (c := c) h.2
    exact ⟨e :: c1, c2, rfl, ⟨h.1, h1⟩, h2⟩

theorem Trace.IsRefinedBy.nil_left {inj : MemoryInjection} :
    ∀ {c : List TraceEvent}, Trace.IsRefinedBy inj [] c → c = []
  | [], _ => rfl
  | _ :: _, h => False.elim h


/-- One external call refined by another: its name, refined arguments and refined observations
(as their events, `TraceEvent.IsRefinedBy`). -/
def ExtCall.IsRefinedBy (inj : MemoryInjection) (cX cY : ExtCall) : Prop :=
  TraceEvent.IsRefinedBy inj (.externalCall cX.1 cX.2.1 cX.2.2) (.externalCall cY.1 cY.2.1 cY.2.2)

/-- A history of external calls refined call by call. -/
def ExtHistIsRefinedBy (inj : MemoryInjection) : List ExtCall → List ExtCall → Prop
  | [], [] => True
  | cX :: hX, cY :: hY => ExtCall.IsRefinedBy inj cX cY ∧ ExtHistIsRefinedBy inj hX hY
  | _, _ => False

theorem ExtHistIsRefinedBy.length_eq {inj : MemoryInjection} :
    ∀ {hX hY : List ExtCall}, ExtHistIsRefinedBy inj hX hY → hX.length = hY.length
  | [], [], _ => rfl
  | _ :: _, _ :: _, h => by simp [ExtHistIsRefinedBy.length_eq h.2]
  | [], _ :: _, h | _ :: _, [], h => False.elim h

/-- The environment's writes refined: into related objects (`inj`), at the same offsets, with
refined bytes. -/
def ExtWritesIsRefinedBy (inj : MemoryInjection) :
    List (AllocId × Nat × Array MemByte) → List (AllocId × Nat × Array MemByte) → Prop
  | [], [] => True
  | (aX, oX, bX) :: wX, (aY, oY, bY) :: wY =>
    inj.map aX = some aY ∧ oX = oY ∧ ByteArrayIsRefinedBy inj bX bY ∧ ExtWritesIsRefinedBy inj wX wY
  | _, _ => False

/-- The environment's writes through arguments refined: the same arguments and offsets, refined
bytes. -/
def ArgWritesIsRefinedBy (inj : MemoryInjection) :
    List (Nat × Int × Array MemByte) → List (Nat × Int × Array MemByte) → Prop
  | [], [] => True
  | (iX, oX, bX) :: wX, (iY, oY, bY) :: wY =>
    iX = iY ∧ oX = oY ∧ ByteArrayIsRefinedBy inj bX bY ∧ ArgWritesIsRefinedBy inj wX wY
  | _, _ => False

/-- **A monotone environment**: given a call history refined by another, its result and its writes
are refined by the other's. This is how a real function behaves (LLVM's refinement is a
congruence: a callee's behaviour on more-defined inputs refines its behaviour on less-defined
ones; Alive2 models unknown calls so), and what lets a caller pass a frozen value where it passed
`poison`. Refinement quantifies over the monotone environments (`Definition.IsRefinedByIn`). -/
structure ExtEnv.Monotone (ext : ExtEnv) : Prop where
  result : ∀ inj hX hY, ExtHistIsRefinedBy inj hX hY →
    RegisterValue.IsRefinedBy inj (ext.result hX) (ext.result hY)
  writes : ∀ inj hX hY, ExtHistIsRefinedBy inj hX hY →
    ExtWritesIsRefinedBy inj (ext.writes hX) (ext.writes hY)
  argWrites : ∀ inj hX hY, ExtHistIsRefinedBy inj hX hY →
    ArgWritesIsRefinedBy inj (ext.argWrites hX) (ext.argWrites hY) := by
    intro _ _ _ _; exact trivial

theorem ExtEnv.default_monotone : ExtEnv.default.Monotone :=
  ⟨fun _ _ _ _ => trivial, fun _ _ _ _ => trivial, fun _ _ _ _ => trivial⟩

/-! ### Refined writes keep memories refined -/

section WriteRel
open MemoryState

/-- What a write leaves at the written object: its bytes, overwritten (`writeObjectBytes.go`). -/
theorem objects_get?_writeObjectBytes_self (mem : MemoryState) (aid off : Nat) (bs : Array MemByte) :
    (mem.writeObjectBytes aid off bs).objects.get? aid =
      (mem.objects.get? aid).map fun mo =>
        { mo with bytes := MemoryState.writeObjectBytes.go off bs 0 bs.size mo.bytes } := by
  cases mem with
  | mk nA nAd uM objs eG eP gA fA aF wR ia =>
    simp only [writeObjectBytes]
    cases h : objs.get? aid with
    | none => simp [h]
    | some mo =>
      simp only [Option.map_some]
      rw [AssocMap.get?_insert, beq_self_eq_true]
      cases mo; rfl

theorem MemByte.isRefinedBy_poison_poison (inj : MemoryInjection) :
    MemByte.IsRefinedBy inj MemByte.poison MemByte.poison := by
  intro i hi
  have : MemByte.poison.getBit i = .poison := by
    unfold MemByte.getBit MemByte.poison; split <;> rfl
  rw [this]; simp [MemBit.IsRefinedBy]

/-- The overwriting loop keeps the size, and refined bytes written into refined arrays give
refined arrays. -/
theorem writeObjectBytes.go_size (off : Nat) (bs : Array MemByte) :
    ∀ (i rem : Nat) (arr : Array MemByte),
      (MemoryState.writeObjectBytes.go off bs i rem arr).size = arr.size
  | _, 0, _ => rfl
  | i, rem + 1, arr => by
    simp only [MemoryState.writeObjectBytes.go]
    rw [writeObjectBytes.go_size off bs (i + 1) rem]
    split <;> simp

theorem writeObjectBytes.go_refined {inj : MemoryInjection} (off : Nat) {bX bY : Array MemByte}
    (hb : ByteArrayIsRefinedBy inj bX bY) :
    ∀ (i rem : Nat) {aX aY : Array MemByte}, ByteArrayIsRefinedBy inj aX aY →
      ByteArrayIsRefinedBy inj (MemoryState.writeObjectBytes.go off bX i rem aX)
        (MemoryState.writeObjectBytes.go off bY i rem aY)
  | _, 0, _, _, h => h
  | i, rem + 1, aX, aY, h => by
    simp only [MemoryState.writeObjectBytes.go]
    apply writeObjectBytes.go_refined off hb (i + 1) rem
    have hsz := h.1
    by_cases hi : off + i < aX.size
    · have hi' : off + i < aY.size := hsz ▸ hi
      rw [dif_pos hi, dif_pos hi']
      refine ⟨by simp [hsz], fun j hj => ?_⟩
      simp only [Array.size_set] at hj
      by_cases hji : j = off + i
      · subst hji
        simp only [Array.getD_eq_getD_getElem?, Array.getElem?_set_self, Option.getD_some]
        by_cases hib : i < bX.size
        · simpa only [Array.getD_eq_getD_getElem?] using hb.2 i hib
        · have hib' : ¬ i < bY.size := hb.1 ▸ hib
          simp only [Array.getElem?_eq_none (Nat.le_of_not_lt hib),
            Array.getElem?_eq_none (Nat.le_of_not_lt hib'), Option.getD_none]
          exact MemByte.isRefinedBy_poison_poison inj
      · have hne : off + i ≠ j := fun e => hji e.symm
        simp only [Array.getD_eq_getD_getElem?, Array.getElem?_set, hne, if_false]
        simpa only [Array.getD_eq_getD_getElem?] using h.2 j hj
    · have hi' : ¬ off + i < aY.size := hsz ▸ hi
      rw [dif_neg hi, dif_neg hi']
      exact h

/-- Two memories related object by object: the same objects with the same size, state and byte
array length, the bytes refined (`inj`). What refined writes (`ExtWritesIsRefinedBy .id`) into one
memory keep. -/
def MemoryState.WriteRel (mX mY : MemoryState) : Prop :=
  ∀ id, match mX.objects.get? id, mY.objects.get? id with
    | some moX, some moY => moX.size = moY.size ∧ moX.state = moY.state ∧
        ByteArrayIsRefinedBy .id moX.bytes moY.bytes
    | none, none => True
    | _, _ => False

theorem MemoryState.WriteRel.refl (m : MemoryState) : MemoryState.WriteRel m m := by
  intro id
  cases m.objects.get? id with
  | none => trivial
  | some mo => exact ⟨rfl, rfl, ByteArrayIsRefinedBy.refl _⟩

theorem MemoryState.WriteRel.write {mX mY : MemoryState} (h : MemoryState.WriteRel mX mY)
    (a off : Nat) {bX bY : Array MemByte} (hb : ByteArrayIsRefinedBy .id bX bY) :
    MemoryState.WriteRel (mX.writeObjectBytes a off bX) (mY.writeObjectBytes a off bY) := by
  intro id
  by_cases ha : a = id
  · subst ha
    rw [objects_get?_writeObjectBytes_self, objects_get?_writeObjectBytes_self]
    have := h a
    revert this
    rcases hX : mX.objects.get? a with _ | moX <;> rcases hY : mY.objects.get? a with _ | moY <;>
      simp only [Option.map_some, Option.map_none] <;> intro this
    · trivial
    · exact this.elim
    · exact this.elim
    · obtain ⟨h1, h2, h3⟩ := this
      refine ⟨h1, h2, ?_⟩
      rw [hb.1]
      exact writeObjectBytes.go_refined off hb 0 _ h3
  · rw [objects_get?_writeObjectBytes_ne _ _ _ _ ha, objects_get?_writeObjectBytes_ne _ _ _ _ ha]
    exact h id

theorem MemoryState.WriteRel.writes {inj : MemoryInjection} (hinj : inj = .id) :
    ∀ {wX wY : List (AllocId × Nat × Array MemByte)} {mX mY : MemoryState},
      MemoryState.WriteRel mX mY → ExtWritesIsRefinedBy inj wX wY →
      MemoryState.WriteRel (wX.foldl (fun m w => m.writeObjectBytes w.1 w.2.1 w.2.2) mX)
        (wY.foldl (fun m w => m.writeObjectBytes w.1 w.2.1 w.2.2) mY)
  | [], [], _, _, h, _ => h
  | (aX, oX, bX) :: wX, (aY, oY, bY) :: wY, _, _, h, hw => by
    subst hinj
    obtain ⟨ha, ho, hb, hr⟩ := hw
    simp only [MemoryInjection.id, Option.some.injEq] at ha
    subst ha; subst ho
    simp only [List.foldl_cons]
    exact MemoryState.WriteRel.writes rfl (h.write aX oX hb) hr
  | [], _ :: _, _, _, _, hw | _ :: _, [], _, _, _, hw => False.elim hw

theorem MemoryState.WriteRel.isRefinedBy {mX mY : MemoryState} (h : MemoryState.WriteRel mX mY)
    (ids : List AllocId) : MemoryState.IsRefinedBy .id ids mX mY := by
  intro id _
  have := h id
  revert this
  rcases hX : mX.objects.get? id with _ | moX <;> rcases hY : mY.objects.get? id with _ | moY <;>
    intro this
  · trivial
  · exact this.elim
  · exact this.elim
  · obtain ⟨h1, h2, h3⟩ := this
    refine ⟨h1, h2, fun _ i _ => ?_⟩
    by_cases hi : i < moX.bytes.size
    · exact h3.2 i hi
    · have hi' : ¬ i < moY.bytes.size := h3.1 ▸ hi
      simp only [Array.getD_eq_getD_getElem?, Array.getElem?_eq_none (Nat.le_of_not_lt hi),
        Array.getElem?_eq_none (Nat.le_of_not_lt hi'), Option.getD_none]
      exact MemByte.isRefinedBy_poison_poison _

end WriteRel


end LeanNanoLlvm.Semantics
