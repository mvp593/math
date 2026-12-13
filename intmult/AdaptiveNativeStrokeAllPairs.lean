/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativeStrokeAnchor
import AdaptiveNativePolyMul
import OAI.Computability.IntegerMultiplication.Code.Pace
import OAI.Computability.IntegerMultiplication.Code.Slice

/-! Deterministic label/anchor generation as `Poly` control (chapters 03 §3, 04 §1).

Generic part, for every coded type `X` with a `Codec X` (Bool, products and
lists inherit the upstream instances):

* `pairOf x` is `[false, true]` flat-mapped with the label `x`:
  `[(false, x), (true, x)]`;
* `expand xs` flat-maps `pairOf` over a list of labels;
* `headSingleton xs = xs.take 1`, i.e. the singleton list of the first
  reference, or `[]` when the list is empty.

Both are `Poly`: `expand` is `List.map pairOf` followed by `List.flatten`
(`Poly.maps` + `Easy.flatten`), and `headSingleton` is `cutLists` at the
ruler `tally 1` projected to its first component.

Specialisation to `StrokeAnchor` (all of `p k hp r` and the coding
`encode : Lbl p k → X` vary; nothing is hardcoded): the encoded labels are
`List.ofFn (fun i => encode ((labelIndex p k).symm i))`, which is exactly
`StrokeAnchor.allLabels` mapped by `encode`, and
`expand` of that list is exactly `StrokeAnchor.allPairs` mapped by
`fun z => (z.1, encode z.2)` — false side before true side, labels in
`labelIndex p k` order.  Applied to the coded `pointsList r`,
`headSingleton` is `[(refOf r).side coded]` when `refOf r = some ref`
and `[]` when `refOf r = none`.

No downstream imports; no `sorry`/`admit`/extra axioms. -/

namespace AdaptiveTape.StrokeMinor.AllPairs

open OAI.Computability.IntegerMultiplication.Code
open AdaptiveTape.AstraPivot
open AdaptiveTape.NativeSite.AstraMint

variable {X : Type} [Codec X]

/-! ## Generic: one label to its two sides, and the flat-map over a list -/

/-- The two sides of one coded label: `[false, true]` flat-mapped with `x`. -/
def pairOf (x : X) : List (Bool × X) :=
  [false, true].flatMap fun b => [(b, x)]

theorem pairOf_eq (x : X) : pairOf x = [(false, x), (true, x)] := rfl

theorem pairOf_poly : OAI.Computability.IntegerMultiplication.Code.Poly (pairOf (X := X)) := by
  have hfalse : OAI.Computability.IntegerMultiplication.Code.Poly
      (fun x : X => ((false, x) : Bool × X)) := by fun_prop
  have htrue : OAI.Computability.IntegerMultiplication.Code.Poly
      (fun x : X => ((true, x) : Bool × X)) := by fun_prop
  have hsing : OAI.Computability.IntegerMultiplication.Code.Poly
      (fun x : X => [(true, x)]) :=
    (htrue.pair (OAI.Computability.IntegerMultiplication.Code.Poly.const
      ([] : List (Bool × X)))).compose
        OAI.Computability.IntegerMultiplication.Code.Poly.cons
  have hfull : OAI.Computability.IntegerMultiplication.Code.Poly
      (fun x : X => [(false, x), (true, x)]) :=
    (hfalse.pair hsing).compose
      OAI.Computability.IntegerMultiplication.Code.Poly.cons
  have heq : pairOf = fun x : X => [(false, x), (true, x)] := by
    funext x
    exact pairOf_eq x
  rw [heq]
  exact hfull

/-- Flat-map `pairOf` over a list of coded labels: for each label its
`false` pair precedes its `true` pair. -/
def expand (xs : List X) : List (Bool × X) :=
  xs.flatMap pairOf

theorem expand_eq_flatten_map (xs : List X) :
    expand xs = (xs.map pairOf).flatten := by
  rfl

theorem expand_poly : OAI.Computability.IntegerMultiplication.Code.Poly (expand (X := X)) := by
  have heq : expand = fun xs : List X => (xs.map pairOf).flatten := by
    funext xs
    exact expand_eq_flatten_map xs
  rw [heq]
  exact (OAI.Computability.IntegerMultiplication.Code.Poly.maps pairOf pairOf_poly).compose Easy.flatten.poly

theorem expand_length (xs : List X) : (expand xs).length = 2 * xs.length := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [expand, pairOf_eq, ih]; omega

theorem expand_nil : expand ([] : List X) = [] := rfl

theorem expand_cons (x : X) (xs : List X) :
    expand (x :: xs) = [(false, x), (true, x)] ++ expand xs := by
  simp [expand, pairOf_eq]

/-! ## Generic: first reference as a singleton list, or empty -/

/-- The first entry of a coded list as a singleton list, or `[]`. -/
def headSingleton (xs : List (Bool × X)) : List (Bool × X) := xs.take 1

theorem headSingleton_eq_cut (xs : List (Bool × X)) :
    headSingleton xs = (cutLists (tally 1, xs)).1 := by
  simp [headSingleton, cutLists, tally]

theorem headSingleton_poly : OAI.Computability.IntegerMultiplication.Code.Poly (headSingleton (X := X)) := by
  have he : Easy (fun xs : List (Bool × X) => ((tally 1, xs) : Tally × List (Bool × X))) := by
    fun_prop
  have hcut : Easy (fun xs : List (Bool × X) => (cutLists (tally 1, xs)).1) :=
    (easy_cut he).fstCompose
  have heq : headSingleton =
      fun xs : List (Bool × X) => (cutLists (tally 1, xs)).1 := by
    funext xs
    exact headSingleton_eq_cut xs
  rw [heq]
  exact hcut.poly

theorem headSingleton_nil : headSingleton ([] : List (Bool × X)) = [] := rfl

theorem headSingleton_cons (y : Bool × X) (ys : List (Bool × X)) :
    headSingleton (y :: ys) = [y] := rfl

theorem headSingleton_length_le_one (xs : List (Bool × X)) :
    (headSingleton xs).length ≤ 1 := by
  simp [headSingleton, List.length_take]

/-! ## Specialisation to `StrokeAnchor.allPairs` -/

variable {p k : ℕ} {hp : 0 < p}

/-- The encoded labels in exact `labelIndex p k` order:
`List.ofFn (fun i => encode ((labelIndex p k).symm i))`. -/
noncomputable def encodedLabels (encode : Lbl p k → X) : List X :=
  List.ofFn fun i => encode ((labelIndex p k).symm i)

/-- The encoded labels are exactly `StrokeAnchor.allLabels` coded by
`encode`: `allLabels` is `(List.finRange _).map (labelIndex p k).symm`,
and `List.ofFn` is that same `finRange` map. -/
theorem encodedLabels_eq_allLabels_map (encode : Lbl p k → X) :
    encodedLabels encode = (StrokeAnchor.allLabels).map encode := by
  apply List.ext_getElem
  · simp [encodedLabels, StrokeAnchor.allLabels]
  · intro i hi hi'
    simp [encodedLabels, StrokeAnchor.allLabels, List.getElem_ofFn]

theorem encodedLabels_length (encode : Lbl p k → X) :
    (encodedLabels encode).length = Fintype.card (Lbl p k) := by
  simp [encodedLabels]

/-- **Order theorem**: `expand` of the encoded labels is exactly
`StrokeAnchor.allPairs` coded by `fun z => (z.1, encode z.2)`:
labels in `labelIndex p k` order (via the `List.ofFn` above), and for
each label the `false` side before the `true` side. -/
theorem expand_encodedLabels_eq_allPairs_map (encode : Lbl p k → X) :
    expand (encodedLabels encode) =
      (StrokeAnchor.allPairs).map (fun z => (z.1, encode z.2)) := by
  rw [encodedLabels_eq_allLabels_map]
  simp only [expand, StrokeAnchor.allPairs, List.map_flatMap, List.flatMap_map]
  apply List.flatMap_congr
  intro u _
  simp [pairOf_eq, Function.comp_def]

theorem expand_encodedLabels_length (encode : Lbl p k → X) :
    (expand (encodedLabels encode)).length = 2 * Fintype.card (Lbl p k) := by
  rw [expand_length, encodedLabels_length]

/-! ## Specialisation: first reference from `pointsList r` -/

variable {r : Key k hp}

/-- The coded point list of `r`. -/
noncomputable def codedPoints (encode : Lbl p k → X) (r : Key k hp) :
    List (Bool × X) :=
  (StrokeAnchor.pointsList r).map fun z => (z.side, encode z.lab)

/-- The first reference of `r`, coded, as a singleton list or empty:
`headSingleton` of the coded `pointsList r`. -/
noncomputable def anchorRefCoded (encode : Lbl p k → X) (r : Key k hp) :
    List (Bool × X) :=
  headSingleton (codedPoints encode r)

theorem anchorRefCoded_length_le_one (encode : Lbl p k → X) (r : Key k hp) :
    (anchorRefCoded encode r).length ≤ 1 :=
  headSingleton_length_le_one _

/-- When `refOf r = some ref`, the coded first reference is exactly the
singleton list of the coded `ref`. -/
theorem anchorRefCoded_of_refOf_some (encode : Lbl p k → X) {ref : Pt r}
    (h : StrokeAnchor.refOf r = some ref) :
    anchorRefCoded encode r = [(ref.side, encode ref.lab)] := by
  unfold anchorRefCoded codedPoints
  cases hpl : StrokeAnchor.pointsList r with
  | nil =>
    exfalso
    simp [StrokeAnchor.refOf, hpl] at h
  | cons z zs =>
    have hz : z = ref := by
      have h' : (StrokeAnchor.pointsList r).head? = some ref := h
      rw [hpl] at h'
      simpa using h'
    subst hz
    simp [hpl, headSingleton]

/-- When `refOf r = none` (no point of `r`), the coded first reference
is the empty list. -/
theorem anchorRefCoded_of_refOf_none (encode : Lbl p k → X)
    (h : StrokeAnchor.refOf r = none) :
    anchorRefCoded encode r = [] := by
  unfold anchorRefCoded codedPoints
  have hpl : StrokeAnchor.pointsList r = [] := by
    have h' : (StrokeAnchor.pointsList r).head? = none := h
    exact List.head?_eq_none_iff.mp h'
  simp [hpl, headSingleton]

/-- General form: the coded first reference is obtained from `refOf r`
by coding the reference into a singleton list, or `[]` for `none`. -/
theorem anchorRefCoded_eq (encode : Lbl p k → X) (r : Key k hp) :
    anchorRefCoded encode r =
      (StrokeAnchor.refOf r).elim [] (fun z => [(z.side, encode z.lab)]) := by
  cases href : StrokeAnchor.refOf r with
  | none =>
    rw [anchorRefCoded_of_refOf_none encode href]
    rfl
  | some ref =>
    rw [anchorRefCoded_of_refOf_some encode href]
    rfl

#print axioms expand_poly
#print axioms headSingleton_poly
#print axioms encodedLabels_eq_allLabels_map
#print axioms expand_encodedLabels_eq_allPairs_map
#print axioms anchorRefCoded_eq
#print axioms anchorRefCoded_of_refOf_some
#print axioms anchorRefCoded_of_refOf_none

end AdaptiveTape.StrokeMinor.AllPairs
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
