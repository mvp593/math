/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativeStrokeAnchor
import OAI.Computability.IntegerMultiplication.Code.Pace

/-!
# Filtering the encoded all-pairs list down to a rectangle's points (`Poly`)

Per chapters 03–04 of `intmult-handoff/completion-proof` (native predictor /
frame rates), the deterministic anchor selection of
`AdaptiveNativeStrokeAnchor` enumerates every `(side, label)` pair
(`allPairs`) and keeps exactly the rectangle points (`pointsList r`, a
`filterMap` by `toPt?`).  This file realizes that filtering step as
compact polynomial control, uniformly in all parameters (`C`, `X`, `p`,
`k`, the key `r`, the label encoding `encode`, the context `z` and the
predicate wire `f`; nothing is specialised):

* `keepOne f (z, (b, x)) = bif f (z, b, x) then [(b, x)] else []`: the
  per-element singleton/empty test for a supplied
  `f : C × Bool × X → Bool`.
* `filterWire f (z, xs)`: `polyPush (keepOne f)` at common data `z` over
  `xs`, flattened — i.e. `xs.filter (fun e => f (z, e.1, e.2))`.
* `filterWire_poly`: if `f` is `Poly`, so is `filterWire f`
  (`Poly.push` for the pushed singletons, `Easy.flatten` to flatten).
* `filterWire_allPairs_eq_pointsList`: for any encoding
  `encode : Lbl p k → X` and any `f` agreeing, at context `z`, with
  rectangle membership per side
  (`f (z, b, encode u) = decide (u ∈ sources/destinations of
  hammingRectangle r)`), the wire sends the encoded `allPairs` list to
  exactly the encoded `pointsList r`:
  `filterWire f (z, allPairs.map (fun x => (x.1, encode x.2))) =
    (pointsList r).map (fun i => (i.side, encode i.lab))`,
  in `allPairs` order — the same order as `pointsList`.

No downstream imports and no dependencies on other workers' files
beyond the built `AdaptiveNativeStrokeAnchor`.  No
`sorry`/`admit`/extra axioms.
-/

namespace AdaptiveTape.StrokeMinor.PointsWireSlim31

open OAI.Computability.IntegerMultiplication.Code
open OAI.Computability.NearSquareRoot.Interchange
open AdaptiveTape.AstraPivot
open AdaptiveTape.NativeSite.AstraMint

variable {C X : Type} [Codec C] [Codec X] [Inhabited C] [Inhabited X]

/-! ## The per-element keep test and the filtering wire -/

/-- Keep test for one element: singleton `[e]` when `f` accepts
`(z, e.1, e.2)`, else the empty list. -/
def keepOne (f : C × Bool × X → Bool) (q : C × (Bool × X)) : List (Bool × X) :=
  bif f (q.1, q.2.1, q.2.2) then [q.2] else []

/-- **`keepOne` is `Poly` whenever `f` is**: the test is `f` after the
`Easy` reassociation `(z, (b, x)) ↦ (z, b, x)`, and the branches are the
`Easy` singleton and constant-empty maps, combined by `Poly.choose`. -/
theorem keepOne_poly {f : C × Bool × X → Bool} (hf : Poly f) :
    Poly (keepOne f) := by
  have htest : Poly (fun q : C × (Bool × X) => f (q.1, q.2.1, q.2.2)) := by
    have hprep : Poly (fun q : C × (Bool × X) =>
        ((q.1, q.2.1, q.2.2) : C × Bool × X)) := by
      have h : Easy (fun q : C × (Bool × X) =>
          ((q.1, q.2.1, q.2.2) : C × Bool × X)) := by fun_prop
      exact h.poly
    exact hprep.compose hf
  have hsing : Poly (fun q : C × (Bool × X) => [q.2]) := by
    have h : Easy (fun q : C × (Bool × X) => [q.2]) := by fun_prop
    exact h.poly
  have hnil : Poly (fun _ : C × (Bool × X) => ([] : List (Bool × X))) :=
    (Easy.const ([] : List (Bool × X))).poly
  exact htest.choose hsing hnil

/-- The filtering wire on `(z, xs)`: push `keepOne f` over `xs` at
common data `z` and flatten the singleton/empty results. -/
def filterWire (f : C × Bool × X → Bool) (q : C × List (Bool × X)) :
    List (Bool × X) :=
  (polyPush (keepOne f) q).flatten

/-- **`filterWire` is `Poly` whenever `f` is**: `Poly.push` of
`keepOne f` (at the identity preparation of `(z, xs)`), composed with
the `Easy` flatten. -/
theorem filterWire_poly {f : C × Bool × X → Bool} (hf : Poly f) :
    Poly (filterWire f) := by
  have hpush : Poly (polyPush (keepOne f)) :=
    Poly.push (f := keepOne f) (default : C) (default : Bool × X)
      (keepOne_poly hf)
  have hprep : Poly (fun q : C × List (Bool × X) =>
      ((q.1, q.2) : C × List (Bool × X))) := by
    have h : Easy (fun q : C × List (Bool × X) =>
        ((q.1, q.2) : C × List (Bool × X))) := by fun_prop
    exact h.poly
  have hflat : Poly (fun q : C × List (Bool × X) =>
      (polyPush (keepOne f) q).flatten) :=
    (hprep.compose hpush).compose (Easy.flatten (X := Bool × X)).poly
  exact hflat

/-- Exact unfolding: the wire is the list filter by `f` at context `z`. -/
theorem filterWire_eq_filter (f : C × Bool × X → Bool) (z : C)
    (xs : List (Bool × X)) :
    filterWire f (z, xs) = xs.filter (fun e => f (z, e.1, e.2)) := by
  have hmain : ∀ ys : List (Bool × X),
      (ys.map (fun e => bif f (z, e.1, e.2) then [e] else [])).flatten =
        ys.filter (fun e => f (z, e.1, e.2)) := by
    intro ys
    induction ys with
    | nil => rfl
    | cons e ys ih =>
      cases h : f (z, e.1, e.2) with
      | false =>
        rw [List.map_cons, List.flatten_cons]
        have hb : (bif f (z, e.1, e.2) then [e] else ([] : List (Bool × X))) = [] := by
          rw [h]
          rfl
        rw [hb, List.nil_append, ih,
          List.filter_cons_of_neg (by simp [h])]
      | true =>
        rw [List.map_cons, List.flatten_cons]
        have hb : (bif f (z, e.1, e.2) then [e] else ([] : List (Bool × X))) = [e] := by
          rw [h]
          rfl
        rw [hb, List.singleton_append, ih,
          List.filter_cons_of_pos (by simp [h])]
  simp only [filterWire, polyPush, keepOne]
  rw [hmain]

/-- Length control: filtering never grows the list. -/
theorem filterWire_length_le (f : C × Bool × X → Bool) (z : C)
    (xs : List (Bool × X)) :
    (filterWire f (z, xs)).length ≤ xs.length := by
  rw [filterWire_eq_filter]
  exact List.length_filter_le _ _

/-! ## Specialisation to `StrokeAnchor.allPairs` / `pointsList` -/

variable {p k : ℕ} {hp : 0 < p} {r : Key k hp} {encode : Lbl p k → X}

/-- Generic list identity behind the specialisation: for any list `l`
of `(side, label)` pairs, `filterMap (toPt? r)` followed by encoding
each point equals mapping `l` by the encoding and then filtering by
`f` at `z`, provided `f` agrees with rectangle membership per side. -/
theorem filterMap_toPt?_map_eq_filter (f : C × Bool × X → Bool) (z : C)
    (hf : ∀ (b : Bool) (u : Lbl p k),
      f (z, b, encode u) =
        decide (u ∈ if b then (hammingRectangle r).destinations
          else (hammingRectangle r).sources))
    (l : List (Bool × Lbl p k)) :
    (l.filterMap (StrokeAnchor.toPt? r)).map
        (fun i => (i.side, encode i.lab)) =
      (l.map (fun x => (x.1, encode x.2))).filter
        (fun e => f (z, e.1, e.2)) := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    obtain ⟨b, u⟩ := x
    by_cases h : u ∈ if b then (hammingRectangle r).destinations
        else (hammingRectangle r).sources
    · have hfx : f (z, b, encode u) = true := by rw [hf b u]; simp [h]
      simp [StrokeAnchor.toPt?, h, hfx, ih]
    · have hfx : f (z, b, encode u) = false := by rw [hf b u]; simp [h]
      simp [StrokeAnchor.toPt?, h, hfx, ih]

/-- **Exact specialisation**: for any encoding `encode` of labels and
any predicate wire `f` agreeing at context `z` with rectangle
membership per side of `hammingRectangle r`, the filtering wire sends
the encoded `StrokeAnchor.allPairs` list to exactly the encoded
`StrokeAnchor.pointsList r`, in order. -/
theorem filterWire_allPairs_eq_pointsList (f : C × Bool × X → Bool) (z : C)
    (hf : ∀ (b : Bool) (u : Lbl p k),
      f (z, b, encode u) =
        decide (u ∈ if b then (hammingRectangle r).destinations
          else (hammingRectangle r).sources)) :
    filterWire f (z, StrokeAnchor.allPairs.map (fun x => (x.1, encode x.2))) =
      (StrokeAnchor.pointsList r).map (fun i => (i.side, encode i.lab)) := by
  rw [filterWire_eq_filter]
  exact (filterMap_toPt?_map_eq_filter f z hf StrokeAnchor.allPairs).symm

/-- Length readback: the filtered encoded list has exactly the number
of points of the rectangle. -/
theorem filterWire_allPairs_length (f : C × Bool × X → Bool) (z : C)
    (hf : ∀ (b : Bool) (u : Lbl p k),
      f (z, b, encode u) =
        decide (u ∈ if b then (hammingRectangle r).destinations
          else (hammingRectangle r).sources)) :
    (filterWire f (z, StrokeAnchor.allPairs.map
      (fun x => (x.1, encode x.2)))).length =
      (StrokeAnchor.pointsList r).length := by
  rw [filterWire_allPairs_eq_pointsList f z hf, List.length_map]

#print axioms keepOne_poly
#print axioms filterWire_poly
#print axioms filterWire_eq_filter
#print axioms filterWire_length_le
#print axioms filterMap_toPt?_map_eq_filter
#print axioms filterWire_allPairs_eq_pointsList
#print axioms filterWire_allPairs_length

end AdaptiveTape.StrokeMinor.PointsWireSlim31
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
