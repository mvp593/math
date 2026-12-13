/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativeStrokeCheckKey
import AdaptiveNativeStrokeEndpointOrder
import OAI.Computability.IntegerMultiplication.Code.Pace

/-!
# Poly rank-term codes from an assumed incident-key oracle (chapters 03–04)

An assumed `Code.Poly` oracle
`f : (Tally × Bool × List Incidence.Key) × PinWire.LabelCode → List Incidence.Key`
returns, on `((tally k, side, Blist.map key), encLabel v)`, exactly the
incident keys of `hammingRectangle` at the label `v` on `side`, in
`StrokeEndpointOrder.incidentKeys` order for `Blist`.  Building on this
oracle (whose own proof is *not* part of this file), this file constructs,
uniformly in `p k hp side sel Blist Hlist` and any tag function
`tag : H → Tally`:

* `block f` — one rank block per selector: the singleton term
  `(tag s, encLabel (sel s), [])` followed by one triple
  `(tag s, encLabel (sel s), [key b])` per incident key `b`, in
  `incidentKeys` order;
* `termCodes f` — the `Poly` flattening (push `block` over the coded
  selector list, then `List.flatten`) of those blocks, giving exactly
  `(rankList …).map (fun t => (tag t.1, encLabel (sel t.1),
  t.2.toList.map (fun b => key b.val)))`.

`f` is only assumed (`hf : Poly f`, and the semantic specification
`hspec` for the readback theorem); no proof of `f` is claimed here.
Namespace `AdaptiveTape.StrokeMinor.TermCodes39`.  No downstream imports.
-/

namespace AdaptiveTape.StrokeMinor.TermCodes39

open OAI.Computability.IntegerMultiplication.Code
open OAI.Computability.NearSquareRoot.Interchange
open AdaptiveTape.StrokeMinor.Incidence PinWire EntryWire
open AdaptiveTape.StrokeMinor.EndpointOrder

noncomputable section

variable {p k : ℕ} {hp : 0 < p} {H : Type*}
variable (f : (Tally × Bool × List Incidence.Key) × PinWire.LabelCode → List Incidence.Key)
variable (tag : H → Tally) (sel : H → Label p (2 ^ k))

/-- One rank block: the singleton `none` term first, then one triple per
key returned by the oracle `f`, each as a singleton key list.  The input
selector code is `(tag, encLabel)` paired as `q.2`. -/
def block (q : (Tally × Bool × List Incidence.Key) × (Tally × PinWire.LabelCode)) :
    List (Tally × PinWire.LabelCode × List Incidence.Key) :=
  (q.2.1, q.2.2, []) ::
    (f (q.1, q.2.2)).map (fun kk => (q.2.1, q.2.2, [kk]))

/-- **`block` is `Poly`** from `Poly f`: the tail list is `polyPush` of the
triple constructor over the oracle output, the head is reattached by
`Poly.cons`. -/
theorem block_poly (hf : Poly f) : Poly (block f) := by
  have hsing : Poly (fun q : (Tally × Bool × List Incidence.Key) × (Tally × PinWire.LabelCode) =>
      (q.2.1, q.2.2, ([] : List Incidence.Key))) := by fun_prop
  have htail : Poly (fun q : (Tally × Bool × List Incidence.Key) × (Tally × PinWire.LabelCode) =>
      (f (q.1, q.2.2)).map (fun kk => (q.2.1, q.2.2, [kk]))) := by
    have hprep : Poly (fun q : (Tally × Bool × List Incidence.Key) × (Tally × PinWire.LabelCode) =>
        ((q.2.1, q.2.2), f (q.1, q.2.2))) := by
      have h1 : Poly (fun q : (Tally × Bool × List Incidence.Key) × (Tally × PinWire.LabelCode) =>
          (q.2.1, q.2.2)) := by fun_prop
      have h2 : Poly (fun q : (Tally × Bool × List Incidence.Key) × (Tally × PinWire.LabelCode) =>
          (q.1, q.2.2)) := by fun_prop
      exact h1.pair (h2.compose hf)
    have htriple : Poly (fun r : (Tally × PinWire.LabelCode) × Incidence.Key =>
        (r.1.1, r.1.2, [r.2])) := by fun_prop
    have hpush : Poly (polyPush (fun r : (Tally × PinWire.LabelCode) × Incidence.Key =>
        (r.1.1, r.1.2, [r.2]))) :=
      Poly.push (([] : Tally), ([] : PinWire.LabelCode)) (([], []) : Incidence.Key) htriple
    have heq : (fun q : (Tally × Bool × List Incidence.Key) × (Tally × PinWire.LabelCode) =>
        (f (q.1, q.2.2)).map (fun kk => (q.2.1, q.2.2, [kk]))) =
        fun q => polyPush (fun r : (Tally × PinWire.LabelCode) × Incidence.Key =>
          (r.1.1, r.1.2, [r.2])) ((q.2.1, q.2.2), f (q.1, q.2.2)) := rfl
    rw [heq]
    exact hprep.compose hpush
  have heq : block f = fun q : (Tally × Bool × List Incidence.Key) × (Tally × PinWire.LabelCode) =>
      (q.2.1, q.2.2, ([] : List Incidence.Key)) ::
        (f (q.1, q.2.2)).map (fun kk => (q.2.1, q.2.2, [kk])) := rfl
  rw [heq]
  exact (hsing.pair htail).compose Poly.cons

/-- All rank terms, coded: push `block f` over the coded selector list and
flatten. -/
def termCodes (q : (Tally × Bool × List Incidence.Key) × List (Tally × PinWire.LabelCode)) :
    List (Tally × PinWire.LabelCode × List Incidence.Key) :=
  (polyPush (block f) q).flatten

/-- **`termCodes` is `Poly`** from `Poly f`: `Poly.push` of `block` composed
with `Easy.flatten`. -/
theorem termCodes_poly (hf : Poly f) : Poly (termCodes f) :=
  (Poly.push (([] : Tally), false, ([] : List Incidence.Key))
    (([] : Tally), ([] : PinWire.LabelCode)) (block_poly f hf)).compose Easy.flatten.poly

variable {Blist : List (HammingRectangleKey p k hp)}

/-- The semantic specification assumed of the oracle `f`: on the coded
rectangle library `Blist.map key` and the coded label `encLabel v`, it
returns the incident keys at `v` on `side`, in `incidentKeys` order. -/
def Spec (side : Bool) : Prop :=
  ∀ v : Label p (2 ^ k), f ((tally k, side, Blist.map key), encLabel v) =
    (incidentKeys hammingRectangle side v Blist).map (fun b => key b.val)

/-- Semantic readback of one block: it is exactly the coded image of
`rankTerms` at the selector `s`. -/
theorem block_eq (side : Bool) (hspec : Spec f (Blist := Blist) side) (s : H) :
    block f ((tally k, side, Blist.map key), (tag s, encLabel (sel s))) =
      (rankTerms hammingRectangle side sel s Blist).map
        (fun t => (tag t.1, encLabel (sel t.1), t.2.toList.map (fun b => key b.val))) := by
  have hf := hspec (sel s)
  simp only [block, rankTerms, List.map_cons, List.map_map, Function.comp_def,
    Option.toList_some, Option.toList_none, List.map_nil, List.map_cons, List.map_nil]
  rw [hf]
  simp [List.map_map]

/-- **Exact rank-term coding**: on `((tally k, side, Blist.map key),
Hlist.map (fun i => (tag i, encLabel (sel i))))`, `termCodes f` returns
exactly `rankList` mapped by the term code. -/
theorem termCodes_eq (side : Bool) (hspec : Spec f (Blist := Blist) side) (Hlist : List H) :
    termCodes f ((tally k, side, Blist.map key),
        Hlist.map (fun i => (tag i, encLabel (sel i)))) =
      (rankList hammingRectangle side sel Hlist Blist).map
        (fun t => (tag t.1, encLabel (sel t.1), t.2.toList.map (fun b => key b.val))) := by
  induction Hlist with
  | nil => rfl
  | cons s ss ih =>
    simp only [termCodes, polyPush, List.map_cons, List.flatten_cons,
      List.map_map] at ih ⊢
    rw [block_eq f tag sel side hspec s, ih]
    simp only [rankList, List.flatMap_cons, List.map_append]

#print axioms block_poly
#print axioms termCodes_poly
#print axioms block_eq
#print axioms termCodes_eq

end

end AdaptiveTape.StrokeMinor.TermCodes39
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
