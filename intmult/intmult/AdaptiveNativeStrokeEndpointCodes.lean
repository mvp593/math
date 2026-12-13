/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativeStrokeEndpointOrder
import AdaptiveNativeStrokeVisitKeys
import AdaptiveNativeStrokeIncident
import AdaptiveNativeStrokePinWire
import AdaptiveNativeStrokeEntryWire

/-!
# Poly endpoint codes for the actual `hammingRectangle` stage route

Per chapters 03-04 of `intmult-handoff/completion-proof`, the stage route
enumerates endpoints by label blocks: for each label `v` (in `Llist` order)
the incident rectangle keys at `v` are taken in `Blist` order
(`StrokeEndpointOrder.endpointList`).  This file builds the Poly code for
that enumeration on packed inputs, assuming an incident-filter Poly `f`

`f : (Tally × Bool × List Incidence.Key) × PinWire.LabelCode → List Incidence.Key`

which (hypothesis `hf_exact` below, *not* proved here) returns, on
`((tally k, side, Blist.map Incidence.key), EntryWire.encLabel v)`, exactly
the incident keys at `v` in `incidentKeys` order for `hammingRectangle`:

`f ((tally k, side, Blist.map key), encLabel v)
  = (incidentKeys hammingRectangle side v Blist).map (fun b => key b.1)`.

The constructed Poly tags each returned key with the label code it came
from (`taggedKeys`, via `polyPush`) and concatenates the label blocks
(`StrokeVisitKeys.polyFlat`).  On the packed Hamming inputs it gives
exactly

`(endpointList hammingRectangle side Llist Blist).map
   (fun e => (encLabel e.1, key e.2.1))`.

All parameters `p k hp side Blist Llist` vary; nothing is hardcoded.
No downstream imports.  No `sorry`/`admit`/extra axioms.
-/

namespace AdaptiveTape.StrokeMinor.EndpointCodesSlim39

open OAI.Computability.IntegerMultiplication.Code
open OAI.Computability.NearSquareRoot
open OAI.Computability.NearSquareRoot.Interchange
open AdaptiveTape.StrokeMinor.EndpointOrder
open AdaptiveTape.StrokeMinor.VisitKeysSlim35
open AdaptiveTape.StrokeMinor.Incidence
open AdaptiveTape.StrokeMinor.PinWire
open AdaptiveTape.StrokeMinor.EntryWire

noncomputable section

variable {p k : ℕ} {hp : 0 < p}

/-- Tag every key returned by `f` at one label with that label's code:
`taggedKeys f (c, lc) = (f (c, lc)).map (fun key => (lc, key))`. -/
def taggedKeys
    (f : (Tally × Bool × List Incidence.Key) × PinWire.LabelCode → List Incidence.Key)
    (q : (Tally × Bool × List Incidence.Key) × PinWire.LabelCode) :
    List (PinWire.LabelCode × Incidence.Key) :=
  (f q).map (fun key => (q.2, key))

/-- **The per-label tagging step is `Poly`** whenever `f` is: it is
`polyPush` of the identity pair over the label code, after preparing
`(q.2, f q)`. -/
theorem taggedKeys_poly
    {f : (Tally × Bool × List Incidence.Key) × PinWire.LabelCode → List Incidence.Key}
    (hf : Poly f) : Poly (taggedKeys f) := by
  have hpush : Poly (polyPush
      (fun q : PinWire.LabelCode × Incidence.Key => q)) :=
    Poly.push ([] : PinWire.LabelCode) (([], []) : Incidence.Key)
      (by fun_prop)
  have hprep : Poly (fun q : (Tally × Bool × List Incidence.Key) × PinWire.LabelCode =>
      (q.2, f q)) :=
    Easy.snd.poly.pair hf
  have heq : taggedKeys f = fun q =>
      polyPush (fun q : PinWire.LabelCode × Incidence.Key => q) (q.2, f q) := by
    funext q
    simp [taggedKeys, polyPush]
  rw [heq]
  exact hprep.compose hpush

/-- The endpoint code: concatenate, over the packed label codes, the
tagged incident keys of each label.  This is `polyFlat` of `taggedKeys f`. -/
def endpointCodes
    (f : (Tally × Bool × List Incidence.Key) × PinWire.LabelCode → List Incidence.Key)
    (q : (Tally × Bool × List Incidence.Key) × List PinWire.LabelCode) :
    List (PinWire.LabelCode × Incidence.Key) :=
  polyFlat (taggedKeys f) q

/-- **`endpointCodes` is `Poly`** whenever the assumed incident filter
`f` is `Poly`: `polyFlat` of the Poly tagging step. -/
theorem endpointCodes_poly
    {f : (Tally × Bool × List Incidence.Key) × PinWire.LabelCode → List Incidence.Key}
    (hf : Poly f) : Poly (endpointCodes f) := by
  unfold endpointCodes
  exact polyFlat_poly (([] : Tally), false, ([] : List Incidence.Key))
    ([] : PinWire.LabelCode) (taggedKeys_poly hf)

/-- Exact per-label block: on the packed Hamming inputs, the tagged keys
at label `v` are exactly the incident keys at `v` paired with `encLabel v`. -/
theorem taggedKeys_exact
    {f : (Tally × Bool × List Incidence.Key) × PinWire.LabelCode → List Incidence.Key}
    (hf : ∀ (side : Bool) (v : Label p (2 ^ k))
        (Blist : List (HammingRectangleKey p k hp)),
      f ((tally k, side, Blist.map Incidence.key), EntryWire.encLabel v) =
        (incidentKeys hammingRectangle side v Blist).map
          (fun b => Incidence.key b.1))
    (side : Bool) (v : Label p (2 ^ k))
    (Blist : List (HammingRectangleKey p k hp)) :
    taggedKeys f ((tally k, side, Blist.map Incidence.key), EntryWire.encLabel v) =
      (incidentKeys hammingRectangle side v Blist).map
        (fun b => (EntryWire.encLabel v, Incidence.key b.1)) := by
  unfold taggedKeys
  rw [hf side v Blist, List.map_map]
  rfl

/-- **Exact endpoint codes for `hammingRectangle`**: on
`((tally k, side, Blist.map key), Llist.map encLabel)` the Poly
`endpointCodes f` returns exactly the endpoint enumeration
`endpointList hammingRectangle side Llist Blist` coded by
`fun e => (encLabel e.1, key e.2.1)`. -/
theorem endpointCodes_exact
    {f : (Tally × Bool × List Incidence.Key) × PinWire.LabelCode → List Incidence.Key}
    (hf : ∀ (side : Bool) (v : Label p (2 ^ k))
        (Blist : List (HammingRectangleKey p k hp)),
      f ((tally k, side, Blist.map Incidence.key), EntryWire.encLabel v) =
        (incidentKeys hammingRectangle side v Blist).map
          (fun b => Incidence.key b.1))
    (side : Bool) (Llist : List (Label p (2 ^ k)))
    (Blist : List (HammingRectangleKey p k hp)) :
    endpointCodes f ((tally k, side, Blist.map Incidence.key),
        Llist.map EntryWire.encLabel) =
      (endpointList hammingRectangle side Llist Blist).map
        (fun e => (EntryWire.encLabel e.1, Incidence.key e.2.1)) := by
  induction Llist with
  | nil => rfl
  | cons v Llist ih =>
    have ih2 : List.flatMap
        (fun x => taggedKeys f ((tally k, side, Blist.map Incidence.key), x))
        (Llist.map EntryWire.encLabel) =
        (endpointList hammingRectangle side Llist Blist).map
          (fun e => (EntryWire.encLabel e.1, Incidence.key e.2.1)) := ih
    have hblock : taggedKeys f
        ((tally k, side, Blist.map Incidence.key), EntryWire.encLabel v) =
        ((incidentKeys hammingRectangle side v Blist).map (Sigma.mk v)).map
          (fun e => (EntryWire.encLabel e.1, Incidence.key e.2.1)) := by
      rw [taggedKeys_exact hf side v Blist, List.map_map]
      rfl
    simp only [List.map_cons, endpointCodes, polyFlat, List.flatMap_cons]
    rw [ih2, hblock]
    unfold endpointList
    simp only [List.flatMap_cons, List.map_append]

/-- Length of the endpoint codes equals the length of the endpoint list. -/
theorem endpointCodes_length
    {f : (Tally × Bool × List Incidence.Key) × PinWire.LabelCode → List Incidence.Key}
    (hf : ∀ (side : Bool) (v : Label p (2 ^ k))
        (Blist : List (HammingRectangleKey p k hp)),
      f ((tally k, side, Blist.map Incidence.key), EntryWire.encLabel v) =
        (incidentKeys hammingRectangle side v Blist).map
          (fun b => Incidence.key b.1))
    (side : Bool) (Llist : List (Label p (2 ^ k)))
    (Blist : List (HammingRectangleKey p k hp)) :
    (endpointCodes f ((tally k, side, Blist.map Incidence.key),
        Llist.map EntryWire.encLabel)).length =
      (endpointList hammingRectangle side Llist Blist).length := by
  rw [endpointCodes_exact hf side Llist Blist, List.length_map]

#print axioms taggedKeys_poly
#print axioms endpointCodes_poly
#print axioms taggedKeys_exact
#print axioms endpointCodes_exact
#print axioms endpointCodes_length

end

end AdaptiveTape.StrokeMinor.EndpointCodesSlim39
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
