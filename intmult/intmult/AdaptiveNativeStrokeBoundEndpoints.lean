/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativeStrokeEndpointFeed
import AdaptiveNativeStrokePrepareBound

/-! # Bound endpoints: `endpointFeed` upgraded to pinned endpoints

Combine, for arbitrary prime `p` and arbitrary `k ≥ 1` (nothing hardcoded,
no term feeds, no prepares):

* `Control.endpointFeed_exact` — `endpointFeed (s, core p k)` is exactly
  `(endpointList hammingRectangle s (List.ofFn (labelIndex p k).symm) l).map
  (fun e => (encLabel e.1, Incidence.key e.2.1))` for the rectangle
  permutation list `l` with `packetKeys (core p k) = l.map Incidence.key`;
* `Control.bookFor_eq` — at `core p k` the reference book is `refBook l`
  for the *same* list `l`;
* `Control.bindTicket_eq` — on `(refBook l, s)` the ticket
  `(a, encLabel e.1, [Incidence.key e.2.1])` binds to exactly
  `(a, encLabel e.1, [pinned e])`.

`boundEndpoints q` is the `Code.Poly` push of `bindTicket` over the
endpoint feed converted to tickets `(tally 0, encLabel e.1, [key e])` with
common data `(bookFor q.2, q.1)`, so it is `Poly` by
`Poly.push`/`bindTicket_poly` composition.  Its exact value at
`(s, core p k)` is `(endpointList hammingRectangle s
(List.ofFn (labelIndex p k).symm) l).map (fun e => (tally 0, encLabel e.1,
[pinned e]))`: one actual pinned endpoint per endpoint, for either side
`s`, both sides using the same rectangle list `l`.

The first tally is `tally 0 = []`, the empty tally of the
`StrokeFanWireSlim40.gateCode` convention (its opcode field with no fan
gate produced here; no `gateCode` is emitted by this wire).
No downstream imports; namespace `AdaptiveTape.StrokeMinor.BoundEndpoints45`.
No `sorry`/`admit`/extra axioms.
-/

namespace AdaptiveTape.StrokeMinor.BoundEndpoints45

open OAI.Computability.IntegerMultiplication.Code
open OAI.Computability.NearSquareRoot.Interchange
open AdaptiveTape.StrokeMinor.Control
open AdaptiveTape.StrokeMinor.EndpointOrder EntryWire PinWire AstraPivot

noncomputable section
set_option maxHeartbeats 740000
set_option synthInstance.maxSize 512

/-- One endpoint code `(encLabel e.1, key e.2.1)` as a preparation ticket
with dummy tally `tally 0`: `(tally 0, encLabel e.1, [key e])`. -/
def boundEndpointTicket (z : LabelCode × Incidence.Key) : PrepTicket :=
  (tally 0, z.1, [z.2])

/-- **The ticket conversion is `Poly`**: constant empty tally, first
projection, and the singleton list of the second projection. -/
theorem boundEndpointTicket_poly : Poly boundEndpointTicket := by
  have sing : Easy (fun z : Incidence.Key => [z]) :=
    (Easy.identity.pair (Easy.const [])).compose Easy.cons
  unfold boundEndpointTicket
  exact ((Easy.const (tally 0)).pair
    (Easy.fst.pair (Easy.snd.compose sing))).poly

/-- The bound endpoints: push `bindTicket` (with side `q.1` and reference
book `bookFor q.2`) over the tickets made from `endpointFeed q`. -/
def boundEndpoints (q : Bool × Core) : List BoundRecord :=
  polyPush bindTicket (((bookFor q.2, q.1)), (endpointFeed q).map boundEndpointTicket)

/-- **`boundEndpoints` is `Poly`**: `Poly.push` of `bindTicket_poly`
composed with the pairing of `bookFor_poly` at `q.2`, the side `q.1`, and
the map of `boundEndpointTicket_poly` over `endpointFeed_poly`. -/
theorem boundEndpoints_poly : Poly boundEndpoints := by
  have hbook : Poly (fun q : Bool × Core => (bookFor q.2, q.1)) :=
    (Easy.snd.poly.compose bookFor_poly).pair Easy.fst.poly
  have htix : Poly (fun q : Bool × Core =>
      (endpointFeed q).map boundEndpointTicket) :=
    endpointFeed_poly.compose
      (Poly.maps boundEndpointTicket boundEndpointTicket_poly)
  exact (hbook.pair htix).compose (Poly.push default default bindTicket_poly)

variable {p k : ℕ} [Fact p.Prime]

/-- **Exact bound endpoints at `core p k`**, for all prime `p`, all
`k ≥ 1` and both sides `s`: `boundEndpoints (s, core p k)` is exactly the
`endpointList` for the selected row/column side mapped to
`fun e => (tally 0, encLabel e.1, [pinned e])`, with the same rectangle
permutation list `l` that `packetKeys (core p k)` maps from. -/
theorem boundEndpoints_exact (hk : 1 ≤ k) :
    ∃ l : List (HammingRectangleKey p k (Fact.out : p.Prime).pos),
      l.Perm Finset.univ.toList ∧
      packetKeys (core p k) = l.map Incidence.key ∧ ∀ s,
      boundEndpoints (s, core p k) =
        (endpointList hammingRectangle s (List.ofFn (labelIndex p k).symm) l).map
          (fun e => (tally 0, encLabel e.1, [pinned e])) := by
  obtain ⟨l, hl, he, hfeed⟩ := endpointFeed_exact (Fact.out : p.Prime).pos hk
  refine ⟨l, hl, he, fun s => ?_⟩
  have hbook : bookFor (core p k) = refBook l := bookFor_eq l he
  unfold boundEndpoints
  rw [hbook, hfeed s]
  simp only [polyPush, List.map_map, Function.comp_def]
  apply List.map_congr_left
  intro e _
  exact bindTicket_eq l hl s e (tally 0)

#print axioms boundEndpointTicket_poly
#print axioms boundEndpoints_poly
#print axioms boundEndpoints_exact

end
end AdaptiveTape.StrokeMinor.BoundEndpoints45
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
