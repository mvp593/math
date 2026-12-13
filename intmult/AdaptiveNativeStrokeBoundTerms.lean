/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativeStrokePrepareBound
import AdaptiveNativeStrokeTermFeed

/-! # Bound rank terms: `termFeed` keys upgraded to pinned endpoints

Combine, for arbitrary prime `p` and arbitrary `k ≥ 1` (nothing hardcoded):

* `Control.termFeed_exact` — `termFeed s (core p k)` is exactly the coded
  image of `rankList hammingRectangle s (selectedAt p k s) (List.ofFn id) rs`:
  one term `(tally t.1.val, encLabel (selectedAt p k s t.1), [])` for
  `t.2 = none`, and `(tally t.1.val, encLabel (selectedAt p k s t.1),
  [Incidence.key b.val])` for `t.2 = some b`;
* `Control.bookFor_eq` — at `core p k` the reference book is `refBook rs` for
  the *same* rectangle permutation list `rs`;
* `Control.bindTicket_eq` — on `(refBook rs, s)` a singleton-key ticket for
  the endpoint `e` binds to exactly `(a, encLabel e.1, [pinned e])`.

`boundTerms s` is the `Code.Poly` push of `bindTicket` over `termFeed s`
with common data `(bookFor q, s)`, so it is `Poly` by
`Poly.push`/`bindTicket_poly` composition.  Its exact value at `core p k`
is the image of the actual `rankList` under
`t ↦ (tally t.1.val, encLabel (selectedAt p k s t.1),
t.2.toList.map (fun b => pinned ⟨selectedAt p k s t.1, b⟩))`:
the `none` term contributes `[]`, and each `some b` contributes the single
actual pinned endpoint `[pinned ⟨selectedAt p k s t.1, b⟩]` for the selected
row (`s = true`) or column (`s = false`) label at `t.1`.

No gate opcodes occur here (no `StrokeFanWireSlim40.gate` is produced), so
the `StrokeFanWireSlim40.gateCode` convention is vacuous for this output.
No downstream imports; namespace `AdaptiveTape.StrokeMinor.BoundTerms44`.
-/

namespace AdaptiveTape.StrokeMinor.BoundTerms44

open OAI.Computability.IntegerMultiplication.Code
open OAI.Computability.NearSquareRoot.Interchange
open AdaptiveTape.StrokeMinor.Control
open AdaptiveTape.StrokeMinor.EndpointOrder EntryWire

noncomputable section
set_option maxHeartbeats 720000
set_option synthInstance.maxSize 512

/-- The bound rank terms: push `bindTicket` (with side `s` and reference
book `bookFor q`) over the coded rank terms `termFeed s q`. -/
def boundTerms (s : Bool) (q : Core) : List BoundRecord :=
  polyPush bindTicket (((bookFor q, s)), termFeed s q)

/-- **`boundTerms s` is `Poly`**: `Poly.push` of `bindTicket_poly` composed
with the pairing of `bookFor_poly`, the constant side `s`, and
`termFeed_poly s`. -/
theorem boundTerms_poly (s : Bool) : Poly (boundTerms s) :=
  ((bookFor_poly.pair (Easy.const s).poly).pair (termFeed_poly s)).compose
    (Poly.push default default bindTicket_poly)

variable {p k : ℕ} [Fact p.Prime]

/-- **Exact bound terms at `core p k`**, for all `p` prime, all `k ≥ 1` and
both sides `s`: `boundTerms s (core p k)` is exactly the `rankList` for the
selected row/column labels, with `t.2 = none` contributing `[]` and
`t.2 = some b` contributing the one actual pinned endpoint
`pinned ⟨selectedAt p k s t.1, b⟩`. -/
theorem boundTerms_exact (hk : 1 ≤ k) :
    ∃ rs : List (HammingRectangleKey p k (Fact.out : p.Prime).pos),
      rs.Perm Finset.univ.toList ∧
      packetKeys (core p k) = rs.map Incidence.key ∧ ∀ s,
      boundTerms s (core p k) =
        (rankList hammingRectangle s (selectedAt p k s) (List.ofFn id) rs).map
          (fun t => (tally t.1.val, encLabel (selectedAt p k s t.1),
            t.2.toList.map (fun b => pinned ⟨selectedAt p k s t.1, b⟩))) := by
  obtain ⟨rs, hr, he, hfeed⟩ := termFeed_exact (Fact.out : p.Prime).pos hk
  refine ⟨rs, hr, he, fun s => ?_⟩
  have hbook : bookFor (core p k) = refBook rs := bookFor_eq rs he
  unfold boundTerms
  rw [hbook, hfeed s]
  simp only [polyPush, List.map_map, Function.comp_def]
  apply List.map_congr_left
  intro t _
  cases hb : t.2 with
  | none =>
    simp [bindTicket, VisitKeysSlim35.polyFlat, hb]
  | some b =>
    simp only [hb, Option.toList_some, List.map_cons, List.map_nil]
    exact bindTicket_eq rs hr s ⟨selectedAt p k s t.1, b⟩ (tally t.1.val)

#print axioms boundTerms_poly
#print axioms boundTerms_exact

end
end AdaptiveTape.StrokeMinor.BoundTerms44
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
