/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativeStrokeCheckKey
import AdaptiveNativeStrokeEndpointOrder

/-!
# Incident-key filter for the actual `StageRoute` endpoint controls

Per chapters 03–04 of `intmult-handoff/completion-proof` (native predictor
repair / native frame rates), the endpoint controls for one label `v` on
one side enumerate, for every rectangle key `b` in an explicit list
`Blist`, exactly those `b` incident to `v` for `hammingRectangle`
(`StrokeEndpointOrder.incidentKeys`).  This file realizes that filtering
as compact polynomial control, uniformly in all parameters (`p`, `k`,
`hp`, the side, the label `v` and the rectangle list `Blist`; nothing is
specialised):

* `incidentFilter` on `((tally k, side, encLabel v), Blist.map key)`
  keeps, in `Blist` order, the encoded rectangle keys `key b` for which
  `StrokeCheckKey.accepts ((tally k, key b), side, encLabel v)` holds;
* `incidentFilter_poly`: it is `Code.Poly` (a `polyPush` of a per-element
  singleton/empty test built from `accepts`, flattened);
* `incidentFilter_eq`: it equals exactly
  `(StrokeEndpointOrder.incidentKeys hammingRectangle side v Blist).map
  (fun b => key b.1)`.

No downstream imports and no dependence on other workers' files beyond
the built `AdaptiveNativeStrokeCheckKey` / `AdaptiveNativeStrokeEndpointOrder`.
No `sorry`/`admit`/extra axioms.
-/

namespace AdaptiveTape.StrokeMinor.IncidentFilterSlim39

open OAI.Computability.IntegerMultiplication.Code
open OAI.Computability.NearSquareRoot
open OAI.Computability.NearSquareRoot.Interchange
open AdaptiveTape.StrokeMinor.Incidence
open AdaptiveTape.StrokeMinor.PinWire
open AdaptiveTape.StrokeMinor.EntryWire
open AdaptiveTape.StrokeMinor.EndpointOrder

noncomputable section
set_option maxHeartbeats 800000

variable {p k : ℕ} {hp : 0 < p}

/-- Common context for one endpoint control: the width tally, the side
and the encoded label. -/
abbrev Ctx := Tally × Bool × LabelCode

/-- Per-element test: keep the encoded rectangle key itself when
`accepts` accepts it at this side and label, else contribute nothing. -/
def keepOne (q : Ctx × Key) : List Key :=
  bif accepts ((q.1.1, q.2), q.1.2.1, q.1.2.2) then [q.2] else []

/-- **`keepOne` is `Poly`**: the test is `accepts` after an `Easy`
reassociation `((t, s, e), kr) ↦ ((t, kr), s, e)`, and the branches are
the `Easy` singleton and constant-empty maps, combined by `Poly.choose`. -/
theorem keepOne_poly : Poly keepOne := by
  have hprep : Poly (fun q : Ctx × Key =>
      (((q.1.1, q.2), q.1.2.1, q.1.2.2) : Request × Bool × LabelCode)) := by
    have h : Easy (fun q : Ctx × Key =>
        (((q.1.1, q.2), q.1.2.1, q.1.2.2) : Request × Bool × LabelCode)) := by
      fun_prop
    exact h.poly
  have htest : Poly (fun q : Ctx × Key =>
      accepts (((q.1.1, q.2), q.1.2.1, q.1.2.2))) :=
    hprep.compose accepts_poly
  have hsing : Poly (fun q : Ctx × Key => [q.2]) := by
    have h : Easy (fun q : Ctx × Key => [q.2]) := by fun_prop
    exact h.poly
  have hnil : Poly (fun _ : Ctx × Key => ([] : List Key)) :=
    (Easy.const ([] : List Key)).poly
  exact htest.choose hsing hnil

/-- The incident-key filter on `(context, encoded rectangle keys)`:
push `keepOne` over the key list at the common context and flatten the
singleton/empty results. -/
def incidentFilter (q : Ctx × List Key) : List Key :=
  (polyPush keepOne q).flatten

/-- **`incidentFilter` is `Poly`**: `Poly.push` of `keepOne` at the
identity preparation, composed with the `Easy` flatten. -/
theorem incidentFilter_poly : Poly incidentFilter := by
  have hpush : Poly (polyPush keepOne) :=
    Poly.push (f := keepOne) (default : Ctx) (default : Key) keepOne_poly
  have hprep : Poly (fun q : Ctx × List Key =>
      ((q.1, q.2) : Ctx × List Key)) := by
    have h : Easy (fun q : Ctx × List Key =>
        ((q.1, q.2) : Ctx × List Key)) := by fun_prop
    exact h.poly
  exact (hprep.compose hpush).compose (Easy.flatten (X := Key)).poly

/-- One rectangle contributes `[key b]` exactly when it is incident to
`v` on this side of `hammingRectangle`, matching `incidentOption`. -/
theorem keepOne_eq_incidentOption (side : Bool) (v : AstraPivot.Lbl p k)
    (b : Interchange.HammingRectangleKey p k hp) :
    keepOne ((tally k, side, encLabel v), key b) =
      ((incidentOption hammingRectangle side v b).toList.map
        (fun x => key x.1)) := by
  by_cases h : v ∈ if side then (hammingRectangle b).destinations
      else (hammingRectangle b).sources
  · have ha : accepts ((tally k, key b), side, encLabel v) = true := by
      rw [accepts_eq]
      simp [h]
    simp [keepOne, incidentOption, h, ha]
  · have ha : accepts ((tally k, key b), side, encLabel v) = false := by
      rw [accepts_eq]
      simp [h]
    simp [keepOne, incidentOption, h, ha]

/-- **Exact endpoint semantics**: on the encoded inputs
`(tally k, side, encLabel v)` and `Blist.map key`, the filter returns
precisely the encoded keys of `incidentKeys hammingRectangle side v
Blist`, in list order. -/
theorem incidentFilter_eq (side : Bool) (v : AstraPivot.Lbl p k)
    (Blist : List (Interchange.HammingRectangleKey p k hp)) :
    incidentFilter ((tally k, side, encLabel v), Blist.map key) =
      (incidentKeys hammingRectangle side v Blist).map (fun b => key b.1) := by
  induction Blist with
  | nil => rfl
  | cons b rest ih =>
    rw [show ((b :: rest).map key) = key b :: rest.map key from rfl]
    have hhead : incidentFilter ((tally k, side, encLabel v), key b :: rest.map key) =
        keepOne ((tally k, side, encLabel v), key b) ++
          incidentFilter ((tally k, side, encLabel v), rest.map key) := by
      simp [incidentFilter, polyPush]
    rw [hhead, ih, keepOne_eq_incidentOption side v b]
    by_cases h : v ∈ if side then (hammingRectangle b).destinations
        else (hammingRectangle b).sources
    · have hopt : incidentOption hammingRectangle side v b =
          some ⟨b, h⟩ := by simp [incidentOption, h]
      simp [incidentKeys, hopt]
    · have hopt : incidentOption hammingRectangle side v b = none := by
        simp [incidentOption, h]
      simp [incidentKeys, hopt]

#print axioms keepOne_poly
#print axioms incidentFilter_poly
#print axioms keepOne_eq_incidentOption
#print axioms incidentFilter_eq

end

end AdaptiveTape.StrokeMinor.IncidentFilterSlim39
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
