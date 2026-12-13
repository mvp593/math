/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativeStrokeFanWire
import AdaptiveNativeStrokeGather
import AdaptiveNativePriceStep
import OAI.Computability.IntegerMultiplication.Code.Pace

/-! # Coded `StrokeGather.gather` lists as `Poly` physical wires

Mirror of `AdaptiveNativeStrokeFanWire` (chapters 03–04 of
`intmult-handoff/completion-proof`) for `StrokeGather.gather` on **both**
sides, reusing `StrokeFanWireSlim40.gateCode`.  All parameters `p k n m`
vary; nothing is hardcoded.

`StrokeGather.stroke side b a c` is `[]` when `a = b`, and otherwise
`[.across b, .feed a b c, .across b]` for `side = false` and
`[.across a, .feed a b c, .across a]` for `side = true`.

Given the Bool `side`, the anchor tally `tally (axisIndex p k b).val`, and
the ordered list of `(tally (axisIndex p k a).val, tally (φ (spike a)).val)`
over `L`, the `Poly` wire `gatherWire` outputs exactly
`(StrokeGather.gather side b φ L).map gateCode`.

Strengthening (`off-anchor-only` coefficient agreement): the coefficient
tally for an entry `a ≠ b` need only agree with
`tally (φ (spike a)).val`; at the anchor `a = b` the stroke is `[]`, so its
coefficient tally is irrelevant and may be arbitrary.  This is proved both
per block (`gatherBlockCode_eq_offAnchor`) and for the whole wire
(`gatherWire_eq_map_offAnchor`); the exact-coefficient versions are
corollaries.

No downstream imports; namespace
`AdaptiveTape.StrokeMinor.StrokeGatherWireSlim41`.
No extra axioms beyond the standard three.
-/

namespace AdaptiveTape.StrokeMinor.StrokeGatherWireSlim41

open OAI.Computability.IntegerMultiplication.Code
open AdaptiveTape.AstraPivot
open AdaptiveTape.NativeSite.AstraMint
open AdaptiveTape.StrokeMinor.StrokeFanWireSlim40

noncomputable section

variable {p k n m : ℕ}

/-- Physical input of the gather wire: `(side, anchor tally)` together with
the ordered list of `(axis tally, coefficient tally)` entries. -/
abbrev GatherInput := (Bool × Tally) × List (Tally × Tally)

/-- Coded gather block on `((side, anchor tally), (axis tally, coeff tally))`:
empty when the axis and anchor tallies have equal length (i.e. `a = b` on
actual axis tallies, regardless of the coefficient tally), else the
three-gate stroke in gate-code form, with the `across` gates on the anchor
for `side = false` and on the source axis for `side = true`. -/
def gatherBlockCode (q : (Bool × Tally) × (Tally × Tally)) : List GateCode :=
  bif decide (q.2.1.length = q.1.2.length) then []
  else bif q.1.1 then
    [(tally 2, q.2.1, tally 0, tally 0),
     (tally 4, q.2.1, q.1.2, q.2.2),
     (tally 2, q.2.1, tally 0, tally 0)]
  else
    [(tally 2, q.1.2, tally 0, tally 0),
     (tally 4, q.2.1, q.1.2, q.2.2),
     (tally 2, q.1.2, tally 0, tally 0)]

/-- **`gatherBlockCode` is `Poly`**: the equal-length test is `Iter.linked`
after the `Easy` swap of the pair components; the side branch is a
`Bool` `Poly.choose`; the leaves are the constant empty list and the two
explicit three-gate lists. -/
theorem gatherBlockCode_poly : Poly gatherBlockCode := by
  have htest : Poly (fun q : (Bool × Tally) × (Tally × Tally) =>
      decide (q.2.1.length = q.1.2.length)) := by
    have hprep : Poly (fun q : (Bool × Tally) × (Tally × Tally) =>
        ((q.2.1, q.1.2) : Tally × Tally)) := by fun_prop
    exact hprep.compose Iter.linked.poly
  have hnil : Poly (fun _ : (Bool × Tally) × (Tally × Tally) => ([] : List GateCode)) :=
    (Easy.const ([] : List GateCode)).poly
  have hside : Poly (fun q : (Bool × Tally) × (Tally × Tally) => q.1.1) := by fun_prop
  have htrue : Poly (fun q : (Bool × Tally) × (Tally × Tally) =>
      ([(tally 2, q.2.1, tally 0, tally 0),
        (tally 4, q.2.1, q.1.2, q.2.2),
        (tally 2, q.2.1, tally 0, tally 0)] : List GateCode)) := by fun_prop
  have hfalse : Poly (fun q : (Bool × Tally) × (Tally × Tally) =>
      ([(tally 2, q.1.2, tally 0, tally 0),
        (tally 4, q.2.1, q.1.2, q.2.2),
        (tally 2, q.1.2, tally 0, tally 0)] : List GateCode)) := by fun_prop
  have hfull : Poly (fun q : (Bool × Tally) × (Tally × Tally) =>
      bif q.1.1 then
        [(tally 2, q.2.1, tally 0, tally 0),
         (tally 4, q.2.1, q.1.2, q.2.2),
         (tally 2, q.2.1, tally 0, tally 0)]
      else
        [(tally 2, q.1.2, tally 0, tally 0),
         (tally 4, q.2.1, q.1.2, q.2.2),
         (tally 2, q.1.2, tally 0, tally 0)]) :=
    Poly.choose hside htrue hfalse
  unfold gatherBlockCode
  exact Poly.choose htest hnil hfull

/-- **Exact coded block, off-anchor strengthening**: for actual anchor/axis
tallies and *any* coefficient tally `ct` that agrees with
`tally (φ (spike a)).val` whenever `a ≠ b`,
`gatherBlockCode` is exactly `(StrokeGather.stroke side b a (φ (spike a))).map gateCode`.
At the anchor `a = b` the stroke is `[]`, so `ct` is unconstrained there. -/
theorem gatherBlockCode_eq_offAnchor (side : Bool) (b a : Axis p k)
    (φ : Reserve p k n →ₗ[ZMod n] ZMod n) (ct : Tally)
    (hct : a ≠ b → ct = tally (φ (spike a)).val) :
    gatherBlockCode
        ((side, tally (axisIndex p k b).val),
          (tally (axisIndex p k a).val, ct))
      = (StrokeGather.stroke (m := m) side b a (φ (spike a))).map gateCode := by
  by_cases h : a = b
  · subst h
    cases side <;> simp [gatherBlockCode, StrokeGather.stroke]
  · have hne : (axisIndex p k a).val ≠ (axisIndex p k b).val := by
      intro hv
      exact h ((axisIndex p k).injective (Fin.ext hv))
    have hdec : ¬ ((tally (axisIndex p k a).val).length =
        (tally (axisIndex p k b).val).length) := by
      simp only [tally_length]
      exact hne
    rw [hct h]
    cases side with
    | false => simp [gatherBlockCode, StrokeGather.stroke, h, hne, gateCode]
    | true => simp [gatherBlockCode, StrokeGather.stroke, h, hne, gateCode]

/-- **Exact coded block** (exact coefficient tally on every entry). -/
theorem gatherBlockCode_eq (side : Bool) (b a : Axis p k)
    (φ : Reserve p k n →ₗ[ZMod n] ZMod n) :
    gatherBlockCode
        ((side, tally (axisIndex p k b).val),
          (tally (axisIndex p k a).val, tally (φ (spike a)).val))
      = (StrokeGather.stroke (m := m) side b a (φ (spike a))).map gateCode :=
  gatherBlockCode_eq_offAnchor side b a φ _ (fun _ => rfl)

/-! ## The coded gather on physical tallies -/

/-- The gather wire: push the coded block over the ordered entries at the
common `(side, anchor tally)`, then flatten — the coded list in actual
gather order. -/
def gatherWire (q : GatherInput) : List GateCode :=
  (polyPush gatherBlockCode q).flatten

/-- **`gatherWire` is `Poly`**, uniformly in the side Bool, the anchor tally
and the ordered entry list (all parameters vary): `Poly.push` of
`gatherBlockCode`, composed with `Easy.flatten`. -/
theorem gatherWire_poly : Poly gatherWire := by
  have hpush : Poly (polyPush gatherBlockCode) :=
    Poly.push (false, ([] : Tally)) (([] : Tally), ([] : Tally)) gatherBlockCode_poly
  exact hpush.compose (Easy.flatten (X := GateCode)).poly

/-- **Exact coded gather, off-anchor strengthening**: from
`(side, tally (axisIndex p k b).val)` and the ordered entries
`(tally (axisIndex p k a).val, coeff a)` over `L`, where `coeff` agrees
with `tally (φ (spike a)).val` at every off-anchor `a ∈ L` (the anchor
coefficient is unconstrained, since its stroke is `[]`), `gatherWire`
outputs exactly `(StrokeGather.gather side b φ L).map gateCode`, in actual
gather order (no reversal), for arbitrary `side`, axes `L b`, and `φ`. -/
theorem gatherWire_eq_map_offAnchor (side : Bool) (b : Axis p k)
    (φ : Reserve p k n →ₗ[ZMod n] ZMod n) (L : List (Axis p k))
    (coeff : Axis p k → Tally)
    (hcoeff : ∀ a ∈ L, a ≠ b → coeff a = tally (φ (spike a)).val) :
    gatherWire
        ((side, tally (axisIndex p k b).val),
          L.map (fun a => (tally (axisIndex p k a).val, coeff a)))
      = ((StrokeGather.gather (m := m) side b φ L).map gateCode) := by
  induction L with
  | nil => rfl
  | cons a L ih =>
    have hhead : coeff a = tally (φ (spike a)).val ∨ a = b := by
      by_cases h : a = b
      · exact Or.inr h
      · exact Or.inl (hcoeff a (by simp) h)
    have htail : ∀ x ∈ L, x ≠ b → coeff x = tally (φ (spike x)).val :=
      fun x hx hne => hcoeff x (by simp [hx]) hne
    have hgather : StrokeGather.gather (m := m) side b φ (a :: L) =
        StrokeGather.stroke (m := m) side b a (φ (spike a)) ++
          StrokeGather.gather (m := m) side b φ L := rfl
    rw [hgather, List.map_append, ← ih htail]
    have hstep : gatherWire
        ((side, tally (axisIndex p k b).val),
          (a :: L).map (fun a => (tally (axisIndex p k a).val, coeff a))) =
        gatherBlockCode
          ((side, tally (axisIndex p k b).val),
            (tally (axisIndex p k a).val, coeff a)) ++
          gatherWire
            ((side, tally (axisIndex p k b).val),
              L.map (fun a => (tally (axisIndex p k a).val, coeff a))) := by
      simp [gatherWire, polyPush]
    rw [hstep]
    congr 1
    rcases hhead with hhead | hhead
    · exact gatherBlockCode_eq_offAnchor side b a φ (coeff a) (fun _ => hhead)
    · subst hhead
      exact gatherBlockCode_eq_offAnchor side a a φ (coeff a) (fun hne => absurd rfl hne)

/-- **Exact coded gather**: from `(side, tally (axisIndex p k b).val)` and
the ordered list of `(tally (axisIndex p k a).val, tally (φ (spike a)).val)`
over `L`, `gatherWire` outputs exactly
`(StrokeGather.gather side b φ L).map gateCode`, in actual gather order,
for arbitrary `side`, axes `L b`, and `φ`. -/
theorem gatherWire_eq_map (side : Bool) (b : Axis p k)
    (φ : Reserve p k n →ₗ[ZMod n] ZMod n) (L : List (Axis p k)) :
    gatherWire
        ((side, tally (axisIndex p k b).val),
          L.map (fun a => (tally (axisIndex p k a).val, tally (φ (spike a)).val)))
      = ((StrokeGather.gather (m := m) side b φ L).map gateCode) :=
  gatherWire_eq_map_offAnchor side b φ L
    (fun a => tally (φ (spike a)).val) (fun _ _ _ => rfl)

theorem gatherWire_length (side : Bool) (b : Axis p k)
    (φ : Reserve p k n →ₗ[ZMod n] ZMod n) (L : List (Axis p k)) :
    (gatherWire
        ((side, tally (axisIndex p k b).val),
          L.map (fun a => (tally (axisIndex p k a).val, tally (φ (spike a)).val)))).length =
      (StrokeGather.gather (m := m) side b φ L).length := by
  rw [gatherWire_eq_map, List.length_map]

#print axioms gatherBlockCode_poly
#print axioms gatherBlockCode_eq_offAnchor
#print axioms gatherBlockCode_eq
#print axioms gatherWire_poly
#print axioms gatherWire_eq_map_offAnchor
#print axioms gatherWire_eq_map
#print axioms gatherWire_length

end
end AdaptiveTape.StrokeMinor.StrokeGatherWireSlim41
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
