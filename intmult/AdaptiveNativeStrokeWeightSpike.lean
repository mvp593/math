/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativeStrokeAlignCode

/-! # Weight of a spike, and closed `Align36.pullL/pullR`

For all varying `p k f`, with `a : Axis p k` and `v : Lbl p k`:

`weight v (spike a) = if hammingDist (v a.1) a.2 = p then 1 else 0`

in `ZMod (2 ^ f)`.  Consequently `Align36.pullL e a` and
`Align36.pullR e a` (from `AdaptiveNativeStrokeAlignCode`, namespace
`AdaptiveTape.StrokeMinor.Align36`) are exactly, with `c = cval`,
`i = point e`, `r = selRef e`:

* `pullL = tsgn i.side * c * (cond r - cond i)`
* `pullR = - pullL`

where `cond w = if hammingDist (w.lab a.1) a.2 = p then 1 else 0`.
No `Poly` occurs.  Chapters 03/04 are the native predictor/frame setting. -/
namespace AdaptiveTape.StrokeMinor.WeightSpikeS38
open AdaptiveTape.AstraPivot AdaptiveTape.StrokeMinor.Align36
open OAI.Computability.NearSquareRoot.Interchange
noncomputable section
set_option maxHeartbeats 1400000
set_option synthInstance.maxSize 512

variable {p k f : ℕ} [Fact p.Prime]

/-- The weight of a spike is the Hamming-distance indicator at that axis. -/
theorem weight_spike (v : Lbl p k) (a : Axis p k) :
    weight v (spike a : Outer p k (ZMod (2 ^ f))) =
      if hammingDist (v a.1) a.2 = p then 1 else 0 := by
  have hterm : ∀ i : Fin (2 * p - 1), ∀ u : Word p (2 ^ k),
      (if hammingDist (v i) u = p then (spike a : Outer p k (ZMod (2 ^ f))) (i, u) else 0) =
        if hammingDist (v i) u = p ∧ (i, u) = a then (1 : ZMod (2 ^ f)) else 0 := by
    intro i u
    by_cases h1 : hammingDist (v i) u = p <;> by_cases h2 : (i, u) = a <;>
      simp [spike, h1, h2]
  change (∑ i, ∑ u, if hammingDist (v i) u = p then
      (spike a : Outer p k (ZMod (2 ^ f))) (i, u) else 0) = _
  simp_rw [hterm]
  rw [Finset.sum_eq_single a.1]
  · rw [Finset.sum_eq_single a.2]
    · simp
    · intro u _ hu
      have hne : (a.1, u) ≠ a := by
        intro h
        apply hu
        exact congrArg Prod.snd h
      simp [hne]
    · simp
  · intro i _ hi
    apply Finset.sum_eq_zero
    intro u _
    have hne : (i, u) ≠ a := by
      intro h
      apply hi
      rw [← congrArg Prod.fst h]
    simp [hne]
  · simp

/-- Closed form of `Align36.dval`: `cval` times the difference of the
two Hamming indicators (selected reference minus moved point). -/
theorem dval_closed {b : Bool} (e : Endpt k (Fact.out : p.Prime).pos b)
    (a : Axis p k) :
    dval (f := f) e a =
      (cval (p := p) (f := f)) *
        ((if hammingDist ((selRef e).lab a.1) a.2 = p then (1 : ZMod (2 ^ f)) else 0) -
         (if hammingDist ((point e).lab a.1) a.2 = p then (1 : ZMod (2 ^ f)) else 0)) := by
  unfold dval
  rw [weight_spike, weight_spike]

/-- **Exact `pullL`, solely in `cval`, the moved point's side (via
`tsgn`), and the two Hamming conditionals.** -/
theorem pullL_closed {b : Bool} (e : Endpt k (Fact.out : p.Prime).pos b)
    (a : Axis p k) :
    pullL (f := f) e a =
      tsgn (f := f) (point e).side * (cval (p := p) (f := f)) *
        ((if hammingDist ((selRef e).lab a.1) a.2 = p then (1 : ZMod (2 ^ f)) else 0) -
         (if hammingDist ((point e).lab a.1) a.2 = p then (1 : ZMod (2 ^ f)) else 0)) := by
  unfold pullL
  rw [dval_closed]
  ring

/-- **Exact `pullR`, solely in `cval`, the moved point's side (via
`tsgn`), and the two Hamming conditionals** (the negative of `pullL`). -/
theorem pullR_closed {b : Bool} (e : Endpt k (Fact.out : p.Prime).pos b)
    (a : Axis p k) :
    pullR (f := f) e a =
      - (tsgn (f := f) (point e).side * (cval (p := p) (f := f)) *
        ((if hammingDist ((selRef e).lab a.1) a.2 = p then (1 : ZMod (2 ^ f)) else 0) -
         (if hammingDist ((point e).lab a.1) a.2 = p then (1 : ZMod (2 ^ f)) else 0))) := by
  unfold pullR
  rw [pullL_closed]

#print axioms weight_spike
#print axioms dval_closed
#print axioms pullL_closed
#print axioms pullR_closed
end
end AdaptiveTape.StrokeMinor.WeightSpikeS38
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
