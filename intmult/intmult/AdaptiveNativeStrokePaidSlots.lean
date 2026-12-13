/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativePriceStep
namespace AdaptiveTape.StrokeMinor.AdaptiveNativeStrokePaidSlots
open OAI.Computability.IntegerMultiplication Code Bits
open AdaptiveTape.NativePrice

noncomputable section
set_option maxHeartbeats 400000
set_option synthInstance.maxSize 512
/-- The paid tally pair as a `Poly` map on
`(isAcross, width, m, idx)`: across gives
`(idx, width + m + idx)`, pair gives `(width + idx, width + idx)`,
as tallies (addition is `addTally` = append). -/
def paidTally (q : Bool × Tally × Tally × Tally) : Tally × Tally :=
  bif q.1 then
    (q.2.2.2, addTally (addTally (q.2.1, q.2.2.1), q.2.2.2))
  else
    (addTally (q.2.1, q.2.2.2), addTally (q.2.1, q.2.2.2))

/-- **`paidTally` is `Poly`** on `Bool × Tally × Tally × Tally`:
a `Bool` branch of pairs built from projections and the `Poly`
tally leaf `addTally`. -/
@[fun_prop]
theorem paidTally_poly : Poly paidTally := by
  unfold paidTally
  fun_prop

/-- Exact across value: for all naturals `width m idx`,
`paidTally (true, tally width, tally m, tally idx) =
  (tally idx, tally (width + m + idx))`. -/
theorem paidTally_true (width m idx : ℕ) :
    paidTally (true, tally width, tally m, tally idx) =
      (tally idx, tally (width + m + idx)) := by
  simp [paidTally, addTally_tally]

/-- Exact pair value: for all naturals `width m idx`,
`paidTally (false, tally width, tally m, tally idx) =
  (tally (width + idx), tally (width + idx))`. -/
theorem paidTally_false (width m idx : ℕ) :
    paidTally (false, tally width, tally m, tally idx) =
      (tally (width + idx), tally (width + idx)) := by
  simp [paidTally, addTally_tally]

#print axioms paidTally_poly
#print axioms paidTally_true
#print axioms paidTally_false
end
end AdaptiveTape.StrokeMinor.AdaptiveNativeStrokePaidSlots
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
