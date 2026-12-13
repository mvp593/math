/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveWalshScheduledChecks
import AdaptiveWalshScheduledInverse
import AdaptiveWalshScheduledRepairedCore

/-! Exact forward/inverse repair-visit counts for the scheduled Walsh core.

`scheduledCheckLedger` enumerates one request for every
`(label, check, axis)` triple: `lanes` is `Finset.univ.toList` over
`WalshFilmLabel k × Fin (walshRepairChecks k)`, and the inner axis list is
`List.finRange (A k)`.  Hence its length is exactly
`labelCount * s * A`.  The repaired core performs four such visits — two
forward (`scheduledChecks`) and two inverse (`scheduledInverse`) — so the
aggregate conversion cost is `4 * count * s * A`, which is at most
`4 * A * W` because `s = R / m^3` gives `s * m^3 ≤ R` (via
`Nat.div_mul_le_self`) and `W = count * R` on the nose
(`WalshGeneratedPhysical.W k = walshBatchWidth k =
walshShiftCount k * (2 ^ walshAlphabetExponent k) ^ (2 * walshHalfLabels k)`,
with `count = (2 ^ walshAlphabetExponent k) ^ (2 * walshHalfLabels k)` the
cardinality of `WalshFilmLabel k`, via the `label` equivalence).  Dimensions
stay symbolic until the final multiplication rewrites.  No new command
claims are made: every call identity below is the checked
`scheduledChecks_calls` / `scheduledInverse_calls`. -/

namespace AdaptiveTape.SharedExecution

open OAI.Computability.NearSquareRoot KernelPass PhysicalWalshNode FixedPoint Space
open OAI.Computability.IntegerMultiplication Code PhysicalWalsh WalshGeneratedPhysical
open OAI.LinearAlgebra.FiniteFourier Matrix
open scoped Classical
open private sh State Lane lanes from AdaptiveWalshScheduledChecks

noncomputable section

variable {k : ℕ} {I : Type}
variable (mask : Finset (Fin k)) (j : Fin (agenda mask).length)

/-- The number of labels in the lane list, kept symbolic. -/
private abbrev labelCount (k : ℕ) : ℕ := Fintype.card (WalshFilmLabel k)

/-- Number of checks per label: `s = walshRepairChecks k = R / m^3`. -/
private abbrev checkCount (k : ℕ) : ℕ := walshRepairChecks k

/-- Axis count of one conversion. -/
private abbrev axisCount (k : ℕ) : ℕ := WalshGeneratedPhysical.A k

/-- `lanes k` is the full univ list over `label × Fin s`, so its length is
`labelCount * s`. -/
theorem lanes_length (k : ℕ) : (lanes k).length = labelCount k * checkCount k := by
  simp [lanes, Lane, labelCount, checkCount]

/-- Exact length of the scheduled check ledger:
`labelCount * s * A`. -/
theorem scheduledCheckLedger_length (k : ℕ) :
    (scheduledCheckLedger k).length =
      labelCount k * checkCount k * axisCount k := by
  simp only [scheduledCheckLedger, List.length_flatMap, List.length_map,
    List.length_finRange, List.map_const', List.sum_replicate_nat, lanes_length]

/-- One forward visit contributes exactly `labelCount * s * A` calls.
This is the checked `scheduledChecks_calls` restated at the length level. -/
theorem scheduledChecks_length (hs : (sh mask j).level = 1)
    (x : State (I := I) mask j) :
    (scheduledChecks mask j hs x).code.calls.length =
      labelCount k * checkCount k * axisCount k := by
  rw [scheduledChecks_calls mask j hs x, List.length_map,
    scheduledCheckLedger_length]

/-- One inverse visit has the same exact length, by the checked
`scheduledInverse_calls`. -/
theorem scheduledInverse_length (hs : (sh mask j).level = 1)
    (x : State (I := I) mask j) :
    (scheduledInverse mask j hs x).code.calls.length =
      labelCount k * checkCount k * axisCount k := by
  rw [scheduledInverse_calls mask j hs x, List.length_map,
    scheduledCheckLedger_length]

/-- The four conversion visits of the repaired core (two forward, two
inverse) contribute `4 * count * s * A` calls in total. Instantiate
`a b c d` with the weighted/saved banks and the two inverse banks of the
core (and their solved columns) to recover the core's conversion part. -/
theorem repairConversion_length (hs : (sh mask j).level = 1)
    (a b c d : State (I := I) mask j) :
    ((scheduledChecks mask j hs a).code.calls ++
      (scheduledChecks mask j hs b).code.calls ++
      (scheduledInverse mask j hs c).code.calls ++
      (scheduledInverse mask j hs d).code.calls).length =
      4 * labelCount k * checkCount k * axisCount k := by
  simp only [List.length_append]
  rw [scheduledChecks_length mask j hs a, scheduledChecks_length mask j hs b,
    scheduledInverse_length mask j hs c, scheduledInverse_length mask j hs d]
  ring

/-- The check budget inequality: `s * m^3 ≤ R` where
`s = walshRepairChecks k`, `m = walshQueryCount k`, `R = walshShiftCount k`. -/
theorem repairChecks_mul_le (k : ℕ) :
    checkCount k * walshQueryCount k ^ 3 ≤ walshShiftCount k := by
  show walshShiftCount k / walshQueryCount k ^ 3 * walshQueryCount k ^ 3 ≤ _
  exact Nat.div_mul_le_self _ _

/-- `W k = count * R` on the nose: the batch width factors through the
label count, using the `label` equivalence for the label cardinality. -/
theorem batchWidth_eq (k : ℕ) :
    WalshGeneratedPhysical.W k = labelCount k * walshShiftCount k := by
  have hc : labelCount k =
      (2 ^ walshAlphabetExponent k) ^ (2 * walshHalfLabels k) := by
    show Fintype.card (WalshFilmLabel k) = _
    rw [Fintype.card_congr (WalshGeneratedPhysical.label k), Fintype.card_fin]
  show walshShiftCount k *
      (2 ^ walshAlphabetExponent k) ^ (2 * walshHalfLabels k) =
    labelCount k * walshShiftCount k
  rw [hc]
  exact mul_comm _ _

/-- The four real conversion visits cost only the `1 / m³` share of the
full axis-by-batch sweep. This keeps the small repair fraction available
when the conversion cost is added to the predictor cost. -/
theorem repairVisit_mul_queryCube_le (k : ℕ) :
    (4 * labelCount k * checkCount k * axisCount k) * walshQueryCount k ^ 3 ≤
      4 * axisCount k * WalshGeneratedPhysical.W k := by
  calc
    _ = (4 * labelCount k * axisCount k) * (checkCount k * walshQueryCount k ^ 3) := by ring
    _ ≤ (4 * labelCount k * axisCount k) * walshShiftCount k :=
      Nat.mul_le_mul_left _ (repairChecks_mul_le k)
    _ = _ := by rw [batchWidth_eq]; ring

/-- Coarser version of the repair visit bound without the query cube. -/
theorem repairVisit_bound (k : ℕ) :
    4 * labelCount k * checkCount k * axisCount k ≤
      4 * axisCount k * WalshGeneratedPhysical.W k := by
  have hmpos : 0 < walshQueryCount k := by unfold walshQueryCount; positivity
  have h1 : checkCount k ≤ checkCount k * walshQueryCount k ^ 3 := by
    nth_rewrite 1 [← mul_one (checkCount k)]
    exact Nat.mul_le_mul_left _ (pow_pos hmpos 3)
  calc
    4 * labelCount k * checkCount k * axisCount k
        = (4 * labelCount k * axisCount k) * checkCount k := by ring
    _ ≤ (4 * labelCount k * axisCount k) *
          (checkCount k * walshQueryCount k ^ 3) :=
        Nat.mul_le_mul_left _ h1
    _ ≤ (4 * labelCount k * axisCount k) * walshShiftCount k :=
        Nat.mul_le_mul_left _ (repairChecks_mul_le k)
    _ = 4 * axisCount k * WalshGeneratedPhysical.W k := by
          rw [batchWidth_eq]; ring

/-- Aggregate length of `scheduledCoreChildLedger`, conditioned only on the
predictor child-ledger length: four predictor copies plus four conversion
copies of the check ledger. -/
theorem scheduledCoreChildLedger_length_withChecks (k : ℕ) :
    (scheduledCoreChildLedger k).length =
      4 * (scheduledPredictorChildLedger k).length +
        4 * labelCount k * checkCount k * axisCount k := by
  simp only [scheduledCoreChildLedger, List.length_append, List.length_map,
    scheduledCheckLedger_length]
  ring

/-- The repaired core's total child-ledger length is bounded by four
predictor copies plus `4 * A * W`. -/
theorem scheduledCoreChildLedger_le (k : ℕ) :
    (scheduledCoreChildLedger k).length ≤
      4 * (scheduledPredictorChildLedger k).length +
        4 * axisCount k * WalshGeneratedPhysical.W k := by
  rw [scheduledCoreChildLedger_length_withChecks]
  exact Nat.add_le_add_left (repairVisit_bound k) _

#print axioms lanes_length
#print axioms scheduledCheckLedger_length
#print axioms scheduledChecks_length
#print axioms scheduledInverse_length
#print axioms repairConversion_length
#print axioms repairChecks_mul_le
#print axioms batchWidth_eq
#print axioms repairVisit_mul_queryCube_le
#print axioms repairVisit_bound
#print axioms scheduledCoreChildLedger_length_withChecks
#print axioms scheduledCoreChildLedger_le

end

end AdaptiveTape.SharedExecution
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
