/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveWalshFilmRequestCount
import AdaptiveWalshFreeRequests
import AdaptiveWalshRectangleCharge
import AdaptiveWalshRepairRequests

namespace AdaptiveTape.SharedExecution

open OAI.LinearAlgebra.FiniteFourier WalshGeneratedPhysical

private noncomputable abbrev commonAxes (k : ℕ) :=
  2 * (walshRoutingGeometry (walshHalfLabels k) (walshAlphabetExponent k)).D

private abbrev freeDegree (k : ℕ) :=
  (1 + walshAlphabetExponent k) ^ (2 * walshHalfLabels k)

/-- Bound the actual concatenated request lists before rank erasure. The
charged rectangle pays for its queries and shifts; the free incidence
counts do not pay for queries. -/
theorem scheduledFilmRequests_length_le (k : ℕ) :
    (scheduledFilmRequests k).length ≤ commonAxes k * W k * (2 * freeDegree k + 1) := by
  rw [scheduledFilmRequests_length_expanded]
  change _ + chargedRectCount k * (walshQueryCount k * walshShiftCount k * commonAxes k) ≤ _
  rw [show chargedRectCount k * (walshQueryCount k * walshShiftCount k * commonAxes k) =
      commonAxes k * walshShiftCount k * (walshQueryCount k * chargedRectCount k) by ac_rfl]
  exact walshRectanglePencilCalls_le (axes := commonAxes k)
    (sum_scheduledFreeRequests_length_le k) le_rfl

/-- Separate invoices for the two classes of calls. The repair conversion
invoice is multiplied by the cube of the query count, to retain its small
share of the whole axis sweep without introducing rounded divisions. -/
theorem scheduledCoreChildLedger_splitBudget (k : ℕ) :
    let predictors := 4 * (scheduledPredictorChildLedger k).length
    let conversions := 4 * (scheduledCheckLedger k).length
    (scheduledCoreChildLedger k).length = predictors + conversions ∧
    predictors ≤ 4 * walshWindowDegree k * (commonAxes k * W k * (2 * freeDegree k + 1)) ∧
    conversions * walshQueryCount k ^ 3 ≤ 4 * A k * W k := by
  intro predictors conversions
  refine ⟨scheduledCoreChildLedger_length k, ?_, ?_⟩
  · dsimp only [predictors]
    rw [scheduledPredictorChildLedger_length, Nat.mul_assoc]
    exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (scheduledFilmRequests_length_le k))
  · dsimp only [conversions]
    rw [scheduledCheckLedger_length]
    rw [← Nat.mul_assoc, ← Nat.mul_assoc]
    exact repairVisit_mul_queryCube_le k

#print axioms scheduledFilmRequests_length_le
#print axioms scheduledCoreChildLedger_splitBudget

end AdaptiveTape.SharedExecution
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
