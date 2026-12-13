/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveWalshFitRootBounds
import AdaptiveWalshFitCheckpoint

/-! Conditional composition from the actual root node norm to both fit guards. -/
namespace AdaptiveTape

open OAI.Computability.NearSquareRoot
open OAI.Computability.NearSquareRoot.FixedPoint
open OAI.Computability.NearSquareRoot.PhysicalWalshNode

/-- The exact two fit guards follow from the same reached node-norm premise used
by the scaled child route, once its per-degree predictor bound is available. -/
theorem walshPairCheckFit_of_nodeNorm {a W k : ℕ} {s : Shape}
    (width : s.w = FixedPoint.componentBits k)
    (x : Fin (walshShiftCount k) → Data s)
    (sign : Fin (walshQueryCount k) → ZMod 2)
    (i : Fin (walshRepairChecks k))
    (hcount : walshMomentLaneLength a W s ≤ count (a+1) s)
    (hsrc : ∀ j : Fin (walshShiftCount k),
      ‖nodeValues (a+1) (FixedPoint.fractionBits k) s (x j)‖ ≤ (2:ℝ)^(17*k))
    (hpred : ∀ j : Fin (walshShiftCount k),
      |generatedWalshRepairPredictorValue k sign j| ≤ (2:ℚ)^k) :
    (∀ c : Fin (walshMomentLaneLength a W s), WalshRecordFitsAt k
      (walshLiveEncodeInput sign (walshAddressBank width x c)
        (walshScaledScale k i.val) i.val).2.2) ∧
    (∀ c : Fin (walshMomentLaneLength a W s), WalshRecordFitsAt k
      (walshLiveEncodeInput sign (walshAddressBankIm width x c)
        (walshScaledScale k i.val) i.val).2.2) := by
  apply walshPairCheckFit_of_envelopes width x sign i hpred
  · exact walshAddressSample_bound_of_nodeNorm width x hcount hsrc
  · exact walshAddressSampleIm_bound_of_nodeNorm width x hcount hsrc

#print axioms walshPairCheckFit_of_nodeNorm
end AdaptiveTape
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
