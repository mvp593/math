/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveWalshFitReached
import AdaptiveWalshFitPredictorWidth

/-! Combine eventual predictor width with the concrete reached ordinary-space norm. -/
namespace AdaptiveTape

open OAI.Computability.NearSquareRoot
open OAI.Computability.NearSquareRoot.FixedPoint
open OAI.Computability.NearSquareRoot.PhysicalWalshNode

/-- At any width above the explicit selector cutoff, the two actual live address
banks fit provided the concrete root rows satisfy the same node norm contract used
by the scaled child route. The seed's satisfaction of `hsrc` remains a caller fact. -/
theorem walshPairCheckFit_of_reachedNorm {a W k : ℕ} {s : Shape}
    (hw : 0 < W) (hpos : 0 < s.level) (hd : W^s.level ∣ s.pref)
    (width : s.w = FixedPoint.componentBits k)
    (x : Fin (walshShiftCount k) → Data s)
    (sign : Fin (walshQueryCount k) → ZMod 2)
    (i : Fin (walshRepairChecks k))
    (hclog : 256 ≤ Nat.clog 2 (2+k))
    (hsrc : ∀ j : Fin (walshShiftCount k),
      ‖nodeValues (a+1) (FixedPoint.fractionBits k) s (x j)‖ ≤ (2:ℝ)^(17*k)) :
    (∀ c : Fin (walshMomentLaneLength a W s), WalshRecordFitsAt k
      (walshLiveEncodeInput sign (walshAddressBank width x c)
        (walshScaledScale k i.val) i.val).2.2) ∧
    (∀ c : Fin (walshMomentLaneLength a W s), WalshRecordFitsAt k
      (walshLiveEncodeInput sign (walshAddressBankIm width x c)
        (walshScaledScale k i.val) i.val).2.2) := by
  have hcount : walshMomentLaneLength a W s ≤ count (a+1) s := by
    change laneCount a W s ≤ count (a+1) s
    exact laneCount_le_count hw hpos hd
  apply walshPairCheckFit_of_nodeNorm width x sign i hcount hsrc
  intro j
  exact generatedPredictor_abs_le_pow_k sign (walshPredictorBits_le_of_clog k hclog) j

#print axioms walshPairCheckFit_of_reachedNorm
end AdaptiveTape
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
