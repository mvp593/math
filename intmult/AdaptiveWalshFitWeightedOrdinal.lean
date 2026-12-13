/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveWalshFitWeightedIdeal
import AdaptiveWalshLiveCheckVector

namespace AdaptiveTape
open OAI.Computability.IntegerMultiplication
open OAI.Computability.NearSquareRoot
open OAI.Computability.NearSquareRoot.FixedPoint
open OAI.Computability.NearSquareRoot.PhysicalWalshNode
open OAI.Computability.NearSquareRoot.FlatWalshNode
open private asRecord from AdaptiveWalshMomentPacket

/-- At each live ordinal the compensated ideal conversion is the exact
predictor-weighted check of the original stored source records. -/
theorem walshPairedWeightedLane_checkOrdinal {a W k : ℕ} {s : Shape}
    (width : s.w = componentBits k) (x : Fin (walshShiftCount k) → Data s)
    (sign : Fin (walshQueryCount k) → ZMod 2) (i : Fin (walshRepairChecks k))
    (hl : 0 < s.level) (g : ℕ) (hg : g < groups W s) (t : Fin s.suff)
    (z : NodeAddress a s) :
    (2 : ℂ)^walshScaledScale k i.val *
      idealChain (W := W) s (List.finRange (a+1))
        (walshPairedWeightedLane (a := a) (W := W) width x sign i) (rowPos a s g z t) =
    ∑ j : Fin (walshShiftCount k),
      (((j.val : ℚ)^i.val * generatedWalshRepairPredictorValue k sign j : ℚ) : ℂ) *
        ∑ u : NodeAddress a s,
          ((KernelPass.Plan.walshMatrix (a+1) ((a+1)^(s.level-1)) z u : ℚ) : ℂ) *
            value k (asRecord width (x j (rowPos a s g u t))) := by
  have h := congrFun (walshPairedWeightedLane_idealChain (a := a) (W := W)
    width x sign i (List.finRange (a+1))) (rowPos a s g z t)
  simp only [Pi.smul_apply, smul_eq_mul, Finset.sum_apply, Complex.ofReal_pow,
    Complex.ofReal_ofNat] at h
  rw [h]
  apply Finset.sum_congr rfl
  intro j _
  rw [idealChain_finRange]
  congr 1
  apply Finset.sum_congr rfl
  intro u _
  have hu : rowPos a s g u t < walshMomentLaneLength a W s :=
    rowPos_lt_laneCount (W := W) s hl g hg u t
  simp [walshRestrictedSource, hu]

#print axioms walshPairedWeightedLane_checkOrdinal
end AdaptiveTape
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
