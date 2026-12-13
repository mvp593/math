/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveWalshFitWeightedNorm
import AdaptiveWalshFitPredictorWidth

namespace AdaptiveTape
open OAI.Computability.IntegerMultiplication
open OAI.Computability.NearSquareRoot
open OAI.Computability.NearSquareRoot.FixedPoint
open OAI.Computability.NearSquareRoot.PhysicalWalsh
open OAI.Computability.NearSquareRoot.PhysicalWalshNode
open OAI.Computability.NearSquareRoot.KernelPass
open private asRecord from AdaptiveWalshMomentPacket

/-- The actual weighted check row fits the recursive conversion envelope when
the source bank leaves `k` bits for the generated predictor. -/
theorem walshPairedWeightedLane_childEnvelope {a W k : ℕ} {s : Shape}
    (width : s.w = componentBits k) (x : Fin (walshShiftCount k) → Data s)
    (sign : Fin (walshQueryCount k) → ZMod 2) (i : Fin (walshRepairChecks k))
    (hdenR : ∀ c : Fin (walshMomentLaneLength a W s), hermiteFractionValid
      (walshLiveEncodeInput sign (walshAddressBank width x c) (walshScaledScale k i.val) i.val).2.2)
    (hfitR : ∀ c : Fin (walshMomentLaneLength a W s), WalshRecordFitsAt k
      (walshLiveEncodeInput sign (walshAddressBank width x c) (walshScaledScale k i.val) i.val).2.2)
    (hdenI : ∀ c : Fin (walshMomentLaneLength a W s), hermiteFractionValid
      (walshLiveEncodeInput sign (walshAddressBankIm width x c) (walshScaledScale k i.val) i.val).2.2)
    (hfitI : ∀ c : Fin (walshMomentLaneLength a W s), WalshRecordFitsAt k
      (walshLiveEncodeInput sign (walshAddressBankIm width x c) (walshScaledScale k i.val) i.val).2.2)
    (hw : 0 < W) (hl : 0 < s.level) (hd : W ^ s.level ∣ s.pref)
    (hvol : count (a+1) s ≤ 2 ^ (2*k)) (hk : 1 ≤ k)
    (hcrit : 6 * walshShiftDegree k ^ 2 * (i.val + 1) + 1 ≤ k)
    (hlog : 256 ≤ Nat.clog 2 (2 + k))
    (hsrc : ∀ j, ‖nodeValues (a+1) (fractionBits k) s (x j)‖ ≤ (2 : ℝ) ^ (16*k)) :
    let y := walshPairedRowField a W s width x sign (walshScaledScale k i.val) i.val
    Reached.childValues (a := a) (W := W) (fractionBits k) s y +
      ((a+1 : ℕ) : ℝ) * (1 / (2 : ℝ) ^ (68*k)) ≤ (2 : ℝ) ^ (17*k) := by
  let y := walshPairedRowField a W s width x sign (walshScaledScale k i.val) i.val
  let v := walshPairedWeightedLane (a := a) (W := W) width x sign i
  change Reached.childValues (a := a) (W := W) (fractionBits k) s y + _ ≤ _
  rw [childValues_eq_lane hl y]
  have hS (j : Fin (walshShiftCount k)) :
      ‖atWidth (walshMomentLaneLength a W s) (meaningRow (fractionBits k) (x j))‖ ≤
        (2 : ℝ) ^ (16*k) := by
    refine (norm_atWidth_mono (laneCount_le_count hw hl hd) _).trans ?_
    exact hsrc j
  have hnorm := walshPairedWeightedLane_norm_le (a := a) (W := W) width x sign i _ hS
    (walshPredictorBits_le_of_clog k hlog)
  rw [← pow_add, show k + 16*k = 17*k by omega] at hnorm
  have herr : ‖atWidth (laneCount a W s) (meaningRow (fractionBits k) y) -
       atWidth (laneCount a W s) v‖ ≤ Real.sqrt (laneCount a W s) * (2 / (2 : ℝ)^fractionBits k) :=
    lane_deviation_le (by positivity) fun n hn =>
      (walshPairedWeightedLane_entry_error width x sign i hdenR hfitR hdenI hfitI n hn).le
  have hsqrt := sqrt_momentLane_le ((laneCount_le_count hw hl hd).trans hvol)
  have hJ : (1 : ℝ) ≤ (walshShiftCount k : ℝ) := by
    rw [shiftCount_eq_two_pow, Nat.cast_pow, Nat.cast_ofNat]
    exact one_le_pow₀ (by norm_num)
  have hunit : 2 / (2 : ℝ)^fractionBits k ≤
      (walshShiftCount k : ℝ) * (1 / (2 : ℝ)^(70*k)) := by
    rw [show fractionBits k = 70*k + 1 by rfl, pow_succ]
    rw [show 2 / ((2 : ℝ)^(70*k) * 2) = 1 / (2 : ℝ)^(70*k) by ring]
    simpa only [one_mul] using mul_le_mul_of_nonneg_right hJ (by positivity : 0 ≤ 1 / (2 : ℝ)^(70*k))
  have hround := mul_le_mul hsqrt hunit (by positivity : 0 ≤ 2 / (2 : ℝ)^fractionBits k)
    (by positivity : 0 ≤ (2 : ℝ)^k)
  let Y := atWidth (laneCount a W s) (meaningRow (fractionBits k) y)
  let V := atWidth (laneCount a W s) v
  have htri : ‖Y‖ ≤ ‖Y - V‖ + ‖V‖ := by
    simpa only [sub_add_cancel] using norm_add_le (Y - V) V
  dsimp only [Y, V] at htri
  change Real.sqrt (laneCount a W s) * _ ≤ _ at hround
  have hguard := perDegreeGuard_of_volume hk hl hvol hcrit
  change ‖atWidth (laneCount a W s) v‖ ≤ _ at hnorm
  linarith only [hguard, hround, herr, hnorm, htri]

#print axioms walshPairedWeightedLane_childEnvelope
end AdaptiveTape
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
