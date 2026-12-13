/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveWalshPairedCompensatedConversionError

namespace AdaptiveTape
open OAI.Computability.IntegerMultiplication
open OAI.Computability.NearSquareRoot
open OAI.Computability.NearSquareRoot.FixedPoint
open OAI.Computability.NearSquareRoot.PhysicalWalsh
open OAI.Computability.NearSquareRoot.PhysicalWalshNode
open OAI.Computability.NearSquareRoot.KernelPass

/-- The conversion error for the actual paired weighted tape, with compensation
applied to the complete converted semantic error.  The input row is the paired
row actually stored by the tape; the ideal is the semantic weighted lane on the
same actual inputs. -/
theorem walshPairedWeightedLane_compensated_target {a W k : ℕ}
    (hw : 0 < W) (parent : Plan (a+1) W W) (hacc : RunAccurateAt hw parent k)
    {s : Shape} (hpos : 2 ≤ s.level) (hd : W^s.level ∣ s.pref)
    (hdepth : 2^s.level ≤ k) (hvol : count (a+1) s ≤ 2^(2*k))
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
    (hk : 1 ≤ k)
    (hcap : walshScaledScale k i.val + 6 * walshShiftDegree k ^ 2 ≤ k)
    (hbudget : ((a+1 : ℕ) : ℝ) * (2 : ℝ) ^ (walshScaledScale k i.val + 2) ≤ (2 : ℝ)^k)
    (henv : Reached.childValues (a := a) (W := W) (fractionBits k) s
        (walshPairedRowField a W s width x sign (walshScaledScale k i.val) i.val) +
        ((a+1 : ℕ) : ℝ) * (1 / (2 : ℝ) ^ (68*k)) ≤ (2 : ℝ) ^ (17*k)) :
    ‖((2 : ℝ)^(walshScaledScale k i.val)) •
      (atWidth (laneCount a W s) (meaningRow (fractionBits k)
        (Reached.applyAxes hw parent s (List.finRange (a+1))
          (walshPairedRowField a W s width x sign (walshScaledScale k i.val) i.val))) -
       atWidth (laneCount a W s) (idealChain (a := a) (W := W) s
         (List.finRange (a+1)) (walshPairedWeightedLane (a := a) (W := W) width x sign i)))‖ ≤
      (3/4) * walshPinnedTarget k := by
  have hraw := walshPairedWeightedLane_compensated_converted_error hw parent hacc hpos
    hd hdepth hvol width x sign i hdenR hfitR hdenI hfitI henv
  have hsqrt := sqrt_momentLane_le ((laneCount_le_count hw (by omega) hd).trans hvol)
  have hJ : (1 : ℝ) ≤ (walshShiftCount k : ℝ) := by
    rw [shiftCount_eq_two_pow, Nat.cast_pow, Nat.cast_ofNat]
    exact one_le_pow₀ (by norm_num)
  have hunit : 2 / (2 : ℝ)^fractionBits k ≤
      (walshShiftCount k : ℝ) * (1 / (2 : ℝ)^(70*k)) := by
    rw [show fractionBits k = 70*k + 1 by rfl, pow_succ]
    rw [show 2 / ((2 : ℝ)^(70*k) * 2) = 1 / (2 : ℝ)^(70*k) by ring]
    simpa only [one_mul] using mul_le_mul_of_nonneg_right hJ
      (by positivity : 0 ≤ 1 / (2 : ℝ)^(70*k))
  refine hraw.trans (le_trans ?_ (perDegree_sum_le_three_quarters hk hcap hsqrt hbudget))
  exact mul_le_mul_of_nonneg_left
    (add_le_add (mul_le_mul_of_nonneg_left hunit (Real.sqrt_nonneg _)) le_rfl) (by positivity)

#print axioms walshPairedWeightedLane_compensated_target
end AdaptiveTape
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
