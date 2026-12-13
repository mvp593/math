/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveWalshPairedConversionTarget
import AdaptiveWalshLogMargin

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
theorem walshPairedWeightedLane_compensated_target_of_volume {a W k : ℕ}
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
    (hx : 4076863488 ≤ Nat.clog 2 (2 + k))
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
  have hcrit := criterion_of_log_two k hx
  have hk : 1 ≤ k := by omega
  have hcap := walshScaledScale_le_criterion (k := k) (l := i.val)
    (by omega : 6 * walshShiftDegree k ^ 2 * walshRepairChecks k + 1 +
      6 * walshShiftDegree k ^ 2 ≤ k) i.isLt
  have haxes := Reached.axes_le_of_count_pos (a := a) (by omega : 0 < s.level) hvol
  have hab : ((a+1 : ℕ) : ℝ) ≤ (k : ℝ) := by exact_mod_cast haxes
  exact walshPairedWeightedLane_compensated_target hw parent hacc hpos hd hdepth hvol
    width x sign i hdenR hfitR hdenI hfitI hk hcap
    (axisBudget_volume_scale hab (log_budget_of_log_extra k i.val hx i.isLt)) henv

#print axioms walshPairedWeightedLane_compensated_target_of_volume
end AdaptiveTape
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
