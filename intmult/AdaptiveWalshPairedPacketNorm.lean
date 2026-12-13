/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveWalshPacketNorm

namespace AdaptiveTape
open OAI.Computability.IntegerMultiplication
open OAI.Computability.NearSquareRoot
open OAI.Computability.NearSquareRoot.FixedPoint
open OAI.Computability.NearSquareRoot.PhysicalWalshNode
open private asRecord from AdaptiveWalshMomentPacket

/-- Squared norm of the compensated rounding error of the actual paired row,
compared with its exact weighted moments before conversion. -/
theorem walshPairedPacket_compensated_sq_le {a W k : ℕ} {s : Shape}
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
    (hcrit : 6 * walshShiftDegree k ^ 2 * walshRepairChecks k + 1 +
      6 * walshShiftDegree k ^ 2 ≤ k)
    (hvol : walshMomentLaneLength a W s ≤ 2 ^ (2 * k)) :
    let d := walshScaledScale k i.val
    ∑ c : Fin (walshMomentLaneLength a W s),
      ‖((2 : ℝ) ^ d) •
        (value k (asRecord width (walshPairedRowField a W s width x sign d i.val c.val)) -
          (⟨(walshAddressMoment width x sign d i.val c : ℝ),
            (walshAddressMomentIm a W s width x sign d i.val c : ℝ)⟩ : ℂ))‖ ^ 2
      ≤ 1 / 2 ^ (136 * k) := by
  have hmul := Nat.mul_le_mul_left (6 * walshShiftDegree k ^ 2)
    (show i.val + 1 ≤ walshRepairChecks k from i.isLt)
  have hd : walshScaledScale k i.val ≤ k := by
    unfold walshScaledScale
    omega
  dsimp only
  refine pairedCompensatedVector_sq_le_volume hvol _ fun c => ?_
  obtain ⟨hr, hi⟩ := walshPairedPacket_entry_error width x sign i hdenR hfitR hdenI hfitI c
  exact walsh_compensated_component_error hd _ _ _ hr hi

#print axioms walshPairedPacket_compensated_sq_le
end AdaptiveTape
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
