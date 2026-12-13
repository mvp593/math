/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveWalshFitWeightedReadback
import AdaptiveWalshPairedTargetVolume
import AdaptiveWalshFitWeightedEnvelope
import AdaptiveWalshFitGuard

namespace AdaptiveTape
open OAI.Computability.IntegerMultiplication
open OAI.Computability.NearSquareRoot
open OAI.Computability.NearSquareRoot.FixedPoint
open OAI.Computability.NearSquareRoot.PhysicalWalsh
open OAI.Computability.NearSquareRoot.PhysicalWalshNode
open OAI.Computability.NearSquareRoot.KernelPass
open private asRecord from AdaptiveWalshMomentPacket

/-- At production ordinals the actual converted weighted packet supplies both
solver components with the same three-quarter error bound. Encoding and
conversion-envelope guards are derived from source headroom. -/
theorem walshPairedWeightedSolverInput_accuracy {a W k : ℕ}
    (hw : 0 < W) (parent : Plan (a+1) W W) (hacc : RunAccurateAt hw parent k)
    {s : Shape} (hpos : 2 ≤ s.level) (hd : W^s.level ∣ s.pref)
    (hdepth : 2^s.level ≤ k) (hvol : count (a+1) s ≤ 2^(2*k))
    (width : s.w = componentBits k) (x : Fin (walshShiftCount k) → Data s)
    (sign : Fin (walshQueryCount k) → ZMod 2) (i : Fin (walshRepairChecks k))
    (hx : 4076863488 ≤ Nat.clog 2 (2+k))
    (hsrc : ∀ j, ‖nodeValues (a+1) (fractionBits k) s (x j)‖ ≤ (2 : ℝ) ^ (16*k))
    (m : Fin (laneCount a W s)) :
    let y := fun l : Fin (walshRepairChecks k) =>
      Reached.applyAxes hw parent s (List.finRange (a+1))
        (walshPairedRowField a W s width x sign (walshScaledScale k l.val) l.val)
    let v := idealChain (a := a) (W := W) s (List.finRange (a+1))
      (walshPairedWeightedLane (a := a) (W := W) width x sign i)
    let r := (2 : ℝ) ^ walshScaledScale k i.val
    (‖(hermiteFractionValue (walshPacketCheckEntry (a := a) (W := W) true s width y i m) : ℝ)
      - r * (v m.val).re‖ ≤ (3/4) * walshPinnedTarget k) ∧
    (‖(hermiteFractionValue (walshPacketCheckEntry (a := a) (W := W) false s width y i m) : ℝ)
      - r * (v m.val).im‖ ≤ (3/4) * walshPinnedTarget k) := by
  intro y v r
  have hl : 0 < s.level := by omega
  have hlog : 256 ≤ Nat.clog 2 (2+k) := by omega
  have hcrit := criterion_of_log_two k hx
  have hk : 1 ≤ k := by omega
  have hmul := Nat.mul_le_mul_left (6 * walshShiftDegree k ^ 2)
    (show i.val + 1 ≤ walshRepairChecks k from i.isLt)
  have hsrc' j := (hsrc j).trans (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2)
    (show 16*k ≤ 17*k by omega))
  have g := walshPairCheckGuards_of_reachedNorm (a := a) hw hl hd width x sign hlog hsrc' i
  have henv := walshPairedWeightedLane_childEnvelope width x sign i
    (fun c => (g c).1) (fun c => (g c).2.1) (fun c => (g c).2.2.1) (fun c => (g c).2.2.2)
    hw hl hd hvol hk (by omega) hlog hsrc
  have hbound := walshPairedWeightedLane_compensated_target_of_volume hw parent hacc hpos
    hd hdepth hvol width x sign i (fun c => (g c).1) (fun c => (g c).2.1)
    (fun c => (g c).2.2.1) (fun c => (g c).2.2.2) hx henv
  have hscale : walshScaledScale k i.val ≤ fractionBits k := by
    unfold walshScaledScale fractionBits
    omega
  exact walshPacketCheckEntry_error_of_lane width y i v m hscale hbound

#print axioms walshPairedWeightedSolverInput_accuracy
end AdaptiveTape
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
