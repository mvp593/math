/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveWalshInverseMarkedStream

namespace AdaptiveTape
open OAI.Computability.IntegerMultiplication OAI.Computability.IntegerMultiplication.Code
open OAI.Computability.NearSquareRoot OAI.Computability.NearSquareRoot.Space
open OAI.Computability.NearSquareRoot.FixedPoint
open OAI.Computability.NearSquareRoot.PhysicalWalsh
open OAI.Computability.NearSquareRoot.PhysicalWalshNode
open OAI.Computability.NearSquareRoot.FlatWalshNode
open OAI.Computability.NearSquareRoot.KernelPass
open private asRecord from AdaptiveWalshMomentPacket

/-- At a live ordinal, the actual solver error and headroom discharge both
record-encoding guards for the streamed inverse input. -/
theorem walshInverseMarkedActual_at {a W k : ℕ} (part second : Bool)
    (hw : 0 < W) (parent : Plan (a+1) W W) (hacc : RunAccurateAt hw parent k)
    {s : Shape} (hpos : 2 ≤ s.level) (hd : W^s.level ∣ s.pref)
    (hdepth : 2^s.level ≤ k) (hvol : count (a+1) s ≤ 2^(2*k))
    (width : s.w = componentBits k) (x : Fin (walshShiftCount k) → Data s)
    (sign : Fin (walshQueryCount k) → ZMod 2) (hx : 4076863488 ≤ Nat.clog 2 (2+k))
    (hsrc : ∀ j, ‖nodeValues (a+1) (fractionBits k) s (x j)‖ ≤ (2 : ℝ)^(16*k))
    (i : Fin (walshRepairChecks k)) (n : Fin (laneCount a W s)) :
    let q := fun m => walshInverseSolverPick second i (walshInverseSolverOutput part hw parent width x sign m)
    walshInverseMarkedPrep (tally (componentBits k),tally (fractionBits k),tally (9*k),q n.val) =
      Dusk.mark (asRecord width (walshInverseEncodeRow width (fun m => walshInverseScaledFraction k (q m)) n.val)) := by
  intro q
  have h := walshInverseSolverRows_lane part second hw parent hacc hpos hd hdepth hvol
    width x sign hx hsrc i n.val n.isLt
  have hk : 1 ≤ k := by have := criterion_of_log_two k hx; omega
  have hf := walshInverseScaledFraction_headroom k hk (q n.val) h.1 _ h.2.1 h.2.2
  exact walshInverseMarkedPrep_at width q n.val hf.1 hf.2.2

#print axioms walshInverseMarkedActual_at
end AdaptiveTape
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
