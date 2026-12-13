/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveWalshStrokeBalancedFold
import AdaptiveWalshStrokeBoost
import AdaptiveWalshAstraWeightedMiddle

namespace AdaptiveTape.SharedExecution.AstraWeighted.Recenter
open OAI.Computability.NearSquareRoot FixedPoint
open VisitSplice WalshGeneratedPhysical Lift
noncomputable section
set_option maxHeartbeats 260000
variable {p : Parent}

theorem leg_gap (u : p.Bank) (a : Place p) (b : Shift p.k) (z : Check p.k → ℂ)
    {U ε : ℝ} (hu : 0 ≤ U) (he : 0 ≤ ε)
    (hx : ∀ l, ‖value p.k (u (checkSlot a l))‖ ≤ U)
    (err : ∀ l, ‖value p.k (u (checkSlot a l)) - z l‖ ≤ ε)
    (fit : cost p.k b.val (walshRepairChecks p.k) U ≤ (2:ℝ)^(24*p.k)) :
    ‖value p.k (leg (lowered u) (slot a b)) - (∑ l, (b.val:ℂ)^l.val * z l)‖ ≤
      spike (70*p.k) + cost p.k b.val (walshRepairChecks p.k) ε := by
  rw [leg_slot]
  exact balanced_leg (fun l => u (checkSlot a l)) z hu he hx err fit

#print axioms leg_gap
end
end AdaptiveTape.SharedExecution.AstraWeighted.Recenter
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
