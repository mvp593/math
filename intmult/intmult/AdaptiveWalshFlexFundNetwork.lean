/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveWalshFlexNetwork
import AdaptiveWalshFlexFunded
import AdaptiveWalshFlexWaveRate

namespace AdaptiveTape.SharedExecution.VisitSplice.Root.Flex
open AstraPredict Pencil MultiplierWorkDraft Film
noncomputable section
set_option maxHeartbeats 420000

theorem paidNetwork (p : InterchangeProgram) (a : Board.Network) (ready : a.Ready) :
    ∃ n, Board.Kernels n a.operations (Budget.allowance p 12).scan (Budget.allowance p 12).scratch := by
  have hv (u : Parent) : u.volume ≤ routeTime p u :=
    (show u.volume ≤ stepRoom u from Nat.le_add_left ..).trans (Nat.le_add_left ..)
  have many : (Budget.allowance p 12).Covers (MaxBill p 4) stepRoom :=
    Budget.wave_funded p 4 hv (Budget.funded p 0)
  exact a.kernels p (Budget.funded p 12) many ready

#print axioms paidNetwork
end
end AdaptiveTape.SharedExecution.VisitSplice.Root.Flex
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
