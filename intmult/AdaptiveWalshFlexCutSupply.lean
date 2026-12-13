/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveWalshFlexDualAt
import AdaptiveWalshFlexRankCast
import AdaptiveWalshFlexPortsReady

namespace AdaptiveTape.SharedExecution.AstraPredict.Pencil.Film.Port
open OAI.Computability.IntegerMultiplication Code Strip
open OAI.Computability.NearSquareRoot KernelPass
open OAI.LinearAlgebra.FiniteFourier WalshGeneratedPhysical VisitSplice
noncomputable section
set_option maxHeartbeats 490000

theorem cutSupply : CutSupply := by
  intro X r P f a frame
  have w := pivot_mask (f:=f) a frame
  have t := recut_at (f:=f) a w
  refine ⟨?_,w.compl.size,?_,?_⟩
  · simp only [span_eq]; exact w.size
  · intro x
    exact (primal_iff (f:=f) a frame x).trans (t (fun i => walshFreePrimalCoordinates (f i).val (x i)))
  · intro x
    exact (dual_iff (f:=f) a frame x).trans (t (fun i => walshFreeDualCoordinates (f i).val (x i)))

/-- All five charts are compiled from their actual headers. -/
theorem ready : Board.ports.Ready := Board.ports_ready cutSupply

#print axioms cutSupply
#print axioms ready
end
end AdaptiveTape.SharedExecution.AstraPredict.Pencil.Film.Port
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
