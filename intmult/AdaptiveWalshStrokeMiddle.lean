/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveWalshStrokePipe
import AdaptiveWalshStrokeCommand

namespace AdaptiveTape.SharedExecution.AstraWeighted.Wiring
open OAI.Computability.IntegerMultiplication Code
open OAI.Computability.NearSquareRoot PhysicalWalshNode Space FixedPoint
open VisitSplice WalshGeneratedPhysical Filter AstraPredict Route
noncomputable section
set_option maxHeartbeats 710000
variable {I : Type} (P : I → Parent) (W : (i : I) → Wiring (P i)) (X : (i : I) → (P i).Bank)

def PointWork : Prop := StrokeLocal P (fun i => post ((W i).left (X i)) ((W i).right (X i)))
    (fun i => prepareInverse ((W i).left (X i)) ((W i).right (X i)))

/-- The check and inverse conversions run with their genuine replies. Only
local point arithmetic between those conversion pairs remains to supply. -/
theorem strokeMiddle (h : PointWork P W X) :
    StrokePipe P (fun i => ((W i).circuit (X i)).ask (X i))
      (fun i => ((W i).circuit (X i)).got) (fun i => ((W i).circuit (X i)).middle) := by
  have f := dual_pipe P .checkPX .checkX (fun i => (W i).d.px) (fun i => (W i).d.x)
    (fun i => formed ((W i).forecast (X i))) (fun i => formed (X i))
  have g := dual_pipe P .inverseZ .inverseFZ (fun i => (W i).d.z) (fun i => (W i).d.fz)
    (fun i => (W i).solve (X i) false) (fun i => (W i).solve (X i) true)
  have first := (StrokePipe.localRun (strokeRows P W X)).join f.stroke
  exact (first.after (StrokePipe.localRun h)).join (((shifts P W X).after g).stroke)

#print axioms strokeMiddle
end
end AdaptiveTape.SharedExecution.AstraWeighted.Wiring
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
