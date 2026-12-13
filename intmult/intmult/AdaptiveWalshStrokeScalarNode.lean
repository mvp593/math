/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveWalshStrokeScalarCore
import AdaptiveWalshStrokeNodeError
import AdaptiveWalshStrokeSliceNode

namespace AdaptiveTape.SharedExecution.AstraWeighted.Recenter
open OAI.Computability.IntegerMultiplication Code
open OAI.Computability.NearSquareRoot FixedPoint
open VisitSplice AstraPredict AstraPredict.Pencil
noncomputable section
set_option maxHeartbeats 360000
variable {p : Parent} {op : Cmd} {L : ℕ} {B S M C F δ : ℝ}

def nodeNoise (p : Parent) (δ : ℝ) :=
  2 * totalNoise p (forecastNoise p (widthGain p * δ)) (widthGain p * δ)

def actual (a : Casts p) (x : p.Bank) := (circuit (wired a) (enterCore x)).ordered (enterCore x)

theorem scalar_node (u : Uniform (Film.ops p) op L) (a : Casts p) (x : p.Bank)
    (f : Film.Fence p S C (widthGain p * δ) F) (g : RepairCaps p (widthGain p * δ))
    (q : ScalarCore p B S M (widthGain p * δ)) (hx : Peak x B) (hd : 0 ≤ δ)
    (children : ∀ j ∈ actual a x, j.node.Point δ) :
    Node.Point ⟨p.k,p.s,p.hd,x,normalized (wired a) x⟩ (nodeNoise p δ) := by
  have paid := Job.Close.of_point hd ((circuit (wired a) (enterCore x)).sites (enterCore x)) children
  have h := ordered_forecasts u f a (enterCore x) paid
  have bounds := scalar_core (wired a) (enterCore x) g q h (route_peak (preChart p.k) x hx)
  exact node_error (wired a) x g q.noise bounds h.middle

#print axioms scalar_node
end
end AdaptiveTape.SharedExecution.AstraWeighted.Recenter
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
