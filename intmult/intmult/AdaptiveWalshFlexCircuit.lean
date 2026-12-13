/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveWalshFlexCore
import AdaptiveWalshFlexFour
import AdaptiveWalshStrokeOuterBank
import AdaptiveWalshStrokeRecenter

namespace AdaptiveTape.SharedExecution.VisitSplice.Root.Flex.Budget
open OAI.Computability.NearSquareRoot Space PhysicalWalshNode FixedPoint
open OAI.Computability.IntegerMultiplication Code
open WalshGeneratedPhysical AstraPredict Route Pencil AstraWeighted Recenter
noncomputable section
set_option maxHeartbeats 380000

def Boundary (d : Budget) := ∀ {I : Type} (P : I → Parent) (x : (i : I) → (P i).Bank),
  d.Pipe P (fun i => Route.request (P i) (x i))
    (fun i => Route.request (P i) (enterCore (p := P i) (x i))) (fun _ => []) ∧
  d.Pipe P (fun i => Route.request (P i) (x i))
    (fun i => Route.request (P i) (Recenter.route (p := P i) (postChart (P i).k) (x i))) (fun _ => [])

def Physical (d : Budget) := ∀ {I : Type} (P : I → Parent) (a : (i : I) → Casts (P i))
    (x : (i : I) → (P i).Bank),
  d.Pipe P (fun i => Route.request (P i) (x i))
    (fun i => Route.request (P i) (Recenter.normalized (wired (a i)) (x i)))
    (fun i => (circuit (wired (a i)) (enterCore (x i))).ordered (enterCore (x i)))

theorem physical {d : Budget} (point : PointMachine) (bound : d.Boundary) (ok : d.Installed) :
    d.Physical := by
  intro I P a x
  let y i := enterCore (x i)
  let b i := Recenter.path (a i) (y i)
  let w i := wired (a i)
  have mid : StrokeMiddle P b := Recenter.middle P w y (point P w y)
  have run := (ok.four P a y).core mid
  exact (run.before (bound P x).1).after (bound P (fun i => (b i).corrected)).2

#print axioms physical
end
end AdaptiveTape.SharedExecution.VisitSplice.Root.Flex.Budget
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
