/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveWalshAstraPredictLegs

/-! The physical signed repair postpass, and the complete conditional
bank-to-bank pipeline. Nothing is assumed about the child orders beyond
the four exact check blocks inside `Middle`. -/
namespace AdaptiveTape.SharedExecution.AstraPredict.Route
open OAI.Computability.NearSquareRoot Space PhysicalWalshNode FixedPoint
open OAI.Computability.IntegerMultiplication Code
open WalshGeneratedPhysical VisitSplice Filter Tape
noncomputable section
set_option maxHeartbeats 1200000

variable {I : Type} (P : I → Parent) (a : (i : I) → Path (P i))

private def regroup (x : Row × Row × Row × Row × Header.Wire) :=
  (((x.2.1,x.2.2.1),(x.2.2.2.1,x.1)),x.2.2.2.2)

private theorem endgame : Pipe P (fun i => (a i).fourOut)
    (fun i => request (P i) (a i).answer) (fun _ => []) := by
  have h := (row_light P (fun i => (a i).pz)).pair ((row_light P (fun i => (a i).pppx)).pair
    ((row_light P (fun i => (a i).px)).pair ((row_light P (fun i => (a i).fz)).pair (wire_light P))))
  have r : Pipe P (fun i => (a i).fourOut) (fun i => (a i).tailIn) (fun _ => []) :=
    Pipe.easy h (show Easy regroup by unfold regroup; fun_prop)
  have t : Pipe P (fun i => (((P i).words (a i).pppx,(P i).words (a i).px),
      ((P i).words (a i).fz,(P i).words (a i).pz)))
      (fun i => (P i).words (a i).answer) (fun _ => []) :=
    Pipe.task (scheduledRepairTailParent_bounded.on (fun i => (a i).tail))
  have z := (row_light P (fun i => (a i).answer)).pair (wire_light P)
  exact ((t.keep (wire_light P)).before r).after (Pipe.easy z Easy.exchange)

theorem finish (op : Cmd) (L : ℕ) (ok : ∀ i, (a i).Ordinary op L) (mid : Middle P a) :
    Pipe P (fun i => request (P i) (a i).x) (fun i => request (P i) (a i).answer)
      (fun i => (a i).ordered) :=
  (((((one ok).join (check mid)).join (two ok)).join (three ok)).join (four ok)).after (endgame P a)

#print axioms finish
end
end AdaptiveTape.SharedExecution.AstraPredict.Route
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
