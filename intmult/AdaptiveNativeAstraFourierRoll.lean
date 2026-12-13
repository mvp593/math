/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativeAstraFourierPacked
import AdaptiveNativeThinFold

/-! Synchronized whole-sheet spectral sweeps, one skinny panel per j. -/
namespace AdaptiveTape.NativeFourier.Wire.Skinny
open NativeAstraChart.Layout NativeStrideGather NativeGood NativeLarge AstraSolve
noncomputable section
set_option maxHeartbeats 1000000
variable {cutoff parameter : ℕ} (j : StrideStage cutoff parameter) (hm : 2 ≤ m j)
    (hJ : J j = rows (m j) * capacity (m j)) (p : ℕ)

/-- Only one list of query indices; no outer traversal over check indices,
labels, clock digits or a side selector. -/
def roll (b : Bool) (ks : List (Fin (m j))) (a : (batch j hm).Sheet) :=
  ks.foldl (fun x k => gateStep j hm hJ k x p b) a

theorem roll_eq (b : Bool) (ks : List (Fin (m j))) (a : (batch j hm).Sheet)
    (ha : (batch j hm).Rectangular a) (r : Fin (batch j hm).span) :
    roll j hm hJ p b ks a r =
      (ks.map (batch j hm).swaps.Q).foldl (fun y q =>
        route (AstraSolve.Setup.context p (m j)).1.1 (batch j hm).thin b q y) (a r) := by
  induction ks generalizing a with
  | nil => rfl
  | cons k ks ih =>
    exact (ih _ (gateStep_rect j hm hJ k a p b)).trans
      (congrArg (fun u => (ks.map (batch j hm).swaps.Q).foldl (fun y q =>
        route (AstraSolve.Setup.context p (m j)).1.1 (batch j hm).thin b q y) u)
          (gateStep_eq j hm hJ k a ha r p b))

def enter := roll j hm hJ p false (List.finRange (m j)).reverse
def leave := roll j hm hJ p true (List.finRange (m j))

theorem enter_eq (a : (batch j hm).Sheet) (ha : (batch j hm).Rectangular a) :
    enter j hm hJ p a = (batch j hm).inCheck p a := by
  funext r
  unfold enter
  erw [roll_eq j hm hJ p _ _ a ha,List.map_reverse]
  exact Batch.foldl_route_false_reverse _ _ _ _

theorem leave_eq (a : (batch j hm).Sheet) (ha : (batch j hm).Rectangular a) :
    leave j hm hJ p a = (batch j hm).outCheck p a := by
  funext r
  unfold leave
  rw [roll_eq j hm hJ p _ _ a ha]
  exact Batch.foldl_route_true _ _ _ _

#print axioms enter_eq
#print axioms leave_eq
end
end AdaptiveTape.NativeFourier.Wire.Skinny
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
