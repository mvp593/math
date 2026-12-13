/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativeAstraChartGrouping
import AdaptiveNativeAstraPivotGate
import AdaptiveNativeAstraFourierAlign

/-! Both kinds of charged gate at the same real ordinal. A main query
uses a positive selector; a reserve conversion acts on the early left
and late right of the pinned diagram. -/
namespace AdaptiveTape.NativeAstraChart.Slab.Wing.Group
open OAI.Computability.NearSquareRoot.Interchange
open NativeLiveFrame NativeLiveFrame.Radices NativeStrideGather NativeFourier
open NativeFourier.Axis InterchangeFrameExec Layout Walk AstraPivot.Physical
noncomputable section
set_option maxHeartbeats 450000
set_option synthInstance.maxSize 512
variable {cutoff parameter : ℕ} {j : StrideStage cutoff parameter}

private theorem loc_eq (hm : 2 ≤ m j)
    (hJ : J j = NativeGood.rows (m j) * NativeLarge.capacity (m j))
    (hn : (Wire.batch j hm).N = (Wire.finalBits j).length)
    (k : Fin (m j)) (r : Fin (Wire.batch j hm).R) (y : Fin (Wire.batch j hm).span)
    (d d' : Fin (Wire.batch j hm).S) (hd : (Wire.batch j hm).swaps.Q k d = d')
    (e : Fin (cols j)) (x x' : Col j) (h : slack j)
    (hx : ((Wire.batch j hm).addr hn (r,cat y d)).val = (global j e x).val)
    (hx' : ((Wire.batch j hm).addr hn (r,cat y d')).val = (global j e x').val) :
    act h (main j k) (main j k) x = x' := by
  let B := Wire.batch j hm
  have hq := B.Q_at hn k r y d
  rw [hd] at hq
  have ht := (Wire.batch_Q j hm hJ k hn (B.addr hn (r,cat y d))).symm.trans hq
  have he : Fin.cast (Wire.preserved j).symm (B.addr hn (r,cat y d)) = global j e x := Fin.ext hx
  rw [he,Q_global h k] at ht
  have hz := (congrArg Fin.val ht).trans hx'
  rw [Fin.val_cast,global_val,global_val] at hz
  exact Fin.ext (Nat.add_left_cancel hz)

variable (H : Ready cutoff parameter) (i : WidePacket cutoff)
  (b : BatchIx H i) (u : Fin (pre (Jb H i))) (v : Lab parameter i)
  (r : Fin (B H i).R) (c : Fin (B H i).C) (g : Fin (G (Jb H i))) (s : Fin (S (Jb H i)))

abbrev place (z : LandAt H i) := atLoc (reserve_eq H i) (sub H i u r c) g s z

include b v in
theorem main_eq (k : Fin (m (Jb H i))) (z : LandAt H i) :
    act (job_slack H.clock.radices i) (main _ k) (main _ k) (place H i u r c g s z) =
      place H i u r c g s (AstraPivot.Gate.step (.pair k) z) := by
  let W := (grouping H i).W
  have hd : (B H i).swaps.Q k (AstraPivot.loc W.count g s z) =
      AstraPivot.loc W.count g s (AstraPivot.Q k z) := by
    exact (congrFun (W.query k) _).trans (AstraPivot.loc_Q W.count g s z k)
  exact loc_eq (j := Jb H i) (physicalArity H i) (physicalStride H i) (physicalPlan H i).size k r
    (cat ((grouping H i).head ((b,u),v)) c) (AstraPivot.loc W.count g s z) (AstraPivot.loc W.count g s (AstraPivot.Q k z)) hd (col H i b v) (place H i u r c g s z) (place H i u r c g s (AstraPivot.Q k z)) (job_slack H.clock.radices i)
    (site_eq H i b u v r c g s z) (site_eq H i b u v r c g s (AstraPivot.Q k z))

#print axioms main_eq
end
end AdaptiveTape.NativeAstraChart.Slab.Wing.Group
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
