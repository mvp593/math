/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativeStrokeChunks
import AdaptiveNativeStrokeReassemble
import AdaptiveNativeStrokeDiagonal
import AdaptiveNativeRouteOrder

namespace AdaptiveTape.NativeAstraChart.Slab.Wing.Group.Slice
open OAI.Computability.IntegerMultiplication Code Bits Carry
open NativeLiveFrame NativeLiveFrame.Radices NativeStrideGather NativeFourier
open InterchangeFrameExec Layout Walk AstraPivot.Physical NativeSite.AstraMint ReadyMint StrokeTwo
noncomputable section
set_option maxHeartbeats 600000
set_option synthInstance.maxSize 512
variable {cutoff parameter : ℕ} (H : Ready cutoff parameter) (t : Here H) (x : t.Data)
attribute [local instance] Slice.prime

def batchRows (b : BatchIx H t.i) := List.ofFn fun z =>
  (liveCell H t b x ((AstraPivot.labelIndex _ _).symm z)).code

theorem stock_batches : stock H t x = (List.ofFn (batchRows H t x)).flatten := by
  have he (b : BatchIx H t.i) : batchRows H t x b = List.ofFn fun z =>
      (liveCell H t b x ((AstraPivot.labelIndex _ _).symm (Fin.cast (labels_eq H t.i) z))).code :=
    List.ofFn_congr (labels_eq H t.i).symm _
  simp only [show batchRows H t x = _ from funext he,NativeFourier.Route.flatten_ofFn_pair]
  rfl

theorem diagonal_live (b : BatchIx H t.i) :
    List.ofFn (fun z => (diagonal H t.i (fun _ => liveCell H t b x)
      ((AstraPivot.labelIndex _ _).symm z)).code) = batchRows H t x b := by
  apply congrArg List.ofFn
  funext z
  exact congrArg (fun y : Cell H t.i => y.code) (register_live H t b _ x)

theorem diagonal_result (b : BatchIx H t.i) :
    List.ofFn (fun z => (diagonal H t.i (fun r => (pencilReplay H t b r).1)
      ((AstraPivot.labelIndex _ _).symm z)).code) = batchRows H t t.result b := by
  apply congrArg List.ofFn
  funext z
  exact congrArg (fun y : Cell H t.i => y.code) (replay_bytes H t b _)

#print axioms stock_batches
#print axioms diagonal_live
#print axioms diagonal_result
end
end AdaptiveTape.NativeAstraChart.Slab.Wing.Group.Slice
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
