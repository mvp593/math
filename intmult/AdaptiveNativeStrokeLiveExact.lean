/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativeStrokeLiveSix

namespace AdaptiveTape.NativeAstraChart.Slab.Wing.Group.Slice
open OAI.Computability.IntegerMultiplication Code Bits Filter
open NativeLiveFrame NativeLiveFrame.Radices NativeStrideGather NativeFourier InterchangeFrameExec
open NativeSite.AstraMint ReadyMint BankJob.RectOrder
noncomputable section
set_option maxHeartbeats 810000
set_option synthInstance.maxSize 512
variable {c t : ℕ} (H : Ready c t) (s : Here H) (b : BatchIx H s.i)

theorem finishedReplay (r : Fin (B H s.i).R) :
    finishedGrid H s b r = (pencilReplay H s b r).1 := by
  rfl

theorem finishedBatch : (packetOf H s).readRows (finalRows (packetOf H s)) (finishedGrid H s b) =
    batchRows H s s.result b := by
  rw [show finishedGrid H s b = (fun r => (pencilReplay H s b r).1) from funext (finishedReplay H s b)]
  unfold BankJob.readRows finalRows StrokeMinor.LabelOrder.labelOrder
  rw [List.map_ofFn]
  exact diagonal_result H s b

#print axioms finishedReplay
#print axioms finishedBatch
end
end AdaptiveTape.NativeAstraChart.Slab.Wing.Group.Slice
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
