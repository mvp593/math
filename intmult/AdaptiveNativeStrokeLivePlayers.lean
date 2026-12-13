/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativeStrokeLiveBoth
import AdaptiveNativeStrokeLiveLength
import AdaptiveNativeStrokePlayer

namespace AdaptiveTape.NativeAstraChart.Slab.Wing.Group.Slice
open OAI.Computability.NearSquareRoot.Interchange Filter
open NativeLiveFrame NativeLiveFrame.Radices NativeStrideGather NativeFourier InterchangeFrameExec
open NativeSite.AstraMint ReadyMint StrokeSchedule Layout
attribute [local instance] Slice.prime
noncomputable section
set_option maxHeartbeats 620000
set_option synthInstance.maxSize 512

theorem livePlayers : Players := by
  obtain ⟨e,h⟩ := liveBoth
  refine ⟨e,?_⟩
  filter_upwards [h] with t ht
  filter_upwards [ht] with c hc H
  refine ⟨_,fun _ => 0,fun _ _ => 0,hc H,?_⟩
  intro s
  rw [two_mul,countSix_eq H s 0 (fun _ => 0)]

theorem liveStages : NativeFourier.Stages := livePlayers.stages

#print axioms livePlayers
#print axioms liveStages
end
end AdaptiveTape.NativeAstraChart.Slab.Wing.Group.Slice
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
