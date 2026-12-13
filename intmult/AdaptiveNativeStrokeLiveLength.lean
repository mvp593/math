/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativeStrokeLiveSix

namespace AdaptiveTape.NativeAstraChart.Slab.Wing.Group.Slice
open OAI.Computability.NearSquareRoot.Interchange
open NativeLiveFrame NativeLiveFrame.Radices NativeStrideGather NativeFourier InterchangeFrameExec
open NativeSite.AstraMint ReadyMint BankJob.RectOrder StrokeSchedule Layout
attribute [local instance] Slice.prime
noncomputable section
set_option maxHeartbeats 820000
set_option synthInstance.maxSize 512
variable {c t : ℕ} (H : Ready c t) (s : Here H)

theorem countSix_eq (a : Fiber H s.i →+ Fiber H s.i)
    (b : Fin (m (Jb H s.i)) → Fiber H s.i →+ Fiber H s.i) :
    countSix H s = (scheduleBy (explicit H s.i) (stage H s.i a b)).length := by
  simp only [countSix,countFive,countFour,countThree,prepareCount,alignCount,gatherCount,distCount,
    undoCount,restoreCount,BankJob.routeCount,instrRoute,stage,AstraPivot.plan,StageRoute.stage,
    StageRoute.partials,StageRoute.mix,StageRoute.scatter,StageRoute.collect,scheduleBy,
    List.length_append,List.length_nil,Nat.add_zero,Nat.zero_add,Nat.add_assoc]
  rfl

#print axioms countSix_eq
end
end AdaptiveTape.NativeAstraChart.Slab.Wing.Group.Slice
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
