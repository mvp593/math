/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativeStrokeSixthPass
import AdaptiveNativeStrokeFinishChain
import AdaptiveNativeStrokeTableRoute

namespace AdaptiveTape.NativeSite.AstraMint.BankJob.RectOrder
open OAI.Computability.IntegerMultiplication Code Bits Filter
open NativeLiveFrame NativeLiveFrame.Radices NativeStrideGather NativeFourier InterchangeFrameExec
open NativeAstraChart.Slab.Wing.Group NativeAstraChart.Slab.Wing.Group.Slice ReadyMint
noncomputable section
set_option maxHeartbeats 770000
set_option synthInstance.maxSize 512

def restoreGrid (u : BankJob) (x : u.signal (Collected u)) := u.routed (restoreFrom u) (restoreOp u) x

def finishGrid (u : BankJob) (x : u.signal (Collected u)) : u.signal (FinalLabel u) :=
  fun r => tableHandler u.H u.i (finishOp u) (restoreGrid u x r)

def restoreCount (u : BankJob) := u.routeCount (restoreFrom u) (restoreOp u)

/-- The only paid calls after query summation come from restoring the occupied cells. -/
theorem sixthDrive (o : RectOrder) : Travel o.collectedRows finalRows finishGrid restoreCount := by
  obtain ⟨a,h⟩ := orderDrive o.collectedRows o.collectedPerm o.collectedRows o.collectedPerm
    o.collectedDom restoreFrom restoreOp o.sixthPass
  obtain ⟨b,k⟩ := o.finishChain
  refine ⟨a+b,?_⟩
  filter_upwards [h,k] with t ht kt
  filter_upwards [ht,kt] with c hc kc
  intro H J C V _ _ i batch v X input carry n g prev
  rw [← Nat.add_assoc]
  exact kc H i (fun j => restoreGrid (atPacket H (i j)) (X j)) input carry
    (g := g+a) (n := fun j => n j + restoreCount (atPacket H (i j)))
    (hc H i batch v X input carry prev)

#print axioms sixthDrive
end
end AdaptiveTape.NativeSite.AstraMint.BankJob.RectOrder
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
