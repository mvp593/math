/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativeStrokeChannelPrice

namespace AdaptiveTape.NativeSite.AstraMint.Channel
open OAI.Computability.IntegerMultiplication Code Bits
open NativeLiveFrame NativeLiveFrame.Radices NativeFourier InterchangeFrameExec ReadyMint
open NativeAstraChart.Slab.Wing.Group.Slice
noncomputable section
set_option maxHeartbeats 750000
set_option synthInstance.maxSize 512

private theorem paid {c t : ℕ} (h : Ready c t) (i : WidePacket c) :
    (score h).n i ≤ workingVolume h i := by
  simp only [score,workingVolume,Nat.le_add_right]

/-- Run a single destination directly from the physical cells and original tickets. -/
theorem run : Fast R V input result := by
  have bound (a : Channel) : (score a.h).n a.s.i ≤ a.V := paid a.h a.s.i
  exact Score.portRun (fun a : Channel => score a.h) s
    (fun a => broadcast a.h a.s a.x) (fun a j => broadcast a.h a.s (a.y j)) bound length width
    (fun a => columnCount a.h a.s) seed row (BankJob.contextFits.pull packet)
    (BankJob.columnFits packet x) feedsFit (fun a => broadcast_code a.h a.s a.x)
    (fun a j => broadcast_code a.h a.s (a.y j)) readFirst readFirst_easy result
    (fun a => mixWork_output a.h a.s a.x a.y)

theorem ticketFits : Fits R V (fun a => a.s.tickets) := run.start.easy Easy.fst.sndCompose

#print axioms run
#print axioms ticketFits
end
end AdaptiveTape.NativeSite.AstraMint.Channel
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
