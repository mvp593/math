/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativeStrokeChannel
import AdaptiveNativeStrokePortRun

namespace AdaptiveTape.NativeSite.AstraMint.Channel
open OAI.Computability.IntegerMultiplication Code Bits
open NativeLiveFrame NativeLiveFrame.Radices NativeFourier InterchangeFrameExec ReadyMint
open NativeAstraChart.Slab.Wing.Group.Slice
noncomputable section
set_option maxHeartbeats 420000
set_option synthInstance.maxSize 512

theorem feedsFit : Fits R V (fun i => List.ofFn i.row) := by
  have each := BankJob.columnFits (fun j : Σ a : Channel, Fin a.num => j.1.packet) (fun j => j.1.y j.2)
  obtain ⟨C,e,hC⟩ := each
  apply ((Cost.const R V 1).add ((((Cost.clock R V e).times C).add (Cost.const _ _ 1)).factor length)).mono
  intro i
  exact (sizeTab i.row (B := C * bill R V e i) (fun j => hC ⟨i,j⟩)).trans
    (by rw [Nat.mul_comm i.num])

#print axioms feedsFit
end
end AdaptiveTape.NativeSite.AstraMint.Channel
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
