/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativeStrokeRegister
import AdaptiveNativeStrokeBankRead

namespace AdaptiveTape.NativeAstraChart.Slab.Wing.Group.Slice
open OAI.Computability.NearSquareRoot.Interchange
open NativeLiveFrame NativeLiveFrame.Radices NativeStrideGather NativeFourier
open InterchangeFrameExec Layout Walk AstraPivot.Physical NativeSite.AstraMint ReadyMint
noncomputable section
set_option maxHeartbeats 560000
set_option synthInstance.maxSize 512
variable {cutoff parameter : ℕ} (H : Ready cutoff parameter) (t : Here H)
attribute [local instance] Slice.prime
variable (b : BatchIx H t.i) (r : Fin (B H t.i).R)

/-- Reference registers for one shift. The replay log is not an input to
this definition. Different shifts project the same control schedule. -/
def pencilReplay := replay H t.i (tableHandler H t.i)
  (stage H t.i (clockBias H t r) (clockMove H t r)) (liveCell H t b t.x)

/-- No assumed agreement of table handlers or of the input bytes. Every
component of the final live deck of this shift is the stage answer. -/
theorem pencilReplay_read (u : Fin (pre (Jb H t.i))) :
    deck H t.i u r (pencilReplay H t b r).1 = deck H t.i u r (liveCell H t b t.result) := by
  rw [read_liveCell]
  exact replay_clock H t b u r (tableHandler H t.i) (liveCell H t b t.x)
    (read_liveCell H t b t.x u r) (tableAgreement H t.i u r _ _ _)

#print axioms pencilReplay_read
end
end AdaptiveTape.NativeAstraChart.Slab.Wing.Group.Slice
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
