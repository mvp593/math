/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativeAstraGatesLift

/-! The exact route boundary of `Recipe.merged`. No premises about routing;
`AtTables` is the remaining obligation for the separate arithmetic layer. -/
namespace AdaptiveTape.NativeAstraChart.Slab.Wing.Group.Slice
open OAI.Computability.NearSquareRoot.Interchange
open NativeLiveFrame NativeLiveFrame.Radices NativeStrideGather NativeFourier
open InterchangeFrameExec Layout Walk AstraPivot.Physical
noncomputable section
set_option maxHeartbeats 100000
set_option synthInstance.maxSize 512
variable {cutoff parameter : ℕ} (H : Ready cutoff parameter) (i : WidePacket cutoff)
attribute [local instance] Slice.prime
variable (b : BatchIx H i) (u : Fin (pre (Jb H i))) (v : Lab parameter i)
  (r : Fin (B H i).R) (bias : Fiber H i →+ Fiber H i)
  (moves : Fin (m (Jb H i)) → Fiber H i →+ Fiber H i)
  (h : Handler H i (Fiber H i)) (Y : Lab parameter i → Cell H i)

abbrev books := (AstraPivot.Recipe.all (k := AstraPivot.Physical.k parameter i) bias moves).some

include b v in
theorem merged (tables : AtTables H i u r h (stage H i bias moves) (books H i bias moves) Y) :
    deck H i u r (record H i h (stage H i bias moves) Y).1 =
      AstraPivot.Recipe.merged (shape (reserve_eq H i)) (modulus_spec parameter i).2
        bias moves (deck H i u r Y) :=
  lift H i b u v r h (stage H i bias moves) (books H i bias moves) Y tables

#print axioms merged
end
end AdaptiveTape.NativeAstraChart.Slab.Wing.Group.Slice
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
