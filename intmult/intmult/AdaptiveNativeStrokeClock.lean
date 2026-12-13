/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativeStrokeReplayPrice
import AdaptiveNativeStrokePencil

namespace AdaptiveTape.NativeAstraChart.Slab.Wing.Group.Slice
open OAI.Computability.NearSquareRoot.Interchange
open NativeLiveFrame NativeLiveFrame.Radices NativeStrideGather NativeFourier
open InterchangeFrameExec Layout Walk AstraPivot.Physical NativeSite.AstraMint ReadyMint
noncomputable section
set_option maxHeartbeats 1100000
set_option synthInstance.maxSize 512
variable {cutoff parameter : ℕ} (H : Ready cutoff parameter) (t : Here H)
attribute [local instance] Slice.prime
variable (b : BatchIx H t.i) (u : Fin (pre (Jb H t.i))) (r : Fin (B H t.i).R)

abbrev clockBias : Fiber H t.i →+ Fiber H t.i := t.fullBias r
abbrev clockMove : Fin (m (Jb H t.i)) → Fiber H t.i →+ Fiber H t.i := t.fullMove r

def clockDeck (x : t.Data) (v : Lab parameter t.i) (z : Fin (T (Jb H t.i))) : Fiber H t.i :=
  t.fullRow r x ((grouping H t.i).head ((b,u),v)) z

private theorem clockShift (v : Lab parameter t.i) (z : Fin (T (Jb H t.i))) :
    AstraPivot.Recipe.merged (shape (reserve_eq H t.i)) (modulus_spec parameter t.i).2
      (clockBias H t r) (clockMove H t r) (clockDeck H t b u r t.x) v z =
      clockDeck H t b u r t.result v z :=
  t.fullClock r (grouping H t.i) (modulus_spec parameter t.i).2
    (fun w => (grouping H t.i).head ((b,u),w)) v z

/-- The `replay` result on the actual clock, with no further hypothesis
on the terminal row. Only the input registers and the local tables need
to be established for this pencil and prefix. -/
theorem replay_clock (h : Handler H t.i (Fiber H t.i)) (Y : Lab parameter t.i → Cell H t.i)
    (src : deck H t.i u r Y = clockDeck H t b u r t.x)
    (tables : AtTables H t.i u r h (stage H t.i (clockBias H t r) (clockMove H t r))
      (books H t.i (clockBias H t r) (clockMove H t r)) Y) :
    deck H t.i u r (replay H t.i h (stage H t.i (clockBias H t r) (clockMove H t r)) Y).1 =
      clockDeck H t b u r t.result := by
  funext v
  exact congrFun ((replay_merged H t.i b v h u r (clockBias H t r) (clockMove H t r) Y tables).trans
    ((congrArg (AstraPivot.Recipe.merged (shape (reserve_eq H t.i)) (modulus_spec parameter t.i).2
      (clockBias H t r) (clockMove H t r)) src).trans
      (funext fun w => funext (clockShift H t b u r w)))) v

#print axioms replay_clock
end
end AdaptiveTape.NativeAstraChart.Slab.Wing.Group.Slice
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
