/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativeStrokeCombineSum
import AdaptiveNativeStrokeBroadcast
import AdaptiveNativeStrokeReassemble

namespace AdaptiveTape.NativeAstraChart.Slab.Wing.Group.Slice
open OAI.Computability.IntegerMultiplication Code Bits Carry
open NativeLiveFrame NativeLiveFrame.Radices NativeStrideGather NativeFourier
open InterchangeFrameExec Layout Walk AstraPivot.Physical NativeSite.AstraMint ReadyMint
noncomputable section
set_option maxHeartbeats 800000
set_option synthInstance.maxSize 512
variable {cutoff parameter : ℕ} (H : Ready cutoff parameter) (t : Here H)
attribute [local instance] Slice.prime
variable (X : Column H t.i) (Y : Fin (m (Jb H t.i)) → Column H t.i)

def columnMix : Column H t.i := fun u r z =>
  clockBias H t r (X u r z) + ∑ j, clockMove H t r j (Y j u r z)

def mixWork := t.combine (broadcast H t X) (fun j => broadcast H t (Y j))

private theorem clockSum (b : BatchIx H t.i) (v : Lab parameter t.i)
    (u : Fin (pre (Jb H t.i))) (r : Fin (B H t.i).R) (z : Fin (T (Jb H t.i)))
    (x : t.Data) (ys : Fin (m (Jb H t.i)) → t.Data) :
    clockDeck H t b u r (t.combine x ys).output v z =
      clockBias H t r (clockDeck H t b u r x v z) +
      ∑ j, clockMove H t r j (clockDeck H t b u r (ys j) v z) :=
  t.combineSum x ys r ((grouping H t.i).head ((b,u),v)) z

theorem mixWork_clock (b : BatchIx H t.i) (v : Lab parameter t.i)
    (u : Fin (pre (Jb H t.i))) (r : Fin (B H t.i).R) :
    clockDeck H t b u r (mixWork H t X Y).output v = columnMix H t X Y u r := by
  funext z
  refine (clockSum H t b v u r z (broadcast H t X) (fun j => broadcast H t (Y j))).trans ?_
  simp only [broadcast_clock,columnMix]

theorem mixWork_live (b : BatchIx H t.i) (v : Lab parameter t.i) :
    liveCell H t b (mixWork H t X Y).output v = register H t.i (columnMix H t X Y) := by
  refine (register_live H t b v _).symm.trans ?_
  apply congrArg (register H t.i)
  funext u r
  exact (congrFun (read_liveCell H t b _ u r) v).trans (mixWork_clock H t X Y b v u r)

theorem mixWork_code : residueBuffer (mixWork H t X Y).output =
    (List.replicate (cols (Jb H t.i)) (register H t.i (columnMix H t X Y)).code).flatten := by
  refine (flatten_stock H t (mixWork H t X Y).output).symm.trans ?_
  unfold stock
  simp only [mixWork_live,List.ofFn_const]

#print axioms mixWork_clock
#print axioms mixWork_code
end
end AdaptiveTape.NativeAstraChart.Slab.Wing.Group.Slice
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
