/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativeStrokeChunks
import AdaptiveNativeStrokeRegister

namespace AdaptiveTape.NativeAstraChart.Slab.Wing.Group.Slice
open OAI.Computability.IntegerMultiplication Code Bits Carry
open NativeLiveFrame NativeLiveFrame.Radices NativeStrideGather NativeFourier
open InterchangeFrameExec Layout Walk AstraPivot.Physical NativeSite.AstraMint ReadyMint
noncomputable section
set_option maxHeartbeats 680000
set_option synthInstance.maxSize 512
variable {cutoff parameter : ℕ} (H : Ready cutoff parameter) (t : Here H)
attribute [local instance] Slice.prime

def broadcast (X : Column H t.i) : t.Data := fun i =>
  readGrid H t.i X (finProdFinEquiv.symm (Fin.cast (stockSize H t) i)).2

theorem broadcast_at (X : Column H t.i) (b : BatchIx H t.i) (v : Lab parameter t.i)
    (z : Col (Jb H t.i)) : broadcast H t X (liveAddress H t b v z) = readGrid H t.i X z := by
  have e : Fin.cast (stockSize H t) (liveAddress H t b v z) = finProdFinEquiv (col H t.i b v,z) := rfl
  exact congrArg (readGrid H t.i X) (congrArg Prod.snd ((congrArg finProdFinEquiv.symm e).trans
    (finProdFinEquiv.symm_apply_apply (col H t.i b v,z))))

theorem broadcast_live (X : Column H t.i) (b : BatchIx H t.i) (v : Lab parameter t.i) :
    liveCell H t b (broadcast H t X) v = register H t.i X := by
  have ext (a b : Cell H t.i) (h : a.x = b.x) : a = b := by cases a; cases b; congr 1
  apply ext
  funext z
  exact congrArg (fun x : ZMod ((score H).p t.i) => born x.val) (broadcast_at H t X b v z)

theorem broadcast_code (X : Column H t.i) : residueBuffer (broadcast H t X) =
    (List.replicate (cols (Jb H t.i)) (register H t.i X).code).flatten := by
  rw [← flatten_stock,stock]
  simp only [broadcast_live,List.ofFn_const]

theorem broadcast_clock (X : Column H t.i) (b : BatchIx H t.i) (v : Lab parameter t.i)
    (u : Fin (pre (Jb H t.i))) (r : Fin (B H t.i).R) :
    clockDeck H t b u r (broadcast H t X) v = X u r := by
  rw [← read_liveCell]
  funext z c
  unfold deck
  rw [broadcast_live]
  exact register_at H t.i X u r z c

#print axioms broadcast_code
#print axioms broadcast_clock
end
end AdaptiveTape.NativeAstraChart.Slab.Wing.Group.Slice
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
