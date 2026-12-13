/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativeStrokeClock
import AdaptiveNativeMakeWidth
import AdaptiveNativeAstraChartPull
import AdaptiveNativeAstraChartBanks

namespace AdaptiveTape.NativeAstraChart.Slab.Wing.Group.Slice
open OAI.Computability.IntegerMultiplication Code Bits Carry
open OAI.Computability.NearSquareRoot.Interchange
open NativeLiveFrame NativeLiveFrame.Radices NativeStrideGather NativeFourier
open NativeFourier.Axis InterchangeFrameExec Layout Walk AstraPivot.Physical NativeSite.AstraMint ReadyMint
noncomputable section
set_option maxHeartbeats 850000
set_option synthInstance.maxSize 512
variable {cutoff parameter : ℕ} (H : Ready cutoff parameter) (t : Here H)
attribute [local instance] Slice.prime
variable (b : BatchIx H t.i) (x : t.Data)

private theorem length_of_batch (j : StrideStage cutoff parameter) (hm : 2 ≤ m j)
    (hJ : J j = NativeGood.rows (m j) * NativeLarge.capacity (m j)) {n : ℕ}
    (len : (Wire.batch j hm).N = n) : n = (NativeLabelWire.bits (strideLabels j)).length :=
  len.symm.trans ((Wire.size j hm hJ).trans (Wire.preserved j).symm)

theorem scoreLength : (score H).n t.i = (NativeLabelWire.bits (strideLabels (Jb H t.i))).length :=
  length_of_batch (Jb H t.i) (physicalArity H t.i) (physicalStride H t.i)
    (n := (score H).n t.i) ((score H).size t.i)

def liveAddress (v : Lab parameter t.i) (z : Col (Jb H t.i)) : Fin ((score H).n t.i) :=
  Fin.cast (scoreLength H t).symm (global (Jb H t.i) (col H t.i b v) z)

/-- The actual singleton residue words occupying a label interval of
one batch. Not restricted to the initial bits: this works at every tick. -/
def liveCell (v : Lab parameter t.i) : Cell H t.i where
  x z := born (x (liveAddress H t b v z)).val
  width z := by
    let j := liveAddress H t b v z
    have hp : (score H).p t.i ≤ m (Jb H t.i) + 2 := by
      rw [Nat.add_comm]; exact (score H).small t.i
    have hr : [born (x j).val] ∈ residueBuffer x := List.mem_ofFn.mpr ⟨j,rfl⟩
    exact residueBuffer_word_length_le x hp hr List.mem_cons_self

private theorem addressAt (j : StrideStage cutoff parameter) (hm : 2 ≤ m j)
    (hJ : J j = NativeGood.rows (m j) * NativeLarge.capacity (m j))
    {n : ℕ} (hn : (Wire.batch j hm).N = n) (e : Fin (cols j)) (u : Fin (pre j))
    (r : Fin (Wire.batch j hm).R) (c : Fin (Wire.batch j hm).C) (d : Fin (T j)) :
    ((Wire.batch j hm).addr hn (r,cat (cat (cat e u) c) d)).val =
      (global j e (site (cat u (Wire.joint j hJ r c)) d)).val := by
  rw [global_val]
  refine ((Wire.batch j hm).addr_val hn (cat e u) r c d).trans ?_
  change (((cat e u).val * NativeGood.rows (m j) + r.val)*NativeLarge.capacity (m j) + c.val)*T j + _ = _
  simp only [site,Wire.joint,Fin.val_cast,cat_val,cells,T]
  erw [cat_val]; rw [hJ]; ring

private theorem read_address (v : Lab parameter t.i) (u : Fin (pre (Jb H t.i)))
    (r : Fin (B H t.i).R) (z : Fin (T (Jb H t.i))) (c : Fin (B H t.i).C) :
    liveAddress H t b v (site (sub H t.i u r c) z) =
      (B H t.i).addr ((score H).size t.i) (r,cat (cat ((grouping H t.i).head ((b,u),v)) c) z) := by
  rw [Group.head]
  apply Fin.ext
  rw [liveAddress,Fin.val_cast,sub]
  exact (addressAt (Jb H t.i) (physicalArity H t.i) (physicalStride H t.i)
    (n := (score H).n t.i) ((score H).size t.i) (col H t.i b v) u r c z).symm

set_option maxHeartbeats 1800000 in
theorem read_liveCell (u : Fin (pre (Jb H t.i))) (r : Fin (B H t.i).R) :
    deck H t.i u r (liveCell H t b x) = clockDeck H t b u r x := by
  funext v z c
  refine (wordValZ_born_val (x (liveAddress H t b v (site (sub H t.i u r c) z)))).trans ?_
  exact congrArg x (read_address H t b v u r z c)

#print axioms liveCell
#print axioms read_liveCell
end
end AdaptiveTape.NativeAstraChart.Slab.Wing.Group.Slice
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
