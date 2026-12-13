/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativeAstraChartMaskRead

/-! The mask walk's physical input/output sites are literally the
addresses fed to `AstraPivot.Physical.grouping`, including the shift
and clock arguments of `Batch.pull`. -/
namespace AdaptiveTape.NativeAstraChart.Slab.Wing.Group
open OAI.Computability.NearSquareRoot.Interchange
open NativeLiveFrame NativeLiveFrame.Radices NativeStrideGather NativeFourier
open NativeFourier.Axis InterchangeFrameExec Layout Walk AstraPivot.Physical
noncomputable section
set_option maxHeartbeats 600000
set_option synthInstance.maxSize 512
variable {cutoff parameter p k : ℕ} (j : StrideStage cutoff parameter)

private theorem address (hm : 2 ≤ m j) (hJ : J j = NativeGood.rows (m j) * NativeLarge.capacity (m j))
    {n : ℕ} (hn : (Wire.batch j hm).N = n) (e : Fin (cols j)) (u : Fin (pre j))
    (r : Fin (Wire.batch j hm).R) (c : Fin (Wire.batch j hm).C) (d : Fin (T j)) :
    ((Wire.batch j hm).addr hn (r,cat (cat (cat e u) c) d)).val =
      (global j e (site (cat u (Wire.joint j hJ r c)) d)).val := by
  rw [global_val]
  refine ((Wire.batch j hm).addr_val hn (cat e u) r c d).trans ?_
  change (((cat e u).val * NativeGood.rows (m j) + r.val)*NativeLarge.capacity (m j) + c.val)*T j + _ = _
  simp only [site,Wire.joint,Fin.val_cast,cat_val,cells,T]
  erw [cat_val]; rw [hJ]; ring

variable (H : Ready cutoff parameter) (i : WidePacket cutoff)
abbrev B := (physicalPlan H i).B
abbrev Lab (parameter : ℕ) (i : WidePacket cutoff) := AstraPivot.Lbl (Mod (parameter := parameter) i) (AstraPivot.Physical.k parameter i)
abbrev BatchIx := Fin (Jb H i).1.geometry.batches

def col (b : BatchIx H i) (v : Lab parameter i) : Fin (cols (Jb H i)) :=
  cat b (Fin.cast (labels_eq H i).symm (AstraPivot.labelIndex _ _ v))

theorem head (b : BatchIx H i) (u : Fin (pre (Jb H i))) (v : Lab parameter i) :
    (grouping H i).head ((b,u),v) = cat (col H i b v) u := rfl

abbrev LandAt := Land (Jb H i) (Mod (parameter := parameter) i) (AstraPivot.Physical.k parameter i)

def sub (u : Fin (pre (Jb H i))) (r : Fin (B H i).R) (c : Fin (B H i).C) : Fin (P (Jb H i)) :=
  cat u (Wire.joint _ (physicalStride H i) r c)

theorem site_eq (b : BatchIx H i) (u : Fin (pre (Jb H i))) (v : Lab parameter i)
    (r : Fin (B H i).R) (c : Fin (B H i).C) (g : Fin (G (Jb H i))) (s : Fin (S (Jb H i))) (z : LandAt H i) :
    ((B H i).addr (physicalPlan H i).size (r,cat (cat ((grouping H i).head ((b,u),v)) c)
      (AstraPivot.loc (grouping H i).W.count g s z))).val =
    (global (Jb H i) (col H i b v) (atLoc (reserve_eq H i) (sub H i u r c) g s z)).val :=
  address (Jb H i) (physicalArity H i) (physicalStride H i) (physicalPlan H i).size
    (col H i b v) u r c (AstraPivot.loc (shape (reserve_eq H i)) g s z)

#print axioms head
#print axioms site_eq
end
end AdaptiveTape.NativeAstraChart.Slab.Wing.Group
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
