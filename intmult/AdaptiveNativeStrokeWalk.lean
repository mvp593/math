/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativeAstraGatesRoute

/-! Equality of concrete row words, not just modular values. This allows
changing a gate implementation under arbitrary subsequent table handlers. -/
namespace AdaptiveTape.NativeAstraChart.Slab.Wing.Group.Slice
open OAI.Computability.NearSquareRoot.Interchange
open NativeLiveFrame NativeLiveFrame.Radices NativeStrideGather NativeFourier
open InterchangeFrameExec Layout Walk AstraPivot.Physical
noncomputable section
set_option maxHeartbeats 460000
set_option synthInstance.maxSize 512
variable {cutoff parameter : ℕ} (H : Ready cutoff parameter) (i : WidePacket cutoff)

private theorem covers (y : Col (Jb H i)) :
    ∃ u r c g s z, y = place H i u r c g s z := by
  obtain ⟨⟨q,g,s,z⟩,eq⟩ := (index H i).surjective y
  obtain ⟨u,d,ed⟩ := Axis.cat_surj (P := pre (Jb H i)) (L := J (Jb H i)) q
  obtain ⟨r,c,ec⟩ := Axis.cat_surj (P := NativeGood.rows (m (Jb H i)))
    (L := NativeLarge.capacity (m (Jb H i))) (Fin.cast (physicalStride H i) d)
  have hd : d = Wire.joint _ (physicalStride H i) r c := by
    have he := congrArg Fin.val ec
    exact Fin.ext he
  refine ⟨u,r,c,g,s,z,?_⟩
  rw [← eq,ed,hd]; rfl

variable (b : BatchIx H i) (v : Lab parameter i) (u : Fin (pre (Jb H i)))
  (r : Fin (B H i).R) (c : Fin (B H i).C) (g : Fin (G (Jb H i))) (s : Fin (S (Jb H i)))

include b v in
private theorem atomic (x : Cell H i) (t : Atom H i) (z : LandAt H i) :
    (advance H i x t).x (place H i u r c g s z) =
    x.x (place H i u r c g s (t.undo.step z)) := by
  cases t with
  | across a => exact congrArg x.x (Group.step H i b u v r c g s (.inl a) z)
  | pair j => exact congrArg x.x (Group.step H i b u v r c g s (.inr j) z)
  | _ =>
    change x.x (pull H i _ (index H i (sub H i u r c,g,s,z))) = _
    rw [pull,Equiv.symm_apply_apply]; rfl

include b v in
theorem walk_words (x : Cell H i) (l : List (Atom H i)) (z : LandAt H i) :
    (walk H i x l).x (place H i u r c g s z) =
    x.x (place H i u r c g s (AstraPivot.Gate.run (AstraPivot.Gate.back l) z)) := by
  induction l generalizing x with
  | nil => rfl
  | cons t l ih =>
    rw [show AstraPivot.Gate.back (t::l) = AstraPivot.Gate.back l ++ [t.undo] by simp [AstraPivot.Gate.back],
      AstraPivot.Gate.run_append]
    exact (ih (advance H i x t)).trans (atomic H i b v u r c g s x t _)

include b v in
theorem replace_walk (x : Cell H i) (l k : List (Atom H i))
    (he : AstraPivot.Gate.run (AstraPivot.Gate.back l) = AstraPivot.Gate.run (AstraPivot.Gate.back k)) :
    walk H i x l = walk H i x k := by
  have hx : (walk H i x l).x = (walk H i x k).x := by
    funext y
    obtain ⟨u,r,c,g,s,z,rfl⟩ := covers H i y
    rw [walk_words H i b v,walk_words H i b v,he]
  generalize walk H i x l = a, walk H i x k = d at *
  cases a; cases d; congr 1

#print axioms walk_words
#print axioms replace_walk
end
end AdaptiveTape.NativeAstraChart.Slab.Wing.Group.Slice
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
