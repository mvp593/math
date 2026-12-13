/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativeAstraGatesWalk
import AdaptiveNativeAstraTriPerm

namespace AdaptiveTape.NativeAstraChart.Slab.Wing.Group.Slice
open NativeLiveFrame NativeLiveFrame.Radices NativeStrideGather NativeFourier
open InterchangeFrameExec Layout Walk AstraPivot.Physical NativeSite.AstraTri NativeLabelControls
open OAI.Computability.IntegerMultiplication Code Bits Strip Strip.Dims NativeLiveFragment
noncomputable section
set_option maxHeartbeats 420000
set_option synthInstance.maxSize 512
variable {cutoff parameter : ℕ} (H : Ready cutoff parameter) (i : WidePacket cutoff)

abbrev blockCap : AstraPivot.Capacity (Mod (parameter := parameter) i)
    (k parameter i) (f (Jb H i)) (m (Jb H i)) (G (Jb H i)) (S (Jb H i)) = T (Jb H i) :=
  shape (reserve_eq H i)

theorem spanPT (j : StrideStage cutoff parameter) : P j * T j = M j := by
  unfold P T M cells; ac_rfl

theorem blocks_pos (j : StrideStage cutoff parameter) : 0 < P j ∧ 0 < T j := by
  have hP : 0 < pre j := by
    rw [pre_room]; exact room_pos_of_admissible (src j) (src j).P
      (fun d hd => ((src j).admissible d (by simp [hd])).1)
  have hJ : 0 < J j := Nat.pos_of_mul_pos_left ((Nat.two_pow_pos _).trans_le (fill_bounds j).1)
  exact ⟨Nat.mul_pos hP hJ, Nat.mul_pos (tailCount_pos _ _) j.1.wordPositive⟩

def segmentAt (x : Cell H i) (q : Fin (P (Jb H i))) (z : Fin (T (Jb H i))) : Word :=
  x.x (Fin.cast (spanPT _) (finProdFinEquiv (q,z)))

private theorem flatten_cast {a b n : ℕ} (h : a*b = n) (x : Fin n → Word) :
    (List.ofFn fun q : Fin a => List.ofFn fun z : Fin b =>
      x (Fin.cast h (finProdFinEquiv (q,z)))).flatten = List.ofFn x := by
  subst n; exact flatten_atRow x

theorem flatten_segments (x : Cell H i) :
    (List.ofFn fun q => List.ofFn (segmentAt H i x q)).flatten = List.ofFn x.x :=
  flatten_cast (spanPT _) x.x

theorem segment_free (x : Cell H i) (t : Atom H i) (q : Fin (P (Jb H i))) :
    segmentAt H i (free H i t x) q = segmentAt H i x q ∘ pullback (blockCap H i) t.undo := by
  funext z
  obtain ⟨⟨g,s,a⟩,rfl⟩ := (AstraPivot.layout (blockCap H i)).surjective z
  rw [Function.comp_apply, show pullback (blockCap H i) t.undo
      (AstraPivot.layout (blockCap H i) (g,s,a)) =
      AstraPivot.layout (blockCap H i) (g,s,t.undo.step a) from at_loc _ _ _ _ _]
  change x.x (pull H i t (index H i (q,g,s,a))) = x.x (index H i (q,g,s,t.undo.step a))
  rw [pull,Equiv.symm_apply_apply]

#print axioms blocks_pos
#print axioms flatten_segments
#print axioms segment_free
end
end AdaptiveTape.NativeAstraChart.Slab.Wing.Group.Slice
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
