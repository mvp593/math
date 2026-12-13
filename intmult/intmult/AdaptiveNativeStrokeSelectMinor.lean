/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativeStrokeBorderHead
import AdaptiveNativeStrokeBorderTail
import AdaptiveNativeStrokePivotZero
import AdaptiveNativeStrokePivotStop
import AdaptiveNativeStrokePivotLoop
import AdaptiveNativeStrokeDetect

namespace AdaptiveTape.StrokeMinor
open Matrix OAI.Computability.NearSquareRoot.Interchange
noncomputable section
variable {L K : Type} [Field K] (A : Matrix L L K)

theorem grow_sound {n : ℕ} (c : MinorROM.Code L K n) (h : Sound A c)
    (x y : L) (hne : residual A c x y ≠ 0) : Sound A (grow A c x y) := by
  unfold Sound
  ext i j
  cases i using Fin.cases with
  | zero => exact grow_head A c x y h hne j
  | succ i => exact grow_tail A c h i j

variable [Fintype L] [DecidableEq L] [DecidableEq K] (order : List L) (cover : ∀ x, x ∈ order)

include cover in
theorem valid : MinorROM.valid A (loop A order (Fintype.card L)).2 = true := by
  have hs := loop_sound A order (fun _ c => grow_sound A c)
    (fun _ c _ _ => locate_some A c order) (Fintype.card L)
  exact loop_valid_of_progress A order (loop_progress A order _) hs
    (fun c h => ⟨(Sound.injective A c h).1,Sound.rows A c h⟩)
    (fun c => locate_none A c order cover) (Sound.injective A _ hs).2

/-- The data are exactly those of the loop; the cast only aligns the
number of successful pivots with the mathematical rank. -/
def select (cover : ∀ x, x ∈ order) : MinorROM.Code L K A.rank :=
  (MinorROM.rank_of_valid A _ (valid A order cover)) ▸ (loop A order (Fintype.card L)).2

theorem select_valid (cover : ∀ x, x ∈ order) : MinorROM.valid A (select A order cover) = true := by
  have transport {n m : ℕ} (h : n = m) (c : MinorROM.Code L K n) :
      MinorROM.valid A (h ▸ c : MinorROM.Code L K m) = MinorROM.valid A c := by subst m; rfl
  exact (transport (MinorROM.rank_of_valid A _ (valid A order cover)) _).trans (valid A order cover)

#print axioms grow_sound
#print axioms valid
#print axioms select_valid
end
end AdaptiveTape.StrokeMinor
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
