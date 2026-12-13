/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveWalshFlexSpineLift
import AdaptiveWalshStrokeCommon

namespace AdaptiveTape.SharedExecution.AstraPredict.Pencil.Film.Port
open OAI.Computability.NearSquareRoot KernelPass
open OAI.Computability.IntegerMultiplication Code
open OAI.LinearAlgebra.FiniteFourier WalshGeneratedPhysical
open private p axes_eq from AdaptiveWalshSharedPencil
open private axes_split from AdaptiveWalshChargedPlans
noncomputable section
set_option maxHeartbeats 460000
variable {k : ℕ}

theorem common_local (k : ℕ) : partialLocal (commonAxes k).reverse =
    partialChart (register k) (register k) := by
  have h := charged_axes k
  rw [two_mul] at h
  exact prefix_chart ((axes_eq k).symm.trans (axes_split _ _ _)) (commonAxes k) h

theorem dst_size (f : Rect k) : dstRank f = (cuts f).c := by
  have h := LinearMap.BilinForm.finrank_orthogonal (geo k).nondegenerate ((geo k).targetSpan f.val)
  rw [Module.finrank_fintype_fun_eq_card,Fintype.card_fin] at h
  exact h.trans ((congrArg (fun d => d - spanSize f) (cuts f).dim_eq.symm).trans
    (Nat.add_sub_cancel_left (spanSize f) (cuts f).c))

theorem free_local {h c : ℕ} (d : h+c = extentD k) (l : List (Fin (A k)))
    (hl : l.map (fun i => tally i.val) = down (tally (h+h))) :
    partialLocal l.reverse = partialChart (freeSlots k h c d) (freeSlots k h c d) := by
  have z : A k = extentD k + extentD k + (p k+p k) :=
    (axes_eq k).symm.trans (axes_split (walshHalfLabels k) (walshAlphabetExponent k) (p k))
  exact triple_chart (n:=h+h) (r:=c+c) (s:=p k+p k) (by omega) l hl

theorem source_local (f : Rect k) {v : WalshFilmLabel k} (hv : v ∈ bitSources f.val) :
    partialLocal (generatedSourceAxes f v).reverse = (sourceEnd f hv 0).fourier := by
  have h := source_axes f v
  rw [if_pos hv,two_mul] at h
  exact free_local (h:=spanSize f) (c:=(cuts f).c) (cuts f).dim_eq _ h

theorem target_local (f : Rect k) {w : WalshFilmLabel k} (hw : w ∈ bitTargets f.val) :
    partialLocal (generatedTargetAxes f w).reverse = (targetEnd f hw 0).fourier := by
  have h := target_axes f w
  rw [if_pos hw,dst_size,two_mul] at h
  exact free_local (h:=(cuts f).c) (c:=spanSize f) ((Nat.add_comm _ _).trans (cuts f).dim_eq) _ h

#print axioms common_local
#print axioms source_local
#print axioms target_local
end
end AdaptiveTape.SharedExecution.AstraPredict.Pencil.Film.Port
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
