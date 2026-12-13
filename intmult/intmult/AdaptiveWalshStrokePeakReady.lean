/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveWalshStrokeJobsCore

namespace AdaptiveTape.SharedExecution.AstraWeighted.Recenter
open OAI.Computability.NearSquareRoot KernelPass FixedPoint PhysicalWalshNode
open OAI.LinearAlgebra.FiniteFourier WalshGeneratedPhysical VisitSplice AstraPredict.Pencil
noncomputable section
set_option maxHeartbeats 410000
variable {p : Parent} {x y : p.Bank} {M S δ : ℝ}

theorem Peak.ready (h : Peak x M) (hm : 0 ≤ M) (hs : widthGain p * M ≤ S) : Ready x S := by
  intro v
  refine le_trans ?_ hs
  unfold widthGain
  apply le_of_sq_le_sq _ (by positivity)
  rw [EuclideanSpace.norm_sq_eq,mul_pow,Real.sq_sqrt (by positivity)]
  apply sum_norm_sq_le_of_bound _ _ hm
  intro i
  exact (Film.part_norm v.part (Film.read x v.g v.t v.w v.b i)).trans (h _)

theorem Peak.spatial_zero (h : Peak x M) (a : Place p) (part : Bool) :
    Near p (spatial part x a) 0 M := by
  intro b z
  rw [← cast_gap]
  simp only [Pi.zero_apply,Rat.cast_zero,sub_zero]
  have e := (Film.part_norm (!part) (Film.read x a.1.1 a.2.2 a.1.2 b z)).trans (h _)
  cases part <;> exact e

theorem PredictsAt.peak (h : PredictsAt x y δ) (hx : Peak x M) :
    Peak y (2 * (δ + predGain p * M)) := by
  intro i
  obtain ⟨⟨b,j⟩,rfl⟩ := (physical p).surjective i
  obtain ⟨a,rfl⟩ := (placeRank p).surjective j
  rw [physical_slot]
  apply Film.joint_norm
  intro part
  have e := h.push (hx.spatial_zero a (!part)) b a.2.1
  rw [← cast_gap] at e
  have ez : walshGeneratedPredictor (0 : Image p) b a.2.1 = 0 := by
    simp [walshGeneratedPredictor,walshCheckSample_eq_sum]
  rw [ez,Rat.cast_zero,sub_zero] at e
  cases part <;> exact e

#print axioms Peak.ready
#print axioms PredictsAt.peak
end
end AdaptiveTape.SharedExecution.AstraWeighted.Recenter
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
