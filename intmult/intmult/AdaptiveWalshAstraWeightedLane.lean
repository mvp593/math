/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveWalshVisitSegment
/-! Single-step and rank transport from PieceBaseNorm and PieceSched, using only visit prerequisites. -/
namespace AdaptiveTape.SharedExecution.AstraWeighted
open OAI.Computability.NearSquareRoot FixedPoint PhysicalWalshNode LevelRecursion VisitSplice
/-- P7-lane: lane-lift preserves a single-step norm bound `≤ C` for
`C ≥ 1`. Adaptation of the norm-squared split of
`exactInterval_lanePlan_le_one` (LevelRecursion:504) to one stage. -/
private theorem walshArrayOperator_lanePlan_opNorm_le {m r : ℕ} (e : Fin r ↪ Fin m)
    (p : ℕ → Fin r → WalshArrayEntry (Fin r)) (t : ℕ) {C : ℝ} (hC : 1 ≤ C)
    (h : ‖walshArrayOperator (p t)‖ ≤ C) :
    ‖walshArrayOperator (walshLanePlan e p t)‖ ≤ C := by
  have hact : ∀ (v : EuclideanSpace ℂ (Fin m)) (a : Fin r),
      (walshArrayOperator (walshLanePlan e p t) v) (e a) =
        (walshArrayOperator (p t) (WithLp.toLp 2 fun b => v (e b))) a := by
    intro v a
    rw [walshArrayOperator_apply, walshArrayOperator_apply]
    have hhit : ∃ b, e b = e a := ⟨a, rfl⟩
    have heq : Classical.choose hhit = a := e.injective (Classical.choose_spec hhit)
    simp only [walshLanePlan, dite_eq_left hhit, heq]
    cases p t a <;> rfl
  have hpark : ∀ (v : EuclideanSpace ℂ (Fin m)) (j : Fin m),
      (¬ ∃ a, e a = j) →
        (walshArrayOperator (walshLanePlan e p t) v) j = v j := by
    intro v j hj
    rw [walshArrayOperator_apply]
    have hcopy : walshLanePlan e p t j = .copy j := by simp [walshLanePlan, hj]
    rw [hcopy]
    simp [WalshArrayEntry.eval]
  apply ContinuousLinearMap.opNorm_le_bound _ (by linarith)
  intro v
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
  have hsplit : ∀ u : EuclideanSpace ℂ (Fin m), (∑ i, ‖u i‖ ^ 2) =
      (∑ a : Fin r, ‖u (e a)‖ ^ 2) +
        ∑ j ∈ Finset.univ \ Finset.univ.map e, ‖u j‖ ^ 2 := by
    intro u
    rw [← Finset.sum_map Finset.univ e (fun j => ‖u j‖ ^ 2)]
    exact (Finset.sum_sdiff (Finset.subset_univ _)).symm.trans (add_comm _ _)
  have hlane_le : (∑ a : Fin r,
      ‖walshArrayOperator (walshLanePlan e p t) v (e a)‖ ^ 2) ≤
      C ^ 2 * (∑ a : Fin r, ‖v (e a)‖ ^ 2) := by
    have h1 : (∑ a : Fin r,
        ‖walshArrayOperator (walshLanePlan e p t) v (e a)‖ ^ 2) =
        ‖walshArrayOperator (p t) (WithLp.toLp 2 fun b => v (e b))‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      exact Finset.sum_congr rfl (fun a _ => by rw [hact v a])
    rw [h1]
    have hle := (walshArrayOperator (p t)).le_opNorm (WithLp.toLp 2 fun b => v (e b))
    have hlin : ‖walshArrayOperator (p t) (WithLp.toLp 2 fun b => v (e b))‖ ≤
        C * ‖(WithLp.toLp 2 fun b => v (e b) : EuclideanSpace ℂ (Fin r))‖ :=
      hle.trans (mul_le_mul_of_nonneg_right h (norm_nonneg _))
    have hsq := pow_le_pow_left₀ (norm_nonneg _) hlin 2
    have hnorm2 : ‖(WithLp.toLp 2 fun b => v (e b) : EuclideanSpace ℂ (Fin r))‖ ^ 2 =
        ∑ a : Fin r, ‖v (e a)‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
    rw [mul_pow, hnorm2] at hsq
    exact hsq
  have hpark_le : (∑ j ∈ Finset.univ \ Finset.univ.map e,
      ‖walshArrayOperator (walshLanePlan e p t) v j‖ ^ 2) ≤
      C ^ 2 * (∑ j ∈ Finset.univ \ Finset.univ.map e, ‖v j‖ ^ 2) := by
    have hC2 : (1 : ℝ) ≤ C ^ 2 := by nlinarith
    calc (∑ j ∈ Finset.univ \ Finset.univ.map e,
          ‖walshArrayOperator (walshLanePlan e p t) v j‖ ^ 2)
        = ∑ j ∈ Finset.univ \ Finset.univ.map e, ‖v j‖ ^ 2 := by
          apply Finset.sum_congr rfl
          intro j hj
          have hnot : ¬ ∃ a, e a = j := by
            rintro ⟨b, hb⟩
            exact (Finset.mem_sdiff.mp hj).2 (Finset.mem_map.mpr ⟨b, Finset.mem_univ _, hb⟩)
          rw [hpark v j hnot]
      _ = 1 * (∑ j ∈ Finset.univ \ Finset.univ.map e, ‖v j‖ ^ 2) := (one_mul _).symm
      _ ≤ C ^ 2 * (∑ j ∈ Finset.univ \ Finset.univ.map e, ‖v j‖ ^ 2) := by
          apply mul_le_mul_of_nonneg_right hC2
          exact Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  rw [hsplit, hsplit v, mul_add]
  exact add_le_add hlane_le hpark_le

theorem visit_lane_schedule {m r : ℕ} (e : Fin r ↪ Fin m)
    {plan : ℕ → Fin r → WalshArrayEntry (Fin r)} {A : ℝ} (hA : 1 ≤ A) {B d s len : ℕ}
    (h : WalshArraySchedule plan A B d s len) :
    WalshArraySchedule (walshLanePlan e plan) A B d s len := by
  induction d generalizing s len with
  | zero =>
    obtain ⟨fits, hnorm⟩ := h
    refine ⟨fits, fun t ht => ?_⟩
    exact walshArrayOperator_lanePlan_opNorm_le e plan (s + t) hA (hnorm t ht)
  | succ d ih =>
    obtain ⟨ls, rfl, fits, items⟩ := h
    refine ⟨ls, rfl, fits, fun i => ?_⟩
    rcases items i with ⟨hl, hn⟩ | ⟨hchild, hcontr⟩
    · left
      refine ⟨hl, ?_⟩
      exact walshArrayOperator_lanePlan_opNorm_le e plan _ hA hn
    · right
      refine ⟨ih hchild, ?_⟩
      exact Parent.exactInterval_lanePlan_le_one_at_aux e plan _ _ hcontr
#print axioms visit_lane_schedule
end AdaptiveTape.SharedExecution.AstraWeighted
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
