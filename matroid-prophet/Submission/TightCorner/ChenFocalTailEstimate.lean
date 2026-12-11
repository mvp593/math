/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import Submission.TightCorner.ChenFocalEvent
import Submission.TightCorner.ChenResidualExcess
import Submission.TightCorner.RoleTiltBridge
import Submission.TightCorner.ExpTailMean

/-! Threshold and integrated error estimates for a frozen family. The geometric
certificate is an explicit premise, allowing the probability calculation to be
checked independently of the chronological stream construction. -/

namespace TightCorner
open OAI.MatroidProphet MeasureTheory Finset

private theorem mem_recordSixRoleFlatten {k : ℕ}
    (Q : (Fin k → Fin 6) → Finset (Finset (Fin k))) (r : Fin k → Fin 6) (R : Finset (Fin k)) :
    (r, R) ∈ recordSixRoleFlatten Q ↔ R ∈ Q r := by
  classical
  constructor
  · intro h
    rcases Finset.mem_biUnion.mp h with ⟨r', _, h⟩
    rcases Finset.mem_image.mp h with ⟨R', hR', h⟩
    cases h
    exact hR'
  · intro h
    exact Finset.mem_biUnion.mpr ⟨r, Finset.mem_univ _, Finset.mem_image.mpr ⟨R, h, rfl⟩⟩

/-- One frozen family suffices for all nonnegative real excess thresholds. -/
theorem chen_frozen_family_tail {k : ℕ} (Y : Finset (Fin k))
    (Q : (Fin k → Fin 6) → Finset (Finset (Fin k)))
    (hvalid : ∀ r R, R ∈ Q r → Disjoint (recordSixRoleAssignmentClass r 1 ∪
      recordSixRoleAssignmentClass r 3 ∪ recordSixRoleAssignmentClass r 5) R ∧
      R ⊆ Y ∧ recordSixRoleAssignmentClass r 5 ⊆ Y)
    (vfun : ∀ r : Fin k → Fin 6, Fin 2 × Fin k →
      (Fin (recordSixRoleResidualDimension r) → ℝ) →ₗ[ℝ] ℝ)
    (cfun : (Fin k → Fin 6) → Fin 2 × Fin k → ℝ)
    (ha : ∀ r R, R ∈ Q r → ∃ y : Fin (recordSixRoleResidualDimension r) → ℝ,
      (∀ s i, vfun r (s, i) y + cfun r (s, i) ≠ 0) ∧
      ∀ i, i ∈ R ↔ 0 < vfun r (0, i) y + cfun r (0, i) ∧
        0 < vfun r (1, i) y + cfun r (1, i))
    (x : ℝ) (hx : 0 ≤ x) :
    (∫ b, if x < chenResidualExcess Q
      (chenFocalRoleEvent (recordDCLayoutEquiv k (recordSeedEquiv k b)).1)
        then (1 : ℝ) else 0 ∂recordFairSeedMeasure k) ≤
      Real.exp (-(d : ℝ) * x + (alpha : ℝ) * k + (bY : ℝ) * Y.card) := by
  classical
  have hbound := recordFairSeed_six_role_affine_event_bound_filter_excess k Y Q x hx
    (by intro r R hR; first | exact (hvalid r R hR).1 | intro _; exact (hvalid r R hR).1)
    (by intro r R hR; first | exact (hvalid r R hR).2.1 | intro _; exact (hvalid r R hR).2.1)
    (by intro r R hR; first | exact (hvalid r R hR).2.2 | intro _; exact (hvalid r R hR).2.2)
    vfun cfun (by intro r R hR; first | exact ha r R hR | intro _; exact ha r R hR)
  refine recordTail_probability_exp_bound_real_exact (n := k) x _
    (by simpa only [Fintype.card_fin] using Finset.card_le_univ Y) hx ?_
  have hiff (b : Seed (47 * k + 27)) : (x < chenResidualExcess Q
      (chenFocalRoleEvent (recordDCLayoutEquiv k (recordSeedEquiv k b)).1)) ↔
      ∃ q ∈ recordSixRoleFlatten Q, x < chenRoleExcess q.1 q.2 ∧
        ∀ i, recordRoleConstraint (chenRoleGenerators q.1)
          (recordSixRoleAssignmentClass q.1 5) q.2 i ((recordSeedEquiv k b).1 i) := by
    rw [lt_chenResidualExcess_iff _ _ hx]
    constructor
    · rintro ⟨r, R, hR, he, hexc⟩
      exact ⟨(r, R), (mem_recordSixRoleFlatten Q r R).mpr hR, hexc,
        (chenFocalRoleEvent_layout _ _ _).mp he⟩
    · rintro ⟨⟨r, R⟩, hR, hexc, he⟩
      exact ⟨r, R, (mem_recordSixRoleFlatten Q r R).mp hR,
        (chenFocalRoleEvent_layout _ _ _).mpr he, hexc⟩
  simp only [Fintype.card_fin] at hbound
  refine (show _ = _ from ?_).trans_le hbound
  apply integral_congr_ae
  filter_upwards with b
  have hb := hiff b
  unfold chenRoleExcess chenRoleGenerators at hb
  by_cases h : x < chenResidualExcess Q
      (chenFocalRoleEvent (recordDCLayoutEquiv k (recordSeedEquiv k b)).1)
  · rw [if_pos h, if_pos (hb.mp h)]
  · rw [if_neg h, if_neg (fun hh => h (hb.mpr hh))]

/-- Integrate the fixed-family tail without conditioning on any group being listed. -/
theorem chen_frozen_family_mean {k : ℕ} (Y : Finset (Fin k))
    (Q : (Fin k → Fin 6) → Finset (Finset (Fin k)))
    (htail : ∀ x : ℝ, 0 ≤ x →
      (∫ b, if x < chenResidualExcess Q
        (chenFocalRoleEvent (recordDCLayoutEquiv k (recordSeedEquiv k b)).1)
          then (1 : ℝ) else 0 ∂recordFairSeedMeasure k) ≤
        Real.exp (-(d : ℝ) * x + (alpha : ℝ) * k + (bY : ℝ) * Y.card)) :
    uniformAverage (fun b => chenResidualExcess Q (chenFocalRoleEvent b)) ≤
      ((alpha : ℝ) * k + (bY : ℝ) * Y.card + 1) / (d : ℝ) := by
  classical
  rw [uniformAverage_dc_eq_recordFairSeed]
  apply integral_le_of_exponential_indicator_tail Integrable.of_finite (measurable_of_countable _)
    (by norm_num [d]) (by
      have hu : 0 ≤ (alpha : ℝ) := by norm_num [alpha, u]
      have hbY : 0 ≤ (bY : ℝ) := by norm_num [bY, cub, u, w, v, rho, p, t]
      positivity)
  intro x hx
  rw [← add_assoc]
  exact htail x hx

end TightCorner
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
