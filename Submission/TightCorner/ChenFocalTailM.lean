/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import Submission.TightCorner.ChenFocalTailEstimate
import Submission.TightCorner.RoleTiltBridgeM
import Submission.TightCorner.ChenResidualExcessM

/-! Lane F: the `m`-versions of `chen_frozen_family_tail` / `chen_frozen_family_mean`.

The pointwise input is `multiplicity_indicator_le_sum` (ChenResidualExcessM), converted
to a flat-family sum over `recordSixRoleFlatten Q` with conjunctive live-and-excess
indicators. The integration step is Lane C's `recordFairSeed_excM_weighted_tilt_bridge`,
whose conclusion is the same `p^x · Σ` shape as the old affine filter bound; the sum is
then enlarged to the whole flat family and closed by the same certified affine bound and
`recordTail_probability_exp_bound_real_exact` used in `ChenFocalTailEstimate`. -/

namespace TightCorner
open OAI.MatroidProphet MeasureTheory Finset

/-- Membership in the flattened family (local copy of the private lemma in
`ChenFocalTailEstimate`). -/
theorem mem_recordSixRoleFlattenM {k : ℕ}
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

/-- ChenResidualExcessM's `chenRoleExcessM` and RoleTiltBridgeM's `recordSixRoleExcM`
are the same function (both use the single `mGen = 143 / 8` now imported from
`ChenResidualExcessM`). -/
theorem chenRoleExcessM_eq_recordSixRoleExcM {ι : Type*} [Fintype ι] [DecidableEq ι]
    (r : ι → Fin 6) (R : Finset ι) :
    chenRoleExcessM r R = recordSixRoleExcM r R := rfl

/-- One frozen family suffices for all nonnegative real `m`-excess thresholds
(multiplicity version). -/
theorem chen_frozen_family_tailM {k : ℕ} (Y : Finset (Fin k))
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
    (∫ b, if x < chenMultiplicityExcess Q
      (chenFocalRoleEvent (recordDCLayoutEquiv k (recordSeedEquiv k b)).1)
        then (1 : ℝ) else 0 ∂recordFairSeedMeasure k) ≤
      Real.exp (-(d : ℝ) * x + (alpha : ℝ) * k + (bY : ℝ) * Y.card) := by
  classical
  -- The threshold function fed to the bridge.
  set E : RecordSeed k → ℝ := fun b =>
    chenMultiplicityExcess Q (chenFocalRoleEvent (recordDCLayoutEquiv k b).1) with hE
  -- Pointwise bound: `multiplicity_indicator_le_sum` converted to a flat sum with
  -- conjunctive (live ∧ excess) indicators, for the bridge's `hpoint`.
  have hpoint : ∀ b : RecordSeed k,
      (if x < E b then (1 : ℝ) else 0) ≤
        ∑ q ∈ recordSixRoleFlatten Q, ((kappa : ℝ) ^ recordSixRoleGenCount q.1)⁻¹ *
          (if (∀ e : Fin k,
              recordRoleConstraint
                (recordSixRoleAssignmentClass q.1 1 ∪ recordSixRoleAssignmentClass q.1 2 ∪
                  recordSixRoleAssignmentClass q.1 3 ∪ recordSixRoleAssignmentClass q.1 4)
                (recordSixRoleAssignmentClass q.1 5) q.2 e (b.1 e)) ∧
            x < recordSixRoleExcM q.1 q.2 then (1 : ℝ) else 0) := by
    intro b
    have hle := multiplicity_indicator_le_sum Q
      (chenFocalRoleEvent (recordDCLayoutEquiv k b).1) hx
    refine hle.trans ?_
    have hsub : chenLivePairs Q (chenFocalRoleEvent (recordDCLayoutEquiv k b).1) ⊆
        recordSixRoleFlatten Q := by
      intro q hq
      obtain ⟨r, R⟩ := q
      rw [mem_chenLivePairs] at hq
      exact (mem_recordSixRoleFlattenM Q r R).mpr hq.1
    have heq : ∀ q ∈ chenLivePairs Q (chenFocalRoleEvent (recordDCLayoutEquiv k b).1),
        ((kappa : ℝ) ^ recordSixRoleGenCount q.1)⁻¹ *
          (if (∀ e : Fin k,
              recordRoleConstraint
                (recordSixRoleAssignmentClass q.1 1 ∪ recordSixRoleAssignmentClass q.1 2 ∪
                  recordSixRoleAssignmentClass q.1 3 ∪ recordSixRoleAssignmentClass q.1 4)
                (recordSixRoleAssignmentClass q.1 5) q.2 e (b.1 e)) ∧
            x < recordSixRoleExcM q.1 q.2 then (1 : ℝ) else 0) =
          ((kappa : ℝ) ^ genCount q.1)⁻¹ *
            (if x < chenRoleExcessM q.1 q.2 then (1 : ℝ) else 0) := by
      intro q hq
      obtain ⟨r, R⟩ := q
      have hq' := mem_chenLivePairs.mp hq
      have hlive : ∀ e : Fin k,
          recordRoleConstraint
            (recordSixRoleAssignmentClass r 1 ∪ recordSixRoleAssignmentClass r 2 ∪
              recordSixRoleAssignmentClass r 3 ∪ recordSixRoleAssignmentClass r 4)
            (recordSixRoleAssignmentClass r 5) R e (b.1 e) :=
        (chenFocalRoleEvent_layout b r R).mp hq'.2
      by_cases hxlt : x < chenRoleExcessM r R
      · rw [if_pos ⟨hlive, by rwa [chenRoleExcessM_eq_recordSixRoleExcM] at hxlt⟩,
          if_pos hxlt, recordSixRoleGenCount_eq_genCount]
      · rw [if_neg (fun h => hxlt (chenRoleExcessM_eq_recordSixRoleExcM r R ▸ h.2)),
          if_neg hxlt, recordSixRoleGenCount_eq_genCount]
    have hnn : ∀ q ∈ recordSixRoleFlatten Q,
        q ∉ chenLivePairs Q (chenFocalRoleEvent (recordDCLayoutEquiv k b).1) →
        0 ≤ ((kappa : ℝ) ^ recordSixRoleGenCount q.1)⁻¹ *
          (if (∀ e : Fin k,
              recordRoleConstraint
                (recordSixRoleAssignmentClass q.1 1 ∪ recordSixRoleAssignmentClass q.1 2 ∪
                  recordSixRoleAssignmentClass q.1 3 ∪ recordSixRoleAssignmentClass q.1 4)
                (recordSixRoleAssignmentClass q.1 5) q.2 e (b.1 e)) ∧
            x < recordSixRoleExcM q.1 q.2 then (1 : ℝ) else 0) := by
      intro q _ _
      apply mul_nonneg (inv_nonneg.mpr (by positivity))
      split_ifs <;> norm_num
    calc (∑ q ∈ chenLivePairs Q (chenFocalRoleEvent (recordDCLayoutEquiv k b).1),
          ((kappa : ℝ) ^ genCount q.1)⁻¹ *
            (if x < chenRoleExcessM q.1 q.2 then (1 : ℝ) else 0))
        = ∑ q ∈ chenLivePairs Q (chenFocalRoleEvent (recordDCLayoutEquiv k b).1),
          ((kappa : ℝ) ^ recordSixRoleGenCount q.1)⁻¹ *
            (if (∀ e : Fin k,
                recordRoleConstraint
                  (recordSixRoleAssignmentClass q.1 1 ∪ recordSixRoleAssignmentClass q.1 2 ∪
                    recordSixRoleAssignmentClass q.1 3 ∪ recordSixRoleAssignmentClass q.1 4)
                  (recordSixRoleAssignmentClass q.1 5) q.2 e (b.1 e)) ∧
              x < recordSixRoleExcM q.1 q.2 then (1 : ℝ) else 0) :=
        Finset.sum_congr rfl (fun q hq => (heq q hq).symm)
      _ ≤ ∑ q ∈ recordSixRoleFlatten Q, ((kappa : ℝ) ^ recordSixRoleGenCount q.1)⁻¹ *
            (if (∀ e : Fin k,
                recordRoleConstraint
                  (recordSixRoleAssignmentClass q.1 1 ∪ recordSixRoleAssignmentClass q.1 2 ∪
                    recordSixRoleAssignmentClass q.1 3 ∪ recordSixRoleAssignmentClass q.1 4)
                  (recordSixRoleAssignmentClass q.1 5) q.2 e (b.1 e)) ∧
              x < recordSixRoleExcM q.1 q.2 then (1 : ℝ) else 0) :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub hnn
  -- Structural hypotheses for the bridge, from `hvalid`.
  have hmemQ : ∀ q ∈ recordSixRoleFlatten Q, q.2 ∈ Q q.1 := by
    intro q hq
    obtain ⟨r, R⟩ := q
    exact (mem_recordSixRoleFlattenM Q r R).mp hq
  have hd1 : ∀ q ∈ recordSixRoleFlatten Q, x < recordSixRoleExcM q.1 q.2 →
      Disjoint (recordSixRoleAssignmentClass q.1 1) q.2 := by
    intro q hq _
    have hd := (hvalid q.1 q.2 (hmemQ q hq)).1
    exact Finset.disjoint_of_subset_left
      (Finset.subset_union_left.trans Finset.subset_union_left) hd
  have hd3 : ∀ q ∈ recordSixRoleFlatten Q, x < recordSixRoleExcM q.1 q.2 →
      Disjoint (recordSixRoleAssignmentClass q.1 3) q.2 := by
    intro q hq _
    have hd := (hvalid q.1 q.2 (hmemQ q hq)).1
    exact Finset.disjoint_of_subset_left
      (Finset.subset_union_right.trans Finset.subset_union_left) hd
  have hd5 : ∀ q ∈ recordSixRoleFlatten Q, x < recordSixRoleExcM q.1 q.2 →
      Disjoint (recordSixRoleAssignmentClass q.1 5) q.2 := by
    intro q hq _
    have hd := (hvalid q.1 q.2 (hmemQ q hq)).1
    exact Finset.disjoint_of_subset_left Finset.subset_union_right hd
  have hdY : ∀ q ∈ recordSixRoleFlatten Q, x < recordSixRoleExcM q.1 q.2 → q.2 ⊆ Y :=
    fun q hq _ => (hvalid q.1 q.2 (hmemQ q hq)).2.1
  have hd5sub : ∀ q ∈ recordSixRoleFlatten Q, x < recordSixRoleExcM q.1 q.2 →
      recordSixRoleAssignmentClass q.1 5 ⊆ Y :=
    fun q hq _ => (hvalid q.1 q.2 (hmemQ q hq)).2.2
  have hcut : ∀ q ∈ recordSixRoleFlatten Q, x < recordSixRoleExcM q.1 q.2 →
      ((recordSixRoleResidualDimension q.1 : ℝ)) ≤
        (recordSixRoleResidualDimension q.1 : ℝ) :=
    fun _ _ _ => le_rfl
  have hbridge := recordFairSeed_excM_weighted_tilt_bridge k Y (recordSixRoleFlatten Q)
    (fun f => (recordSixRoleResidualDimension f : ℝ)) x E hpoint hd1 hd3 hd5 hdY hd5sub hcut
  -- Enlarge the filtered sum to the whole flat family (terms are nonnegative).
  have hWnn : ∀ q : (Fin k → Fin 6) × Finset (Fin k),
      0 ≤ (v : ℝ) ^ (recordSixRoleResidualDimension q.1 : ℝ) *
        (∏ e, recordSixRoleChoiceWeight Y
          ((rho : ℝ) * (p : ℝ) ^ ((mu : ℝ) - 1 / 4))
          ((rho : ℝ) * (p : ℝ) ^ (mu : ℝ) / (v : ℝ)) (p : ℝ)
          ((1 - (p : ℝ)) * (p : ℝ) ^ (nu : ℝ) / (v : ℝ)) e (q.1 e)) := by
    intro q
    apply mul_nonneg (Real.rpow_nonneg
      (by exact_mod_cast (show (0 : ℚ) ≤ v by decide +kernel)) _)
    apply Finset.prod_nonneg
    intro e _
    have hr : (0 : ℝ) < (rho : ℝ) := by exact_mod_cast (show (0 : ℚ) < rho by decide +kernel)
    have hp' : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (show (0 : ℚ) < p by decide +kernel)
    have hv' : (0 : ℝ) < (v : ℝ) := by exact_mod_cast (show (0 : ℚ) < v by decide +kernel)
    have h1p : (0 : ℝ) < 1 - (p : ℝ) := by
      have : (p : ℝ) < 1 := by exact_mod_cast (show p < 1 by decide +kernel)
      linarith
    unfold recordSixRoleChoiceWeight
    split_ifs <;> positivity
  have hsumle : (∑ q ∈ (recordSixRoleFlatten Q).filter
        (fun q => x < recordSixRoleExcM q.1 q.2),
        (v : ℝ) ^ (recordSixRoleResidualDimension q.1 : ℝ) *
          (∏ e, recordSixRoleChoiceWeight Y
            ((rho : ℝ) * (p : ℝ) ^ ((mu : ℝ) - 1 / 4))
            ((rho : ℝ) * (p : ℝ) ^ (mu : ℝ) / (v : ℝ)) (p : ℝ)
            ((1 - (p : ℝ)) * (p : ℝ) ^ (nu : ℝ) / (v : ℝ)) e (q.1 e))) ≤
      ∑ q ∈ recordSixRoleFlatten Q,
        (v : ℝ) ^ (recordSixRoleResidualDimension q.1 : ℝ) *
          (∏ e, recordSixRoleChoiceWeight Y
            ((rho : ℝ) * (p : ℝ) ^ ((mu : ℝ) - 1 / 4))
            ((rho : ℝ) * (p : ℝ) ^ (mu : ℝ) / (v : ℝ)) (p : ℝ)
            ((1 - (p : ℝ)) * (p : ℝ) ^ (nu : ℝ) / (v : ℝ)) e (q.1 e)) :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
      (fun q _ _ => hWnn q)
  -- Flattened sum = assignment-indexed sum (as in RoleTiltBridge).
  have hsum : (∑ q ∈ recordSixRoleFlatten Q,
        (v : ℝ) ^ (recordSixRoleResidualDimension q.1 : ℝ) *
          (∏ e, recordSixRoleChoiceWeight Y
            ((rho : ℝ) * (p : ℝ) ^ ((mu : ℝ) - 1 / 4))
            ((rho : ℝ) * (p : ℝ) ^ (mu : ℝ) / (v : ℝ)) (p : ℝ)
            ((1 - (p : ℝ)) * (p : ℝ) ^ (nu : ℝ) / (v : ℝ)) e (q.1 e))) =
      ∑ f, (v : ℝ) ^ recordSixRoleResidualDimension f *
        (∑ R ∈ Q f, ∏ e, recordSixRoleChoiceWeight Y
          ((rho : ℝ) * (p : ℝ) ^ ((mu : ℝ) - 1 / 4))
          ((rho : ℝ) * (p : ℝ) ^ (mu : ℝ) / (v : ℝ)) (p : ℝ)
          ((1 - (p : ℝ)) * (p : ℝ) ^ (nu : ℝ) / (v : ℝ)) e (f e)) := by
    rw [recordSixRole_sum_flatten Q (fun q =>
      (v : ℝ) ^ (recordSixRoleResidualDimension q.1 : ℝ) *
        (∏ e, recordSixRoleChoiceWeight Y
          ((rho : ℝ) * (p : ℝ) ^ ((mu : ℝ) - 1 / 4))
          ((rho : ℝ) * (p : ℝ) ^ (mu : ℝ) / (v : ℝ)) (p : ℝ)
          ((1 - (p : ℝ)) * (p : ℝ) ^ (nu : ℝ) / (v : ℝ)) e (q.1 e)))]
    apply Finset.sum_congr rfl
    intro f _
    have hlocal :
        (∑ R ∈ Q f, (v : ℝ) ^ (recordSixRoleResidualDimension f : ℝ) *
          (∏ e, recordSixRoleChoiceWeight Y
            ((rho : ℝ) * (p : ℝ) ^ ((mu : ℝ) - 1 / 4))
            ((rho : ℝ) * (p : ℝ) ^ (mu : ℝ) / (v : ℝ)) (p : ℝ)
            ((1 - (p : ℝ)) * (p : ℝ) ^ (nu : ℝ) / (v : ℝ)) e (f e))) =
          (v : ℝ) ^ (recordSixRoleResidualDimension f : ℝ) *
            (∑ R ∈ Q f, ∏ e, recordSixRoleChoiceWeight Y
              ((rho : ℝ) * (p : ℝ) ^ ((mu : ℝ) - 1 / 4))
              ((rho : ℝ) * (p : ℝ) ^ (mu : ℝ) / (v : ℝ)) (p : ℝ)
              ((1 - (p : ℝ)) * (p : ℝ) ^ (nu : ℝ) / (v : ℝ)) e (f e)) := by
      rw [← Finset.mul_sum]
    simpa only [Real.rpow_natCast] using hlocal
  have haffine := certified_six_role_fin_affine_intersection_tail_bound_on
    Y vfun cfun Q (fun f R hR => (hvalid f R hR).2.1) ha
  have hp0 : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (show (0 : ℚ) < p by decide +kernel)
  refine recordTail_probability_exp_bound_real_exact (n := k) x _
    (by simpa only [Fintype.card_fin] using Finset.card_le_univ Y) hx ?_
  -- Identify the goal integral with the bridge integral (decidable instances may differ).
  have hInteq : (∫ b, if x < chenMultiplicityExcess Q
        (chenFocalRoleEvent (recordDCLayoutEquiv k (recordSeedEquiv k b)).1)
          then (1 : ℝ) else 0 ∂recordFairSeedMeasure k) =
      ∫ r, if x < E (recordSeedEquiv k r) then (1 : ℝ) else 0
        ∂recordFairSeedMeasure k := by
    apply integral_congr_ae
    filter_upwards with b
    by_cases h : x < E (recordSeedEquiv k b) <;> simp [hE]
  rw [hInteq]
  calc (∫ r, if x < E (recordSeedEquiv k r) then (1 : ℝ) else 0
        ∂recordFairSeedMeasure k)
      ≤ (p : ℝ) ^ x * (∑ q ∈ (recordSixRoleFlatten Q).filter
          (fun q => x < recordSixRoleExcM q.1 q.2),
          (v : ℝ) ^ (recordSixRoleResidualDimension q.1 : ℝ) *
            (∏ e, recordSixRoleChoiceWeight Y
              ((rho : ℝ) * (p : ℝ) ^ ((mu : ℝ) - 1 / 4))
              ((rho : ℝ) * (p : ℝ) ^ (mu : ℝ) / (v : ℝ)) (p : ℝ)
              ((1 - (p : ℝ)) * (p : ℝ) ^ (nu : ℝ) / (v : ℝ)) e (q.1 e))) := hbridge
    _ ≤ (p : ℝ) ^ x * (∑ q ∈ recordSixRoleFlatten Q,
          (v : ℝ) ^ (recordSixRoleResidualDimension q.1 : ℝ) *
            (∏ e, recordSixRoleChoiceWeight Y
              ((rho : ℝ) * (p : ℝ) ^ ((mu : ℝ) - 1 / 4))
              ((rho : ℝ) * (p : ℝ) ^ (mu : ℝ) / (v : ℝ)) (p : ℝ)
              ((1 - (p : ℝ)) * (p : ℝ) ^ (nu : ℝ) / (v : ℝ)) e (q.1 e))) :=
      mul_le_mul_of_nonneg_left hsumle (Real.rpow_nonneg hp0.le _)
    _ = (p : ℝ) ^ x * (∑ f, (v : ℝ) ^ recordSixRoleResidualDimension f *
          (∑ R ∈ Q f, ∏ e, recordSixRoleChoiceWeight Y
            ((rho : ℝ) * (p : ℝ) ^ ((mu : ℝ) - 1 / 4))
            ((rho : ℝ) * (p : ℝ) ^ (mu : ℝ) / (v : ℝ)) (p : ℝ)
            ((1 - (p : ℝ)) * (p : ℝ) ^ (nu : ℝ) / (v : ℝ)) e (f e))) := by
      rw [hsum]
    _ ≤ (p : ℝ) ^ x *
          (((1 + (u : ℝ)) ^ (Fintype.card (Fin k) - Y.card) *
            (1 + (u : ℝ) + (2 / 3 : ℝ) * (u : ℝ) * (1 / (p : ℝ) - 1) +
              (w : ℝ)) ^ Y.card) * (1 + (v : ℝ)) ^ (2 * Y.card)) :=
      mul_le_mul_of_nonneg_left haffine (Real.rpow_nonneg hp0.le _)
    _ = (p : ℝ) ^ x *
          ((1 + (u : ℝ)) ^ (k - Y.card) *
            (1 + (u : ℝ) + (2 / 3 : ℝ) * (u : ℝ) * (1 / (p : ℝ) - 1) +
              (w : ℝ)) ^ Y.card * (1 + (v : ℝ)) ^ (2 * Y.card)) := by
      simp only [Fintype.card_fin]

/-- Integrate the multiplicity tail without conditioning on any group being listed. -/
theorem chen_frozen_family_meanM {k : ℕ} (Y : Finset (Fin k))
    (Q : (Fin k → Fin 6) → Finset (Finset (Fin k)))
    (htail : ∀ x : ℝ, 0 ≤ x →
      (∫ b, if x < chenMultiplicityExcess Q
        (chenFocalRoleEvent (recordDCLayoutEquiv k (recordSeedEquiv k b)).1)
          then (1 : ℝ) else 0 ∂recordFairSeedMeasure k) ≤
        Real.exp (-(d : ℝ) * x + (alpha : ℝ) * k + (bY : ℝ) * Y.card)) :
    uniformAverage (fun b => chenMultiplicityExcess Q (chenFocalRoleEvent b)) ≤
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
