/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import Submission.TightCorner.RoleTiltBridge
import Submission.TightCorner.RoleTilt
import Submission.TightCorner.ChenResidualExcessM

namespace TightCorner

open Finset MeasureTheory

/-! `mGen` is now imported from `ChenResidualExcessM` (the single definition `143 / 8`
in `TightCorner`); this file previously defined its own copy, removed to avoid a
name collision when both files are imported together. -/

/-- Number of generator labels of a six-role assignment: classes 1, 2, 3, 4. -/
def recordSixRoleGenCount {ι : Type*} [Fintype ι] [DecidableEq ι]
    (f : ι → Fin 6) : ℕ :=
  (recordSixRoleAssignmentClass f 1).card +
    (recordSixRoleAssignmentClass f 2).card +
    (recordSixRoleAssignmentClass f 3).card +
    (recordSixRoleAssignmentClass f 4).card

/-- `recordSixRoleGenCount` is definitionally ChenResidualExcessM's `genCount`:
both are the sum of the four generator class cardinalities in the same order. -/
theorem recordSixRoleGenCount_eq_genCount {ι : Type*} [Fintype ι] [DecidableEq ι]
    (f : ι → Fin 6) : recordSixRoleGenCount f = genCount f := rfl

/-- The `μ`-excess of a candidate pair, as in
`recordSixRole_classes_probability_tilt_product_excess_bound`. Generic in the ground
type `ι` so it applies both to `Fin n` candidates and to the abstract families of
`RoleTilt`. -/
noncomputable def recordSixRoleExcMu {ι : Type*} [Fintype ι] [DecidableEq ι]
    (f : ι → Fin 6) (R : Finset ι) : ℝ :=
  (R.card : ℝ) - ((mu : ℝ) - 1 / 4) * (recordSixRoleAssignmentClass f 1).card -
    (mu : ℝ) * (recordSixRoleAssignmentClass f 2).card -
    (mu : ℝ) * (recordSixRoleAssignmentClass f 3).card -
    (mu : ℝ) * (recordSixRoleAssignmentClass f 4).card -
    (nu : ℝ) * (recordSixRoleAssignmentClass f 5).card

/-- The reduced-charge (`m`-level) excess: charges `m-1/4, m, m, m, ν` in place of
`μ-1/4, μ, μ, μ, ν`. -/
noncomputable def recordSixRoleExcM {ι : Type*} [Fintype ι] [DecidableEq ι]
    (f : ι → Fin 6) (R : Finset ι) : ℝ :=
  (R.card : ℝ) - ((mGen : ℝ) - 1 / 4) * (recordSixRoleAssignmentClass f 1).card -
    (mGen : ℝ) * (recordSixRoleAssignmentClass f 2).card -
    (mGen : ℝ) * (recordSixRoleAssignmentClass f 3).card -
    (mGen : ℝ) * (recordSixRoleAssignmentClass f 4).card -
    (nu : ℝ) * (recordSixRoleAssignmentClass f 5).card

/-- Since `mGen = μ - 13`, the `m`-excess exceeds the `μ`-excess by exactly eight per
generator label. -/
theorem recordSixRoleExcM_eq {ι : Type*} [Fintype ι] [DecidableEq ι]
    (f : ι → Fin 6) (R : Finset ι) :
    recordSixRoleExcM f R =
      recordSixRoleExcMu f R + 13 * (recordSixRoleGenCount f : ℝ) := by
  unfold recordSixRoleExcM recordSixRoleExcMu recordSixRoleGenCount mGen mu
  push_cast
  ring

/-- The scalar tilt estimate at an arbitrary real excess threshold (no sign hypothesis on
the threshold): the residual slack factor is at most `p^y` whenever `y` is below the slack.
This is `recordSixRole_probability_tilt_excess_bound` with its `0 ≤ x` hypothesis dropped;
the proof is identical because `Real.rpow_le_rpow_of_exponent_ge` needs no sign on the
threshold. The existing lemma cannot be applied at the shifted threshold `x - 5j`, which
may be negative, hence this reproved variant. -/
theorem recordSixRole_tilt_excess_bound_any
    (alpha mu' nu cutoff y : ℝ) (g₀ g₂ g₃ g₄ z r o₂ o₄ : ℕ)
    (hExcess : y ≤ (r : ℝ) - alpha * g₀ - mu' * g₂ - mu' * g₃ - mu' * g₄ - nu * z)
    (hCutoff : cutoff ≤ ((g₂ + g₃ + g₄ + z : ℕ) : ℝ)) :
    (rho : ℝ) ^ ((g₀ + g₂ + g₃ + g₄ : ℕ) : ℝ) * (1 - (p : ℝ)) ^ (z : ℝ) * (p : ℝ) ^ (r : ℝ) /
        (p : ℝ) ^ ((o₂ + o₄ : ℕ) : ℝ) ≤
      (p : ℝ) ^ y * (v : ℝ) ^ cutoff *
        (((rho : ℝ) * (p : ℝ) ^ alpha) ^ (g₀ : ℝ) *
          (((rho : ℝ) * (p : ℝ) ^ mu' / (v : ℝ)) ^ (g₂ : ℝ) / (p : ℝ) ^ (o₂ : ℝ)) *
          ((rho : ℝ) * (p : ℝ) ^ mu' / (v : ℝ)) ^ (g₃ : ℝ) *
          (((rho : ℝ) * (p : ℝ) ^ mu' / (v : ℝ)) ^ (g₄ : ℝ) / (p : ℝ) ^ (o₄ : ℝ)) *
          ((1 - (p : ℝ)) * (p : ℝ) ^ nu / (v : ℝ)) ^ (z : ℝ)) := by
  have hrho : 0 < (rho : ℝ) := by exact_mod_cast (show (0 : ℚ) < rho by decide +kernel)
  have hp : 0 < (p : ℝ) := by exact_mod_cast (show (0 : ℚ) < p by decide +kernel)
  have hp1 : (p : ℝ) < 1 := by exact_mod_cast (show p < 1 by decide +kernel)
  have hv : 0 < (v : ℝ) := by exact_mod_cast (show (0 : ℚ) < v by decide +kernel)
  have hv1 : (v : ℝ) ≤ 1 := by exact_mod_cast (show v ≤ 1 by decide +kernel)
  have hid := recordSixRole_probability_tilt_factorization
    (rho : ℝ) (p : ℝ) (v : ℝ) alpha mu' nu g₀ g₂ g₃ g₄ z r o₂ o₄ hrho hp hp1 hv
  let T :=
    ((rho : ℝ) * (p : ℝ) ^ alpha) ^ (g₀ : ℝ) *
      (((rho : ℝ) * (p : ℝ) ^ mu' / (v : ℝ)) ^ (g₂ : ℝ) / (p : ℝ) ^ (o₂ : ℝ)) *
      ((rho : ℝ) * (p : ℝ) ^ mu' / (v : ℝ)) ^ (g₃ : ℝ) *
      (((rho : ℝ) * (p : ℝ) ^ mu' / (v : ℝ)) ^ (g₄ : ℝ) / (p : ℝ) ^ (o₄ : ℝ)) *
      ((1 - (p : ℝ)) * (p : ℝ) ^ nu / (v : ℝ)) ^ (z : ℝ)
  have hT : 0 ≤ T := by dsimp [T]; positivity
  rw [hid]
  have hpExcess : (p : ℝ) ^ ((r : ℝ) - alpha * g₀ - mu' * g₂ - mu' * g₃ - mu' * g₄ - nu * z) ≤
      (p : ℝ) ^ y :=
    Real.rpow_le_rpow_of_exponent_ge hp hp1.le hExcess
  have hvDim : (v : ℝ) ^ ((g₂ + g₃ + g₄ + z : ℕ) : ℝ) ≤ (v : ℝ) ^ cutoff :=
    Real.rpow_le_rpow_of_exponent_ge hv hv1 hCutoff
  have hdim0 : 0 ≤ (v : ℝ) ^ ((g₂ + g₃ + g₄ + z : ℕ) : ℝ) := Real.rpow_nonneg hv.le _
  have hpx0 : 0 ≤ (p : ℝ) ^ y := Real.rpow_nonneg hp.le _
  calc
    _ = ((v : ℝ) ^ ((g₂ + g₃ + g₄ + z : ℕ) : ℝ) * T) *
        (p : ℝ) ^ ((r : ℝ) - alpha * g₀ - mu' * g₂ - mu' * g₃ - mu' * g₄ - nu * z) := by
      dsimp [T]
      ring
    _ ≤ ((v : ℝ) ^ ((g₂ + g₃ + g₄ + z : ℕ) : ℝ) * T) * (p : ℝ) ^ y :=
      mul_le_mul_of_nonneg_left hpExcess (mul_nonneg hdim0 hT)
    _ ≤ ((v : ℝ) ^ cutoff * T) * (p : ℝ) ^ y :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hvDim hT) hpx0
    _ = (p : ℝ) ^ y * (v : ℝ) ^ cutoff * T := by ring

/-- Class-indexed tilt estimate at an arbitrary real threshold `y` (no sign hypothesis),
with the tilt written as the per-element choice-weight product. Mirrors
`recordSixRole_classes_probability_tilt_product_excess_bound`, but allows `y < 0`, which
is what the shifted threshold `x - 5j` requires. -/
theorem recordSixRole_classes_tilt_product_bound_any
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (Y R : Finset ι) (f : ι → Fin 6) (cutoff y : ℝ)
    (h5 : recordSixRoleAssignmentClass f 5 ⊆ Y)
    (hExcess : y ≤ (R.card : ℝ) - ((mu : ℝ) - 1 / 4) *
      (recordSixRoleAssignmentClass f 1).card -
      (mu : ℝ) * (recordSixRoleAssignmentClass f 2).card -
      (mu : ℝ) * (recordSixRoleAssignmentClass f 3).card -
      (mu : ℝ) * (recordSixRoleAssignmentClass f 4).card -
      (nu : ℝ) * (recordSixRoleAssignmentClass f 5).card)
    (hCutoff : cutoff ≤ (recordSixRoleResidualDimension f : ℝ)) :
    (rho : ℝ) ^ (((recordSixRoleAssignmentClass f 1 ∪
        recordSixRoleAssignmentClass f 2 ∪ recordSixRoleAssignmentClass f 3 ∪
        recordSixRoleAssignmentClass f 4).card : ℕ) : ℝ) *
      (1 - (p : ℝ)) ^ (recordSixRoleAssignmentClass f 5).card *
      (p : ℝ) ^ R.card /
        (p : ℝ) ^ ((recordSixRoleAssignmentClass f 2 ∪
          recordSixRoleAssignmentClass f 4) ∩ Y).card ≤
      (p : ℝ) ^ y * (v : ℝ) ^ cutoff *
        (∏ e, recordSixRoleChoiceWeight Y
          ((rho : ℝ) * (p : ℝ) ^ ((mu : ℝ) - 1 / 4))
          ((rho : ℝ) * (p : ℝ) ^ (mu : ℝ) / (v : ℝ)) (p : ℝ)
          ((1 - (p : ℝ)) * (p : ℝ) ^ (nu : ℝ) / (v : ℝ)) e (f e)) := by
  let C₂ := recordSixRoleAssignmentClass f 2
  let C₄ := recordSixRoleAssignmentClass f 4
  have hgen := recordSixRole_generator_card_sum f
  have hdim := recordSixRoleResidualDimension_card_sum f
  have hdisj : Disjoint (C₂ ∩ Y) (C₄ ∩ Y) := by
    rw [Finset.disjoint_left]
    intro e he₂ he₄
    exact (Finset.disjoint_left.mp
      (recordSixRoleAssignmentClass_disjoint f 2 4 (by decide))
      (Finset.mem_inter.mp he₂).1 (Finset.mem_inter.mp he₄).1)
  have hUnion : ((C₂ ∪ C₄) ∩ Y) = (C₂ ∩ Y) ∪ (C₄ ∩ Y) := by
    ext e
    simp only [Finset.mem_inter, Finset.mem_union]
    tauto
  have hO : ((C₂ ∪ C₄) ∩ Y).card = (C₂ ∩ Y).card + (C₄ ∩ Y).card := by
    rw [hUnion, Finset.card_union_of_disjoint hdisj]
  have hExcess' : y ≤ (R.card : ℝ) - ((mu : ℝ) - 1 / 4) *
      (recordSixRoleAssignmentClass f 1).card - (mu : ℝ) * C₂.card -
      (mu : ℝ) * (recordSixRoleAssignmentClass f 3).card -
      (mu : ℝ) * C₄.card - (nu : ℝ) * (recordSixRoleAssignmentClass f 5).card := by
    simpa [C₂, C₄] using hExcess
  have hCutoff' : cutoff ≤
      ((C₂.card + (recordSixRoleAssignmentClass f 3).card + C₄.card +
        (recordSixRoleAssignmentClass f 5).card : ℕ) : ℝ) := by
    simpa [hdim, C₂, C₄] using hCutoff
  have h := recordSixRole_tilt_excess_bound_any
    ((mu : ℝ) - 1 / 4) (mu : ℝ) (nu : ℝ) cutoff y
    (recordSixRoleAssignmentClass f 1).card C₂.card
    (recordSixRoleAssignmentClass f 3).card C₄.card
    (recordSixRoleAssignmentClass f 5).card R.card (C₂ ∩ Y).card (C₄ ∩ Y).card
    hExcess' hCutoff'
  have hprod := recordSixRoleChoiceWeight_product_overlap_card_formula
    Y ((rho : ℝ) * (p : ℝ) ^ ((mu : ℝ) - 1 / 4))
      ((rho : ℝ) * (p : ℝ) ^ (mu : ℝ) / (v : ℝ)) (p : ℝ)
      ((1 - (p : ℝ)) * (p : ℝ) ^ (nu : ℝ) / (v : ℝ)) f
      (by exact_mod_cast (show (p : ℚ) ≠ 0 by decide +kernel)) h5
  rw [hgen, hO]
  dsimp [C₂, C₄] at h ⊢
  calc
    _ ≤ (p : ℝ) ^ y * (v : ℝ) ^ cutoff *
        (((rho : ℝ) * (p : ℝ) ^ ((mu : ℝ) - 1 / 4)) ^
            (recordSixRoleAssignmentClass f 1).card *
          (((rho : ℝ) * (p : ℝ) ^ (mu : ℝ) / (v : ℝ)) ^
              (recordSixRoleAssignmentClass f 2).card /
            (p : ℝ) ^ (recordSixRoleAssignmentClass f 2 ∩ Y).card) *
          ((rho : ℝ) * (p : ℝ) ^ (mu : ℝ) / (v : ℝ)) ^
            (recordSixRoleAssignmentClass f 3).card *
          (((rho : ℝ) * (p : ℝ) ^ (mu : ℝ) / (v : ℝ)) ^
              (recordSixRoleAssignmentClass f 4).card /
            (p : ℝ) ^ (recordSixRoleAssignmentClass f 4 ∩ Y).card) *
          ((1 - (p : ℝ)) * (p : ℝ) ^ (nu : ℝ) / (v : ℝ)) ^
            (recordSixRoleAssignmentClass f 5).card) := by
      simpa only [Real.rpow_natCast] using h
    _ = _ := congrArg (fun z : ℝ => (p : ℝ) ^ y * (v : ℝ) ^ cutoff * z) hprod.symm

/-- `κ · p^13 > 1` at the certified parameters, in rational form. -/
theorem kappa_mul_p_pow_thirteen_gt_one : (1 : ℚ) < kappa * p ^ 13 := by
  rw [p_eq]
  norm_num [kappa]

/-- The comparison factor `κ^{-j} · p^{x-13j} ≤ p^x`: since `κ p^13 > 1`, the factor
`(κ p^13)^{-j} ≤ 1`. -/
theorem kappa_inv_mul_rpow_le {x : ℝ} {j : ℕ} :
    ((kappa : ℝ) ^ j)⁻¹ * ((p : ℝ) ^ (x - 13 * (j : ℝ))) ≤ (p : ℝ) ^ x := by
  have hp : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (show (0 : ℚ) < p by decide +kernel)
  have hk : (1 : ℝ) < (kappa : ℝ) * (p : ℝ) ^ 13 := by
    have h := kappa_mul_p_pow_thirteen_gt_one
    have h' : ((1 : ℚ) : ℝ) < (((kappa * p ^ 13 : ℚ) : ℝ)) := by exact_mod_cast h
    have hcast : ((kappa * p ^ 13 : ℚ) : ℝ) = (kappa : ℝ) * (p : ℝ) ^ 13 := by
      push_cast
      ring
    rw [hcast] at h'
    simpa using h'
  have hsplit : (p : ℝ) ^ (x - 13 * (j : ℝ)) = (p : ℝ) ^ x / ((p : ℝ) ^ 13) ^ j := by
    rw [Real.rpow_sub hp]
    congr 1
    rw [← pow_mul, ← Real.rpow_natCast]
    congr 1
    push_cast
    ring
  rw [hsplit]
  have hone : (1 : ℝ) ≤ ((kappa : ℝ) * (p : ℝ) ^ 13) ^ j :=
    one_le_pow₀ hk.le
  rw [div_eq_mul_inv]
  have heq : (((p : ℝ) ^ 13) ^ j)⁻¹ * (((kappa : ℝ) ^ j))⁻¹ =
      (((kappa : ℝ) * (p : ℝ) ^ 13) ^ j)⁻¹ := by
    rw [mul_pow, mul_inv_rev, mul_comm]
  calc
    (((kappa : ℝ) ^ j)⁻¹ * ((p : ℝ) ^ x * (((p : ℝ) ^ 13) ^ j)⁻¹))
        = (p : ℝ) ^ x * (((kappa : ℝ) * (p : ℝ) ^ 13) ^ j)⁻¹ := by
        rw [← heq]; ring
    _ ≤ (p : ℝ) ^ x * 1 :=
        mul_le_mul_of_nonneg_left (inv_le_one_of_one_le₀ hone) (Real.rpow_nonneg hp.le x)
    _ = (p : ℝ) ^ x := mul_one _

/-- Per-candidate weighted tilt comparison: under the `m`-excess filter `x < excM f R`,
the `κ^{-j}`-weighted probability term is at most `p^x` times the (unchanged, `μ`-weighted)
tilt product for the candidate. -/
theorem recordSixRole_weighted_tilt_comparison
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (Y R : Finset ι) (f : ι → Fin 6) (cutoff x : ℝ)
    (h5 : recordSixRoleAssignmentClass f 5 ⊆ Y)
    (hExcessM : x < (R.card : ℝ) - ((mGen : ℝ) - 1 / 4) *
        (recordSixRoleAssignmentClass f 1).card -
        (mGen : ℝ) * (recordSixRoleAssignmentClass f 2).card -
        (mGen : ℝ) * (recordSixRoleAssignmentClass f 3).card -
        (mGen : ℝ) * (recordSixRoleAssignmentClass f 4).card -
        (nu : ℝ) * (recordSixRoleAssignmentClass f 5).card)
    (hCutoff : cutoff ≤ (recordSixRoleResidualDimension f : ℝ)) :
    ((kappa : ℝ) ^ recordSixRoleGenCount f)⁻¹ *
        ((rho : ℝ) ^ (((recordSixRoleAssignmentClass f 1 ∪
            recordSixRoleAssignmentClass f 2 ∪ recordSixRoleAssignmentClass f 3 ∪
            recordSixRoleAssignmentClass f 4).card : ℕ) : ℝ) *
          (1 - (p : ℝ)) ^ (recordSixRoleAssignmentClass f 5).card *
          (p : ℝ) ^ R.card /
            (p : ℝ) ^ ((recordSixRoleAssignmentClass f 2 ∪
              recordSixRoleAssignmentClass f 4) ∩ Y).card) ≤
      (p : ℝ) ^ x * ((v : ℝ) ^ cutoff *
        (∏ e, recordSixRoleChoiceWeight Y
          ((rho : ℝ) * (p : ℝ) ^ ((mu : ℝ) - 1 / 4))
          ((rho : ℝ) * (p : ℝ) ^ (mu : ℝ) / (v : ℝ)) (p : ℝ)
          ((1 - (p : ℝ)) * (p : ℝ) ^ (nu : ℝ) / (v : ℝ)) e (f e))) := by
  classical
  set j := recordSixRoleGenCount f with hj
  -- From `x < excM f R = excMu f R + 5j` we get `x - 5j ≤ excMu f R`.
  have hExcessMu : x - 13 * (j : ℝ) ≤ recordSixRoleExcMu f R := by
    have hrel := recordSixRoleExcM_eq f R
    have hM : x < recordSixRoleExcM f R := by simpa [recordSixRoleExcM] using hExcessM
    rw [hrel, ← hj] at hM
    linarith
  have htilt := recordSixRole_classes_tilt_product_bound_any Y R f cutoff (x - 13 * (j : ℝ)) h5
    hExcessMu hCutoff
  have hweight := kappa_inv_mul_rpow_le (x := x) (j := j)
  calc
    ((kappa : ℝ) ^ j)⁻¹ *
        ((rho : ℝ) ^ (((recordSixRoleAssignmentClass f 1 ∪
            recordSixRoleAssignmentClass f 2 ∪ recordSixRoleAssignmentClass f 3 ∪
            recordSixRoleAssignmentClass f 4).card : ℕ) : ℝ) *
          (1 - (p : ℝ)) ^ (recordSixRoleAssignmentClass f 5).card *
          (p : ℝ) ^ R.card /
            (p : ℝ) ^ ((recordSixRoleAssignmentClass f 2 ∪
              recordSixRoleAssignmentClass f 4) ∩ Y).card)
        ≤ ((kappa : ℝ) ^ j)⁻¹ *
          ((p : ℝ) ^ (x - 13 * (j : ℝ)) * ((v : ℝ) ^ cutoff *
            (∏ e, recordSixRoleChoiceWeight Y
              ((rho : ℝ) * (p : ℝ) ^ ((mu : ℝ) - 1 / 4))
              ((rho : ℝ) * (p : ℝ) ^ (mu : ℝ) / (v : ℝ)) (p : ℝ)
              ((1 - (p : ℝ)) * (p : ℝ) ^ (nu : ℝ) / (v : ℝ)) e (f e)))) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity : (0 : ℝ) ≤ ((kappa : ℝ) ^ j)⁻¹)
      -- `htilt` has the factor grouped as `p^y * v^cutoff * ∏`; regroup by ring.
      calc
        _ ≤ _ := htilt
        _ = _ := by ring
    _ = (((kappa : ℝ) ^ j)⁻¹ * (p : ℝ) ^ (x - 13 * (j : ℝ))) *
        ((v : ℝ) ^ cutoff *
          (∏ e, recordSixRoleChoiceWeight Y
            ((rho : ℝ) * (p : ℝ) ^ ((mu : ℝ) - 1 / 4))
            ((rho : ℝ) * (p : ℝ) ^ (mu : ℝ) / (v : ℝ)) (p : ℝ)
            ((1 - (p : ℝ)) * (p : ℝ) ^ (nu : ℝ) / (v : ℝ)) e (f e))) := by ring
    _ ≤ (p : ℝ) ^ x * ((v : ℝ) ^ cutoff *
        (∏ e, recordSixRoleChoiceWeight Y
          ((rho : ℝ) * (p : ℝ) ^ ((mu : ℝ) - 1 / 4))
          ((rho : ℝ) * (p : ℝ) ^ (mu : ℝ) / (v : ℝ)) (p : ℝ)
          ((1 - (p : ℝ)) * (p : ℝ) ^ (nu : ℝ) / (v : ℝ)) e (f e))) := by
      have hprod0 : 0 ≤ (v : ℝ) ^ cutoff *
          (∏ e, recordSixRoleChoiceWeight Y
            ((rho : ℝ) * (p : ℝ) ^ ((mu : ℝ) - 1 / 4))
            ((rho : ℝ) * (p : ℝ) ^ (mu : ℝ) / (v : ℝ)) (p : ℝ)
            ((1 - (p : ℝ)) * (p : ℝ) ^ (nu : ℝ) / (v : ℝ)) e (f e)) := by
        apply mul_nonneg (Real.rpow_nonneg (by exact_mod_cast (show (0 : ℚ) ≤ v by decide +kernel)) _)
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
      exact mul_le_mul_of_nonneg_right hweight hprod0

/-- Filtered weighted sum form of the six-role tilt (Lane C analogue of
`recordSixRole_finite_family_probability_tilt_varying_bound_filter_excess`): filtering by
the `m`-excess `x < excM q` and weighting each probability term by `κ^{-genCount}` still
bounds by `p^x` times the *unchanged* `μ`-weighted tilt sum. -/
theorem recordSixRole_finite_family_weighted_tilt_varying_bound_filter_excessM
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (Y : Finset ι) (F : Finset ((ι → Fin 6) × Finset ι))
    (cutoff : (ι → Fin 6) → ℝ) (x : ℝ)
    (h5 : ∀ q ∈ F, x < recordSixRoleExcM q.1 q.2 →
      recordSixRoleAssignmentClass q.1 5 ⊆ Y)
    (hCutoff : ∀ q ∈ F, x < recordSixRoleExcM q.1 q.2 →
      cutoff q.1 ≤ (recordSixRoleResidualDimension q.1 : ℝ)) :
    (∑ q ∈ F.filter (fun q => x < recordSixRoleExcM q.1 q.2),
      ((kappa : ℝ) ^ recordSixRoleGenCount q.1)⁻¹ *
        ((rho : ℝ) ^ ((recordSixRoleAssignmentClass q.1 1 ∪
            recordSixRoleAssignmentClass q.1 2 ∪ recordSixRoleAssignmentClass q.1 3 ∪
            recordSixRoleAssignmentClass q.1 4).card : ℝ) *
          (1 - (p : ℝ)) ^ (recordSixRoleAssignmentClass q.1 5).card *
          (p : ℝ) ^ q.2.card /
            (p : ℝ) ^ ((recordSixRoleAssignmentClass q.1 2 ∪
              recordSixRoleAssignmentClass q.1 4) ∩ Y).card)) ≤
      (p : ℝ) ^ x * (∑ q ∈ F.filter (fun q => x < recordSixRoleExcM q.1 q.2),
        (v : ℝ) ^ cutoff q.1 *
          (∏ e, recordSixRoleChoiceWeight Y
            ((rho : ℝ) * (p : ℝ) ^ ((mu : ℝ) - 1 / 4))
            ((rho : ℝ) * (p : ℝ) ^ (mu : ℝ) / (v : ℝ)) (p : ℝ)
            ((1 - (p : ℝ)) * (p : ℝ) ^ (nu : ℝ) / (v : ℝ)) e (q.1 e))) := by
  classical
  calc
    _ ≤ ∑ q ∈ F.filter (fun q => x < recordSixRoleExcM q.1 q.2),
        (p : ℝ) ^ x * ((v : ℝ) ^ cutoff q.1 *
          (∏ e, recordSixRoleChoiceWeight Y
            ((rho : ℝ) * (p : ℝ) ^ ((mu : ℝ) - 1 / 4))
            ((rho : ℝ) * (p : ℝ) ^ (mu : ℝ) / (v : ℝ)) (p : ℝ)
            ((1 - (p : ℝ)) * (p : ℝ) ^ (nu : ℝ) / (v : ℝ)) e (q.1 e))) := by
      apply Finset.sum_le_sum
      intro q hq
      have hq' := Finset.mem_filter.mp hq
      exact recordSixRole_weighted_tilt_comparison Y q.2 q.1 (cutoff q.1) x
        (h5 q hq'.1 hq'.2) hq'.2 (hCutoff q hq'.1 hq'.2)
    _ = _ := by rw [← Finset.mul_sum]

/-- Per-candidate probability bound for a fixed six-role pair: the integral of the pair's
live indicator is at most the probability term `term_q`. This is the per-element ingredient
of `recordFairSeed_six_role_assignment_union_testset_bound`, extracted via
`recordFairSeed_role_probability_overlap_subset_bound` with the same structural hypotheses. -/
theorem recordFairSeed_six_role_assignment_probability_bound (n : ℕ)
    [DecidablePred roleD] [DecidablePred roleC]
    (Y : Finset (Fin n)) (q : (Fin n → Fin 6) × Finset (Fin n))
    (hR0 : Disjoint (recordSixRoleAssignmentClass q.1 1) q.2)
    (hRminus : Disjoint (recordSixRoleAssignmentClass q.1 3) q.2)
    (hRZ : Disjoint (recordSixRoleAssignmentClass q.1 5) q.2)
    (hRY : q.2 ⊆ Y)
    [∀ e, DecidablePred (recordRoleConstraint
      (recordSixRoleAssignmentClass q.1 1 ∪ recordSixRoleAssignmentClass q.1 2 ∪
        recordSixRoleAssignmentClass q.1 3 ∪ recordSixRoleAssignmentClass q.1 4)
      (recordSixRoleAssignmentClass q.1 5) q.2 e)] :
    (∫ r, if (∀ e : Fin n,
        recordRoleConstraint
          (recordSixRoleAssignmentClass q.1 1 ∪ recordSixRoleAssignmentClass q.1 2 ∪
            recordSixRoleAssignmentClass q.1 3 ∪ recordSixRoleAssignmentClass q.1 4)
          (recordSixRoleAssignmentClass q.1 5) q.2 e ((recordSeedEquiv n r).1 e))
      then (1 : ℝ) else 0 ∂recordFairSeedMeasure n) ≤
      (rho : ℝ) ^
        (recordSixRoleAssignmentClass q.1 1 ∪ recordSixRoleAssignmentClass q.1 2 ∪
          recordSixRoleAssignmentClass q.1 3 ∪ recordSixRoleAssignmentClass q.1 4).card *
        (1 - (p : ℝ)) ^ (recordSixRoleAssignmentClass q.1 5).card *
        (p : ℝ) ^ q.2.card /
        (p : ℝ) ^ ((recordSixRoleAssignmentClass q.1 2 ∪
          recordSixRoleAssignmentClass q.1 4) ∩ Y).card := by
  classical
  let J : Finset (Fin n) := recordSixRoleAssignmentClass q.1 1 ∪
    recordSixRoleAssignmentClass q.1 2 ∪ recordSixRoleAssignmentClass q.1 3 ∪
    recordSixRoleAssignmentClass q.1 4
  let K : Finset (Fin n) := recordSixRoleAssignmentClass q.1 2 ∪
    recordSixRoleAssignmentClass q.1 4
  let Z : Finset (Fin n) := recordSixRoleAssignmentClass q.1 5
  have hJZ : Disjoint J Z := recordSixRole_generator_witness_disjoint q.1
  have hJR := recordSixRole_overlap_subset q.1 q.2 Y hR0 hRminus hRY
  have hprob := recordFairSeed_role_probability_overlap_subset_bound n
    J Z q.2 Y K hJZ (by simpa [Z] using hRZ) (by simpa [J, K] using hJR)
  simpa only [record_role_probability_weight_eq_p, J, K, Z] using hprob

/-- Bridge theorem (Lane C): integrate a pointwise Lane-B-style inequality against the fair
seed measure. Assume that for every seed `b`, the indicator of `x < E b` is at most the sum
over the finite flat family `flat` of `κ^{-genCount q.1}` times the indicator that `q` is
live at `b` and `x < excM q` (hypothesis `hpoint`). Then:

`∫ 1[x < E] ≤ Σ_{q ∈ flat, x < excM q} κ^{-genCount q.1} · term_q
            ≤ p^x · Σ_{q ∈ flat, x < excM q} v^{cutoff q.1} · ∏ choiceWeight`

with the `μ`-weights unchanged on the right. The first inequality uses the per-candidate
probability bound; the second is the filtered weighted tilt bound above. -/
theorem recordFairSeed_excM_weighted_tilt_bridge (n : ℕ)
    [DecidablePred roleD] [DecidablePred roleC]
    (Y : Finset (Fin n))
    (flat : Finset ((Fin n → Fin 6) × Finset (Fin n)))
    (cutoff : (Fin n → Fin 6) → ℝ) (x : ℝ) (E : RecordSeed n → ℝ)
    [∀ (q : (Fin n → Fin 6) × Finset (Fin n)) (b : RecordSeed n),
      Decidable (∀ e : Fin n,
        recordRoleConstraint
          (recordSixRoleAssignmentClass q.1 1 ∪ recordSixRoleAssignmentClass q.1 2 ∪
            recordSixRoleAssignmentClass q.1 3 ∪ recordSixRoleAssignmentClass q.1 4)
          (recordSixRoleAssignmentClass q.1 5) q.2 e (b.1 e))]
    (hpoint : ∀ b : RecordSeed n,
      (if x < E b then (1 : ℝ) else 0) ≤
        ∑ q ∈ flat, ((kappa : ℝ) ^ recordSixRoleGenCount q.1)⁻¹ *
          (if (∀ e : Fin n,
              recordRoleConstraint
                (recordSixRoleAssignmentClass q.1 1 ∪ recordSixRoleAssignmentClass q.1 2 ∪
                  recordSixRoleAssignmentClass q.1 3 ∪ recordSixRoleAssignmentClass q.1 4)
                (recordSixRoleAssignmentClass q.1 5) q.2 e (b.1 e)) ∧
            x < recordSixRoleExcM q.1 q.2 then (1 : ℝ) else 0))
    (hR0 : ∀ q ∈ flat, x < recordSixRoleExcM q.1 q.2 →
      Disjoint (recordSixRoleAssignmentClass q.1 1) q.2)
    (hRminus : ∀ q ∈ flat, x < recordSixRoleExcM q.1 q.2 →
      Disjoint (recordSixRoleAssignmentClass q.1 3) q.2)
    (hRZ : ∀ q ∈ flat, x < recordSixRoleExcM q.1 q.2 →
      Disjoint (recordSixRoleAssignmentClass q.1 5) q.2)
    (hRY : ∀ q ∈ flat, x < recordSixRoleExcM q.1 q.2 → q.2 ⊆ Y)
    (h5 : ∀ q ∈ flat, x < recordSixRoleExcM q.1 q.2 →
      recordSixRoleAssignmentClass q.1 5 ⊆ Y)
    (hCutoff : ∀ q ∈ flat, x < recordSixRoleExcM q.1 q.2 →
      cutoff q.1 ≤ (recordSixRoleResidualDimension q.1 : ℝ))
    [∀ q : (Fin n → Fin 6) × Finset (Fin n), ∀ e,
      DecidablePred (recordRoleConstraint
        (recordSixRoleAssignmentClass q.1 1 ∪ recordSixRoleAssignmentClass q.1 2 ∪
          recordSixRoleAssignmentClass q.1 3 ∪ recordSixRoleAssignmentClass q.1 4)
        (recordSixRoleAssignmentClass q.1 5) q.2 e)] :
    (∫ r, if x < E (recordSeedEquiv n r) then (1 : ℝ) else 0
        ∂recordFairSeedMeasure n) ≤
      (p : ℝ) ^ x * (∑ q ∈ flat.filter (fun q => x < recordSixRoleExcM q.1 q.2),
        (v : ℝ) ^ cutoff q.1 *
          (∏ e, recordSixRoleChoiceWeight Y
            ((rho : ℝ) * (p : ℝ) ^ ((mu : ℝ) - 1 / 4))
            ((rho : ℝ) * (p : ℝ) ^ (mu : ℝ) / (v : ℝ)) (p : ℝ)
            ((1 - (p : ℝ)) * (p : ℝ) ^ (nu : ℝ) / (v : ℝ)) e (q.1 e))) := by
  classical
  -- Step 1: pointwise inequality integrated over the seed.
  have hstep1 : (∫ r, if x < E (recordSeedEquiv n r) then (1 : ℝ) else 0
        ∂recordFairSeedMeasure n) ≤
      ∫ r, (∑ q ∈ flat, ((kappa : ℝ) ^ recordSixRoleGenCount q.1)⁻¹ *
          (if (∀ e : Fin n,
              recordRoleConstraint
                (recordSixRoleAssignmentClass q.1 1 ∪ recordSixRoleAssignmentClass q.1 2 ∪
                  recordSixRoleAssignmentClass q.1 3 ∪ recordSixRoleAssignmentClass q.1 4)
                (recordSixRoleAssignmentClass q.1 5) q.2 e ((recordSeedEquiv n r).1 e)) ∧
            x < recordSixRoleExcM q.1 q.2 then (1 : ℝ) else 0))
        ∂recordFairSeedMeasure n := by
    apply integral_mono_ae
    · apply Integrable.of_finite
    · apply Integrable.of_finite
    · exact Filter.Eventually.of_forall (fun r => hpoint (recordSeedEquiv n r))
  -- Step 2: interchange integral and finite sum; restrict to the filtered subfamily.
  have hint : ∀ q ∈ flat, Integrable
      (fun r => ((kappa : ℝ) ^ recordSixRoleGenCount q.1)⁻¹ *
        (if (∀ e : Fin n,
            recordRoleConstraint
              (recordSixRoleAssignmentClass q.1 1 ∪ recordSixRoleAssignmentClass q.1 2 ∪
                recordSixRoleAssignmentClass q.1 3 ∪ recordSixRoleAssignmentClass q.1 4)
              (recordSixRoleAssignmentClass q.1 5) q.2 e ((recordSeedEquiv n r).1 e)) ∧
          x < recordSixRoleExcM q.1 q.2 then (1 : ℝ) else 0))
      (recordFairSeedMeasure n) := fun q _ => Integrable.of_finite
  rw [integral_finsetSum flat hint] at hstep1
  -- Step 3: per-candidate comparison; for filtered `q` the integral of the conjunctive
  -- indicator equals `κ^{-j}` times the live probability, bounded by the weighted term;
  -- for unfiltered `q` the integrand is identically zero.
  have hperq : ∀ q ∈ flat,
      (∫ r, ((kappa : ℝ) ^ recordSixRoleGenCount q.1)⁻¹ *
          (if (∀ e : Fin n,
              recordRoleConstraint
                (recordSixRoleAssignmentClass q.1 1 ∪ recordSixRoleAssignmentClass q.1 2 ∪
                  recordSixRoleAssignmentClass q.1 3 ∪ recordSixRoleAssignmentClass q.1 4)
                (recordSixRoleAssignmentClass q.1 5) q.2 e ((recordSeedEquiv n r).1 e)) ∧
            x < recordSixRoleExcM q.1 q.2 then (1 : ℝ) else 0)
        ∂recordFairSeedMeasure n) ≤
        if x < recordSixRoleExcM q.1 q.2 then
          ((kappa : ℝ) ^ recordSixRoleGenCount q.1)⁻¹ *
            ((rho : ℝ) ^
              (recordSixRoleAssignmentClass q.1 1 ∪ recordSixRoleAssignmentClass q.1 2 ∪
                recordSixRoleAssignmentClass q.1 3 ∪ recordSixRoleAssignmentClass q.1 4).card *
              (1 - (p : ℝ)) ^ (recordSixRoleAssignmentClass q.1 5).card *
              (p : ℝ) ^ q.2.card /
              (p : ℝ) ^ ((recordSixRoleAssignmentClass q.1 2 ∪
                recordSixRoleAssignmentClass q.1 4) ∩ Y).card)
        else 0 := by
    intro q hq
    by_cases hqM : x < recordSixRoleExcM q.1 q.2
    · rw [if_pos hqM]
      have hprob := recordFairSeed_six_role_assignment_probability_bound n Y q
        (hR0 q hq hqM) (hRminus q hq hqM) (hRZ q hq hqM) (hRY q hq hqM)
      have heq : ∀ r, ((kappa : ℝ) ^ recordSixRoleGenCount q.1)⁻¹ *
            (if (∀ e : Fin n,
                recordRoleConstraint
                  (recordSixRoleAssignmentClass q.1 1 ∪ recordSixRoleAssignmentClass q.1 2 ∪
                    recordSixRoleAssignmentClass q.1 3 ∪ recordSixRoleAssignmentClass q.1 4)
                  (recordSixRoleAssignmentClass q.1 5) q.2 e ((recordSeedEquiv n r).1 e)) ∧
              x < recordSixRoleExcM q.1 q.2 then (1 : ℝ) else 0) =
          ((kappa : ℝ) ^ recordSixRoleGenCount q.1)⁻¹ *
            (if (∀ e : Fin n,
                recordRoleConstraint
                  (recordSixRoleAssignmentClass q.1 1 ∪ recordSixRoleAssignmentClass q.1 2 ∪
                    recordSixRoleAssignmentClass q.1 3 ∪ recordSixRoleAssignmentClass q.1 4)
                  (recordSixRoleAssignmentClass q.1 5) q.2 e ((recordSeedEquiv n r).1 e))
              then (1 : ℝ) else 0) := by
        intro r
        by_cases hlive : ∀ e : Fin n,
            recordRoleConstraint
              (recordSixRoleAssignmentClass q.1 1 ∪ recordSixRoleAssignmentClass q.1 2 ∪
                recordSixRoleAssignmentClass q.1 3 ∪ recordSixRoleAssignmentClass q.1 4)
              (recordSixRoleAssignmentClass q.1 5) q.2 e ((recordSeedEquiv n r).1 e)
        · rw [if_pos ⟨hlive, hqM⟩, if_pos hlive]
        · rw [if_neg (fun h => hlive h.1), if_neg hlive]
      rw [integral_congr_ae (Filter.Eventually.of_forall heq)]
      rw [integral_const_mul]
      have hprob' := mul_le_mul_of_nonneg_left hprob (by positivity : (0 : ℝ) ≤ ((kappa : ℝ) ^ recordSixRoleGenCount q.1)⁻¹)
      convert hprob' using 1
      congr 1
      apply integral_congr_ae
      refine Filter.Eventually.of_forall (fun r => ?_)
      by_cases h : ∀ e : Fin n, recordRoleConstraint
            (recordSixRoleAssignmentClass q.1 1 ∪ recordSixRoleAssignmentClass q.1 2 ∪
              recordSixRoleAssignmentClass q.1 3 ∪ recordSixRoleAssignmentClass q.1 4)
            (recordSixRoleAssignmentClass q.1 5) q.2 e ((recordSeedEquiv n r).1 e)
      · dsimp only
        rw [if_pos h, if_pos h]
      · dsimp only
        rw [if_neg h, if_neg h]
    · rw [if_neg hqM]
      have hzero : ∀ r, ((kappa : ℝ) ^ recordSixRoleGenCount q.1)⁻¹ *
            (if (∀ e : Fin n,
                recordRoleConstraint
                  (recordSixRoleAssignmentClass q.1 1 ∪ recordSixRoleAssignmentClass q.1 2 ∪
                    recordSixRoleAssignmentClass q.1 3 ∪ recordSixRoleAssignmentClass q.1 4)
                  (recordSixRoleAssignmentClass q.1 5) q.2 e ((recordSeedEquiv n r).1 e)) ∧
              x < recordSixRoleExcM q.1 q.2 then (1 : ℝ) else 0) = 0 := by
        intro r
        rw [if_neg (fun h => hqM h.2), mul_zero]
      rw [integral_congr_ae (Filter.Eventually.of_forall hzero)]
      simp
  have hstep2 : (∑ q ∈ flat, ∫ r, ((kappa : ℝ) ^ recordSixRoleGenCount q.1)⁻¹ *
          (if (∀ e : Fin n,
              recordRoleConstraint
                (recordSixRoleAssignmentClass q.1 1 ∪ recordSixRoleAssignmentClass q.1 2 ∪
                  recordSixRoleAssignmentClass q.1 3 ∪ recordSixRoleAssignmentClass q.1 4)
                (recordSixRoleAssignmentClass q.1 5) q.2 e ((recordSeedEquiv n r).1 e)) ∧
            x < recordSixRoleExcM q.1 q.2 then (1 : ℝ) else 0)
        ∂recordFairSeedMeasure n) ≤
      ∑ q ∈ flat.filter (fun q => x < recordSixRoleExcM q.1 q.2),
        ((kappa : ℝ) ^ recordSixRoleGenCount q.1)⁻¹ *
          ((rho : ℝ) ^
            (recordSixRoleAssignmentClass q.1 1 ∪ recordSixRoleAssignmentClass q.1 2 ∪
              recordSixRoleAssignmentClass q.1 3 ∪ recordSixRoleAssignmentClass q.1 4).card *
            (1 - (p : ℝ)) ^ (recordSixRoleAssignmentClass q.1 5).card *
            (p : ℝ) ^ q.2.card /
            (p : ℝ) ^ ((recordSixRoleAssignmentClass q.1 2 ∪
              recordSixRoleAssignmentClass q.1 4) ∩ Y).card) := by
    rw [Finset.sum_filter]
    apply Finset.sum_le_sum
    intro q hq
    simpa using hperq q hq
  -- Step 4: filtered weighted tilt bound.
  have htilt := recordSixRole_finite_family_weighted_tilt_varying_bound_filter_excessM
    Y flat cutoff x h5 hCutoff
  refine le_trans hstep1 (le_trans hstep2 ?_)
  simpa only [Real.rpow_natCast] using htilt

end TightCorner
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
