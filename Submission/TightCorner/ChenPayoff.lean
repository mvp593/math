/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import Submission.TightCorner.BranchRetune
import Submission.TightCorner.PhaseRounding

/-! The scalar and phase part of Chen (29)–(30), at the exact-record parameters.
The hypotheses retain the main-branch maximum-label deficit and the fallback
branch recovery separately; no lower bound on the main branch alone is assumed. -/

namespace TightCorner
open scoped BigOperators
open OAI.MatroidProphet

noncomputable def chenBeta : ℝ := ((B : ℝ) - 1) / (B : ℝ)
noncomputable def chenMainCoeff : ℝ := chenBeta * (t : ℝ) * (slack B : ℝ) / (K : ℝ)
noncomputable def chenMaxDeficit : ℝ := (t : ℝ) * ((gamma : ℝ) * (kappa : ℝ) + (a0 : ℝ)) / (K : ℝ)
noncomputable def chenPhaseCoeff : ℝ := (1 - (t : ℝ)) * chenMainCoeff

private theorem realB_pos : 0 < (B : ℝ) := by
  exact_mod_cast ((by norm_num : (0 : ℚ) < 141).trans base_gt)

private theorem realB_one_lt : 1 < (B : ℝ) := by
  exact_mod_cast ((by norm_num : (1 : ℚ) < 141).trans base_gt)

private theorem realK_pos : 0 < (K : ℝ) := by
  norm_num [K, kappa, nu]

private theorem realT_pos : 0 < (t : ℝ) := by norm_num [t]
private theorem realT_lt_one : (t : ℝ) < 1 := by norm_num [t]

private theorem chenBeta_eq : chenBeta = 1 - ((theta : ℝ) ^ phases)⁻¹ := by
  have hb : (B : ℝ) = (theta : ℝ) ^ phases := by simp only [B, Rat.cast_pow]
  rw [chenBeta, sub_div, div_self realB_pos.ne', one_div, hb]

private theorem chenPhaseCoeff_nonneg : 0 ≤ chenPhaseCoeff := by
  have hs : 0 < (slack B : ℝ) := by exact_mod_cast slack_B_pos
  have hb : 0 ≤ chenBeta := div_nonneg (sub_nonneg.mpr realB_one_lt.le) realB_pos.le
  exact mul_nonneg (sub_nonneg.mpr realT_lt_one.le)
    (div_nonneg (mul_nonneg (mul_nonneg hb realT_pos.le) hs.le) realK_pos.le)

/-- Pointwise in the phase, the maximum branch cancels the entire maximum-label deficit. -/
theorem chen_branch_cancel {W m main maximum : ℝ} (hm : 0 ≤ m)
    (hmain : chenMainCoeff * W - chenMaxDeficit * m ≤ main) (hmax : m / 4 ≤ maximum) :
    chenPhaseCoeff * W ≤ (1 - (t : ℝ)) * main + (t : ℝ) * maximum := by
  have hc : (1 - (t : ℝ)) * ((gamma : ℝ) * (kappa : ℝ) + (a0 : ℝ)) / (K : ℝ) ≤ 1 / 4 := by
    have hq : (((1 - t) * (gamma * (kappa : ℚ) + a0) / K : ℚ) : ℝ) ≤
        (((1 : ℚ) / 4 : ℚ) : ℝ) := Rat.cast_le.mpr cancel_max_branch
    simpa only [Rat.cast_div, Rat.cast_sub, Rat.cast_one, Rat.cast_mul, Rat.cast_add,
      Rat.cast_natCast, Rat.cast_ofNat] using hq
  have hd : (1 - (t : ℝ)) * chenMaxDeficit ≤ (t : ℝ) / 4 := by
    calc
      _ = (t : ℝ) * ((1 - (t : ℝ)) * ((gamma : ℝ) * (kappa : ℝ) + (a0 : ℝ)) / (K : ℝ)) := by
        unfold chenMaxDeficit
        ring
      _ ≤ _ := by simpa only [← mul_div_assoc, mul_one] using
        (mul_le_mul_of_nonneg_left hc realT_pos.le)
  have hdm := mul_le_mul_of_nonneg_right hd hm
  have hmain' := mul_le_mul_of_nonneg_left hmain (sub_nonneg.mpr realT_lt_one.le)
  have hmax' := mul_le_mul_of_nonneg_left hmax realT_pos.le
  unfold chenPhaseCoeff
  nlinarith only [hmain', hmax', hdm]

private theorem chen_phase_average_coeff_eq :
    chenPhaseCoeff * (1 - ((theta : ℝ) ^ phases)⁻¹) / ((phases : ℝ) * ((theta : ℝ) - 1)) =
      (recordRatio : ℝ) := by
  rw [← chenBeta_eq, ← coeff_eq_recordRatio]
  simp only [chenPhaseCoeff, chenMainCoeff, chenBeta, coeff, Rat.cast_div, Rat.cast_mul,
    Rat.cast_sub, Rat.cast_one, Rat.cast_pow, Rat.cast_natCast, Rat.cast_inv, div_eq_mul_inv, mul_inv_rev]
  ring

/-- The exact real coefficient follows from per-phase certified branch payoffs.
This analytic lemma makes no assertion that the branch inequalities hold for the policy. -/
theorem chen_exact_average_lower {n : ℕ} (M : Matroid (Fin n)) (w : Weights n)
    (hw : ∀ e, 0 ≤ w e) (m main maximum : Fin phases → ℝ)
    (hm : ∀ q, 0 ≤ m q)
    (hmain : ∀ q : Fin phases,
      chenMainCoeff * optimum M (fun e => phaseRound (theta : ℝ) phases q.val (w e)) -
        chenMaxDeficit * m q ≤ main q)
    (hmax : ∀ q, m q / 4 ≤ maximum q) :
    (recordRatio : ℝ) * optimum M w ≤
      (∑ q : Fin phases, ((1 - (t : ℝ)) * main q + (t : ℝ) * maximum q)) / (phases : ℝ) := by
  have hθ : 1 < (theta : ℝ) := by norm_num [theta]
  have hL : 0 < phases := by norm_num [phases]
  rw [← chen_phase_average_coeff_eq]
  exact phasePayoff_average_lower M w hw hθ hL chenPhaseCoeff_nonneg _
    (fun q => chen_branch_cancel (hm q) (hmain q) (hmax q))

private theorem improvedProb_nonneg : 0 ≤ (improvedBranchProb : ℝ) := by
  norm_num [improvedBranchProb, improvedBranchCut]

private theorem improvedProb_le_one : (improvedBranchProb : ℝ) ≤ 1 := by
  norm_num [improvedBranchProb, improvedBranchCut]

private theorem improved_average_cancels :
    (1 - (improvedBranchProb : ℝ)) * chenMaxDeficit * ((theta : ℝ) / ((theta : ℝ) - 1)) ≤
      (phases : ℝ) * (improvedBranchProb : ℝ) / 4 := by
  have hq : (((1 - improvedBranchProb) * (t * (gamma * (kappa : ℚ) + a0) / K) *
      (theta / (theta - 1)) : ℚ) : ℝ) ≤ ((((phases : ℚ) * improvedBranchProb / 4) : ℚ) : ℝ) :=
    Rat.cast_le.mpr improved_branch_cancels_rat
  simpa only [chenMaxDeficit, Rat.cast_mul, Rat.cast_div, Rat.cast_sub, Rat.cast_one,
    Rat.cast_add, Rat.cast_natCast, Rat.cast_ofNat] using hq

private theorem improved_phase_average_coeff_eq :
    ((1 - (improvedBranchProb : ℝ)) * chenMainCoeff) * (1 - ((theta : ℝ) ^ phases)⁻¹) /
      ((phases : ℝ) * ((theta : ℝ) - 1)) = (exactImprovedRatio : ℝ) := by
  simp only [exactImprovedRatio, Rat.cast_div, Rat.cast_mul, Rat.cast_sub, Rat.cast_one]
  rw [← chen_phase_average_coeff_eq, chenPhaseCoeff, div_mul_div_comm]
  let a := (1 - (improvedBranchProb : ℝ)) * chenMainCoeff * (1 - ((theta : ℝ) ^ phases)⁻¹)
  have he : (1 - (t : ℝ)) * chenMainCoeff * (1 - ((theta : ℝ) ^ phases)⁻¹) *
      (1 - (improvedBranchProb : ℝ)) = a * (1 - (t : ℝ)) := by
    dsimp only [a]
    ring
  rw [he, mul_div_mul_right _ _ (sub_ne_zero.mpr (ne_of_gt realT_lt_one))]

/-- The fine-grid maximum branch pays the coarse-grid deficit in aggregate,
so cancellation no longer requires a large branch probability in each phase. -/
private theorem chen_improved_average_lower_exact {n : ℕ} (M : Matroid (Fin n)) (w : Weights n)
    (hw : ∀ e, 0 ≤ w e) (m : Fin phases → ℝ) (fine : ℝ) (main : Fin phases → ℝ)
    (maximum : ℝ) (hfine : 0 ≤ fine)
    (hm : (∑ q, m q) ≤ ((theta : ℝ) / ((theta : ℝ) - 1)) * fine)
    (hmain : ∀ q : Fin phases,
      chenMainCoeff * optimum M (fun e => phaseRound (theta : ℝ) phases q.val (w e)) -
        chenMaxDeficit * m q ≤ main q)
    (hmax : fine / 4 ≤ maximum) :
    (exactImprovedRatio : ℝ) * optimum M w ≤
      (∑ q : Fin phases, ((1 - (improvedBranchProb : ℝ)) * main q +
        (improvedBranchProb : ℝ) * maximum)) / (phases : ℝ) := by
  have hθ : 1 < (theta : ℝ) := by norm_num [theta]
  have hL : 0 < phases := by norm_num [phases]
  have hLr : 0 < (phases : ℝ) := by exact_mod_cast hL
  have hs : 0 < (slack B : ℝ) := by exact_mod_cast slack_B_pos
  have hb : 0 ≤ chenBeta := div_nonneg (sub_nonneg.mpr realB_one_lt.le) realB_pos.le
  have ha : 0 ≤ chenMainCoeff :=
    div_nonneg (mul_nonneg (mul_nonneg hb realT_pos.le) hs.le) realK_pos.le
  have hd : 0 ≤ chenMaxDeficit := by
    unfold chenMaxDeficit
    have hg : 0 ≤ (gamma : ℝ) := by exact_mod_cast gamma_pos.le
    have h0 : 0 ≤ (a0 : ℝ) := by
      have hq : 0 ≤ a0 := one_div_nonneg.mpr decay_pos.le
      exact_mod_cast hq
    exact div_nonneg (mul_nonneg realT_pos.le (add_nonneg (mul_nonneg hg (Nat.cast_nonneg _)) h0))
      realK_pos.le
  have hp0 := sub_nonneg.mpr improvedProb_le_one
  have hp := mul_le_mul_of_nonneg_left (phaseOptimum_sum_lower M w hw hθ hL) (mul_nonneg hp0 ha)
  have hsum := Finset.sum_le_sum (s := Finset.univ) (fun q _ => hmain q)
  simp only [Finset.sum_sub_distrib, ← Finset.mul_sum] at hsum
  have hma := mul_le_mul_of_nonneg_left hsum hp0
  have hloss := mul_le_mul_of_nonneg_left hm (mul_nonneg hp0 hd)
  have hcash := mul_le_mul_of_nonneg_right improved_average_cancels hfine
  have hrecover := mul_le_mul_of_nonneg_left hmax (mul_nonneg hLr.le improvedProb_nonneg)
  rw [← improved_phase_average_coeff_eq]
  apply (le_div_iff₀ hLr).2
  have he : (((1 - (improvedBranchProb : ℝ)) * chenMainCoeff) *
      (1 - ((theta : ℝ) ^ phases)⁻¹) / ((phases : ℝ) * ((theta : ℝ) - 1)) * optimum M w) *
      (phases : ℝ) = ((1 - (improvedBranchProb : ℝ)) * chenMainCoeff) *
        (((1 - ((theta : ℝ) ^ phases)⁻¹) / ((theta : ℝ) - 1)) * optimum M w) := by
    field_simp [hLr.ne', sub_ne_zero.mpr hθ.ne']
  rw [he, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul]
  linear_combination hp + hma + hloss + hcash + hrecover

/-- The stated bound at the short coefficient, by monotonicity from the exact coefficient. -/
theorem chen_improved_average_lower {n : ℕ} (M : Matroid (Fin n)) (w : Weights n)
    (hw : ∀ e, 0 ≤ w e) (m : Fin phases → ℝ) (fine : ℝ) (main : Fin phases → ℝ)
    (maximum : ℝ) (hfine : 0 ≤ fine)
    (hm : (∑ q, m q) ≤ ((theta : ℝ) / ((theta : ℝ) - 1)) * fine)
    (hmain : ∀ q : Fin phases,
      chenMainCoeff * optimum M (fun e => phaseRound (theta : ℝ) phases q.val (w e)) -
        chenMaxDeficit * m q ≤ main q)
    (hmax : fine / 4 ≤ maximum) :
    (improvedRatio : ℝ) * optimum M w ≤
      (∑ q : Fin phases, ((1 - (improvedBranchProb : ℝ)) * main q +
        (improvedBranchProb : ℝ) * maximum)) / (phases : ℝ) := by
  have hexact := chen_improved_average_lower_exact M w hw m fine main maximum hfine hm hmain hmax
  have hle : (improvedRatio : ℝ) ≤ (exactImprovedRatio : ℝ) :=
    Rat.cast_le.mpr improvedRatio_le_exactImprovedRatio
  have hnn : 0 ≤ optimum M w := optimum_nonneg M w
  exact (mul_le_mul_of_nonneg_right hle hnn).trans hexact

end TightCorner
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
