/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import Quartic.SourceContactHeight

namespace Quartic

/-- The elementary logarithmic loss in the sharper contact estimate is
absorbed by `7 x^(1/3)`. This does not require any modularity input. -/
theorem sourceContact_log_sq_le_seven_rpow (x : ℝ) (hx : 1 ≤ x) :
    (1 + Real.log x) ^ 2 ≤ 7 * x ^ (1 / 3 : ℝ) := by
  have hxp : 0 < x := zero_lt_one.trans_le hx
  have hlog := Real.log_nonneg hx
  let a := (Real.log x - 5) / 6
  have ha : 1 + Real.log x ≤ 6 * Real.exp a := by
    have h := Real.add_one_le_exp a
    dsimp [a] at h ⊢
    linarith only [h]
  have hsq : (1 + Real.log x) ^ 2 ≤ (6 * Real.exp a) ^ 2 := by
    gcongr
  have he : 36 / 7 < Real.exp (5 / 3) := by
    have h := Real.sum_le_exp_of_nonneg (x := (5 / 3 : ℝ)) (by norm_num) 5
    norm_num [Finset.sum_range_succ, Nat.factorial] at h
    linarith only [h]
  have htwice : a + a = Real.log x * (1 / 3) - 5 / 3 := by dsimp [a]; ring
  have hconst : 36 * Real.exp (-(5 / 3 : ℝ)) ≤ 7 := by
    rw [Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _)]
    linarith only [he]
  calc
    _ ≤ (6 * Real.exp a) ^ 2 := hsq
    _ = (36 * Real.exp (-(5 / 3 : ℝ))) * x ^ (1 / 3 : ℝ) := by
      rw [mul_pow, pow_two (Real.exp a), ← Real.exp_add, htwice,
        sub_eq_add_neg, Real.exp_add, Real.rpow_def_of_pos hxp]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hconst (by positivity)

private theorem scale_contact_estimate (n : ℕ) (C M : ℝ) (hM : 1 ≤ M)
    (hC : C ≤ (2 : ℝ) ^ n) :
    C * M ^ 2 * (1 + Real.log M) ^ 2 ≤ (2 : ℝ) ^ (n + 3) * M ^ (7 / 3 : ℝ) := by
  have hp : 0 < M := zero_lt_one.trans_le hM
  have hC' : (max 0 C) * 7 ≤ (2 : ℝ) ^ (n + 3) := by
    have hmax : max 0 C ≤ (2 : ℝ) ^ n := max_le (by positivity) hC
    rw [pow_add]
    calc
      _ ≤ (2 : ℝ) ^ n * 7 := mul_le_mul_of_nonneg_right hmax (by norm_num)
      _ ≤ _ := mul_le_mul_of_nonneg_left (by norm_num) (by positivity)
  calc
    _ ≤ max 0 C * M ^ 2 * (1 + Real.log M) ^ 2 := by
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (le_max_right 0 C) (sq_nonneg M)) (sq_nonneg _)
    _ ≤ max 0 C * M ^ 2 * (7 * M ^ (1 / 3 : ℝ)) :=
      mul_le_mul_of_nonneg_left (sourceContact_log_sq_le_seven_rpow M hM) (by positivity)
    _ = (max 0 C * 7) * M ^ (7 / 3 : ℝ) := by
      rw [show (7 / 3 : ℝ) = 2 + 1 / 3 by norm_num, Real.rpow_add hp, Real.rpow_two]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hC' (by positivity)

/-- Only the quadratic-logarithmic estimate has to be supplied by the
height argument: it implies the `7/3` estimate at the source constant. -/
theorem sourceContactHeightPremise_of_quadratic
    (C : ℝ) (hC : C < sourceContactDyadic 221231)
    (hquad : ∀ q : ℚ, q ≠ 0 → q ≠ 1 → q ≠ 2401 → q ≠ -(343 : ℚ) / 32 →
      Height.logHeight₁ q ≤ C * (sourceContactOddRadical q : ℝ) ^ 2 *
        (1 + Real.log (sourceContactOddRadical q : ℝ)) ^ 2) :
    sourceContactHeightPremise := by
  unfold sourceContactHeightPremise
  refine ⟨C, hC, fun q h0 h1 h2401 h32 => ⟨?_, hquad q h0 h1 h2401 h32⟩⟩
  have hn : 1 ≤ sourceContactOddRadical q := sourceContactOddRadical_pos q
  have hr : (1 : ℝ) ≤ sourceContactOddRadical q := by exact_mod_cast hn
  have hscale (n : ℕ) (hnC : C < sourceContactDyadic n) :
      Height.logHeight₁ q ≤ sourceContactDyadic (n + 3) *
        (sourceContactOddRadical q : ℝ) ^ (7 / 3 : ℝ) := by
    rw [sourceContactDyadic_eq] at hnC ⊢
    exact (hquad q h0 h1 h2401 h32).trans (scale_contact_estimate n C _ hr hnC.le)
  exact hscale 221231 hC

/-- Transfer the conditional contact-height estimate to an external
integer majorant for the odd-contact radical. This is the exact bridge
needed when the source rows provide `radical^3 ∣ c` and hence a bound by
the scalar divisor parameter. -/
theorem sourceContactHeight_le_of_radical_le
    (hprem : sourceContactHeightPremise) (q : ℚ)
    (hq0 : q ≠ 0) (hq1 : q ≠ 1) (hq2401 : q ≠ 2401)
    (hqminus : q ≠ -(343 : ℚ) / 32) (M : ℕ)
    (hrad : sourceContactOddRadical q ≤ M) :
    Height.logHeight₁ q ≤ sourceContactDyadic 221234 * (M : ℝ)^(7/3 : ℝ) := by
  rcases hprem with ⟨C, hC, hbound⟩
  have hq := (hbound q hq0 hq1 hq2401 hqminus).1
  have hrad' : (sourceContactOddRadical q : ℝ) ≤ (M : ℝ) := by exact_mod_cast hrad
  have hpow : (sourceContactOddRadical q : ℝ)^(7/3 : ℝ) ≤
      (M : ℝ)^(7/3 : ℝ) := by
    exact Real.rpow_le_rpow (by positivity) hrad' (by norm_num)
  have hK : 0 ≤ sourceContactDyadic 221234 := by
    rw [sourceContactDyadic_eq]
    positivity
  exact hq.trans (mul_le_mul_of_nonneg_left hpow hK)

end Quartic
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
