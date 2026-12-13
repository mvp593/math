/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveWalshVisitRootClamped
import AdaptiveSharperLedger

namespace AdaptiveTape.SharedExecution.VisitSplice.Root

open Filter
open WalshGeneratedPhysical

/-- Level bound: if `(A k) ^ j ≤ k + 1` (with `2 ≤ A k`), then eventually
`(j : ℝ) + 1 ≤ Real.exp (adaptiveSharpTargetPenalty (log (2 + k)))`.

Proof: put `x = log (2 + k)`.  Taking logs in `2 ^ j ≤ (A k) ^ j ≤ k + 1`
gives `j * log 2 ≤ x`, and since `log 2 ≥ 3 / 5` this yields `j + 1 ≤ 2 * x`
for `x ≥ 3`.  Also `penalty x = x ^ (5/6) * log (2 + x) ^ (1/3) ≥ x ^ (5/6)`
once `log (2 + x) ≥ 1`, so `exp (penalty x) ≥ penalty x ^ 2 / 2 ≥ x ^ (5/3) / 2 ≥ 2 * x`
once `x ≥ 8` (using `x ^ (2/3) ≥ 4`). -/
theorem level_le_exp_adaptiveSharpTargetPenalty_eventually :
    ∀ᶠ k : ℕ in atTop, ∀ j : ℕ, (A k) ^ j ≤ k + 1 →
      (j : ℝ) + 1 ≤ Real.exp (adaptiveSharpTargetPenalty (Real.log (2 + (k : ℝ)))) := by
  have hxtend : Tendsto (fun k : ℕ => Real.log (2 + (k : ℝ))) atTop atTop :=
    Real.tendsto_log_atTop.comp
      (tendsto_atTop_add_const_left atTop (2 : ℝ) tendsto_natCast_atTop_atTop)
  filter_upwards [hxtend.eventually_ge_atTop (8 : ℝ)] with k hk j hj
  set x : ℝ := Real.log (2 + (k : ℝ)) with hx_def
  have hx0 : 0 < x := by linarith
  have hA : 2 ≤ A k := AdaptiveTape.SharedExecution.VisitSplice.A_ge_two k
  have hk0 : (0 : ℝ) ≤ (k : ℝ) := by exact_mod_cast Nat.zero_le k
  -- Step 1: `j + 1 ≤ 2 * x`.
  have h2j : (2 : ℝ) ^ j ≤ (k : ℝ) + 1 := by
    have h1 : (2 : ℝ) ^ j ≤ ((A k : ℕ) : ℝ) ^ j := by
      apply pow_le_pow_left₀ (by norm_num)
      exact_mod_cast hA
    have h2 : ((A k : ℕ) : ℝ) ^ j ≤ (k : ℝ) + 1 := by
      have := hj
      exact_mod_cast this
    exact le_trans h1 h2
  have hlogj : (j : ℝ) * Real.log 2 ≤ x := by
    have hpos : (0 : ℝ) < (2 : ℝ) ^ j := by positivity
    have hle : Real.log ((2 : ℝ) ^ j) ≤ Real.log ((k : ℝ) + 1) :=
      Real.log_le_log hpos h2j
    rw [Real.log_pow] at hle
    have hle2 : Real.log ((k : ℝ) + 1) ≤ x := by
      rw [hx_def]
      apply Real.log_le_log (by linarith)
      have : ((k : ℝ) + 1) ≤ 2 + (k : ℝ) := by ring_nf; norm_num
      linarith
    push_cast at hle
    linarith
  have hlog2 : (3 / 5 : ℝ) ≤ Real.log 2 := by
    have h := Real.log_two_gt_d9
    norm_num at h ⊢
    linarith
  have hjx : (j : ℝ) + 1 ≤ 2 * x := by
    have h35 : (3 / 5 : ℝ) * (j : ℝ) ≤ x := by
      calc (3 / 5 : ℝ) * (j : ℝ) ≤ Real.log 2 * (j : ℝ) := by
            apply mul_le_mul_of_nonneg_right hlog2 (by exact_mod_cast Nat.zero_le j)
        _ = (j : ℝ) * Real.log 2 := by ring
        _ ≤ x := hlogj
    linarith
  -- Step 2: `2 * x ≤ penalty x ^ 2 / 2 ≤ exp (penalty x)`.
  have hL : (1 : ℝ) ≤ Real.log (2 + x) := by
    have h1 : Real.log 10 ≤ Real.log (2 + x) :=
      Real.log_le_log (by norm_num) (by linarith)
    have h2 : (1 : ℝ) ≤ Real.log 10 := by
      rw [Real.le_log_iff_exp_le (by norm_num : (0 : ℝ) < 10)]
      have := Real.exp_one_lt_d9
      linarith
    linarith
  have hL0 : 0 ≤ Real.log (2 + x) := by linarith
  set pen : ℝ := adaptiveSharpTargetPenalty x with hpen_def
  have hpen_nonneg : 0 ≤ pen := by
    rw [hpen_def]
    unfold adaptiveSharpTargetPenalty
    exact mul_nonneg (Real.rpow_nonneg hx0.le _) (Real.rpow_nonneg hL0 _)
  have hpen_ge : x ^ (5 / 6 : ℝ) ≤ pen := by
    have hfac : (1 : ℝ) ≤ Real.log (2 + x) ^ (1 / 3 : ℝ) :=
      Real.one_le_rpow hL (by norm_num)
    rw [hpen_def]
    unfold adaptiveSharpTargetPenalty
    exact le_mul_of_one_le_right (Real.rpow_nonneg hx0.le _) hfac
  have hpen2 : x ^ (5 / 3 : ℝ) ≤ pen ^ 2 := by
    have hsq : (x ^ (5 / 6 : ℝ)) ^ 2 = x ^ (5 / 3 : ℝ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hx0.le]
      norm_num
    rw [← hsq]
    exact pow_le_pow_left₀ (Real.rpow_nonneg hx0.le _) hpen_ge 2
  have hx23 : (4 : ℝ) ≤ x ^ (2 / 3 : ℝ) := by
    have h13 : (2 : ℝ) ≤ x ^ (1 / 3 : ℝ) := by
      have he : (1 / 3 : ℝ) = (3 : ℝ)⁻¹ := by norm_num
      rw [he, Real.le_rpow_inv_iff_of_pos (by norm_num) hx0.le (by norm_num)]
      norm_num
      linarith [hk]
    have hsq : (x ^ (1 / 3 : ℝ)) ^ 2 = x ^ (2 / 3 : ℝ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hx0.le]
      norm_num
    rw [← hsq]
    calc (4 : ℝ) = (2 : ℝ) ^ 2 := by norm_num
      _ ≤ (x ^ (1 / 3 : ℝ)) ^ 2 :=
          pow_le_pow_left₀ (by norm_num) h13 2
  have h4x : 4 * x ≤ x ^ (5 / 3 : ℝ) := by
    have hdecomp : x ^ (5 / 3 : ℝ) = x * x ^ (2 / 3 : ℝ) := by
      have he : (5 / 3 : ℝ) = 1 + 2 / 3 := by norm_num
      rw [he, Real.rpow_add hx0, Real.rpow_one]
    rw [hdecomp]
    calc 4 * x = x * 4 := by ring
      _ ≤ x * x ^ (2 / 3 : ℝ) :=
          mul_le_mul_of_nonneg_left hx23 hx0.le
  have hexp : pen ^ 2 / 2 ≤ Real.exp pen := by
    have h := Real.pow_div_factorial_le_exp (x := pen) hpen_nonneg 2
    have h2fact : (((Nat.factorial 2) : ℕ) : ℝ) = 2 := by norm_num
    rw [h2fact] at h
    linarith [h]
  linarith [hjx, hpen2, h4x, hexp]

#print axioms level_le_exp_adaptiveSharpTargetPenalty_eventually

end AdaptiveTape.SharedExecution.VisitSplice.Root
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
