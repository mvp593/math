/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveWalshLiveRationalCheck

namespace AdaptiveTape

/-- The absolute row sum of the lift back to any shift is at most `2^k`.
The exponent uses the existing check-count criterion, not a bound on a
newly enlarged bank. -/
theorem walshRepairLift_weight_le (k : ℕ) (hx : 4076863488 ≤ Nat.clog 2 (2+k))
    (j : Fin (walshShiftCount k)) :
    (∑ i : Fin (walshRepairChecks k), (j.val : ℚ)^i.val) ≤ (2:ℚ)^k := by
  let s := walshRepairChecks k
  let b := 6 * walshShiftDegree k ^ 2
  have hc : b*s+2+b ≤ k := criterion_of_log_two k hx
  have hw : (walshShiftCount k : ℚ) = 2^b := by rw [shiftCount_eq_two_pow, Nat.cast_pow, Nat.cast_ofNat]
  have hs : (s : ℚ) ≤ (2:ℚ)^b := by
    rw [← hw]
    exact_mod_cast repairChecks_le_shiftCount k
  have hj : (j.val : ℚ) ≤ (2:ℚ)^b := by rw [← hw]; exact_mod_cast j.isLt.le
  calc
    _ ≤ ∑ _ : Fin s, (2:ℚ)^(b*s) := by
      apply Finset.sum_le_sum
      intro i _
      calc
        _ ≤ ((2:ℚ)^b)^i.val := pow_le_pow_left₀ (by positivity) hj _
        _ = (2:ℚ)^(b*i.val) := (pow_mul _ _ _).symm
        _ ≤ _ := pow_le_pow_right₀ (by norm_num) (Nat.mul_le_mul_left b i.isLt.le)
    _ = (s:ℚ) * (2:ℚ)^(b*s) := by simp [nsmul_eq_mul]
    _ ≤ (2:ℚ)^b * (2:ℚ)^(b*s) := mul_le_mul_of_nonneg_right hs (by positivity)
    _ ≤ _ := by rw [← pow_add]; exact pow_le_pow_right₀ (by norm_num) (by omega)

/-- Lifting a repair vector from degree space to an original shift loses at
most one width exponent of the solver's certified output accuracy. -/
theorem walshRepairLift_error (k : ℕ) (hx : 4076863488 ≤ Nat.clog 2 (2+k))
    (j : Fin (walshShiftCount k)) (u v : Fin (walshRepairChecks k) → ℚ)
    (h : ∀ i, |u i - v i| ≤ 1 / (2:ℚ)^(58*k)) :
    |(∑ i, (j.val : ℚ)^i.val * u i) - (∑ i, (j.val : ℚ)^i.val * v i)| ≤
      1 / (2:ℚ)^(57*k) := by
  rw [← Finset.sum_sub_distrib]
  calc
    _ ≤ ∑ i : Fin (walshRepairChecks k), |(j.val : ℚ)^i.val * u i - (j.val : ℚ)^i.val * v i| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i : Fin (walshRepairChecks k), (j.val : ℚ)^i.val * (1 / (2:ℚ)^(58*k)) := by
      apply Finset.sum_le_sum
      intro i _
      have h0 : 0 ≤ (j.val : ℚ)^i.val := by positivity
      rw [← mul_sub, abs_mul, abs_of_nonneg h0]
      exact mul_le_mul_of_nonneg_left (h i) h0
    _ = (∑ i : Fin (walshRepairChecks k), (j.val : ℚ)^i.val) * (1 / (2:ℚ)^(58*k)) :=
      (Finset.sum_mul _ _ _).symm
    _ ≤ (2:ℚ)^k * (1 / (2:ℚ)^(58*k)) :=
      mul_le_mul_of_nonneg_right (walshRepairLift_weight_le k hx j) (by positivity)
    _ = _ := by rw [show 58*k = k + 57*k by omega, pow_add]; field_simp

/-- Combining both lifted corrections with the actual generated predictor
retains a `2^(-55k)` spectral margin before downstream rounding. -/
theorem walshRepairSpectral_error (k : ℕ) (hx : 4076863488 ≤ Nat.clog 2 (2+k))
    (sign : Fin (walshQueryCount k) → ZMod 2) (j : Fin (walshShiftCount k))
    (u₁ u₂ v₁ v₂ : Fin (walshRepairChecks k) → ℚ)
    (h₁ : ∀ i, |u₁ i - v₁ i| ≤ 1 / (2:ℚ)^(58*k))
    (h₂ : ∀ i, |u₂ i - v₂ i| ≤ 1 / (2:ℚ)^(58*k)) :
    let p := generatedWalshRepairPredictorValue k sign j
    let lift (u : Fin (walshRepairChecks k) → ℚ) := ∑ i, (j.val : ℚ)^i.val * u i
    |(-p * lift u₁ + lift u₂) - (-p * lift v₁ + lift v₂)| ≤ 1 / (2:ℚ)^(55*k) := by
  intro p lift
  have hp : |p| ≤ (2:ℚ)^k := generatedPredictor_abs_le_pow_k sign
    (walshPredictorBits_le_of_clog k (by omega)) j
  have l₁ : |lift u₁ - lift v₁| ≤ 1 / (2:ℚ)^(57*k) := walshRepairLift_error k hx j u₁ v₁ h₁
  have l₂ : |lift u₂ - lift v₂| ≤ 1 / (2:ℚ)^(57*k) := walshRepairLift_error k hx j u₂ v₂ h₂
  have hk : 1 ≤ k := by have := criterion_of_log_two k hx; omega
  rw [show (-p * lift u₁ + lift u₂) - (-p * lift v₁ + lift v₂) =
    (-p) * (lift u₁ - lift v₁) + (lift u₂ - lift v₂) by ring]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_neg]
  calc
    _ ≤ (2:ℚ)^k * (1 / (2:ℚ)^(57*k)) + 1 / (2:ℚ)^(57*k) :=
      add_le_add (mul_le_mul hp l₁ (abs_nonneg _) (by positivity)) l₂
    _ = ((2:ℚ)^k + 1) / (2:ℚ)^(57*k) := by ring
    _ ≤ (2:ℚ)^(2*k) / (2:ℚ)^(57*k) := by
      apply div_le_div_of_nonneg_right _ (by positivity)
      calc
        _ ≤ (2:ℚ)^(k+1) := by
          have hh : (1:ℚ) ≤ 2^k := one_le_pow₀ (by norm_num)
          rw [pow_succ]
          linarith
        _ ≤ _ := pow_le_pow_right₀ (by norm_num) (by omega)
    _ = _ := by rw [show 57*k = 2*k + 55*k by omega, pow_add]; field_simp

#print axioms walshRepairSpectral_error
#print axioms walshRepairLift_weight_le
#print axioms walshRepairLift_error
end AdaptiveTape
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
