/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveWalshBankMajor
import AdaptiveWalshFenceBound
import AdaptiveWalshFilmRequestCount

namespace AdaptiveTape.SharedExecution.VisitSplice.Root.BankAgenda.Scale
open Filter
open private numeratorCoeff from AdaptiveWalshScheduledDescriptorFilm
noncomputable section
set_option maxHeartbeats 350000

theorem coeff_reserve : ∀ᶠ k : ℕ in atTop, ∀ n, ‖(numeratorCoeff k n : ℂ)‖ ≤ reserve k := by
  filter_upwards [FenceBound.walshNumeratorCoeffBound_le_eventual] with k hk n
  exact (numeratorCoeff_norm_le_walshBound n).trans (hk.1.trans
    (into_reserve (factor (n := 4) (m := 6) (by decide)) (by decide)))

private theorem nonneg {Q B x : ℝ} (hq : 0 ≤ Q) (hb : 0 ≤ B) (hx : 0 ≤ x) (ds : List ℕ) :
    0 ≤ scheduledHornerBudget Q B ds x := by
  induction ds generalizing x with
  | nil => exact hx
  | cons d ds ih => exact ih (add_nonneg (mul_nonneg hq hx) hb)

theorem horner {k : ℕ} {R z B x : ℝ} (u : Major k R z x 1 0) (b : Major k R z B 3 9) :
    Major k R z (scheduledHornerBudget (walshQueryCount k) B
      (scheduledDescending (walshWindowDegree k)) x) 3 12 := by
  have hq : (2:ℝ) ≤ walshQueryCount k := by
    exact_mod_cast (show 2 ≤ walshQueryCount k by
      unfold walshQueryCount; have := Nat.one_le_two_pow (n := walshQueryExponent k); omega)
  have a := u.plus b.twice
  have c := a.batch (by positivity) (horner_reserve k)
  apply c.smaller (nonneg (by positivity) b.nn u.nn _)
  refine (scheduledHornerBudget_le _ _ _ hq b.nn _).trans ?_
  rw [scheduledDescending_length,mul_comm]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity)
    (le_add_of_nonneg_right (by norm_num)) _) a.nn

#print axioms coeff_reserve
#print axioms horner
end
end AdaptiveTape.SharedExecution.VisitSplice.Root.BankAgenda.Scale
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
