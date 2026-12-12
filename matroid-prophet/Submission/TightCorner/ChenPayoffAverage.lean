/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import Submission.TightCorner.Parameters
import Submission.OAI.Probability.MatroidProphet.WeightedPayoff
import Mathlib.Tactic.LinearCombination

/-! Average the H-conditional weighted rank estimate. At this step the only
uses of H are the mass identity for the retained optimum and the mass upper
bound on all candidates (Chen (6)); neither depends on a chosen arrival order. -/

namespace TightCorner
open OAI.MatroidProphet

theorem chen_main_payoff_average {α : Type*} [DecidableEq α] (V : Finset α)
    (massY massU payoff : Finset α → ℝ) (W m : ℝ)
    (hY : bitsExpectation (fun _ => (h : ℝ)) V massY = (1 - (h : ℝ)) * W)
    (hU : bitsExpectation (fun _ => (h : ℝ)) V massU ≤ (1 - (h : ℝ)) / (h : ℝ) * W)
    (hpay : ∀ H ⊆ V,
      (boost : ℝ) / (K : ℝ) *
        ((((B : ℝ) - 1) / B) * ((gamma : ℝ) * massY H - (loss B : ℝ) * massU H) -
          ((gamma : ℝ) * (kappa : ℝ) + (a0 : ℝ)) * m) ≤ payoff H) :
    (((B : ℝ) - 1) / B) * (boost : ℝ) * (slack B : ℝ) / (K : ℝ) * W -
      (boost : ℝ) * ((gamma : ℝ) * (kappa : ℝ) + (a0 : ℝ)) / (K : ℝ) * m ≤
      bitsExpectation (fun _ => (h : ℝ)) V payoff := by
  let β := ((B : ℝ) - 1) / B
  let τ := (boost : ℝ) / (K : ℝ)
  let q : α → ℝ := fun _ => (h : ℝ)
  let E := fun f => bitsExpectation q V f
  have hB : 1 < (B : ℝ) := by exact_mod_cast ((by norm_num : (1 : ℚ) < 139).trans base_gt)
  have hβ : 0 ≤ β := div_nonneg (sub_pos.mpr hB).le (zero_lt_one.trans hB).le
  have hτ : 0 ≤ τ := by dsimp [τ]; norm_num [boost, K, kappa, nu]
  have hL : 0 ≤ (loss B : ℝ) := by
    have h₁ : 0 ≤ (epsilon : ℝ) + (K : ℝ) * (1 - (rho : ℝ)) * tau / 4 := by norm_num [epsilon, alpha, cub, mu, rho, kappa, u, d, K, nu, boost, tau, t]
    have h₂ : 0 ≤ (K : ℝ) / (boost : ℝ) * ((boost : ℝ) / 4 * ((1 - (rho : ℝ)) * (tau : ℝ)) + ((boost : ℝ) + 1/20) * (rho : ℝ) / (kappa : ℝ)) := by norm_num [K, kappa, nu, rho, boost, tau, t]
    have hden := (sub_pos.mpr hB).le
    simpa [loss] using add_nonneg h₁ (div_nonneg h₂ hden)
  have he := bitsExpectation_mono q (fun _ => by norm_num [q, h])
    (fun _ => by norm_num [q, h]) V hpay
  change E (fun H => τ * (β * ((gamma : ℝ) * massY H - (loss B : ℝ) * massU H) -
    ((gamma : ℝ) * kappa + a0) * m)) ≤ E payoff at he
  dsimp only [E] at he
  simp only [bitsExpectation_mul_const, bitsExpectation_sub, bitsExpectation_const, q, hY] at he
  change E massU ≤ (1 - (h : ℝ)) / (h : ℝ) * W at hU
  have hu := mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hU hL) hβ) hτ
  have hs : (slack B : ℝ) = (1 - (h : ℝ)) * ((gamma : ℝ) - (loss B : ℝ) / (h : ℝ)) := by
    simp [slack]
  rw [hs]
  change β * (boost : ℝ) * _ / (K : ℝ) * W - (boost : ℝ) * _ / (K : ℝ) * m ≤ E payoff
  change τ * (β * ((gamma : ℝ) * ((1 - (h : ℝ)) * W) - (loss B : ℝ) * E massU) -
    ((gamma : ℝ) * kappa + a0) * m) ≤ E payoff at he
  simp only [τ, div_eq_mul_inv] at he hu ⊢
  linear_combination he + hu

end TightCorner
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
