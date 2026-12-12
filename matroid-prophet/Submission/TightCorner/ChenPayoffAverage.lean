/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import Submission.TightCorner.Parameters
import Submission.OAI.Probability.MatroidProphet.WeightedPayoff
import Mathlib.Tactic.LinearCombination

/-! The trimmed candidate mass pays all three loss terms. Since the
resulting coefficient is positive, only a lower bound on candidate mass
is needed. -/

namespace TightCorner
open OAI.MatroidProphet

theorem chen_main_payoff_average {α : Type*} [DecidableEq α] (V : Finset α)
    (massY massU payoff : Finset α → ℝ) (W m : ℝ)
    (hY : (1-33/4000) * bitsExpectation (fun _ => (h : ℝ)) V massU ≤
      bitsExpectation (fun _ => (h : ℝ)) V massY)
    (hU : (1 - (h : ℝ)) * W ≤ bitsExpectation (fun _ => (h : ℝ)) V massU)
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
  have hγ : 0 ≤ (gamma : ℝ) := by exact_mod_cast gamma_pos.le
  have hs : (slack B : ℝ) = (1 - (h : ℝ)) * ((gamma : ℝ) * (1-33/4000) - (loss B : ℝ)) := by
    unfold slack; push_cast; rfl
  have hp : 0 ≤ (gamma : ℝ) * (1-33/4000) - (loss B : ℝ) := by
    have hh : 0 < (slack B : ℝ) := by exact_mod_cast slack_B_pos
    rw [hs] at hh
    exact (pos_of_mul_pos_right hh (by norm_num [h])).le
  have he := bitsExpectation_mono q (fun _ => by norm_num [q, h])
    (fun _ => by norm_num [q, h]) V hpay
  change E (fun H => τ * (β * ((gamma : ℝ) * massY H - (loss B : ℝ) * massU H) -
    ((gamma : ℝ) * kappa + a0) * m)) ≤ E payoff at he
  dsimp only [E] at he
  simp only [bitsExpectation_mul_const, bitsExpectation_sub, bitsExpectation_const] at he
  rw [hs]
  change β * (boost : ℝ) * _ / (K : ℝ) * W - (boost : ℝ) * _ / (K : ℝ) * m ≤ E payoff
  have hu := mul_le_mul_of_nonneg_left hU hp
  have hy := mul_le_mul_of_nonneg_left hY hγ
  unfold q at he
  simp only [τ, div_eq_mul_inv] at he hu hy ⊢
  linear_combination he + τ * β * hu + τ * β * hy

end TightCorner
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
