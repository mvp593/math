/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import Submission.PublicKnausgard.Part51d
section Src_Distinct67_WPD_LongDev_LargeCond
noncomputable section
open Filter Complex
open scoped BigOperators ArithmeticFunction Real
namespace Distinct67.WPD
open LowBand BHB BHB.Red BHB.Arith
namespace LongDev
theorem lcu_gen {θ' : ℝ} (hθ0 : 0 < θ') (hθ1 : θ' < 1 / 2) {H : ℝ → ℝ} (hH : Adm H) {θ₁ h : ℝ}
    (hcut : θ' + 5 * eps θ' ≤ θ₁) (hh : h ≤ 1 - 3 * eps θ') :
    ∃ (C : ℝ) (c : ℕ), 0 < C ∧ ∀ᶠ T in atTop, ∀ (v : ℕ → ℝ) (M : ℝ), 0 ≤ M → v 0 = 0 →
      (∀ n, |v n| ≤ M) → SuppGt (T ^ θ₁) v → SuppLe (T ^ h) v →
      LCU θ' H T (dconv v BHB.MT.kap2) (C * M * Real.log T ^ c) := by
  obtain ⟨C, T₀, c, hC, hband⟩ := D9.large_conductor_band_V hθ0 hθ1 H hH 2
  refine ⟨8 * C, c + 2, by positivity, ?_⟩
  filter_upwards [eventually_ge_atTop T₀, eventually_ge_atTop (Real.exp 1)] with T hT₀ he
  intro v M hM hv0 hvb hlowv hupv
  have hTpos : 0 < T := (Real.exp_pos 1).trans_le he
  have hL : 1 ≤ Real.log T := by
    rw [← Real.log_exp 1]; exact Real.log_le_log (Real.exp_pos 1) he
  have hT1 : 1 ≤ T := (Real.log_nonneg_iff hTpos).mp (by linarith)
  have hX0 : X0 θ' T ≤ A0 θ' T * T ^ θ₁ := by
    unfold X0 A0
    rw [← Real.rpow_add hTpos]
    exact Real.rpow_le_rpow_of_exponent_le hT1 (by linarith)
  have hupA : SuppLe (A0 θ' T) v := D9.LargeCondAux.suppLe_mono hupv
    (Real.rpow_le_rpow_of_exponent_le hT1 hh)
  intro g r Q hg hr hQ hcap
  have hgn : g ≤ g * r * Q := (Nat.le_mul_of_pos_right g hr).trans (Nat.le_mul_of_pos_right (g*r) hQ)
  have hgT : (g:ℝ) ≤ T := (show (g:ℝ) ≤ (g*r*Q:ℕ) by exact_mod_cast hgn).trans
      (hcap.trans ((Real.rpow_le_rpow_of_exponent_le hT1 (hθ1.le.trans (by norm_num))).trans_eq
        (Real.rpow_one T)))
  have hg1 : (1:ℝ) ≤ g := by exact_mod_cast hg
  have hglog : Real.log g ≤ Real.log T := Real.log_le_log (by linarith) hgT
  let b : ℕ → ℕ → ℝ := fun g₁ =>
    dconv (rd v g₁ (r * (g / g₁))) (rd BHB.MT.kap2 (g / g₁) r)
  let K : ℕ → ℝ := fun g₁ => C * M * (1 + Real.log (g / g₁ : ℕ)) ^ 2 * Real.log T ^ c
  have hdiv : ∀ g₁ ∈ g.divisors, 1 ≤ g₁ ∧ 1 ≤ g / g₁ ∧ g₁ ≤ g ∧ g / g₁ ≤ g := by
    intro g₁ hg₁
    have h1 := Nat.pos_of_mem_divisors hg₁
    exact ⟨h1, Nat.div_pos (Nat.divisor_le hg₁) h1, Nat.divisor_le hg₁, Nat.div_le_self _ _⟩
  have hdb : ∀ g₁ ∈ g.divisors, ∃ (s : ℕ) (B : ℝ), DB s B (b g₁) := by
    intro g₁ hg₁
    obtain ⟨_, h2, _, _⟩ := hdiv g₁ hg₁
    exact ⟨_, _, (D9.LargeCondAux.DB_rd_of_bdd hM hv0 hvb g₁
      (r * (g / g₁))).dconv (HighPrime.reduced_kap2_DB h2 r) hM (sq_nonneg _)⟩
  have hlcb : ∀ g₁ ∈ g.divisors, LCB θ' H T g (b g₁) (K g₁) := by
    intro g₁ hg₁
    obtain ⟨h1, h2, h3, _⟩ := hdiv g₁ hg₁
    have hg₁0 : (0:ℝ) < g₁ := by exact_mod_cast h1
    have hlow : SuppGt (T ^ θ₁ / g) (rd v g₁ (r * (g / g₁))) := by
      apply BHB.Arith.T2.suppGt_mono (hlowv.rd h1 _)
      exact div_le_div_of_nonneg_left (by positivity) hg₁0 (by exact_mod_cast h3)
    have hupp : SuppLe (A0 θ' T) (rd v g₁ (r * (g / g₁))) := by
      apply D9.LargeCondAux.suppLe_mono (hupA.rd h1 _)
      exact div_le_self (by unfold A0; positivity) (by exact_mod_cast h1)
    have := hband T hT₀ g (T ^ θ₁) M _ _ _ hg hM (sq_nonneg _) hX0
      (D9.LargeCondAux.DB_rd_of_bdd hM hv0 hvb g₁ _)
      (HighPrime.reduced_kap2_DB h2 r) hlow hupp
    simpa [K, b, mul_comm, mul_assoc, mul_left_comm] using this
  have hsum := LCB.sum hH hTpos g.divisors b K hdb hlcb
  have hrd : rd (dconv v BHB.MT.kap2) g r = fun m => ∑ g₁ ∈ g.divisors, b g₁ m :=
    rd_dconv v BHB.MT.kap2 hg r
  rw [hrd]
  have hKle : ∑ g₁ ∈ g.divisors, K g₁ ≤ wt g r * (8 * C * M * Real.log T ^ (c + 2)) := by
    have hterm : ∀ g₁ ∈ g.divisors, K g₁ ≤ 4 * C * M * Real.log T ^ (c + 2) := by
      intro g₁ hg₁
      obtain ⟨_, h2, _, h4⟩ := hdiv g₁ hg₁
      have hl0 := Real.log_natCast_nonneg (g / g₁)
      have hl : Real.log (g / g₁ : ℕ) ≤ Real.log T :=
        (Real.log_le_log (by exact_mod_cast h2) (by exact_mod_cast h4)).trans hglog
      have hsq : (1 + Real.log (g / g₁ : ℕ)) ^ 2 ≤ 4 * Real.log T ^ 2 := by nlinarith
      have hc0 : 0 ≤ Real.log T ^ c := pow_nonneg (by linarith) c
      calc K g₁ = C * M * (1 + Real.log (g / g₁ : ℕ)) ^ 2 * Real.log T ^ c := rfl
        _ ≤ C * M * (4 * Real.log T ^ 2) * Real.log T ^ c := by gcongr
        _ = 4 * C * M * Real.log T ^ (c + 2) := by rw [pow_add]; ring
    have hcard : (g.divisors.card : ℝ) ≤ wt g r := by
      rw [← dtau_two]
      have h1 : 1 ≤ dtau 2 g := one_le_dtau (by norm_num) (by omega)
      have h2 : 1 ≤ dtau 2 r := one_le_dtau (by norm_num) (by omega)
      unfold wt
      calc dtau 2 g = dtau 2 g ^ 1 * 1 := by ring
        _ ≤ dtau 2 g ^ 16 * dtau 2 r ^ 8 :=
          mul_le_mul (pow_le_pow_right₀ h1 (by norm_num)) (one_le_pow₀ h2) zero_le_one
            (by positivity)
    calc ∑ g₁ ∈ g.divisors, K g₁ ≤ ∑ _g₁ ∈ g.divisors, 4 * C * M * Real.log T ^ (c + 2) :=
          Finset.sum_le_sum hterm
      _ = (g.divisors.card : ℝ) * (4 * C * M * Real.log T ^ (c + 2)) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ wt g r * (4 * C * M * Real.log T ^ (c + 2)) :=
          mul_le_mul_of_nonneg_right hcard (by positivity)
      _ ≤ wt g r * (8 * C * M * Real.log T ^ (c + 2)) := by
          have hw : 0 ≤ wt g r := by unfold wt; positivity
          have : 4 * C * M * Real.log T ^ (c + 2) ≤ 8 * C * M * Real.log T ^ (c + 2) := by
            have : 0 ≤ C * M * Real.log T ^ (c + 2) := by positivity
            nlinarith
          exact mul_le_mul_of_nonneg_left this hw
  refine (hsum r Q hr hQ hcap).trans ?_
  have hnn : 0 ≤ (r:ℝ) * T * (Q + (Q:ℝ) ^ (3 / 2 : ℝ) * T ^ (-eps θ')) := by positivity
  calc (∑ g₁ ∈ g.divisors, K g₁) * (r * T * (Q + (Q:ℝ) ^ (3 / 2 : ℝ) * T ^ (-eps θ')))
      ≤ (wt g r * (8 * C * M * Real.log T ^ (c + 2))) *
          (r * T * (Q + (Q:ℝ) ^ (3 / 2 : ℝ) * T ^ (-eps θ'))) :=
        mul_le_mul_of_nonneg_right hKle hnn
    _ = 8 * C * M * Real.log T ^ (c + 2) * wt g r *
          (r * T * (Q + (Q:ℝ) ^ (3 / 2 : ℝ) * T ^ (-eps θ'))) := by ring
end LongDev
end Distinct67.WPD
end
end Src_Distinct67_WPD_LongDev_LargeCond
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
