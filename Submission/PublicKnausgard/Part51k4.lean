/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import Submission.PublicKnausgard.Part51k3
section Src_Distinct67_WPD_LongDev_SmallCond
noncomputable section
open Filter Complex
open scoped BigOperators ArithmeticFunction Real
namespace Distinct67.WPD
open LowBand BHB BHB.Red BHB.Arith
namespace LongDev
set_option maxHeartbeats 800000 in
theorem scu_hwm0_aux {θ' θ₁ h c : ℝ} {H : ℝ → ℝ} {M : ℝ} {a : ℝ → ℕ → ℝ}
    {T L S K : ℝ} {N Z : ℕ} {Wt : ℕ → ℝ → ℝ} {g r q : ℕ} {ψ : DirichletCharacter ℂ q} {B A : ℕ}
    (hT0 : 0 < T) (hS : 0 < S) (hS₂ : S ≤ T ^ 2) (hNT : (N : ℝ) ≤ T) (hThT : T ^ h ≤ T) (hThS : T ^ h ≤ S)
    (hM0 : 0 ≤ M) (hZc : T ^ c ≤ (Z : ℝ))
    (hW : ∀ (w : ℝ → ℝ) (Mw : ℝ), 0 ≤ Mw → (∀ t, 0 ≤ t → |w t| ≤ Mw) →
      eVariationOn w (Set.Ici 0) ≤ ENNReal.ofReal Mw →
      ∀ (g r Dm q : ℕ) (χ : DirichletCharacter ℂ q) (S : ℝ) (b₀ U : ℕ),
      1 ≤ g → (g:ℝ) ≤ T → 1 ≤ Dm → (Dm:ℝ) ≤ T ^ 3 → 0 < q → (q:ℝ) ≤ Real.log T ^ A → χ ≠ 1 →
      T ^ c ≤ (b₀ : ℝ) → (U : ℝ) ≤ S → (U : ℝ) ≤ T → 0 ≤ S → S ≤ T ^ 2 →
      Summable (SCU.blk H χ g r Dm w (Real.log T) S b₀ U) ∧
        ‖∑' j, SCU.blk H χ g r Dm w (Real.log T) S b₀ U j‖ ≤ K * Mw * S / Real.log T ^ ((B+1)+1))
    (hWt : ∀ m, 1 ≤ m → (∀ t, 0 ≤ t → |Wt m t| ≤ M) ∧
      eVariationOn (Wt m) (Set.Ici 0) ≤ ENNReal.ofReal M ∧
      ∀ p, p.Prime → ¬ p ∣ m → a T (p * m) = un T p * Wt m (un T p))
    (hLdef : L = Real.log T)
    (d Dm : ℕ) (hd1 : 1 ≤ d) (hDm1 : 1 ≤ Dm) (hdT' : (d:ℝ) ≤ T) (hDmT : (Dm:ℝ) ≤ T)
    (hgd : 1 ≤ g / d) (hgdT : ((g / d : ℕ) : ℝ) ≤ T) (hq : 0 < q)
    (hqA : (q:ℝ) ≤ Real.log T ^ A) (hχ : ψ ≠ 1) :
    ∀ m₀ ∈ Finset.Icc 1 N, Summable (SCU.blk H ψ (g / d) r (d * m₀ * Dm) (Wt (d * m₀)) L (S / m₀)
          (SCU.lo T θ₁ d Z m₀) (SCU.hi T h d m₀)) ∧
        ‖∑' j, SCU.blk H ψ (g / d) r (d * m₀ * Dm) (Wt (d * m₀)) L (S / m₀)
          (SCU.lo T θ₁ d Z m₀) (SCU.hi T h d m₀) j‖ ≤ K * M * (S / m₀) / L ^ (B + 1 + 1) := by
  subst hLdef
  intro m₀ hm₀
  obtain ⟨hm₀1, hm₀N⟩ := Finset.mem_Icc.mp hm₀
  have hm₀0 : (0:ℝ) < m₀ := by exact_mod_cast hm₀1
  have hm₀1' : (1:ℝ) ≤ m₀ := by exact_mod_cast hm₀1
  have hm₀T : (m₀:ℝ) ≤ T := (show (m₀:ℝ) ≤ N by exact_mod_cast hm₀N).trans hNT
  have hdm1 : 1 ≤ d * m₀ := Nat.mul_pos hd1 hm₀1
  obtain ⟨hWb, hWv, -⟩ := hWt (d * m₀) hdm1
  have hdm0 : (0:ℝ) < ((d * m₀ : ℕ) : ℝ) := by exact_mod_cast hdm1
  have hmask1 : 1 ≤ d * m₀ * Dm := Nat.mul_pos hdm1 hDm1
  have hmaskT : ((d * m₀ * Dm : ℕ) : ℝ) ≤ T ^ 3 := by
    push_cast
    have := mul_le_mul (mul_le_mul hdT' hm₀T (by positivity) hT0.le) hDmT (by positivity) (by positivity)
    nlinarith
  have hlo : T ^ c ≤ ((SCU.lo T θ₁ d Z m₀ : ℕ) : ℝ) :=
    hZc.trans (by exact_mod_cast le_max_left _ _)
  have hhi0 : ((SCU.hi T h d m₀ : ℕ) : ℝ) ≤ T ^ h / ((d * m₀ : ℕ) : ℝ) :=
    Nat.floor_le (div_nonneg (Real.rpow_nonneg hT0.le _) hdm0.le)
  have hhiS : ((SCU.hi T h d m₀ : ℕ) : ℝ) ≤ S / m₀ := by
    refine hhi0.trans ?_
    rw [div_le_div_iff₀ hdm0 hm₀0]
    have : (m₀:ℝ) ≤ ((d * m₀ : ℕ) : ℝ) := by exact_mod_cast Nat.le_mul_of_pos_left m₀ hd1
    nlinarith [Real.rpow_nonneg hT0.le h]
  have hhiT : ((SCU.hi T h d m₀ : ℕ) : ℝ) ≤ T := by
    refine hhi0.trans ((div_le_self (Real.rpow_nonneg hT0.le _) ?_).trans hThT)
    exact_mod_cast hdm1
  have hSm : S / m₀ ≤ T ^ 2 := (div_le_self hS.le hm₀1').trans hS₂
  exact hW (Wt (d * m₀)) M hM0 hWb hWv (g / d) r (d * m₀ * Dm) q ψ (S / m₀)
    (SCU.lo T θ₁ d Z m₀) (SCU.hi T h d m₀) hgd hgdT hmask1 hmaskT (by omega) hqA hχ hlo
    hhiS hhiT (by positivity) hSm
end LongDev
end Distinct67.WPD
end
end Src_Distinct67_WPD_LongDev_SmallCond
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
