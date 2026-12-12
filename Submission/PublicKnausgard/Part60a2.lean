/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import Submission.PublicKnausgard.Part60a1
attribute [-instance] Classical.propDecidable Classical.decEq
section Src_Distinct67_WPF_MomAS4
open MeasureTheory
noncomputable section
namespace Distinct67.WPF.MA
open Distinct67 Distinct67.WPF.Raw
theorem bm2 {n : ℕ} {τ₁ τ₂ : ℝ → ℝ} (h₁ : BM τ₁) (h₂ : BM τ₂) (a b : Fin n) :
    Measurable (fun u : Fin n → ℝ => τ₁ (u a) * τ₂ (u b)) ∧ ∃ C, ∀ u : Fin n → ℝ, |τ₁ (u a) * τ₂ (u b)| ≤ C := by
  obtain ⟨m₁, C₁, hC₁⟩ := h₁
  obtain ⟨m₂, C₂, hC₂⟩ := h₂
  refine ⟨(m₁.comp (measurable_pi_apply a)).mul (m₂.comp (measurable_pi_apply b)), C₁ * C₂, fun u => ?_⟩
  rw [abs_mul]
  exact mul_le_mul (hC₁ _) (hC₂ _) (abs_nonneg _) ((abs_nonneg _).trans (hC₁ 0))
theorem pairing_22 {A : Kern} (hA : A.Regular) (hc : Conc A 2) (τ₁ τ₂ : ℝ → ℝ) (h₁ : BM τ₁) (h₂ : BM τ₂) :
    pairing A (jprod [τ₁, τ₂]) =
      ∫ u in Set.Ici (0 : Fin 2 → ℝ), (∏ i, u i) * (A.f 2 u * (τ₁ (u 0) * τ₂ (u 1))) := by
  rw [pairing_conc_eq hc (concJprod [τ₁, τ₂])]
  simp_rw [jprod2_f]
  have hG := bm2 h₁ h₂ (0 : Fin 2) 1
  have key := sym_sum (ι := Equiv.Perm (Fin 2)) (fun π => π) (fun u => (∏ i, u i) * A.f 2 u)
    (fun u => τ₁ (u 0) * τ₂ (u 1))
    (fun π u => by
      simp only
      rw [show (fun i => u (π i)) = u ∘ π from rfl, hA.symm 2 π u]
      congr 1
      exact Equiv.prod_comp π u)
    (fun π => by
      have := integrableOn_prod_mul' (hA.reg 2) (hG.1.comp (Measurable.of_eval
        fun i => measurable_pi_apply (π i))) (fun u => hG.2.choose_spec fun i => u (π i))
      simpa [Fin.prod_univ_two, mul_assoc] using this)
  simp only [mul_assoc] at key ⊢
  rw [key, Fintype.card_perm, Fintype.card_fin]
  simp
theorem pairing_21 {A : Kern} (hc : Conc A 2) (τ : ℝ → ℝ) :
    pairing A (jprod [τ]) = -∫ w in Set.Ici (0 : Fin 2 → ℝ), (∏ i, w i) * (A.f 2 w * τ (w 0)) := by
  rw [pairing_conc_succ (a := 1) hc (concJprod [τ])]
  simp only [jprod1_f, Nat.factorial_one, Nat.cast_one, inv_one, one_mul]
  rfl
end Distinct67.WPF.MA
end
end Src_Distinct67_WPF_MomAS4
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
