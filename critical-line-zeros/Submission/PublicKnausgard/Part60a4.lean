/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import Submission.PublicKnausgard.Part60a3
attribute [-instance] Classical.propDecidable Classical.decEq
section Src_Distinct67_WPF_MomAS4
open MeasureTheory
noncomputable section
namespace Distinct67.WPF.MA
open Distinct67 Distinct67.WPF.Raw
theorem pairing_33 {A : Kern} (hA : A.Regular) (hc : Conc A 3) (τ₁ τ₂ τ₃ : ℝ → ℝ)
    (h₁ : BM τ₁) (h₂ : BM τ₂) (h₃ : BM τ₃) :
    pairing A (jprod [τ₁, τ₂, τ₃]) =
      ∫ u in Set.Ici (0 : Fin 3 → ℝ), (∏ i, u i) * (A.f 3 u * (τ₁ (u 0) * τ₂ (u 1) * τ₃ (u 2))) := by
  rw [pairing_conc_eq hc (concJprod [τ₁, τ₂, τ₃])]
  simp_rw [jprod3_f]
  have hG := bm3 h₁ h₂ h₃ (0 : Fin 3) 1 2
  have key := sym_sum (ι := Equiv.Perm (Fin 3)) (fun π => π) (fun u => (∏ i, u i) * A.f 3 u)
    (fun u => τ₁ (u 0) * τ₂ (u 1) * τ₃ (u 2))
    (fun π u => by
      simp only
      rw [show (fun i => u (π i)) = u ∘ π from rfl, hA.symm 3 π u]
      congr 1
      exact Equiv.prod_comp π u)
    (fun π => by
      have := integrableOn_prod_mul' (hA.reg 3) (hG.1.comp (measurable_pi_iff.mpr
        fun i => measurable_pi_apply (π i))) (fun u => hG.2.choose_spec fun i => u (π i))
      simpa [mul_assoc] using this)
  simp only [mul_assoc] at key ⊢
  rw [key, Fintype.card_perm, Fintype.card_fin]
  rw [← mul_assoc, inv_mul_cancel₀ (by positivity), one_mul]
end Distinct67.WPF.MA
end
end Src_Distinct67_WPF_MomAS4
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
