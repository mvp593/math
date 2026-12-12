/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import Submission.PublicKnausgard.Part60a4
attribute [-instance] Classical.propDecidable Classical.decEq
section Src_Distinct67_WPF_MomAS4
open MeasureTheory
noncomputable section
namespace Distinct67.WPF.MA
open Distinct67 Distinct67.WPF.Raw
theorem pairing_43 {A : Kern} (hA : A.Regular) (hc : Conc A 4) (τ₁ τ₂ τ₃ : ℝ → ℝ)
    (h₁ : BM τ₁) (h₂ : BM τ₂) (h₃ : BM τ₃) :
    pairing A (jprod [τ₁, τ₂, τ₃]) =
      -∫ w in Set.Ici (0 : Fin 4 → ℝ), (∏ i, w i) * (A.f 4 w * (τ₁ (w 0) * τ₂ (w 1) * τ₃ (w 2))) := by
  rw [pairing_conc_succ (a := 3) hc (concJprod [τ₁, τ₂, τ₃])]
  simp_rw [jprod3_f]
  have hG := bm3 h₁ h₂ h₃ (0 : Fin 4) 1 2
  have hinit : ∀ (w : Fin 4 → ℝ) (π : Equiv.Perm (Fin 3)),
      τ₁ (Fin.init w (π 0)) * τ₂ (Fin.init w (π 1)) * τ₃ (Fin.init w (π 2)) =
        (fun v : Fin 4 → ℝ => τ₁ (v 0) * τ₂ (v 1) * τ₃ (v 2)) (fun i => w (liftLast π i)) := by
    intro w π
    simp only [Fin.init]
    rw [show (0 : Fin 4) = (0 : Fin 3).castSucc from rfl, show (1 : Fin 4) = (1 : Fin 3).castSucc from rfl,
      show (2 : Fin 4) = (2 : Fin 3).castSucc from rfl,
      liftLast_castSucc, liftLast_castSucc, liftLast_castSucc]
  simp_rw [hinit]
  have key := sym_sum (ι := Equiv.Perm (Fin 3)) liftLast (fun w => (∏ i, w i) * A.f 4 w)
    (fun v : Fin 4 → ℝ => τ₁ (v 0) * τ₂ (v 1) * τ₃ (v 2))
    (fun π u => by
      simp only
      rw [show (fun i => u (liftLast π i)) = u ∘ liftLast π from rfl, hA.symm 4 (liftLast π) u]
      congr 1
      exact Equiv.prod_comp (liftLast π) u)
    (fun π => by
      have := integrableOn_prod_mul' (hA.reg 4) (hG.1.comp (measurable_pi_iff.mpr
        fun i => measurable_pi_apply (liftLast π i))) (fun u => hG.2.choose_spec fun i => u (liftLast π i))
      simpa [mul_assoc] using this)
  simp only [mul_assoc] at key ⊢
  rw [key, Fintype.card_perm, Fintype.card_fin]
  congr 1
  rw [← mul_assoc, inv_mul_cancel₀ (by positivity), one_mul]
end Distinct67.WPF.MA
end
end Src_Distinct67_WPF_MomAS4
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
