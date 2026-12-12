/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import Submission.PublicKnausgard.Part60a2
attribute [-instance] Classical.propDecidable Classical.decEq
section Src_Distinct67_WPF_MomAS4
open MeasureTheory
noncomputable section
namespace Distinct67.WPF.MA
open Distinct67 Distinct67.WPF.Raw
theorem pairing_32 {A : Kern} (hA : A.Regular) (hc : Conc A 3) (τ₁ τ₂ : ℝ → ℝ) (h₁ : BM τ₁) (h₂ : BM τ₂) :
    pairing A (jprod [τ₁, τ₂]) =
      -∫ w in Set.Ici (0 : Fin 3 → ℝ), (∏ i, w i) * (A.f 3 w * (τ₁ (w 0) * τ₂ (w 1))) := by
  rw [pairing_conc_succ (a := 2) hc (concJprod [τ₁, τ₂])]
  simp_rw [jprod2_f]
  have hG := bm2 h₁ h₂ (0 : Fin 3) 1
  have hinit : ∀ (w : Fin 3 → ℝ) (π : Equiv.Perm (Fin 2)),
      τ₁ (Fin.init w (π 0)) * τ₂ (Fin.init w (π 1)) =
        (fun v : Fin 3 → ℝ => τ₁ (v 0) * τ₂ (v 1)) (fun i => w (liftLast π i)) := by
    intro w π
    simp only [Fin.init]
    rw [show (0 : Fin 3) = (0 : Fin 2).castSucc from rfl, show (1 : Fin 3) = (1 : Fin 2).castSucc from rfl,
      liftLast_castSucc, liftLast_castSucc]
  simp_rw [hinit]
  have key := sym_sum (ι := Equiv.Perm (Fin 2)) liftLast (fun w => (∏ i, w i) * A.f 3 w)
    (fun v : Fin 3 → ℝ => τ₁ (v 0) * τ₂ (v 1))
    (fun π u => by
      simp only
      rw [show (fun i => u (liftLast π i)) = u ∘ liftLast π from rfl, hA.symm 3 (liftLast π) u]
      congr 1
      exact Equiv.prod_comp (liftLast π) u)
    (fun π => by
      have := integrableOn_prod_mul' (hA.reg 3) (hG.1.comp (Measurable.of_eval
        fun i => measurable_pi_apply (liftLast π i))) (fun u => hG.2.choose_spec fun i => u (liftLast π i))
      simpa [Fin.prod_univ_two, mul_assoc] using this)
  simp only [mul_assoc] at key ⊢
  rw [key, Fintype.card_perm, Fintype.card_fin]
  simp
set_option maxHeartbeats 4000000 in
theorem jprod3_f (τ₁ τ₂ τ₃ : ℝ → ℝ) (u : Fin 3 → ℝ) :
    (jprod [τ₁, τ₂, τ₃]).f 3 u = ∑ π : Equiv.Perm (Fin 3), τ₁ (u (π 0)) * τ₂ (u (π 1)) * τ₃ (u (π 2)) := by
  have h := jprod_f_self [τ₁, τ₂, τ₃] u
  simp only [List.length_cons, List.length_nil] at h
  refine h.trans ?_
  refine Finset.sum_congr ?_ (fun π _ => ?_)
  · ext σ
    simp
  · rw [Fin.prod_univ_three]
    rfl
theorem bm3 {n : ℕ} {τ₁ τ₂ τ₃ : ℝ → ℝ} (h₁ : BM τ₁) (h₂ : BM τ₂) (h₃ : BM τ₃) (a b c : Fin n) :
    Measurable (fun u : Fin n → ℝ => τ₁ (u a) * τ₂ (u b) * τ₃ (u c)) ∧
      ∃ C, ∀ u : Fin n → ℝ, |τ₁ (u a) * τ₂ (u b) * τ₃ (u c)| ≤ C := by
  obtain ⟨m12, C12, hC12⟩ := bm2 h₁ h₂ a b
  obtain ⟨m₃, C₃, hC₃⟩ := h₃
  refine ⟨m12.mul (m₃.comp (measurable_pi_apply c)), C12 * C₃, fun u => ?_⟩
  rw [abs_mul]
  exact mul_le_mul (hC12 u) (hC₃ _) (abs_nonneg _) ((abs_nonneg _).trans (hC12 0))
end Distinct67.WPF.MA
end
end Src_Distinct67_WPF_MomAS4
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
