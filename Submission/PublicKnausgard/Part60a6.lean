/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import Submission.PublicKnausgard.Part60a5
attribute [-instance] Classical.propDecidable Classical.decEq
section Src_Distinct67_WPF_MomAS4
open MeasureTheory
noncomputable section
namespace Distinct67.WPF.MA
open Distinct67 Distinct67.WPF.Raw
theorem pairing_23 {A : Kern} (hA : A.Regular) (hc : Conc A 2) (τ₁ τ₂ τ₃ : ℝ → ℝ)
    (h₁ : BM τ₁) (h₂ : BM τ₂) (h₃ : BM τ₃)
    (hs₁ : ∀ x, τ₁ x ≠ 0 → 0 ≤ x ∧ x ≤ 1) (hs₂ : ∀ x, τ₂ x ≠ 0 → 0 ≤ x ∧ x ≤ 1)
    (hs₃ : ∀ x, τ₃ x ≠ 0 → 0 ≤ x ∧ x ≤ 1) :
    pairing A (jprod [τ₁, τ₂, τ₃]) =
      -((∫ x in Set.Ici (0 : ℝ), x * τ₁ x) *
          (∫ u in Set.Ici (0 : Fin 2 → ℝ), (∏ i, u i) * (A.f 2 u * (τ₂ (u 0) * τ₃ (u 1)))) +
        (∫ x in Set.Ici (0 : ℝ), x * τ₂ x) *
          (∫ u in Set.Ici (0 : Fin 2 → ℝ), (∏ i, u i) * (A.f 2 u * (τ₁ (u 0) * τ₃ (u 1)))) +
        (∫ x in Set.Ici (0 : ℝ), x * τ₃ x) *
          (∫ u in Set.Ici (0 : Fin 2 → ℝ), (∏ i, u i) * (A.f 2 u * (τ₁ (u 0) * τ₂ (u 1))))) := by
  rw [pairing_comm, pairing_conc_succ (a := 2) (concJprod [τ₁, τ₂, τ₃]) hc]
  have hf3 : ∀ w : Fin 3 → ℝ, (jprod [τ₁, τ₂, τ₃]).f (2 + 1) w =
      ∑ π : Equiv.Perm (Fin 3), τ₁ (w (π 0)) * τ₂ (w (π 1)) * τ₃ (w (π 2)) := jprod3_f τ₁ τ₂ τ₃
  simp_rw [hf3]
  obtain ⟨CA, hCA⟩ := (hA.reg 2).bdd
  obtain ⟨RA, hRA⟩ := (hA.reg 2).supp
  obtain ⟨m₁, C₁, hC₁⟩ := h₁; obtain ⟨m₂, C₂, hC₂⟩ := h₂; obtain ⟨m₃, C₃, hC₃⟩ := h₃
  have hI : ∀ π : Equiv.Perm (Fin 3), IntegrableOn (fun w : Fin 3 → ℝ => (∏ i, w i) *
      (τ₁ (w (π 0)) * τ₂ (w (π 1)) * τ₃ (w (π 2)) * A.f 2 (Fin.init w))) (Set.Ici 0) := by
    intro π
    refine integrableOn_prod_mul (C := C₁ * C₂ * C₃ * CA) (R := max 1 RA) ?_ (fun w => ?_) (fun w hw i => ?_)
    · exact (((m₁.comp (measurable_pi_apply (π 0))).mul (m₂.comp (measurable_pi_apply (π 1)))).mul
        (m₃.comp (measurable_pi_apply (π 2)))).mul ((hA.reg 2).meas.comp (measurable_pi_iff.mpr fun j => measurable_pi_apply _))
    · rw [abs_mul, abs_mul, abs_mul]
      have h01 : 0 ≤ C₁ := (abs_nonneg _).trans (hC₁ 0)
      have h02 : 0 ≤ C₂ := (abs_nonneg _).trans (hC₂ 0)
      have h03 : 0 ≤ C₃ := (abs_nonneg _).trans (hC₃ 0)
      exact mul_le_mul (mul_le_mul (mul_le_mul (hC₁ _) (hC₂ _) (abs_nonneg _) h01) (hC₃ _) (abs_nonneg _) (mul_nonneg h01 h02))
        (hCA _) (abs_nonneg _) (mul_nonneg (mul_nonneg h01 h02) h03)
    · have ht1 : τ₁ (w (π 0)) ≠ 0 := fun h => hw (by rw [h]; ring)
      have ht2 : τ₂ (w (π 1)) ≠ 0 := fun h => hw (by rw [h]; ring)
      have ht3 : τ₃ (w (π 2)) ≠ 0 := fun h => hw (by rw [h]; ring)
      have hpi : π (π.symm i) = i := π.apply_symm_apply i
      have : ∃ j : Fin 3, π j = i := ⟨π.symm i, hpi⟩
      rcases this with ⟨j, rfl⟩
      fin_cases j
      · exact ⟨(hs₁ _ ht1).1, (hs₁ _ ht1).2.trans (le_max_left _ _)⟩
      · exact ⟨(hs₂ _ ht2).1, (hs₂ _ ht2).2.trans (le_max_left _ _)⟩
      · exact ⟨(hs₃ _ ht3).1, (hs₃ _ ht3).2.trans (le_max_left _ _)⟩
  have he : ∀ w : Fin 3 → ℝ, (∏ i, w i) * ((∑ π : Equiv.Perm (Fin 3), τ₁ (w (π 0)) * τ₂ (w (π 1)) * τ₃ (w (π 2))) *
      A.f 2 (Fin.init w)) = ∑ π : Equiv.Perm (Fin 3), (∏ i, w i) * (τ₁ (w (π 0)) * τ₂ (w (π 1)) * τ₃ (w (π 2)) * A.f 2 (Fin.init w)) := by
    intro w; rw [Finset.sum_mul, Finset.mul_sum]
  rw [integral_congr_ae (Filter.Eventually.of_forall he), integral_finset_sum _ fun π _ => hI π]
  have hperm_sum : ∀ f : Equiv.Perm (Fin 3) → ℝ,
      ∑ π : Equiv.Perm (Fin 3), f π =
        (f (Equiv.swap 0 2) + f (Equiv.swap 0 2 * Equiv.swap 0 1)) +
        (f (Equiv.swap 1 2) + f (Equiv.swap 1 2 * Equiv.swap 0 1)) +
        (f 1 + f (Equiv.swap 0 1)) := by
    intro f
    have hU : (Finset.univ : Finset (Equiv.Perm (Fin 3))) =
        {Equiv.swap 0 2, Equiv.swap 0 2 * Equiv.swap 0 1, Equiv.swap 1 2, Equiv.swap 1 2 * Equiv.swap 0 1,
          1, Equiv.swap 0 1} := by decide
    rw [hU, Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]; ring
  rw [hperm_sum]
  have hterm : ∀ (f0 f1 f2 : ℝ → ℝ),
      ∫ w in Set.Ici (0 : Fin 3 → ℝ), (∏ i, w i) * (f0 (w 0) * f1 (w 1) * f2 (w 2) * A.f 2 (Fin.init w)) =
        (∫ x in Set.Ici (0 : ℝ), x * f2 x) *
          ∫ u in Set.Ici (0 : Fin 2 → ℝ), (∏ i, u i) * (A.f 2 u * (f0 (u 0) * f1 (u 1))) := by
    intro f0 f1 f2
    have e2 : ∀ w : Fin 3 → ℝ, (∏ i, w i) * (f0 (w 0) * f1 (w 1) * f2 (w 2) * A.f 2 (Fin.init w)) =
        (w 2 * f2 (w 2)) *
          ((fun u : Fin 2 → ℝ => (∏ i, u i) * (A.f 2 u * (f0 (u 0) * f1 (u 1)))) (fun j => w ((2 : Fin 3).succAbove j))) := by
      intro w
      have h0 : (2 : Fin 3).succAbove (0 : Fin 2) = 0 := rfl
      have h1 : (2 : Fin 3).succAbove (1 : Fin 2) = 1 := rfl
      have hinit : Fin.init w = fun j : Fin 2 => w ((2 : Fin 3).succAbove j) := by
        funext j; fin_cases j <;> rfl
      dsimp only
      rw [hinit, Fin.prod_univ_three, Fin.prod_univ_two, h0, h1]; ring
    rw [integral_congr_ae (Filter.Eventually.of_forall e2),
      split_var (n := 2) (2 : Fin 3) (fun x => x * f2 x) (fun u => (∏ i, u i) * (A.f 2 u * (f0 (u 0) * f1 (u 1))))]
  have hswap2 : ∀ (f0 f1 : ℝ → ℝ),
      ∫ u in Set.Ici (0 : Fin 2 → ℝ), (∏ i, u i) * (A.f 2 u * (f0 (u 1) * f1 (u 0))) =
        ∫ u in Set.Ici (0 : Fin 2 → ℝ), (∏ i, u i) * (A.f 2 u * (f0 (u 0) * f1 (u 1))) := by
    intro f0 f1
    rw [← setIntegral_Ici_comp_perm _ (Equiv.swap (0 : Fin 2) 1)]
    congr 1; funext u
    have hAs := hA.symm 2 (Equiv.swap (0 : Fin 2) 1) u
    rw [show (fun i => u (Equiv.swap 0 1 i)) = u ∘ Equiv.swap 0 1 from rfl, hAs, Fin.prod_univ_two, Fin.prod_univ_two]
    simp only [Equiv.swap_apply_left, Equiv.swap_apply_right, Function.comp_apply]
    ring
  have e_s02 : ∀ w : Fin 3 → ℝ, (∏ i, w i) * (τ₁ (w (Equiv.swap (0 : Fin 3) 2 0)) * τ₂ (w (Equiv.swap (0 : Fin 3) 2 1)) * τ₃ (w (Equiv.swap (0 : Fin 3) 2 2)) * A.f 2 (Fin.init w)) =
      (∏ i, w i) * (τ₃ (w 0) * τ₂ (w 1) * τ₁ (w 2) * A.f 2 (Fin.init w)) := by
    intro w
    rw [show Equiv.swap (0 : Fin 3) 2 0 = 2 by decide, show Equiv.swap (0 : Fin 3) 2 1 = 1 by decide,
      show Equiv.swap (0 : Fin 3) 2 2 = 0 by decide]; ring
  have e_s02s : ∀ w : Fin 3 → ℝ, (∏ i, w i) * (τ₁ (w ((Equiv.swap (0 : Fin 3) 2 * Equiv.swap 0 1 : Equiv.Perm (Fin 3)) 0)) * τ₂ (w ((Equiv.swap (0 : Fin 3) 2 * Equiv.swap 0 1 : Equiv.Perm (Fin 3)) 1)) * τ₃ (w ((Equiv.swap (0 : Fin 3) 2 * Equiv.swap 0 1 : Equiv.Perm (Fin 3)) 2)) * A.f 2 (Fin.init w)) =
      (∏ i, w i) * (τ₃ (w 0) * τ₁ (w 1) * τ₂ (w 2) * A.f 2 (Fin.init w)) := by
    intro w
    rw [show (Equiv.swap (0 : Fin 3) 2 * Equiv.swap 0 1 : Equiv.Perm (Fin 3)) 0 = 1 by decide,
      show (Equiv.swap (0 : Fin 3) 2 * Equiv.swap 0 1 : Equiv.Perm (Fin 3)) 1 = 2 by decide,
      show (Equiv.swap (0 : Fin 3) 2 * Equiv.swap 0 1 : Equiv.Perm (Fin 3)) 2 = 0 by decide]; ring
  have e_s12 : ∀ w : Fin 3 → ℝ, (∏ i, w i) * (τ₁ (w (Equiv.swap (1 : Fin 3) 2 0)) * τ₂ (w (Equiv.swap (1 : Fin 3) 2 1)) * τ₃ (w (Equiv.swap (1 : Fin 3) 2 2)) * A.f 2 (Fin.init w)) =
      (∏ i, w i) * (τ₁ (w 0) * τ₃ (w 1) * τ₂ (w 2) * A.f 2 (Fin.init w)) := by
    intro w
    rw [show Equiv.swap (1 : Fin 3) 2 0 = 0 by decide, show Equiv.swap (1 : Fin 3) 2 1 = 2 by decide,
      show Equiv.swap (1 : Fin 3) 2 2 = 1 by decide]; ring
  have e_s12s : ∀ w : Fin 3 → ℝ, (∏ i, w i) * (τ₁ (w ((Equiv.swap (1 : Fin 3) 2 * Equiv.swap 0 1 : Equiv.Perm (Fin 3)) 0)) * τ₂ (w ((Equiv.swap (1 : Fin 3) 2 * Equiv.swap 0 1 : Equiv.Perm (Fin 3)) 1)) * τ₃ (w ((Equiv.swap (1 : Fin 3) 2 * Equiv.swap 0 1 : Equiv.Perm (Fin 3)) 2)) * A.f 2 (Fin.init w)) =
      (∏ i, w i) * (τ₂ (w 0) * τ₃ (w 1) * τ₁ (w 2) * A.f 2 (Fin.init w)) := by
    intro w
    rw [show (Equiv.swap (1 : Fin 3) 2 * Equiv.swap 0 1 : Equiv.Perm (Fin 3)) 0 = 2 by decide,
      show (Equiv.swap (1 : Fin 3) 2 * Equiv.swap 0 1 : Equiv.Perm (Fin 3)) 1 = 0 by decide,
      show (Equiv.swap (1 : Fin 3) 2 * Equiv.swap 0 1 : Equiv.Perm (Fin 3)) 2 = 1 by decide]; ring
  have e_1 : ∀ w : Fin 3 → ℝ, (∏ i, w i) * (τ₁ (w ((1 : Equiv.Perm (Fin 3)) 0)) * τ₂ (w ((1 : Equiv.Perm (Fin 3)) 1)) * τ₃ (w ((1 : Equiv.Perm (Fin 3)) 2)) * A.f 2 (Fin.init w)) =
      (∏ i, w i) * (τ₁ (w 0) * τ₂ (w 1) * τ₃ (w 2) * A.f 2 (Fin.init w)) := by intro w; rfl
  have e_s01 : ∀ w : Fin 3 → ℝ, (∏ i, w i) * (τ₁ (w (Equiv.swap (0 : Fin 3) 1 0)) * τ₂ (w (Equiv.swap (0 : Fin 3) 1 1)) * τ₃ (w (Equiv.swap (0 : Fin 3) 1 2)) * A.f 2 (Fin.init w)) =
      (∏ i, w i) * (τ₂ (w 0) * τ₁ (w 1) * τ₃ (w 2) * A.f 2 (Fin.init w)) := by
    intro w
    rw [show Equiv.swap (0 : Fin 3) 1 0 = 1 by decide, show Equiv.swap (0 : Fin 3) 1 1 = 0 by decide,
      show Equiv.swap (0 : Fin 3) 1 2 = 2 by decide]; ring
  rw [integral_congr_ae (Filter.Eventually.of_forall e_s02), integral_congr_ae (Filter.Eventually.of_forall e_s02s),
    integral_congr_ae (Filter.Eventually.of_forall e_s12), integral_congr_ae (Filter.Eventually.of_forall e_s12s),
    integral_congr_ae (Filter.Eventually.of_forall e_1), integral_congr_ae (Filter.Eventually.of_forall e_s01),
    hterm, hterm, hterm, hterm, hterm, hterm]
  have hs_23 : ∫ u in Set.Ici (0 : Fin 2 → ℝ), (∏ i, u i) * (A.f 2 u * (τ₃ (u 0) * τ₂ (u 1))) =
      ∫ u in Set.Ici (0 : Fin 2 → ℝ), (∏ i, u i) * (A.f 2 u * (τ₂ (u 0) * τ₃ (u 1))) := by
    rw [← hswap2 τ₂ τ₃]; congr 1; funext u; ring
  have hs_13 : ∫ u in Set.Ici (0 : Fin 2 → ℝ), (∏ i, u i) * (A.f 2 u * (τ₃ (u 0) * τ₁ (u 1))) =
      ∫ u in Set.Ici (0 : Fin 2 → ℝ), (∏ i, u i) * (A.f 2 u * (τ₁ (u 0) * τ₃ (u 1))) := by
    rw [← hswap2 τ₁ τ₃]; congr 1; funext u; ring
  have hs_12 : ∫ u in Set.Ici (0 : Fin 2 → ℝ), (∏ i, u i) * (A.f 2 u * (τ₂ (u 0) * τ₁ (u 1))) =
      ∫ u in Set.Ici (0 : Fin 2 → ℝ), (∏ i, u i) * (A.f 2 u * (τ₁ (u 0) * τ₂ (u 1))) := by
    rw [← hswap2 τ₁ τ₂]; congr 1; funext u; ring
  rw [hs_23, hs_13, hs_12]
  norm_num; ring
end Distinct67.WPF.MA
end
end Src_Distinct67_WPF_MomAS4
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
