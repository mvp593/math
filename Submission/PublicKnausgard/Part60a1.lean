/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import Submission.PublicKnausgard.Part59
attribute [-instance] Classical.propDecidable Classical.decEq
section Src_Distinct67_WPF_MomAS4
open MeasureTheory
noncomputable section
namespace Distinct67.WPF.MA
open Distinct67 Distinct67.WPF.Raw
theorem sym_sum {n : ℕ} {ι : Type*} [Fintype ι] (ρ : ι → Equiv.Perm (Fin n)) (H G : (Fin n → ℝ) → ℝ)
    (hH : ∀ x u, H (fun i => u (ρ x i)) = H u)
    (hint : ∀ x, IntegrableOn (fun u => H u * G (fun i => u (ρ x i))) (Set.Ici 0)) :
    ∫ u in Set.Ici (0 : Fin n → ℝ), H u * ∑ x, G (fun i => u (ρ x i)) =
      (Fintype.card ι : ℝ) * ∫ u in Set.Ici (0 : Fin n → ℝ), H u * G u := by
  simp_rw [Finset.mul_sum]
  rw [integral_finset_sum _ fun x _ => hint x]
  have h1 : ∀ x, ∫ u in Set.Ici (0 : Fin n → ℝ), H u * G (fun i => u (ρ x i)) =
      ∫ u in Set.Ici (0 : Fin n → ℝ), H u * G u := by
    intro x
    rw [← setIntegral_Ici_comp_perm (fun u => H u * G u) (ρ x)]
    congr 1
    funext u
    rw [hH]
  simp only [h1, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
theorem split_var {n : ℕ} (k : Fin (n + 1)) (g : ℝ → ℝ) (H : (Fin n → ℝ) → ℝ) :
    ∫ w in Set.Ici (0 : Fin (n + 1) → ℝ), g (w k) * H (fun j => w (k.succAbove j)) =
      (∫ x in Set.Ici (0 : ℝ), g x) * ∫ v in Set.Ici (0 : Fin n → ℝ), H v := by
  set e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) k with he
  have hp : MeasurePreserving e volume (volume.prod volume) :=
    measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) => (volume : Measure ℝ)) k
  have hev : ∀ w, e w = (w k, fun j => w (k.succAbove j)) := fun w => rfl
  have hpre : Set.Ici (0 : Fin (n + 1) → ℝ) = e ⁻¹' (Set.Ici 0 ×ˢ Set.Ici 0) := by
    ext w
    simp only [Set.mem_Ici, Set.mem_preimage, Set.mem_prod, hev, Pi.le_def, Pi.zero_apply]
    constructor
    · intro h; exact ⟨h k, fun j => h _⟩
    · intro h i
      rcases Fin.eq_self_or_eq_succAbove k i with rfl | ⟨j, rfl⟩
      · exact h.1
      · exact h.2 j
  have e2 : (fun w : Fin (n + 1) → ℝ => g (w k) * H (fun j => w (k.succAbove j))) =
      fun w => (fun p : ℝ × (Fin n → ℝ) => g p.1 * H p.2) (e w) := by
    funext w; rw [hev]
  rw [hpre, e2, hp.setIntegral_preimage_emb e.measurableEmbedding (fun p => g p.1 * H p.2),
    ← Measure.prod_restrict, integral_prod_mul]
def liftLast {n : ℕ} (π : Equiv.Perm (Fin n)) : Equiv.Perm (Fin (n + 1)) :=
  (finSuccEquivLast.trans (Equiv.optionCongr π)).trans finSuccEquivLast.symm
theorem liftLast_castSucc {n : ℕ} (π : Equiv.Perm (Fin n)) (i : Fin n) :
    liftLast π i.castSucc = (π i).castSucc := by
  simp [liftLast]
theorem single_f_self (d : ℕ) (F : (Fin d → ℝ) → ℝ) (u : Fin d → ℝ) : (Kern.single d F).f d u = F u := by
  simp [Kern.single]
theorem concSingle (d : ℕ) (F : (Fin d → ℝ) → ℝ) : Conc (Kern.single d F) d := by
  intro r hr u
  simp [Kern.single, hr]
theorem concJprod (σs : List (ℝ → ℝ)) : Conc (jprod σs) σs.length := fun r hr u => jprod_f_ne σs hr u
theorem mul_jk_f (g : ℝ → ℝ) (L : Kern) (n : ℕ) (w : Fin (n + 1) → ℝ) :
    (jk g * L).f (n + 1) w = ∑ k : Fin (n + 1), g (w k) * L.f n (fun j => w (k.succAbove j)) := by
  rw [Kern.mul_f]
  have hzero : ∀ S : Finset (Fin (n + 1)), S ∉ Finset.univ.image (fun k => ({k} : Finset (Fin (n + 1)))) →
      (jk g).f S.card (Kern.restrict w S) * L.f Sᶜ.card (Kern.restrict w Sᶜ) = 0 := by
    intro S hS
    have hc : S.card ≠ 1 := by
      intro h
      obtain ⟨k, rfl⟩ := Finset.card_eq_one.mp h
      exact hS (Finset.mem_image_of_mem _ (Finset.mem_univ k))
    simp [jk, Kern.single, hc]
  have hsub : (∑ S ∈ Finset.univ.image (fun k => ({k} : Finset (Fin (n + 1)))), (jk g).f S.card (Kern.restrict w S) * L.f Sᶜ.card (Kern.restrict w Sᶜ)) =
      ∑ S, (jk g).f S.card (Kern.restrict w S) * L.f Sᶜ.card (Kern.restrict w Sᶜ) :=
    Finset.sum_subset (Finset.subset_univ _) (fun S _ hS => hzero S hS)
  have hgoal : (∑ S, (jk g).f S.card (Kern.restrict w S) * L.f Sᶜ.card (Kern.restrict w Sᶜ)) =
      ∑ k, g (w k) * L.f n fun j => w (k.succAbove j) := by
    rw [← hsub, Finset.sum_image (fun a _ b _ h => Finset.singleton_injective h)]
    refine Finset.sum_congr rfl fun k _ => ?_
    congr 1
    · rw [Kern.f_restrict_eq (jk g) w {k} (fun _ : Fin 1 => k) (fun a b h => absurd h (by
          rw [Subsingleton.elim a b]; exact lt_irrefl _)) (fun _ => Finset.mem_singleton_self k)
          (Finset.card_singleton k)]
      simp [jk, Kern.single]
    · refine Kern.f_restrict_eq L w {k}ᶜ k.succAbove (Fin.strictMono_succAbove k) (fun j => ?_) ?_
      · simp [Fin.succAbove_ne]
      · rw [Finset.card_compl, Finset.card_singleton, Fintype.card_fin]; omega
  rw [← hgoal]
  apply Finset.sum_congr rfl
  intro S _
  have hcompl : (@compl (Finset (Fin (n + 1))) (@BooleanAlgebra.toCompl (Finset (Fin (n + 1))) (@Finset.booleanAlgebra (Fin (n + 1)) (Fin.fintype (n + 1)) (Classical.decEq (Fin (n + 1))))) S) = (@compl (Finset (Fin (n + 1))) (@BooleanAlgebra.toCompl (Finset (Fin (n + 1))) (@Finset.booleanAlgebra (Fin (n + 1)) (Fin.fintype (n + 1)) (instDecidableEqFin (n + 1)))) S) := by ext x; simp [Finset.mem_compl]
  exact congrArg (fun T => (jk g).f S.card (Kern.restrict w S) * L.f T.card (Kern.restrict w T)) hcompl
set_option maxHeartbeats 800000 in
theorem jprod2_f (τ₁ τ₂ : ℝ → ℝ) (u : Fin 2 → ℝ) :
    (jprod [τ₁, τ₂]).f 2 u = ∑ π : Equiv.Perm (Fin 2), τ₁ (u (π 0)) * τ₂ (u (π 1)) := by
  have h := jprod_f_self [τ₁, τ₂] u
  simp only [List.length_cons, List.length_nil] at h
  refine h.trans (Finset.sum_congr ?_ (fun π _ => ?_))
  · ext σ; simp
  · simp [Fin.prod_univ_two]
theorem jprod1_f (τ : ℝ → ℝ) (u : Fin 1 → ℝ) : (jprod [τ]).f 1 u = τ (u 0) := by
  have h := jprod_f_self [τ] u
  simpa using h
def BM (f : ℝ → ℝ) : Prop := Measurable f ∧ ∃ C, ∀ x, |f x| ≤ C
theorem integrableOn_prod_mul' {n : ℕ} {F : (Fin n → ℝ) → ℝ} (hF : FnRegular F) {G : (Fin n → ℝ) → ℝ}
    (hG : Measurable G) {C : ℝ} (hC : ∀ u, |G u| ≤ C) :
    IntegrableOn (fun u => (∏ i, u i) * (F u * G u)) (Set.Ici 0) := by
  obtain ⟨CF, hCF⟩ := hF.bdd
  obtain ⟨R, hR⟩ := hF.supp
  refine integrableOn_prod_mul (hF.meas.mul hG) (C := CF * C) (R := R) (fun u => ?_) (fun u hu => ?_)
  · rw [abs_mul]
    exact mul_le_mul (hCF u) (hC u) (abs_nonneg _) ((abs_nonneg _).trans (hCF u))
  · exact hR u (left_ne_zero_of_mul hu)
end Distinct67.WPF.MA
end
end Src_Distinct67_WPF_MomAS4
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
