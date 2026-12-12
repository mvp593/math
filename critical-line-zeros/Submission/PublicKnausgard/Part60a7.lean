/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import Submission.PublicKnausgard.Part60a6
attribute [-instance] Classical.propDecidable Classical.decEq
section Src_Distinct67_WPF_MomAS4
open MeasureTheory
noncomputable section
namespace Distinct67.WPF.MA
open Distinct67 Distinct67.WPF.Raw
theorem split_pair22 (G H : (Fin 2 → ℝ) → ℝ) :
    ∫ w in Set.Ici (0 : Fin 4 → ℝ), G ![w 0, w 1] * H ![w 2, w 3] =
      (∫ u in Set.Ici (0 : Fin 2 → ℝ), G u) * ∫ v in Set.Ici (0 : Fin 2 → ℝ), H v := by
  let eq4 : Fin 2 ⊕ Fin 2 ≃ Fin 4 := finSumFinEquiv
  set e : (Fin 4 → ℝ) ≃ᵐ (Fin 2 → ℝ) × (Fin 2 → ℝ) :=
    ((MeasurableEquiv.piCongrLeft (fun _ : Fin 4 => ℝ) eq4).symm).trans
      (MeasurableEquiv.sumPiEquivProdPi (fun _ : Fin 2 ⊕ Fin 2 => ℝ)) with he
  have hp1 : MeasurePreserving (MeasurableEquiv.piCongrLeft (fun _ : Fin 4 => ℝ) eq4).symm volume volume :=
    (volume_measurePreserving_piCongrLeft (fun _ : Fin 4 => ℝ) eq4).symm
  have hp : MeasurePreserving e volume (volume.prod volume) :=
    (volume_measurePreserving_sumPiEquivProdPi (fun _ : Fin 2 ⊕ Fin 2 => ℝ)).comp hp1
  have hev : ∀ w : Fin 4 → ℝ, e w = (![w 0, w 1], ![w 2, w 3]) := by
    intro w
    ext i <;> fin_cases i <;>
      simp [e, eq4, MeasurableEquiv.piCongrLeft, MeasurableEquiv.sumPiEquivProdPi, finSumFinEquiv]
  have hpre : Set.Ici (0 : Fin 4 → ℝ) = e ⁻¹' (Set.Ici 0 ×ˢ Set.Ici 0) := by
    ext w
    simp only [Set.mem_Ici, Set.mem_preimage, Set.mem_prod, hev, Pi.le_def, Pi.zero_apply]
    constructor
    · intro h; refine ⟨fun i => by fin_cases i <;> simp [h], fun i => by fin_cases i <;> simp [h]⟩
    · rintro ⟨h1, h2⟩ i; fin_cases i
      · simpa using h1 0
      · simpa using h1 1
      · simpa using h2 0
      · simpa using h2 1
  have e2 : (fun w : Fin 4 → ℝ => G ![w 0, w 1] * H ![w 2, w 3]) =
      fun w => (fun p : (Fin 2 → ℝ) × (Fin 2 → ℝ) => G p.1 * H p.2) (e w) := by
    funext w; rw [hev]
  rw [hpre, e2, hp.setIntegral_preimage_emb e.measurableEmbedding (fun p => G p.1 * H p.2),
    ← Measure.prod_restrict, integral_prod_mul]
theorem mul_single2_f (K₁ K₂ : (Fin 2 → ℝ) → ℝ) (w : Fin 4 → ℝ) :
    (Kern.single 2 K₁ * Kern.single 2 K₂).f 4 w =
      K₁ ![w 0, w 1] * K₂ ![w 2, w 3] + K₁ ![w 0, w 2] * K₂ ![w 1, w 3] + K₁ ![w 0, w 3] * K₂ ![w 1, w 2] +
      K₁ ![w 1, w 2] * K₂ ![w 0, w 3] + K₁ ![w 1, w 3] * K₂ ![w 0, w 2] + K₁ ![w 2, w 3] * K₂ ![w 0, w 1] := by
  classical
  rw [Kern.mul_f]
  set T : Finset (Finset (Fin 4)) := {{0, 1}, {0, 2}, {0, 3}, {1, 2}, {1, 3}, {2, 3}}
  have hzero : ∀ S : Finset (Fin 4), S ∉ T →
      (Kern.single 2 K₁).f S.card (Kern.restrict w S) * (Kern.single 2 K₂).f Sᶜ.card (Kern.restrict w Sᶜ) = 0 := by
    intro S hS
    have hc : S.card ≠ 2 := by
      intro h
      have hmem : S ∈ T := by revert S h; decide
      exact hS hmem
    simp [Kern.single, hc]
  have hsub : (∑ S, (Kern.single 2 K₁).f S.card (Kern.restrict w S) * (Kern.single 2 K₂).f Sᶜ.card (Kern.restrict w Sᶜ)) =
      ∑ S ∈ T, (Kern.single 2 K₁).f S.card (Kern.restrict w S) * (Kern.single 2 K₂).f Sᶜ.card (Kern.restrict w Sᶜ) :=
    (Finset.sum_subset (s₁ := T) (s₂ := Finset.univ)
      (f := fun S => (Kern.single 2 K₁).f S.card (Kern.restrict w S) * (Kern.single 2 K₂).f Sᶜ.card (Kern.restrict w Sᶜ))
      (Finset.subset_univ _) (fun S _ hS => hzero S hS)).symm
  have hgoal : (∑ S, (Kern.single 2 K₁).f S.card (Kern.restrict w S) * (Kern.single 2 K₂).f Sᶜ.card (Kern.restrict w Sᶜ)) =
        K₁ ![w 0, w 1] * K₂ ![w 2, w 3] + K₁ ![w 0, w 2] * K₂ ![w 1, w 3] + K₁ ![w 0, w 3] * K₂ ![w 1, w 2] +
        K₁ ![w 1, w 2] * K₂ ![w 0, w 3] + K₁ ![w 1, w 3] * K₂ ![w 0, w 2] + K₁ ![w 2, w 3] * K₂ ![w 0, w 1] := by
    rw [hsub]
    have hT : ∀ S ∈ T, ∀ a b c d : Fin 4, S = {a, b} → a < b → Sᶜ = {c, d} → c < d →
        (Kern.single 2 K₁).f S.card (Kern.restrict w S) * (Kern.single 2 K₂).f Sᶜ.card (Kern.restrict w Sᶜ) =
          K₁ ![w a, w b] * K₂ ![w c, w d] := by
      intro S _ a b c d hS hab hSc hcd
      have h1' := Kern.f_restrict_eq (Kern.single 2 K₁) w S ![a, b]
          (fun i j hij => by fin_cases i <;> fin_cases j <;> simp_all)
          (fun i => by fin_cases i <;> simp [hS]) (by rw [hS, Finset.card_pair hab.ne])
      have h2' := Kern.f_restrict_eq (Kern.single 2 K₂) w Sᶜ ![c, d]
          (fun i j hij => by fin_cases i <;> fin_cases j <;> simp_all)
          (fun i => by fin_cases i <;> simp [hSc]) (by rw [hSc, Finset.card_pair hcd.ne])
      rw [h1', h2', single_f_self, single_f_self]
      congr 1 <;> congr 1 <;> (funext i; fin_cases i <;> rfl)
    rw [show T = {{0, 1}, {0, 2}, {0, 3}, {1, 2}, {1, 3}, {2, 3}} from rfl,
      Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
    rw [hT {0, 1} (by decide) 0 1 2 3 rfl (by decide) (by decide) (by decide),
      hT {0, 2} (by decide) 0 2 1 3 rfl (by decide) (by decide) (by decide),
      hT {0, 3} (by decide) 0 3 1 2 rfl (by decide) (by decide) (by decide),
      hT {1, 2} (by decide) 1 2 0 3 rfl (by decide) (by decide) (by decide),
      hT {1, 3} (by decide) 1 3 0 2 rfl (by decide) (by decide) (by decide),
      hT {2, 3} (by decide) 2 3 0 1 rfl (by decide) (by decide) (by decide)]
    ring
  rw [← hgoal]
  apply Finset.sum_congr rfl
  intro S _
  have hcompl : (@compl (Finset (Fin 4)) (@BooleanAlgebra.toCompl (Finset (Fin 4)) (@Finset.booleanAlgebra (Fin 4) (Fin.fintype 4) (Classical.decEq (Fin 4)))) S) = (@compl (Finset (Fin 4)) (@BooleanAlgebra.toCompl (Finset (Fin 4)) (@Finset.booleanAlgebra (Fin 4) (Fin.fintype 4) (instDecidableEqFin 4))) S) := by ext x; simp [Finset.mem_compl]
  exact congrArg (fun U => (Kern.single 2 K₁).f S.card (Kern.restrict w S) * (Kern.single 2 K₂).f U.card (Kern.restrict w U)) hcompl
end Distinct67.WPF.MA
end
end Src_Distinct67_WPF_MomAS4
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
