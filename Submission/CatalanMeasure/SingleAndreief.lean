/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
module

public import Mathlib.MeasureTheory.Integral.Pi
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.GroupTheory.Perm.Sign

@[expose] public section

open MeasureTheory Finset

namespace CatalanMeasure

noncomputable section

variable {α : Type*} [MeasurableSpace α] {n : ℕ}

/-- The moment matrix for two families of functions on one measure space. -/
def singleMomentMatrix (μ : Measure α) (F G : Fin n → α → ℂ) : Matrix (Fin n) (Fin n) ℂ :=
  Matrix.of fun i j => ∫ x, F i x * G j x ∂μ

/-- The determinant of the values of `F` at a tuple of points. -/
def singleRowDet (F : Fin n → α → ℂ) (x : Fin n → α) : ℂ :=
  (Matrix.of fun i j => F i (x j)).det

/-- A raw integrand with one determinant expanded only in its `F` rows. -/
def singleRaw (F G : Fin n → α → ℂ) (x : Fin n → α) : ℂ :=
  singleRowDet F x * ∏ i, G i (x i)

/-- The fully antisymmetrized Andreief integrand. -/
def singleDouble (F G : Fin n → α → ℂ) (x : Fin n → α) : ℂ :=
  singleRowDet F x * singleRowDet G x

theorem singleRowDet_comp_perm (F : Fin n → α → ℂ) (x : Fin n → α)
    (σ : Equiv.Perm (Fin n)) :
    singleRowDet F (x ∘ σ) = (Equiv.Perm.sign σ : ℂ) * singleRowDet F x := by
  change (Matrix.of fun i j => F i (x (σ j))).det =
    (Equiv.Perm.sign σ : ℂ) * (Matrix.of fun i j => F i (x j)).det
  have heq : (Matrix.of fun i j => F i (x (σ j))) =
      (Matrix.of fun i j => F i (x j)).submatrix id σ := by
    ext i j
    rfl
  have h := Matrix.det_permute' σ (Matrix.of fun i j => F i (x j))
  rw [heq]
  exact h

theorem sum_singleRaw_perm (F G : Fin n → α → ℂ) (x : Fin n → α) :
    ∑ σ : Equiv.Perm (Fin n), singleRaw F G (x ∘ σ) = singleDouble F G x := by
  unfold singleRaw singleDouble
  simp_rw [singleRowDet_comp_perm, Function.comp_apply]
  change ∑ σ : Equiv.Perm (Fin n),
      ((Equiv.Perm.sign σ : ℂ) * (Matrix.of fun i j => F i (x j)).det) *
        ∏ i, G i (x (σ i)) =
    (Matrix.of fun i j => F i (x j)).det * (Matrix.of fun i j => G i (x j)).det
  rw [← Matrix.det_transpose (Matrix.of fun i j => G i (x j))]
  change _ = (Matrix.of fun i j => F i (x j)).det *
    (Matrix.of fun i j => G j (x i)).det
  rw [Matrix.det_apply' (Matrix.of fun i j => G j (x i))]
  simp only [Matrix.transpose_apply, Matrix.of_apply, mul_sum]
  apply sum_congr rfl
  intro σ hσ
  ring

theorem singleRaw_expand (F G : Fin n → α → ℂ) (x : Fin n → α) :
    singleRaw F G x = ∑ σ : Equiv.Perm (Fin n),
      (Equiv.Perm.sign σ : ℂ) * ∏ i, (F (σ i) (x i) * G i (x i)) := by
  unfold singleRaw singleRowDet
  rw [Matrix.det_apply', sum_mul]
  apply sum_congr rfl
  intro σ hσ
  simp only [Matrix.of_apply]
  calc
    ((Equiv.Perm.sign σ : ℂ) * ∏ i, F (σ i) (x i)) * ∏ i, G i (x i) =
        (Equiv.Perm.sign σ : ℂ) *
          ((∏ i, F (σ i) (x i)) * ∏ i, G i (x i)) := by ring
    _ = (Equiv.Perm.sign σ : ℂ) * ∏ i, (F (σ i) (x i) * G i (x i)) := by
      rw [← Finset.prod_mul_distrib]

theorem integrable_singleRaw (μ : Measure α) [IsFiniteMeasure μ]
    (F G : Fin n → α → ℂ)
    (hint : ∀ i j, Integrable (fun x => F i x * G j x) μ) :
    Integrable (fun x : Fin n → α => singleRaw F G x) (Measure.pi fun _ : Fin n => μ) := by
  have hsum := integrable_finsetSum
    (μ := Measure.pi fun _ : Fin n => μ) (univ : Finset (Equiv.Perm (Fin n)))
    (f := fun σ (x : Fin n → α) =>
      (Equiv.Perm.sign σ : ℂ) * ∏ i, (F (σ i) (x i) * G i (x i)))
    (fun σ hσ => (Integrable.fintype_prod (μ := fun _ : Fin n => μ)
      (f := fun i x => F (σ i) x * G i x) (fun i => hint (σ i) i)).const_mul _)
  refine hsum.congr (Filter.Eventually.of_forall fun x => ?_)
  exact (singleRaw_expand F G x).symm

theorem integral_singleRaw (μ : Measure α) [IsFiniteMeasure μ]
    (F G : Fin n → α → ℂ)
    (hint : ∀ i j, Integrable (fun x => F i x * G j x) μ) :
    ∫ x : Fin n → α, singleRaw F G x ∂(Measure.pi fun _ : Fin n => μ) =
      (singleMomentMatrix μ F G).det := by
  rw [show (fun x : Fin n → α => singleRaw F G x) =
      fun x => ∑ σ : Equiv.Perm (Fin n),
        (Equiv.Perm.sign σ : ℂ) * ∏ i, (F (σ i) (x i) * G i (x i)) by
        funext x; exact singleRaw_expand F G x]
  rw [integral_finsetSum _ (fun σ hσ =>
    (Integrable.fintype_prod (μ := fun _ : Fin n => μ)
      (f := fun i x => F (σ i) x * G i x) (fun i => hint (σ i) i)).const_mul _)]
  rw [Matrix.det_apply']
  apply sum_congr rfl
  intro σ hσ
  rw [integral_const_mul,
    integral_fintype_prod_eq_prod (f := fun i x => F (σ i) x * G i x)
      (μ := fun _ : Fin n => μ)]
  simp [singleMomentMatrix]

theorem integral_single_perm (μ : Measure α) [IsFiniteMeasure μ] (σ : Equiv.Perm (Fin n))
    (H : (Fin n → α) → ℂ) :
    ∫ x, H (x ∘ σ) ∂(Measure.pi fun _ : Fin n => μ) =
      ∫ x, H x ∂(Measure.pi fun _ : Fin n => μ) := by
  have heq : ⇑((MeasurableEquiv.piCongrLeft (fun _ : Fin n => α) σ).symm) =
      fun x => x ∘ σ := by
    ext x i
    change ((Equiv.piCongrLeft (fun _ : Fin n => α) σ).symm x) i = x (σ i)
    rw [Equiv.piCongrLeft_symm_apply]
  simpa only [heq] using
    (measurePreserving_piCongrLeft (fun _ : Fin n => μ) σ).symm.integral_comp' H

theorem integral_singleDouble (μ : Measure α) [IsFiniteMeasure μ]
    (F G : Fin n → α → ℂ)
    (hint : ∀ i j, Integrable (fun x => F i x * G j x) μ) :
    ∫ x : Fin n → α, singleDouble F G x ∂(Measure.pi fun _ : Fin n => μ) =
      (n.factorial : ℂ) * (singleMomentMatrix μ F G).det := by
  have hraw := integrable_singleRaw μ F G hint
  have hsum := integrable_finsetSum
    (μ := Measure.pi fun _ : Fin n => μ) (univ : Finset (Equiv.Perm (Fin n)))
    (f := fun σ (x : Fin n → α) => singleRaw F G (x ∘ σ))
    (fun σ hσ => by
      have := (measurePreserving_piCongrLeft (fun _ : Fin n => μ) σ).symm.integrable_comp_of_integrable hraw
      have heq : ⇑((MeasurableEquiv.piCongrLeft (fun _ : Fin n => α) σ).symm) =
          fun x => x ∘ σ := by
        ext x i
        change ((Equiv.piCongrLeft (fun _ : Fin n => α) σ).symm x) i = x (σ i)
        rw [Equiv.piCongrLeft_symm_apply]
      convert this using 1 <;> funext x <;> simp [heq, Function.comp_def])
  calc
    ∫ x : Fin n → α, singleDouble F G x ∂(Measure.pi fun _ : Fin n => μ) =
        ∫ x, ∑ σ : Equiv.Perm (Fin n), singleRaw F G (x ∘ σ)
          ∂(Measure.pi fun _ : Fin n => μ) := by
          apply integral_congr_ae
          filter_upwards with x
          exact (sum_singleRaw_perm F G x).symm
    _ = ∑ σ : Equiv.Perm (Fin n),
        ∫ x, singleRaw F G (x ∘ σ) ∂(Measure.pi fun _ : Fin n => μ) :=
          integral_finsetSum _ (fun σ hσ => by
            have := (measurePreserving_piCongrLeft (fun _ : Fin n => μ) σ).symm.integrable_comp_of_integrable hraw
            have heq : ⇑((MeasurableEquiv.piCongrLeft (fun _ : Fin n => α) σ).symm) =
                fun x => x ∘ σ := by
              ext x i
              change ((Equiv.piCongrLeft (fun _ : Fin n => α) σ).symm x) i = x (σ i)
              rw [Equiv.piCongrLeft_symm_apply]
            convert this using 1 <;> funext x <;> simp [heq, Function.comp_def])
    _ = _ := by
      simp only [integral_single_perm μ, integral_singleRaw μ F G hint,
        sum_const, card_univ, Fintype.card_perm, Fintype.card_fin,
        nsmul_eq_mul]

end
end CatalanMeasure
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
