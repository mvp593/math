/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
module

public import Submission.CatalanMeasure.GenD.Analytic.AtomBase
public import Submission.CatalanMeasure.GenD.Signed.ShiftedColumns

@[expose] public section

namespace CatalanMeasure.GenD.Analytic

open Matrix Finset Polynomial Set MeasureTheory
open CatalanMeasure.Parametric OAI.InternalCatalan

noncomputable section

/-- Replacing selected rows by atom combinations commutes with a right column transform.
This lets a grouped selected-row determinant be moved to the unshifted coefficient basis. -/
theorem rowSelectedAtomMatrix_mul_right
    {n J : ℕ} (A B : Matrix (Fin n) (Fin n) ℝ)
    (U : Fin n → Fin J → ℝ) (W : Fin J → Fin n → ℝ) (S : Finset (Fin n)) :
    rowSelectedAtomMatrix (A * B) U (fun a k => ∑ l, W a l * B l k) S =
      rowSelectedAtomMatrix A U W S * B := by
  classical
  ext r k
  by_cases hr : r ∈ S
  · simp only [rowSelectedAtomMatrix, Matrix.of_apply, Matrix.mul_apply, if_pos hr]
    calc
      (∑ a, U r a * ∑ l, W a l * B l k) =
          ∑ a, ∑ l, U r a * W a l * B l k := by
            apply Finset.sum_congr rfl
            intro a ha
            rw [Finset.mul_sum]
            apply Finset.sum_congr rfl
            intro l hl
            ring
      _ = ∑ l, ∑ a, U r a * W a l * B l k := Finset.sum_comm
      _ = ∑ l, (∑ a, U r a * W a l) * B l k := by
            apply Finset.sum_congr rfl
            intro l hl
            rw [Finset.sum_mul]
  · simp only [rowSelectedAtomMatrix, Matrix.of_apply, Matrix.mul_apply, if_neg hr]

theorem det_rowSelectedAtomMatrix_mul_right_of_det_eq_one
    {n J : ℕ} (A B : Matrix (Fin n) (Fin n) ℝ)
    (U : Fin n → Fin J → ℝ) (W : Fin J → Fin n → ℝ) (S : Finset (Fin n))
    (hB : B.det = 1) :
    (rowSelectedAtomMatrix (A * B) U (fun a k => ∑ l, W a l * B l k) S).det =
      (rowSelectedAtomMatrix A U W S).det := by
  rw [rowSelectedAtomMatrix_mul_right, Matrix.det_mul, hB, mul_one]

theorem det_rowSelectedAtomMatrix_shiftedColumnBasis
    {n J : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (U : Fin n → Fin J → ℝ) (W : Fin J → Fin n → ℝ) (S : Finset (Fin n))
    (d : ℝ) :
    (rowSelectedAtomMatrix (A * shiftedColumnBasis n d) U
      (fun a k => ∑ l, W a l * shiftedColumnBasis n d l k) S).det =
      (rowSelectedAtomMatrix A U W S).det := by
  apply det_rowSelectedAtomMatrix_mul_right_of_det_eq_one
  exact det_shiftedColumnBasis n d

theorem shifted_perturbation {n j : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (V : Matrix (Fin n) (Fin j) ℝ) (W : Matrix (Fin j) (Fin n) ℝ) (x d : ℝ) :
    (A + x • (V*W)).det =
      (A*shiftedColumnBasis n d + x • (V*(W*shiftedColumnBasis n d))).det := by
  rw [← det_mul_shiftedColumnBasis (A + x • (V*W)) d, Matrix.add_mul, Matrix.smul_mul, Matrix.mul_assoc]

/-- The shifted matrices still evaluate the original arithmetic polynomial. -/
theorem shifted_node_delta (P : Parameters) (hP : Admissible P)
    (τ : (N : ℕ) → Fin ((P.n0 - P.g0) * N) → ℝ)
    (hτinj : ∀ N, Function.Injective (τ N))
    (hτzero : ∀ N i, τ N i ≠ 0) (hτone : ∀ N i, τ N i ≠ 1)
    {N : ℕ} (hN : 0 < N) (x d : ℝ) :
    aeval x (deltaPoly P N) =
      (realBaseMatrix P N * shiftedColumnBasis (P.n N) d +
        (x-catalan) • (Matrix.of (nodeAtomVectors P τ N) *
          (Matrix.of (nodeAtomWeights P τ N) * shiftedColumnBasis (P.n N) d))).det := by
  rw [node_delta_matrix_eq P hP τ hτinj hτzero hτone hN x]
  exact shifted_perturbation _ _ _ _ _

def shiftedFilter (P : Parameters) (N k : ℕ) (d : ℝ) : ℝ[X] :=
  Parametric.filteredColumn P N k * (1-C d * X)^(P.n N-1-k)

theorem shifted_base_entry (P : Parameters) (N : ℕ) (r k : Fin (P.n N)) (d : ℝ) :
    (realBaseMatrix P N * shiftedColumnBasis (P.n N) d) r k =
      ∫ z : ℝ×ℝ, realRowAmplitude P N r z.1 * (shiftedFilter P N k d).eval z.2 / (1-z.1*z.2)
        ∂realPlaceMeasure.prod (volume.restrict (Ioo (0 : ℝ) 1)) := by
  let μ := realPlaceMeasure.prod (volume.restrict (Ioo (0 : ℝ) 1))
  let f (j : Fin (P.n N)) (z : ℝ×ℝ) :=
    realRowAmplitude P N r z.1 * (Parametric.filteredColumn P N j).eval z.2 / (1-z.1*z.2)
  let c (j : Fin (P.n N)) := shiftedColumnBasis (P.n N) d j k
  have hInt (j : Fin (P.n N)) : Integrable (fun z => f j z * c j) μ :=
    (integrable_realPlaceRow P N r (Parametric.filteredColumn P N j)).mul_const _
  have hPnt (z : ℝ×ℝ) : (∑ j : Fin (P.n N), f j z * c j) =
      realRowAmplitude P N r z.1 * (shiftedFilter P N k d).eval z.2 / (1-z.1*z.2) := by
    dsimp [f, c, shiftedFilter, Parametric.filteredColumn]
    simp only [eval_mul, eval_pow, eval_X, eval_sub, eval_one, eval_C, pow_add]
    have h := eval_shiftedColumnBasis d z.2 k
    calc
      _ = (realRowAmplitude P N r z.1 * z.2^(P.b N) * (1-z.2)^(P.q N) / (1-z.1*z.2)) *
        ∑ j : Fin (P.n N), z.2^(j : ℕ) * shiftedColumnBasis (P.n N) d j k := by
          rw [mul_sum]
          apply sum_congr rfl
          intro j _
          ring
      _ = _ := by rw [h]; ring
  change _ = ∫ z, _ ∂μ
  simp_rw [← hPnt]
  rw [integral_finsetSum _ (fun j _ => hInt j), Matrix.mul_apply]
  apply sum_congr rfl
  intro j _
  rw [integral_mul_const]
  congr 1
  exact realEntry_eq_realPlace_product P N r j

/-- The shifted base entry in the variable order used by the mixed-majorant adapter:
the coefficient-column function is the first product coordinate and the physical row
amplitude is the second. This is just product-measure swap plus symmetry of the Cauchy kernel. -/
theorem shifted_base_entry_swapped (P : Parameters) (N : ℕ)
    (r k : Fin (P.n N)) (d : ℝ) :
    (realBaseMatrix P N * shiftedColumnBasis (P.n N) d) r k =
      ∫ z : ℝ × ℝ,
        (shiftedFilter P N k.val d).eval z.1 *
          (realRowAmplitude P N r.val z.2 * paramPinKernel z.1 z.2)
        ∂((volume.restrict (Ioo (0 : ℝ) 1)).prod realPlaceMeasure) := by
  rw [shifted_base_entry]
  let f : ℝ × ℝ → ℝ := fun z =>
    realRowAmplitude P N r.val z.1 *
      ((shiftedFilter P N k.val d).eval z.2 / (1-z.1*z.2))
  have hswap := MeasureTheory.integral_prod_swap
    (μ := realPlaceMeasure) (ν := volume.restrict (Ioo (0 : ℝ) 1)) f
  have hfun (z : ℝ × ℝ) : f z.swap =
      (shiftedFilter P N k.val d).eval z.1 *
        (realRowAmplitude P N r.val z.2 * paramPinKernel z.1 z.2) := by
    simp only [f, Prod.swap, paramPinKernel]
    ring
  calc
    _ = ∫ z : ℝ × ℝ, f z ∂(realPlaceMeasure.prod (volume.restrict (Ioo (0 : ℝ) 1))) := by
      apply MeasureTheory.integral_congr_ae
      exact Filter.Eventually.of_forall fun z => by dsimp [f]; ring
    _ = ∫ z : ℝ × ℝ, f z.swap ∂((volume.restrict (Ioo (0 : ℝ) 1)).prod realPlaceMeasure) :=
          hswap.symm
    _ = _ := by
      apply MeasureTheory.integral_congr_ae
      exact Filter.Eventually.of_forall hfun

end
end CatalanMeasure.GenD.Analytic
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
