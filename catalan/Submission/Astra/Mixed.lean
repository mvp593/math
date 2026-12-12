/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import Submission.Astra.Projection
import Submission.CatalanMeasure.MixedArbitraryAtoms

namespace Astra
open Matrix MeasureTheory Finset CatalanMeasure
noncomputable section
variable {p m n : ℕ}

def joint (h : p+m=n) (F : Fin (p+m) → ℝ → ℝ) (V : Fin (p+m) → Fin m → ℝ)
    (G : Fin n → ℝ → ℝ) (K : ℝ → ℝ → ℝ) (W : Mat m n) (t s : Fin p → ℝ) :=
  rowDetWithAtoms F V t * (of fun i j : Fin p => K (t i) (s j)).det *
    (rows h (of fun i k => G k (s i)) W).det

theorem mixed_bound (h : p+m=n) (A : Mat n n) (U : Mat n m) (W : Mat m n)
    (μ ν : Measure ℝ) [IsFiniteMeasure μ] [IsFiniteMeasure ν] [NullSingletonClass μ]
    (F : Fin (p+m) → ℝ → ℝ) (V : Fin (p+m) → Fin m → ℝ)
    (G : Fin n → ℝ → ℝ) (K : ℝ → ℝ → ℝ) (Bd : ℝ) (hBd : 0 ≤ Bd)
    (hv : ∀ r j, U (finCongr h r) j = V r j)
    (ha : ∀ r k, A (finCongr h r) k = ∫ z : ℝ × ℝ, F r z.1 * (G k z.2 * K z.1 z.2) ∂μ.prod ν)
    (hint : ∀ r k, Integrable (fun z : ℝ × ℝ => F r z.1 * (G k z.2 * K z.1 z.2)) (μ.prod ν))
    (hpoint : ∀ᵐ w ∂pairMeasure μ ν p, |joint h F V G K W w.1 w.2| ≤ Bd) :
    |border A U W| ≤ Bd * (pairMeasure μ ν p).real Set.univ := by
  classical
  by_cases hb : border A U W = 0
  · rw [hb,abs_zero]; exact mul_nonneg hBd measureReal_nonneg
  obtain ⟨L,D,hD,hd,he⟩ := project h A U W hb
  let g (i : Fin p) (x : ℝ) := ∑ k, G k x * L k i
  let f (r : Fin (p+m)) (k : Fin n) (z : ℝ × ℝ) := F r z.1 * (G k z.2 * K z.1 z.2)
  have hg (r : Fin (p+m)) (i : Fin p) (z : ℝ × ℝ) : F r z.1 * (g i z.2 * K z.1 z.2) =
      ∑ k, f r k z * L k i := by
    dsimp [g,f]; rw [sum_mul,mul_sum]; apply sum_congr rfl; intros; ring
  have ht (r i) : Integrable (fun z : ℝ × ℝ => F r z.1 * (g i z.2 * K z.1 z.2)) (μ.prod ν) := by
    simp_rw [hg r i]; exact integrable_finsetSum _ (fun k _ => (hint r k).mul_const _)
  have hmat : mixedMatrixWithAtoms μ ν F V g K = (cols h (A*L) U).submatrix (finCongr h) (finCongr h) := by
    ext r c
    obtain ⟨c,rfl⟩ := finSumFinEquiv.surjective c
    change _ = fromCols (A*L) U (finCongr h r) ((order h).symm (order h c))
    rw [Equiv.symm_apply_apply]
    cases c with
    | inl i =>
      simp only [mixedMatrixWithAtoms,of_apply,finSumFinEquiv_apply_left,Fin.addCases_left,fromCols_apply_inl]
      simp_rw [hg r i]
      rw [integral_finsetSum _ (fun k _ => (hint r k).mul_const _),Matrix.mul_apply]
      apply sum_congr rfl; intro k _; rw [ha, integral_mul_const]
    | inr j => simp [mixedMatrixWithAtoms]; exact (hv r j).symm
  have hpt : ∀ᵐ w ∂pairMeasure μ ν p, |mixedDoubleWithAtoms F V g K w.1 w.2| * 1 ≤ Bd * D := by
    filter_upwards [hpoint] with w hw
    refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right hw hD.le)
    unfold mixedDoubleWithAtoms joint
    rw [mul_one,abs_mul,abs_mul _ (rows _ _ _).det, mul_assoc, he]
    rfl
  have hbound := abs_det_mixedMatrixWithAtoms_mul_weight_le μ ν F V g K zero_le_one ht hpt
  rw [hmat,det_submatrix_equiv_self,mul_one,← hd,mul_right_comm Bd D] at hbound
  exact le_of_mul_le_mul_right hbound hD
end
end Astra
#print axioms Astra.mixed_bound
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
