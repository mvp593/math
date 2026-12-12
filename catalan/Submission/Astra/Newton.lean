/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import Submission.Astra.Projection
import Submission.CatalanMeasure.GenVandermondeSharp

namespace Astra
open Matrix Polynomial Finset CatalanMeasure
noncomputable section
variable {p m n : ℕ}

def van (s : Fin p → ℝ) : ℝ[X] := ∏ i, (X-C (s i))

theorem van_monic (s : Fin p → ℝ) : (van s).Monic :=
  monic_prod_of_monic _ _ fun i _ => monic_X_sub_C _

theorem van_degree (s : Fin p → ℝ) : (van s).natDegree = p := by
  rw [van, natDegree_prod_of_monic _ _ fun i _ => monic_X_sub_C _]; simp

theorem van_degree_lt (h : p+m=n) (s : Fin p → ℝ) (j : Fin m) :
    (van s * X^(j : ℕ)).natDegree < n := by
  rw [natDegree_mul_X_pow _ (van_monic s).ne_zero, van_degree]; omega

def residual (s : Fin p → ℝ) (W : Mat m n) : Mat m m :=
  of fun a j => ∑ k : Fin n, W a k * (van s * X^(j : ℕ)).coeff k

/-- A full evaluation block and a block of arbitrary linear functionals. The monic
change of polynomial basis creates zeros above the residual weight determinant. -/
theorem newton_det (h : p+m=n) (s b : Fin p → ℝ) (W : Mat m n) :
    (rows h (of fun i k => b i * s i ^ (k : ℕ)) W).det =
      (of fun i k : Fin p => b i * s i ^ (k : ℕ)).det * (residual s W).det := by
  let P := van s
  have hPmonic : P.Monic := van_monic s
  have hPdeg : P.natDegree = p := van_degree s
  have hPeval (i) : P.eval (s i) = 0 := by
    rw [show P = van s from rfl,van,eval_prod]
    exact prod_eq_zero (mem_univ i) (by simp)
  let ρ := order h
  have hρl : ∀ j : Fin p, ((ρ (Sum.inl j) : Fin n) : ℕ) = j := fun j => by simp [ρ,order]
  have hρr : ∀ i : Fin m, ((ρ (Sum.inr i) : Fin n) : ℕ) = p + i := fun i => by simp [ρ,order]
  let Γ : Matrix (Fin n) (Fin p ⊕ Fin m) ℝ := sharpGamma P
  have hΓρ : Γ.submatrix ρ id = Matrix.fromBlocks 1 (Matrix.of fun b i => (P * X ^ (i : ℕ)).coeff
      ((ρ (Sum.inl b) : Fin n) : ℕ)) 0
      (Matrix.of fun j i => (P * X ^ (i : ℕ)).coeff (p + j)) := by
    ext (b | j) (b' | i)
    · rw [Matrix.fromBlocks_apply₁₁, Matrix.one_apply]
      show Γ (ρ (Sum.inl b)) (Sum.inl b') = _
      rw [show Γ = sharpGamma P from rfl, sharpGamma_inl, hρl]
      by_cases he : b = b'
      · subst he; simp
      · rw [if_neg (fun h' => he (Fin.ext h')), if_neg he]
    · rfl
    · rw [Matrix.fromBlocks_apply₂₁, Matrix.zero_apply]
      show Γ (ρ (Sum.inr j)) (Sum.inl b') = _
      rw [show Γ = sharpGamma P from rfl, sharpGamma_inl, hρr]
      exact if_neg (by have := b'.isLt; omega)
    · rw [Matrix.fromBlocks_apply₂₂, Matrix.of_apply]
      show Γ (ρ (Sum.inr j)) (Sum.inr i) = _
      rw [show Γ = sharpGamma P from rfl, sharpGamma_inr, hρr]
  have hΓ22 : (Matrix.of fun j i : Fin m => (P * X ^ (i : ℕ)).coeff (p + j)).det = 1 := by
    rw [Matrix.det_of_upperTriangular]
    · apply prod_eq_one
      intro i _
      rw [Matrix.of_apply, coeff_mul_X_pow', if_pos (show (i : ℕ) ≤ p + i by omega),
        show p + (i : ℕ) - i = p by omega, ← hPdeg]
      exact hPmonic.coeff_natDegree
    · intro j i hij
      rw [Matrix.of_apply, coeff_mul_X_pow']
      split_ifs with he
      · apply coeff_eq_zero_of_natDegree_lt
        rw [hPdeg]
        have : (i : ℕ) < j := hij
        omega
      · rfl
  let Ω := fromRows (of fun i (k : Fin n) => b i * s i ^ (k : ℕ)) W
  have hΩΓ : Ω * Γ = fromBlocks (of fun i k : Fin p => b i * s i ^ (k : ℕ)) 0
      (of fun j i => ∑ a : Fin n, W j a * Γ a (.inl i)) (residual s W) := by
    ext (l|j) (k|i)
    · rw [fromBlocks_apply₁₁,mul_apply,of_apply]
      have hk : (k : ℕ) < n := by omega
      rw [sum_eq_single (⟨k,hk⟩ : Fin n)]
      · simp [Ω,Γ]
      · intro a _ ha
        simp [Γ, show (a:ℕ) ≠ k from fun hh => ha (Fin.ext hh)]
      · simp
    · rw [fromBlocks_apply₁₂,mul_apply,Matrix.zero_apply]
      have hev := eval_eq_sum_range' (van_degree_lt h s i) (s l)
      rw [eval_mul,show (van s).eval (s l) = 0 from hPeval l,zero_mul,Finset.sum_range] at hev
      rw [← mul_zero (b l), hev, mul_sum]
      apply sum_congr rfl; intro a _
      simp only [Ω,Γ,P,sharpGamma_inr,fromRows_apply_inl,of_apply]; ring
    · rfl
    · rfl
  have hprod : Ω.submatrix id ρ * Γ.submatrix ρ id = Ω * Γ :=
    submatrix_mul_equiv Ω Γ id ρ id
  have hdet : (Γ.submatrix ρ id).det = 1 := by rw [hΓρ,det_fromBlocks_zero₂₁,det_one,hΓ22,one_mul]
  have he : (rows h (of fun i k => b i * s i ^ (k : ℕ)) W).submatrix ρ ρ = Ω.submatrix id ρ := by
    ext i j; simp only [rows, submatrix_apply, show order h = ρ from rfl, Equiv.symm_apply_apply]; rfl
  rw [← det_submatrix_equiv_self ρ, he, ← mul_one (Ω.submatrix id ρ).det, ← hdet, ← det_mul,
    hprod,hΩΓ,det_fromBlocks_zero₁₂]
end
end Astra
#print axioms Astra.newton_det
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
