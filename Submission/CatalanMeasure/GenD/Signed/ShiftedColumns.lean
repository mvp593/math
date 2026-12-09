/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
module

public import Submission.CatalanMeasure.GenD.Signed.VandermondeScaling
public import Mathlib.Algebra.Polynomial.Roots

@[expose] public section

namespace CatalanMeasure

open Finset Polynomial Matrix

noncomputable section

/-- Coefficient matrix for the basis x^k (1-dx)^(n-1-k). -/
def shiftedColumnBasis (n : ℕ) (d : ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun j k => (X ^ (k : ℕ) * (1 - C d * X) ^ (n-1-k)).coeff j

theorem det_shiftedColumnBasis (n : ℕ) (d : ℝ) : (shiftedColumnBasis n d).det = 1 := by
  classical
  rw [Matrix.det_of_isLowerTriangular]
  · apply prod_eq_one
    intro k _
    simp [shiftedColumnBasis, coeff_X_pow_mul', coeff_zero_eq_eval_zero]
  · intro i j hij
    change (i : ℕ) < (j : ℕ) at hij
    have h : ¬ j ≤ i := not_le.mpr (show i < j from hij)
    simp [shiftedColumnBasis, coeff_X_pow_mul', h]

/-- The transformation preserves every full determinant, including perturbations. -/
theorem det_mul_shiftedColumnBasis {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (d : ℝ) :
    (A * shiftedColumnBasis n d).det = A.det := by
  rw [Matrix.det_mul, det_shiftedColumnBasis, mul_one]

theorem eval_shiftedColumnBasis {n : ℕ} (d x : ℝ) (k : Fin n) :
    ∑ j : Fin n, x ^ (j : ℕ) * shiftedColumnBasis n d j k =
      x ^ (k : ℕ) * (1-d*x) ^ (n-1-k) := by
  let P : ℝ[X] := X ^ (k : ℕ) * (1-C d * X) ^ (n-1-k)
  have hlin : ((1 : ℝ[X]) - C d * X).natDegree ≤ 1 := by
    apply (natDegree_sub_le _ _).trans
    simpa using (natDegree_C_mul_le d (X : ℝ[X]))
  have hdeg : P.natDegree < n := by
    refine lt_of_le_of_lt (natDegree_mul_le.trans (Nat.add_le_add (le_of_eq (natDegree_X_pow _))
      (natDegree_pow_le.trans (Nat.mul_le_mul_left _ hlin)))) ?_
    simp only [Nat.mul_one]
    omega
  have h := eval_eq_sum_range' hdeg x
  rw [Finset.sum_range] at h
  simpa only [P, eval_mul, eval_pow, eval_X, eval_sub, eval_one, eval_C,
    shiftedColumnBasis, Matrix.of_apply, mul_comm (x ^ _) _] using h.symm

private theorem shifted_vandermonde {p : ℕ} (s : Fin p → ℝ) (d : ℝ) :
    (Matrix.of fun l k : Fin p => s l ^ (k : ℕ) * (1-d*s l) ^ (p-1-k)).det =
      (Matrix.vandermonde s).det := by
  have he : Matrix.of (fun l k : Fin p => s l ^ (k : ℕ) * (1-d*s l) ^ (p-1-k)) =
      Matrix.vandermonde s * shiftedColumnBasis p d := by
    ext l k
    exact (eval_shiftedColumnBasis d (s l) k).symm
  rw [he, det_mul_shiftedColumnBasis]

private theorem shifted_entry {D k : ℕ} (hk : k ≤ D) (s a : ℝ) (ha : a ≠ 0) :
    a ^ D * (s/a) ^ k = s ^ k * a ^ (D-k) := by
  rw [div_pow, ← Nat.sub_add_cancel hk, pow_add]
  rw [Nat.sub_add_cancel hk]
  field_simp

/-- Reversing the basis polynomials at the common degree n-1 gives
the translated powers (x-d)^(n-1-k) of the keyhole numerator. -/
theorem reverse_shiftedColumnBasis {n : ℕ} (d : ℝ) (k : Fin n) :
    (∑ j : Fin n, C (shiftedColumnBasis n d j k) * X ^ (n-1-j)) =
      (X-C d) ^ (n-1-k) := by
  classical
  apply Polynomial.eq_of_infinite_eval_eq
  apply (Set.Ioi_infinite (0 : ℝ)).mono
  intro x hx
  have hx' : x ≠ 0 := (show 0 < x from hx).ne'
  change Polynomial.eval x _ = Polynomial.eval x _
  simp only [eval_finsetSum, eval_mul, eval_C, eval_pow, eval_X, eval_sub]
  have hr := congrArg (fun y : ℝ => x ^ (n-1) * y) (eval_shiftedColumnBasis d (1/x) k)
  rw [mul_sum] at hr
  have hpow (j : Fin n) : x^(n-1) * (1/x)^(j : ℕ) = x^(n-1-j) := by
    simpa using shifted_entry (D := n-1) (show (j : ℕ) ≤ n-1 by omega) 1 x hx'
  simp_rw [← mul_assoc, hpow] at hr
  rw [← mul_pow] at hr
  have hxd : x * (1 - d * (1/x)) = x-d := by field_simp
  simpa only [hxd, mul_comm (x ^ _) _] using hr

/-- All minors of the shifted basis obey the original free-node field bound
when d = 1/4, uniformly in the missing columns. -/
theorem shifted_minor_le {p n : ℕ} (s : Fin p → ℝ) (d : ℝ)
    (hs : ∀ l, 0 ≤ s l) (ha : ∀ l, 0 < 1-d*s l)
    (E : Fin p → ℕ) (hE : Function.Injective E) (hEn : ∀ i, E i < n) :
    |(Matrix.of fun l k : Fin p => s l ^ E k * (1-d*s l) ^ (n-1-E k)).det| ≤
      (∏ l, (1+(1-d)*s l)) ^ (n-p) * |(Matrix.vandermonde s).det| := by
  classical
  cases p with
  | zero => simp
  | succ p =>
    let a (l : Fin (p+1)) := 1-d*s l
    let y (l : Fin (p+1)) := s l/a l
    have hpn : p+1 ≤ n := by
      let f (i : Fin (p+1)) : Fin n := ⟨E i, hEn i⟩
      simpa using Fintype.card_le_of_injective f (fun i j h => hE (congrArg Fin.val h))
    have h := genVandermonde_scaled y (fun l => div_nonneg (hs l) (ha l).le) zero_lt_one E hE hEn
    simp only [one_pow, prod_const_one, one_mul, mul_one] at h
    have scale (D : ℕ) (e : Fin (p+1) → ℕ) (he : ∀ i, e i ≤ D) :
        (Matrix.of fun l k => s l ^ e k * a l ^ (D-e k)).det =
          (∏ l, a l) ^ D * (Matrix.of fun l k => y l ^ e k).det := by
      rw [← prod_pow]
      convert Matrix.det_mul_column (fun l => a l ^ D)
        (Matrix.of fun l k : Fin (p+1) => y l ^ e k) using 2
      ext l k
      exact (shifted_entry (he k) (s l) (a l) (ha l).ne').symm
    have hv := scale p (fun i => (i : ℕ)) (fun i => by omega)
    change _ = _ * (Matrix.vandermonde y).det at hv
    have hv' : (Matrix.vandermonde s).det = (∏ l, a l)^p * (Matrix.vandermonde y).det := by
      rw [← shifted_vandermonde s d]
      exact hv
    have hA : 0 ≤ ∏ l, a l := prod_nonneg fun l _ => (ha l).le
    have same (l : Fin (p+1)) : a l * (1+y l) = 1+(1-d)*s l := by
      dsimp [a, y]
      field_simp [(ha l).ne']
      ring
    change |(Matrix.of fun l k => s l ^ E k * a l ^ (n-1-E k)).det| ≤ _
    rw [scale (n-1) E (fun i => by have := hEn i; omega), abs_mul,
      abs_of_nonneg (pow_nonneg hA _), hv', abs_mul, abs_of_nonneg (pow_nonneg hA _)]
    calc
      _ ≤ (∏ l, a l) ^ (n-1) * ((∏ l, (1+y l)) ^ (n-(p+1)) * |(Matrix.vandermonde y).det|) :=
        mul_le_mul_of_nonneg_left h (pow_nonneg hA _)
      _ = _ := by
        have he : n-1 = (n-(p+1)) + p := by omega
        rw [he, pow_add]
        simp_rw [← same]
        rw [prod_mul_distrib, mul_pow]
        ring

end
end CatalanMeasure
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
