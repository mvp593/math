/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
module

public import Submission.CatalanMeasure.DetExpansion
public import Submission.CatalanMeasure.GroupedRowCauchyBinetRing
public import Mathlib.LinearAlgebra.Matrix.Polynomial

@[expose] public section

open Finset Polynomial

namespace CatalanMeasure
noncomputable section

variable {n J : ℕ}

/-- Polynomial weight attached to choosing atom `a` in column `k`. -/
def polyAtomWeight (β : Fin J → Fin n → ℝ) (o : Option (Fin J)) (k : Fin n) : ℝ[X] :=
  o.elim 1 (fun a => X * C (β a k))

/-- The columns in which a choice function selects an atom. -/
def atomSupport (f : Fin n → Option (Fin J)) : Finset (Fin n) :=
  univ.filter fun k => (f k).isSome

/-- Product of the scalar coefficients selected by `f`. -/
def atomBetaProduct (β : Fin J → Fin n → ℝ) (f : Fin n → Option (Fin J)) : ℝ :=
  ∏ k, (f k).elim 1 (fun a => β a k)

/-- Multilinear determinant expansion for a polynomial rank-`J` perturbation.

This is the polynomial-valued version of `det_add_atoms`; each selected column contributes one
factor of `X`, so the support cardinality records the order of the term. -/
theorem det_add_atoms_poly (A : Matrix (Fin n) (Fin n) ℝ) (Φ : Fin n → Fin J → ℝ)
    (β : Fin J → Fin n → ℝ) :
    (Matrix.of fun r k => C (A r k) + X * C (∑ a, Φ r a * β a k)).det =
      ∑ f : Fin n → Option (Fin J),
        (∏ k, polyAtomWeight β (f k) k) * C ((atomMatrix A Φ f).det) := by
  classical
  let V : Fin n → Option (Fin J) → (Fin n → ℝ[X]) := fun k o r =>
    o.elim (C (A r k)) (fun a => C (Φ r a))
  have hcol : (Matrix.of fun r k => C (A r k) + X * C (∑ a, Φ r a * β a k)).transpose =
      fun k => ∑ o : Option (Fin J), polyAtomWeight β o k • V k o := by
    funext k r
    simp only [Matrix.transpose_apply, Matrix.of_apply, Fintype.sum_option, polyAtomWeight, V,
      Option.elim, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, one_mul, mul_sum,
      map_sum, map_mul]
    congr 1
    apply sum_congr rfl
    intro a _
    ring
  rw [← Matrix.det_transpose, hcol]
  change Matrix.detRowAlternating (fun k => ∑ o : Option (Fin J),
    polyAtomWeight β o k • V k o) = _
  have hms := (Matrix.detRowAlternating (R := ℝ[X]) (n := Fin n)).toMultilinearMap.map_sum
    (fun k o => polyAtomWeight β o k • V k o)
  rw [AlternatingMap.coe_multilinearMap] at hms
  rw [hms]
  apply sum_congr rfl
  intro f _
  have hsm := (Matrix.detRowAlternating (R := ℝ[X]) (n := Fin n)).toMultilinearMap.map_smul_univ
    (fun k => polyAtomWeight β (f k) k) (fun k => V k (f k))
  rw [AlternatingMap.coe_multilinearMap] at hsm
  rw [hsm, smul_eq_mul]
  congr 1
  change (Matrix.of fun k r => V k (f k) r).det = C ((atomMatrix A Φ f).det)
  have hmat : (Matrix.of fun k r => V k (f k) r) = (atomMatrix A Φ f).transpose.map C := by
    ext r k
    rcases hfk : f r with _ | a <;> simp [V, atomMatrix, hfk]
  rw [hmat]
  rw [Matrix.transpose_map, Matrix.det_transpose]
  exact (RingHom.map_det (C : ℝ →+* ℝ[X]) (atomMatrix A Φ f)).symm

/-- Exact coefficient identity for the degree-`m` slice of a rank-`J` determinant perturbation.

The sum is still indexed by columnwise atom choices, but terms are grouped by their exact degree.
This isolates the algebraic order-selection step independently of any contour estimate. -/
theorem coeff_det_add_atoms_poly (A : Matrix (Fin n) (Fin n) ℝ) (Φ : Fin n → Fin J → ℝ)
    (β : Fin J → Fin n → ℝ) (m : ℕ) :
    ((Matrix.of fun r k => C (A r k) + X * C (∑ a, Φ r a * β a k)).det).coeff m =
      ∑ f : Fin n → Option (Fin J),
        (X ^ (atomSupport f).card *
          C (atomBetaProduct β f * (atomMatrix A Φ f).det)).coeff m := by
  classical
  rw [det_add_atoms_poly]
  rw [finsetSum_coeff]
  apply sum_congr rfl
  intro f _
  let S := atomSupport f
  have hprod : (∏ k, polyAtomWeight β (f k) k) = X ^ S.card * C (atomBetaProduct β f) := by
    calc
      (∏ k, polyAtomWeight β (f k) k) =
          ∏ k, (if k ∈ S then X else 1) * C ((f k).elim 1 (fun a => β a k)) := by
            apply prod_congr rfl
            intro k hk
            rcases hfk : f k with _ | a
            · simp [polyAtomWeight, atomSupport, S, hfk]
            · simp [polyAtomWeight, atomSupport, S, hfk]
      _ = (∏ k, if k ∈ S then X else 1) *
          ∏ k, C ((f k).elim 1 (fun a => β a k)) := prod_mul_distrib
      _ = X ^ S.card * C (atomBetaProduct β f) := by
          rw [Finset.prod_ite_mem_eq]
          simp [atomBetaProduct, S, map_prod]
  rw [hprod, mul_assoc]
  congr 1
  rw [← C_mul]

private theorem coeff_X_pow_mul_C_ite (c : ℝ) (k m : ℕ) :
    (X ^ k * C c : ℝ[X]).coeff m = if k = m then c else 0 := by
  rw [coeff_X_pow_mul']
  by_cases h : k = m
  · subst m
    simp
  · by_cases hle : k ≤ m
    · have hpos : m - k ≠ 0 := by omega
      simp [h, hle, coeff_C, hpos]
    · simp [h, hle]

/-- The same coefficient identity with the order condition made explicit. -/
theorem coeff_det_add_atoms_poly_order (A : Matrix (Fin n) (Fin n) ℝ)
    (Φ : Fin n → Fin J → ℝ) (β : Fin J → Fin n → ℝ) (m : ℕ) :
    ((Matrix.of fun r k => C (A r k) + X * C (∑ a, Φ r a * β a k)).det).coeff m =
      ∑ f : Fin n → Option (Fin J),
        if (atomSupport f).card = m then
          atomBetaProduct β f * (atomMatrix A Φ f).det else 0 := by
  rw [coeff_det_add_atoms_poly]
  apply sum_congr rfl
  intro f _
  rw [coeff_X_pow_mul_C_ite]

/-- The row version of `atomMatrix`: a row either comes from the base matrix or from one
of the atom rows. -/
def rowAtomMatrix (A : Matrix (Fin n) (Fin n) ℝ) (W : Fin J → Fin n → ℝ)
    (f : Fin n → Option (Fin J)) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun r k => (f r).elim (A r k) (fun a => W a k)

/-- Reusing one atom in two selected rows makes the selected-row determinant vanish. -/
theorem rowAtomMatrix_det_eq_zero_of_repeated_atom
    (A : Matrix (Fin n) (Fin n) ℝ) (W : Fin J → Fin n → ℝ)
    (f : Fin n → Option (Fin J)) {i j : Fin n} (hij : i ≠ j) {a : Fin J}
    (hi : f i = some a) (hj : f j = some a) : (rowAtomMatrix A W f).det = 0 := by
  apply Matrix.det_zero_of_row_eq hij
  ext k
  simp [rowAtomMatrix, hi, hj]

/-- Expand a finite-rank perturbation by rows instead of columns. This form exposes the
atom-row determinant needed for a joint, rather than columnwise, estimate. -/
theorem det_add_atoms_poly_rows (A : Matrix (Fin n) (Fin n) ℝ)
    (U : Fin n → Fin J → ℝ) (W : Fin J → Fin n → ℝ) :
    (Matrix.of fun r k => C (A r k) + X * C (∑ a, U r a * W a k)).det =
      ∑ f : Fin n → Option (Fin J),
        (∏ r, polyAtomWeight (fun a r => U r a) (f r) r) *
          C ((rowAtomMatrix A W f).det) := by
  classical
  have h := det_add_atoms_poly (A := A.transpose)
    (Φ := fun r a => W a r) (β := fun a r => U r a)
  have hmat : (Matrix.of fun r k => C (A.transpose r k) +
      X * C (∑ a, W a r * U k a)) =
      (Matrix.of fun r k => C (A r k) + X * C (∑ a, U r a * W a k)).transpose := by
    apply Matrix.ext
    intro r
    intro k
    simp only [Matrix.transpose_apply, Matrix.of_apply]
    have hs : (∑ a, W a r * U k a) = ∑ a, U k a * W a r := by
      apply sum_congr rfl
      intro a _
      ring
    rw [hs]
  rw [hmat, Matrix.det_transpose] at h
  have hrow (f : Fin n → Option (Fin J)) :
      atomMatrix A.transpose (fun r a => W a r) f = (rowAtomMatrix A W f).transpose := by
    ext r k
    rcases hfr : f r with _ | a <;> simp [rowAtomMatrix, atomMatrix, hfr]
  simp_rw [hrow, Matrix.det_transpose] at h
  exact h

/-- The degree-`m` coefficient expanded by selected rows. -/
theorem coeff_det_add_atoms_poly_rows_order (A : Matrix (Fin n) (Fin n) ℝ)
    (U : Fin n → Fin J → ℝ) (W : Fin J → Fin n → ℝ) (m : ℕ) :
    ((Matrix.of fun r k => C (A r k) + X * C (∑ a, U r a * W a k)).det).coeff m =
      ∑ f : Fin n → Option (Fin J),
        if (atomSupport f).card = m then
          (∏ r, (f r).elim 1 (fun a => U r a)) * (rowAtomMatrix A W f).det else 0 := by
  rw [coeff_det_add_atoms_poly_rows_order_ring]
  apply sum_congr rfl
  intro f hf
  simp only [atomSupport, rowAtomMatrix, rowAtomMatrixRing]
  rfl

end
end CatalanMeasure
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
