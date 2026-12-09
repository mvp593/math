/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
module

public import Submission.CatalanMeasure.Quadrature

@[expose] public section

open Matrix Polynomial

namespace CatalanMeasure

/-- An evaluation determinant of degree-bounded polynomial rows factors exactly into the
determinant of their coefficient rows and the Vandermonde of the query nodes. -/
theorem det_eval_poly_rows_eq_coeff_mul_vandermonde {J : ℕ}
    (P : Fin J → ℂ[X]) (z : Fin J → ℂ)
    (hdeg : ∀ i, (P i).natDegree < J) :
    (Matrix.of fun i j => (P i).eval (z j)).det =
      (Matrix.of fun (i k : Fin J) => (P i).coeff (k : ℕ)).det *
        (Matrix.vandermonde z).det := by
  classical
  let Cmat : Matrix (Fin J) (Fin J) ℂ := fun i k => (P i).coeff (k : ℕ)
  let Vmat (x : Fin J → ℂ) : Matrix (Fin J) (Fin J) ℂ :=
    fun k j => x j ^ (k : ℕ)
  have heval (x : Fin J → ℂ) :
      Matrix.of (fun i j => (P i).eval (x j)) = Cmat * Vmat x := by
    ext i j
    change (P i).eval (x j) = _
    rw [Matrix.mul_apply, Polynomial.eval_eq_sum_range' (hdeg i) (x j),
      ← Fin.sum_univ_eq_sum_range (fun k : ℕ => (P i).coeff k * (x j)^k)]
  have he := congrArg Matrix.det (heval z)
  rw [Matrix.det_mul] at he
  have hv : (Vmat z).det = (Matrix.vandermonde z).det := by
    rw [show Vmat z = (Matrix.vandermonde z)ᵀ by
      ext k j
      simp [Vmat, Matrix.vandermonde]]
    exact Matrix.det_transpose _
  rw [hv] at he
  exact he

/-- The coefficient/Vandermonde factorization holds for arbitrary polynomial rows after
reducing each row modulo the node polynomial. The remainder coefficient determinant is the
node-dependent quotient factor, so this removes the otherwise restrictive degree hypothesis
without asserting a bound on that quotient. -/
theorem det_eval_poly_rows_eq_remainder_coeff_mul_vandermonde {n : ℕ} (hn : 0 < n)
    (P : Fin n → ℂ[X]) (z : Fin n → ℂ) :
    (Matrix.of fun i j => (P i).eval (z j)).det =
      (Matrix.of fun (i k : Fin n) =>
        (P i %ₘ ∏ j : Fin n, (X - C (z j))).coeff (k : ℕ)).det *
        (Matrix.vandermonde z).det := by
  let D : ℂ[X] := ∏ j : Fin n, (X - C (z j))
  let R : Fin n → ℂ[X] := fun i => P i %ₘ D
  have hDmono : D.Monic := by
    dsimp [D]
    exact monic_prod_X_sub_C (fun j : Fin n => z j) Finset.univ
  have hDdeg : D.natDegree = n := by
    dsimp [D]
    rw [natDegree_finsetProd_X_sub_C_eq_card]
    simp
  have hDne : D ≠ 1 := by
    intro he
    have := congrArg natDegree he
    rw [hDdeg] at this
    simp at this
    omega
  have hdeg : ∀ i, (R i).natDegree < n := by
    intro i
    change (P i %ₘ D).natDegree < n
    have h := natDegree_modByMonic_lt (P i) hDmono hDne
    rw [hDdeg] at h
    exact h
  have heval : ∀ i j, (R i).eval (z j) = (P i).eval (z j) := by
    intro i j
    have hroot : D.eval (z j) = 0 := by
      dsimp [D]
      rw [eval_prod]
      apply Finset.prod_eq_zero (Finset.mem_univ j)
      simp
    have hroot' : Polynomial.eval₂ (RingHom.id ℂ) (z j) D = 0 := by
      simpa using hroot
    have h := eval₂_modByMonic_eq_self_of_root (f := RingHom.id ℂ) (p := P i) hroot'
    simpa [R] using h
  have heq : Matrix.of (fun i j => (R i).eval (z j)) =
      Matrix.of (fun i j => (P i).eval (z j)) := by
    ext i j
    exact heval i j
  rw [← heq]
  simpa [R, D] using det_eval_poly_rows_eq_coeff_mul_vandermonde R z hdeg

/-- Reduction modulo a positive-degree monic polynomial commutes with multiplying by a
constant polynomial. This scalar rule, together with `add_modByMonic`, lets interpolation
identities pass through the contour-node remainder operation. -/
theorem modByMonic_C_mul {c : ℂ} (p q : ℂ[X]) (hq : q.Monic)
    (hqpos : 0 < degree q) :
    (C c * p) %ₘ q = C c * (p %ₘ q) := by
  rw [mul_modByMonic]
  have hc : (C c) %ₘ q = C c :=
    (modByMonic_eq_self_iff hq).2 (lt_of_le_of_lt (degree_C_le (a := c)) hqpos)
  rw [hc]
  apply (modByMonic_eq_self_iff hq).2
  calc
    degree (C c * (p %ₘ q)) ≤ degree (C c) + degree (p %ₘ q) :=
      degree_mul_le (C c) (p %ₘ q)
    _ ≤ 0 + degree (p %ₘ q) := add_le_add_left (degree_C_le (a := c)) _
    _ < degree q := by simpa using degree_modByMonic_lt p hq

/-- A finite scalar-polynomial interpolation sum passes through a contour-node remainder.
Together with `rowP_restricted_interpolate`, this exposes the selected remainder rows as mixtures
of the remainders of one shared polynomial basis. -/
theorem modByMonic_sum_C_mul {ι : Type} [DecidableEq ι] (s : Finset ι)
    (c : ι → ℂ) (P : ι → ℂ[X]) (q : ℂ[X]) (hq : q.Monic)
    (hqpos : 0 < degree q) :
    (∑ a ∈ s, C (c a) * P a) %ₘ q = ∑ a ∈ s, C (c a) * (P a %ₘ q) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, add_modByMonic, ih,
      modByMonic_C_mul (c := c a) (P a) q hq hqpos]

theorem norm_det_eval_poly_rows_eq_remainder_coeff_mul_vandermonde {n : ℕ}
    (hn : 0 < n) (P : Fin n → ℂ[X]) (z : Fin n → ℂ) :
    ‖(Matrix.of fun i j => (P i).eval (z j)).det‖ =
      ‖(Matrix.of fun (i k : Fin n) =>
        (P i %ₘ ∏ j : Fin n, (X - C (z j))).coeff (k : ℕ)).det‖ *
        ‖(Matrix.vandermonde z).det‖ := by
  rw [det_eval_poly_rows_eq_remainder_coeff_mul_vandermonde hn P z, norm_mul]

/-- A remainder-coefficient bound gives the Vandermonde-scaled evaluation bound with no
restriction on the degrees of the original polynomial rows. The coefficient determinant is
allowed to depend on the query nodes through the node-polynomial remainders. -/
theorem norm_det_eval_poly_rows_le_of_remainder_coeff {n : ℕ} (hn : 0 < n)
    (P : Fin n → ℂ[X]) (z : Fin n → ℂ) {B : ℝ}
    (hB : ‖(Matrix.of fun (i k : Fin n) =>
      (P i %ₘ ∏ j : Fin n, (X - C (z j))).coeff (k : ℕ)).det‖ ≤ B) :
    ‖(Matrix.of fun i j => (P i).eval (z j)).det‖ ≤
      B * ‖(Matrix.vandermonde z).det‖ := by
  rw [norm_det_eval_poly_rows_eq_remainder_coeff_mul_vandermonde hn P z]
  exact mul_le_mul_of_nonneg_right hB (norm_nonneg _)

/-- Norm form of the coefficient/Vandermonde factorization, ready for a separate estimate on
the coefficient determinant. -/
theorem norm_det_eval_poly_rows_le_coeff_mul_vandermonde {J : ℕ}
    (P : Fin J → ℂ[X]) (z : Fin J → ℂ)
    (hdeg : ∀ i, (P i).natDegree < J) :
    ‖(Matrix.of fun i j => (P i).eval (z j)).det‖ ≤
      ‖(Matrix.of fun (i k : Fin J) => (P i).coeff (k : ℕ)).det‖ *
        ‖(Matrix.vandermonde z).det‖ := by
  rw [det_eval_poly_rows_eq_coeff_mul_vandermonde P z hdeg, norm_mul]

/-- The evaluation determinant of a complete Lagrange basis is the Vandermonde at the
query nodes times the reciprocal interpolation Vandermonde. The cross-multiplied form avoids
a separate nonzero-denominator hypothesis and is convenient on contour grids. -/
theorem det_quadBasis_eval_mul_vandermonde {J : ℕ}
    (τ : Fin J → ℝ) (z : Fin J → ℂ) (hτ : Function.Injective τ) :
    (Matrix.of fun i j =>
      (((OAI.InternalCatalan.quadBasis τ i).map (algebraMap ℝ ℂ)).eval (z j))).det *
        (Matrix.vandermonde (fun i => (τ i : ℂ))).det = (Matrix.vandermonde z).det := by
  classical
  let τC : Fin J → ℂ := fun i => (τ i : ℂ)
  let q : Fin J → ℂ[X] := fun i =>
    (OAI.InternalCatalan.quadBasis τ i).map (algebraMap ℝ ℂ)
  let Cmat : Matrix (Fin J) (Fin J) ℂ := fun i k => (q i).coeff k
  let Vmat (x : Fin J → ℂ) : Matrix (Fin J) (Fin J) ℂ :=
    fun k j => x j ^ (k : ℕ)
  have hdeg (i : Fin J) : (q i).natDegree < J := by
    have hb := Lagrange.natDegree_basis (s := Finset.univ) hτ.injOn
      (Finset.mem_univ i)
    have hb' : (OAI.InternalCatalan.quadBasis τ i).natDegree = J - 1 := by
      simpa [OAI.InternalCatalan.quadBasis, Fintype.card_fin] using hb
    have hpos : 0 < J := Fin.pos i
    have hlt : J - 1 < J := Nat.sub_lt hpos (by omega)
    dsimp [q]
    exact (natDegree_map_le).trans_lt (by rw [hb']; exact hlt)
  have heval (x : Fin J → ℂ) :
      Matrix.of (fun i j => (q i).eval (x j)) = Cmat * Vmat x := by
    ext i j
    change (q i).eval (x j) = _
    rw [Matrix.mul_apply]
    rw [Polynomial.eval_eq_sum_range' (hdeg i) (x j)]
    rw [← Fin.sum_univ_eq_sum_range (fun k : ℕ => (q i).coeff k * (x j)^k)]
  have hnodes : Matrix.of (fun i j => (q i).eval (τC j)) = 1 := by
    ext i j
    change (q i).eval (τC j) = if i = j then 1 else 0
    have heval : (q i).eval (τC j) =
        (((OAI.InternalCatalan.quadBasis τ i).eval (τ j) : ℝ) : ℂ) := by
      rw [Polynomial.eval_map,
        show τC j = algebraMap ℝ ℂ (τ j) by rfl,
        Polynomial.eval₂_at_apply]
      rfl
    rw [heval]
    by_cases hij : i = j
    · subst j
      simp [OAI.InternalCatalan.quadBasis, Lagrange.eval_basis_self hτ.injOn]
    · simp [hij, OAI.InternalCatalan.quadBasis,
        Lagrange.eval_basis_of_ne hij (Finset.mem_univ j)]
  have hEvalz := heval z
  have hEvalτ := heval τC
  rw [hnodes] at hEvalτ
  have hdetτ : Cmat.det * (Matrix.vandermonde τC).det = 1 := by
    have h := congrArg Matrix.det hEvalτ
    rw [Matrix.det_mul] at h
    have htranspose : (Vmat τC).det = (Matrix.vandermonde τC).det := by
      rw [show Vmat τC = (Matrix.vandermonde τC)ᵀ by
        ext k j
        simp [Vmat, Matrix.vandermonde]]
      exact Matrix.det_transpose _
    rw [htranspose] at h
    simpa using h.symm
  have hdetz :
      (Matrix.of fun i j => (q i).eval (z j)).det =
        Cmat.det * (Matrix.vandermonde z).det := by
    have h := congrArg Matrix.det hEvalz
    rw [Matrix.det_mul] at h
    have htranspose : (Vmat z).det = (Matrix.vandermonde z).det := by
      rw [show Vmat z = (Matrix.vandermonde z)ᵀ by
        ext k j
        simp [Vmat, Matrix.vandermonde]]
      exact Matrix.det_transpose _
    rw [htranspose] at h
    exact h
  change (Matrix.of fun i j => (q i).eval (z j)).det * _ = _
  rw [hdetz]
  calc
    Cmat.det * (Matrix.vandermonde z).det * (Matrix.vandermonde τC).det =
        (Cmat.det * (Matrix.vandermonde τC).det) * (Matrix.vandermonde z).det := by ring
    _ = (Matrix.vandermonde z).det := by rw [hdetτ]; ring

/-- The same identity after arbitrary row combinations of the Lagrange basis. This is the
form needed after grouping assignments on a fixed selected-row support: the row-combination
determinant is separated from the shared contour-node Vandermonde. -/
theorem det_row_combination_quadBasis_eval_mul_vandermonde {J : ℕ}
    (τ : Fin J → ℝ) (z : Fin J → ℂ) (hτ : Function.Injective τ)
    (A : Matrix (Fin J) (Fin J) ℂ) :
    (Matrix.of fun i j => ∑ k, A i k *
      (((OAI.InternalCatalan.quadBasis τ k).map (algebraMap ℝ ℂ)).eval (z j))).det *
        (Matrix.vandermonde (fun i => (τ i : ℂ))).det =
      A.det * (Matrix.vandermonde z).det := by
  classical
  let E : Matrix (Fin J) (Fin J) ℂ := Matrix.of fun k j =>
    (((OAI.InternalCatalan.quadBasis τ k).map (algebraMap ℝ ℂ)).eval (z j))
  have hmat : Matrix.of (fun i j => ∑ k, A i k * E k j) = A * E := by
    ext i j
    simp [Matrix.mul_apply]
  have hdet := congrArg Matrix.det hmat
  rw [Matrix.det_mul] at hdet
  change (Matrix.of fun i j => ∑ k, A i k * E k j).det * _ = _
  rw [hdet]
  calc
    (A.det * E.det) * (Matrix.vandermonde (fun i => (τ i : ℂ))).det =
        A.det * (E.det * (Matrix.vandermonde (fun i => (τ i : ℂ))).det) := by ring
    _ = A.det * (Matrix.vandermonde z).det := by
      rw [det_quadBasis_eval_mul_vandermonde τ z hτ]

/-- Extract a shared polynomial factor from every evaluation row. Since the query points
vary by column, the factor is the product of its evaluations, rather than a single scalar
power. -/
theorem det_eval_common_poly_factor {J : ℕ} (S : ℂ[X])
    (P : Fin J → ℂ[X]) (z : Fin J → ℂ) :
    (Matrix.of fun i j => (S * P i).eval (z j)).det =
      (Matrix.of fun i j => (P i).eval (z j)).det * ∏ j, S.eval (z j) := by
  classical
  let E : Matrix (Fin J) (Fin J) ℂ := Matrix.of fun i j => (P i).eval (z j)
  let D : Matrix (Fin J) (Fin J) ℂ := Matrix.diagonal fun j => S.eval (z j)
  have hmat : Matrix.of (fun i j => (S * P i).eval (z j)) = E * D := by
    ext i j
    simp [E, D, Matrix.mul_apply, Matrix.diagonal, Polynomial.eval_mul]
    ring
  rw [hmat, Matrix.det_mul, Matrix.det_diagonal]

/-- Lagrange row-combinations with a shared polynomial multiplier still carry exactly the
query-node Vandermonde. This is the algebraic shape of the common `rowCommonFactor` and
`(X - 1)^(3N)` factors in the atom polynomials. -/
theorem det_common_mul_row_combination_quadBasis_eval_mul_vandermonde {J : ℕ}
    (τ : Fin J → ℝ) (z : Fin J → ℂ) (hτ : Function.Injective τ)
    (S : ℂ[X]) (A : Matrix (Fin J) (Fin J) ℂ) :
    (Matrix.of fun i j =>
      (S * ∑ k, Polynomial.C (A i k) *
        (OAI.InternalCatalan.quadBasis τ k).map (algebraMap ℝ ℂ)).eval (z j)).det *
        (Matrix.vandermonde (fun i => (τ i : ℂ))).det =
      (∏ j, S.eval (z j)) * A.det * (Matrix.vandermonde z).det := by
  classical
  let q : Fin J → ℂ[X] := fun k =>
    (OAI.InternalCatalan.quadBasis τ k).map (algebraMap ℝ ℂ)
  have hcommon := det_eval_common_poly_factor S
    (fun i => ∑ k, Polynomial.C (A i k) * q k) z
  have hcomb := det_row_combination_quadBasis_eval_mul_vandermonde τ z hτ A
  change (Matrix.of fun i j => (S * ∑ k, Polynomial.C (A i k) * q k).eval (z j)).det * _ = _
  rw [hcommon]
  have heval : Matrix.of (fun i j => (∑ k, Polynomial.C (A i k) * q k).eval (z j)) =
      Matrix.of (fun i j => ∑ k, A i k * (q k).eval (z j)) := by
    ext i j
    change (Polynomial.evalRingHom (z j)) (∑ k, Polynomial.C (A i k) * q k) = _
    rw [map_sum]
    change (∑ k, (Polynomial.C (A i k) * q k).eval (z j)) = _
    apply Finset.sum_congr rfl
    intro k hk
    rw [Polynomial.eval_mul, Polynomial.eval_C]
  rw [heval]
  calc
    _ = ((Matrix.of fun i j => ∑ k, A i k * (q k).eval (z j)).det *
          (Matrix.vandermonde (fun i => (τ i : ℂ))).det) * ∏ j, S.eval (z j) := by ring
    _ = _ := by rw [hcomb]; ring

/-- A row-selected polynomial matrix still has an exact coefficient/Vandermonde
factorization when each selected row is a linear combination of a fixed polynomial family.
This exposes the remaining coefficient determinant separately from the query-node Vandermonde,
without expanding the row combinations assignmentwise. -/
theorem det_eval_selected_poly_rows_eq_coeff_mul_vandermonde {n J : ℕ}
    (A : Fin n → ℂ[X]) (U : Fin n → Fin J → ℂ) (W : Fin J → ℂ[X])
    (S : Finset (Fin n)) (z : Fin n → ℂ)
    (hdeg : ∀ i, (if i ∈ S then ∑ a, Polynomial.C (U i a) * W a else A i).natDegree < n) :
    (Matrix.of fun i j =>
      if i ∈ S then ∑ a, U i a * (W a).eval (z j) else (A i).eval (z j)).det =
      (Matrix.of fun (i k : Fin n) =>
        (if i ∈ S then ∑ a, Polynomial.C (U i a) * W a else A i).coeff (k : ℕ)).det *
        (Matrix.vandermonde z).det := by
  let P : Fin n → ℂ[X] := fun i =>
    if i ∈ S then ∑ a, Polynomial.C (U i a) * W a else A i
  have hentry : Matrix.of (fun i j =>
      if i ∈ S then ∑ a, U i a * (W a).eval (z j) else (A i).eval (z j)) =
      Matrix.of (fun i j => (P i).eval (z j)) := by
    ext i j
    by_cases hi : i ∈ S
    · simp [P, hi, Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C]
    · simp [P, hi]
  rw [hentry]
  simpa [P] using det_eval_poly_rows_eq_coeff_mul_vandermonde P z hdeg

end CatalanMeasure

end
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
