/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
module

public import Submission.CatalanMeasure.GenD.Signed.Keyhole
public import Submission.CatalanMeasure.JointFourierCoefficient
public import Submission.CatalanMeasure.GroupedRowCauchyBinetRing

@[expose] public section

open Finset Polynomial
open CatalanMeasure.GenD.Signed.Keyhole

namespace CatalanMeasure

/-- Polynomial encoding of the finite keyhole Laurent tail. -/
noncomputable def keyholeCoefficientKernel (L : ℕ) : ℝ[X] :=
  ∑ l ∈ range L, C (centralR l) * X ^ (2 * (L - 1 - l))

/-- The finite keyhole functional is one ordinary polynomial coefficient after multiplying
by a reversed finite kernel. This turns each column functional into a common coefficient
extraction, suitable for the shared-grid determinant identity. -/
theorem keyholeFunctional_eq_kernel_coeff_of_cutoff (I L : ℕ) (Q : ℝ[X])
    (hdeg : Q.natDegree < L) :
    keyholeFunctional I Q =
      4 * (Q * keyholeCoefficientKernel L).coeff (I + 2 * (L - 1)) := by
  have hcoeff : (Q * keyholeCoefficientKernel L).coeff (I + 2 * (L - 1)) =
      ∑ l ∈ range L, centralR l * Q.coeff (I + 2 * l) := by
    unfold keyholeCoefficientKernel
    rw [mul_sum, finsetSum_coeff]
    apply sum_congr rfl
    intro l hl
    rw [← mul_assoc, mul_comm Q (C (centralR l)), coeff_mul_X_pow']
    have hl' : l ≤ L - 1 := by
      have h := mem_range.mp hl
      omega
    have he : 2 * (L - 1 - l) ≤ I + 2 * (L - 1) := by omega
    rw [if_pos he]
    · rw [coeff_C_mul]
      congr 1
      congr 2
      omega
  unfold keyholeFunctional
  rw [hcoeff]
  congr 1
  have hsub : range (Q.natDegree + 1) ⊆ range L := range_mono (by omega)
  apply sum_subset hsub
  intro l hl hnot
  have hl' : Q.natDegree < l := by
    have h1 := mem_range.mp hl
    have h2 : ¬ l < Q.natDegree + 1 := by simpa using hnot
    omega
  rw [coeff_eq_zero_of_natDegree_lt (by omega : Q.natDegree < I + 2 * l), mul_zero]

theorem keyholeFunctional_eq_kernel_coeff (I : ℕ) (Q : ℝ[X]) :
    keyholeFunctional I Q =
      4 * (Q * keyholeCoefficientKernel (Q.natDegree + 1)).coeff
        (I + 2 * Q.natDegree) := by
  simpa using keyholeFunctional_eq_kernel_coeff_of_cutoff I (Q.natDegree + 1) Q
    (by omega)

/-- Any fixed real matrix entry can be represented by the keyhole functional of a monomial.
This lets a fixed physical-row matrix participate in the same polynomial keyhole encoding as
its selected atom rows. -/
theorem keyholeFunctional_monomial_realizes_scalar (I : ℕ) (a : ℝ) :
    keyholeFunctional I (C (a / 4) * X ^ I) = a := by
  by_cases ha : a = 0
  · simp [ha, keyholeFunctional]
  have hc : a / 4 ≠ 0 := by exact div_ne_zero ha (by norm_num)
  rw [keyholeFunctional, Polynomial.natDegree_C_mul_X_pow I (a / 4) hc]
  have hterm (l : ℕ) (hl : l ∈ range (I + 1)) :
      centralR l * (C (a / 4) * X ^ I).coeff (I + 2 * l) =
        if l = 0 then a / 4 else 0 := by
    by_cases h : l = 0
    · subst l
      simp [centralR]
    · have hn : I + 2 * l ≠ I := by omega
      simp [hn, h]
  have hsum : (∑ l ∈ range (I + 1), centralR l *
      (C (a / 4) * X ^ I).coeff (I + 2 * l)) = a / 4 := by
    calc
      _ = ∑ l ∈ range (I + 1), (if l = 0 then a / 4 else 0) := by
        apply sum_congr rfl
        intro l hl
        exact hterm l hl
      _ = a / 4 := by simp
  rw [hsum]
  ring

/-- Encode every fixed physical row of an assignment by monomials while leaving the selected
atom rows as their original polynomials. Applying the columnwise keyhole functionals recovers
the mixed constant/polynomial row matrix exactly. -/
theorem keyholeFunctional_row_assignment_monomial_encoding {m J : ℕ}
    (A : Matrix (Fin m) (Fin m) ℝ) (I : Fin m → ℕ)
    (W : Fin J → Fin m → ℝ[X])
    (f : Fin m → Option (Fin J)) :
    Matrix.of (fun i j => keyholeFunctional (I j)
      ((f i).elim (C (A i j / 4) * X ^ (I j)) (fun a => W a j))) =
      Matrix.of (fun i j => (f i).elim (A i j)
        (fun a => keyholeFunctional (I j) (W a j))) := by
  ext i j
  cases hf : f i with
  | none =>
      simpa [hf] using keyholeFunctional_monomial_realizes_scalar (I j) (A i j)
  | some a => simp [hf]

/-- The fixed-support assignment sum is unchanged when each constant physical row is encoded
by the monomials from `keyholeFunctional_row_assignment_monomial_encoding`. -/
theorem weighted_row_assignment_keyhole_monomial_encoding {m J : ℕ}
    (A : Matrix (Fin m) (Fin m) ℝ) (I : Fin m → ℕ)
    (U : Fin m → Fin J → ℝ) (W : Fin J → Fin m → ℝ[X])
    (S : Finset (Fin m)) :
    ∑ f ∈ Finset.univ.filter (fun f : Fin m → Option (Fin J) => atomSupport f = S),
      (∏ r, (f r).elim 1 (fun a => U r a)) *
        (Matrix.of fun i j => (f i).elim (A i j)
          (fun a => keyholeFunctional (I j) (W a j))).det =
    ∑ f ∈ Finset.univ.filter (fun f : Fin m → Option (Fin J) => atomSupport f = S),
      (∏ r, (f r).elim 1 (fun a => U r a)) *
        (Matrix.of fun i j => keyholeFunctional (I j)
          ((f i).elim (C (A i j / 4) * X ^ (I j)) (fun a => W a j))).det := by
  apply Finset.sum_congr rfl
  intro f hf
  congr 1
  exact congrArg Matrix.det (keyholeFunctional_row_assignment_monomial_encoding A I W f).symm

/-- A determinant of keyhole functionals is a shared-grid coefficient extraction. The same
kernel, coefficient degree, and root grid work in every matrix entry; the factor `4^m`
accounts for the normalization of `keyholeFunctional`. -/
theorem keyhole_matrix_root_grid_identity {m Qgrid L I : ℕ} (hQ : 0 < Qgrid)
    (R : Fin m → Fin m → ℝ[X])
    (hdeg : ∀ i j, (R i j).natDegree < L)
    (hgrid : ∀ i j,
      ((R i j) * keyholeCoefficientKernel L).natDegree < Qgrid)
    (hcoef : I + 2 * (L - 1) < Qgrid) :
    (Qgrid : ℂ)^m *
        (Matrix.of fun i j =>
          (keyholeFunctional I (R i j) : ℂ)).det =
      (4 : ℂ)^m * ∑ z : Fin m → Fin Qgrid,
        (Matrix.of fun i j =>
          (((R i j) * keyholeCoefficientKernel L).map (algebraMap ℝ ℂ)).eval
            (rootK Qgrid ^ (z j).val)).det *
          ∏ j, (rootK Qgrid ^ (-((I + 2 * (L - 1) : ℕ) : ℤ))) ^ (z j).val := by
  classical
  let d : Fin m → ℕ := fun _ => I + 2 * (L - 1)
  let P : Fin m → Fin m → ℝ[X] := fun i j =>
    (R i j) * keyholeCoefficientKernel L
  have hdetEntry (i j : Fin m) :
      (keyholeFunctional I (R i j) : ℂ) =
        (4 : ℂ) * ((P i j).coeff (d j) : ℂ) := by
    have h := keyholeFunctional_eq_kernel_coeff_of_cutoff I L (R i j) (hdeg i j)
    dsimp [P, d]
    exact_mod_cast h
  have hmat : Matrix.of (fun i j => (keyholeFunctional I (R i j) : ℂ)) =
      (4 : ℂ) • Matrix.of (fun i j => ((P i j).coeff (d j) : ℂ)) := by
    ext i j
    simp only [Matrix.of_apply, Matrix.smul_apply, smul_eq_mul]
    exact hdetEntry i j
  have hroot := determinant_columnwise_root_grid_identity hQ P d
    (fun i j => hgrid i j) (fun _ => hcoef) (fun _ => (1 : ℝ))
  calc
    (Qgrid : ℂ)^m *
        (Matrix.of fun i j =>
          (keyholeFunctional I (R i j) : ℂ)).det =
      (4 : ℂ)^m * ((Qgrid : ℂ)^m *
        (Matrix.of fun i j => ((P i j).coeff (d j) : ℂ)).det) := by
          rw [hmat, Matrix.det_smul, Fintype.card_fin]
          ring
    _ = _ := by
      have hroot' : (Qgrid : ℂ)^m *
          (Matrix.of fun i j => ((P i j).coeff (d j) : ℂ)).det =
        ∑ z : Fin m → Fin Qgrid,
          (Matrix.of fun i j =>
            ((P i j).map (algebraMap ℝ ℂ)).eval (rootK Qgrid ^ (z j).val)).det *
            ∏ j, (rootK Qgrid ^ (-(d j : ℤ))) ^ (z j).val := by
        simpa [d, P, mul_one] using hroot
      exact congrArg (fun x : ℂ => (4 : ℂ)^m * x) hroot'

/-- The keyhole coefficient identity with a possibly different extraction index in each
column. This is the form needed when a shifted atom weight has degree `12N + k`. -/
theorem keyhole_matrix_root_grid_identity_columns {m Qgrid L : ℕ} (hQ : 0 < Qgrid)
    (I : Fin m → ℕ) (R : Fin m → Fin m → ℝ[X])
    (hdeg : ∀ i j, (R i j).natDegree < L)
    (hgrid : ∀ i j,
      ((R i j) * keyholeCoefficientKernel L).natDegree < Qgrid)
    (hcoef : ∀ j, I j + 2 * (L - 1) < Qgrid) :
    (Qgrid : ℂ)^m *
        (Matrix.of fun i j => (keyholeFunctional (I j) (R i j) : ℂ)).det =
      (4 : ℂ)^m * ∑ z : Fin m → Fin Qgrid,
        (Matrix.of fun i j =>
          (((R i j) * keyholeCoefficientKernel L).map (algebraMap ℝ ℂ)).eval
            (rootK Qgrid ^ (z j).val)).det *
          ∏ j, (rootK Qgrid ^ (-((I j + 2 * (L - 1) : ℕ) : ℤ))) ^ (z j).val := by
  classical
  let d : Fin m → ℕ := fun j => I j + 2 * (L - 1)
  let P : Fin m → Fin m → ℝ[X] := fun i j =>
    (R i j) * keyholeCoefficientKernel L
  have hdetEntry (i j : Fin m) :
      (keyholeFunctional (I j) (R i j) : ℂ) =
        (4 : ℂ) * ((P i j).coeff (d j) : ℂ) := by
    have h := keyholeFunctional_eq_kernel_coeff_of_cutoff (I j) L (R i j) (hdeg i j)
    dsimp [P, d]
    exact_mod_cast h
  have hmat : Matrix.of (fun i j => (keyholeFunctional (I j) (R i j) : ℂ)) =
      (4 : ℂ) • Matrix.of (fun i j => ((P i j).coeff (d j) : ℂ)) := by
    ext i j
    simp only [Matrix.of_apply, Matrix.smul_apply, smul_eq_mul]
    exact hdetEntry i j
  have hroot := determinant_columnwise_root_grid_identity hQ P d
    (fun i j => hgrid i j) (fun j => hcoef j) (fun _ => (1 : ℝ))
  calc
    (Qgrid : ℂ)^m *
        (Matrix.of fun i j => (keyholeFunctional (I j) (R i j) : ℂ)).det =
      (4 : ℂ)^m * ((Qgrid : ℂ)^m *
        (Matrix.of fun i j => ((P i j).coeff (d j) : ℂ)).det) := by
          rw [hmat, Matrix.det_smul, Fintype.card_fin]
          ring
    _ = _ := by
      have hroot' : (Qgrid : ℂ)^m *
          (Matrix.of fun i j => ((P i j).coeff (d j) : ℂ)).det =
        ∑ z : Fin m → Fin Qgrid,
          (Matrix.of fun i j =>
            ((P i j).map (algebraMap ℝ ℂ)).eval (rootK Qgrid ^ (z j).val)).det *
            ∏ j, (rootK Qgrid ^ (-(d j : ℤ))) ^ (z j).val := by
        simpa [d, P, mul_one] using hroot
      exact congrArg (fun x : ℂ => (4 : ℂ)^m * x) hroot'

/-- Radial root-grid version of the column-dependent keyhole identity. The radial powers on
coefficients are kept explicitly, allowing the Fourier-grid determinant to be evaluated on
contours whose radius varies from column to column. -/
theorem keyhole_matrix_root_grid_identity_columns_radial {m Qgrid L : ℕ}
    (hQ : 0 < Qgrid) (I : Fin m → ℕ) (r : Fin m → ℝ)
    (R : Fin m → Fin m → ℝ[X])
    (hdeg : ∀ i j, (R i j).natDegree < L)
    (hgrid : ∀ i j,
      ((R i j) * keyholeCoefficientKernel L).natDegree < Qgrid)
    (hcoef : ∀ j, I j + 2 * (L - 1) < Qgrid) :
    (Qgrid : ℂ)^m *
        (Matrix.of fun i j => (keyholeFunctional (I j) (R i j) : ℂ)).det *
        ∏ j, (r j : ℂ) ^ (I j + 2 * (L - 1)) =
      (4 : ℂ)^m * ∑ z : Fin m → Fin Qgrid,
        (Matrix.of fun i j =>
          (((R i j * keyholeCoefficientKernel L).map (algebraMap ℝ ℂ)).eval
            ((r j : ℂ) * rootK Qgrid ^ (z j).val))).det *
          ∏ j, (rootK Qgrid ^ (-((I j + 2 * (L - 1) : ℕ) : ℤ))) ^ (z j).val := by
  classical
  let d : Fin m → ℕ := fun j => I j + 2 * (L - 1)
  let P : Fin m → Fin m → ℝ[X] := fun i j =>
    (R i j) * keyholeCoefficientKernel L
  have hdetEntry (i j : Fin m) :
      (keyholeFunctional (I j) (R i j) : ℂ) =
        (4 : ℂ) * ((P i j).coeff (d j) : ℂ) := by
    have h := keyholeFunctional_eq_kernel_coeff_of_cutoff (I j) L (R i j) (hdeg i j)
    dsimp [P, d]
    exact_mod_cast h
  have hmat : Matrix.of (fun i j => (keyholeFunctional (I j) (R i j) : ℂ)) =
      (4 : ℂ) • Matrix.of (fun i j => ((P i j).coeff (d j) : ℂ)) := by
    ext i j
    simp only [Matrix.of_apply, Matrix.smul_apply, smul_eq_mul]
    exact hdetEntry i j
  have hroot := determinant_columnwise_root_grid_identity hQ P d
    (fun i j => hgrid i j) (fun j => hcoef j) r
  have hdet :
      (Matrix.of fun i j => (keyholeFunctional (I j) (R i j) : ℂ)).det =
        (4 : ℂ)^m * (Matrix.of fun i j => ((P i j).coeff (d j) : ℂ)).det := by
    rw [hmat, Matrix.det_smul, Fintype.card_fin]
  have hroot' :
      (Qgrid : ℂ)^m * (Matrix.of fun i j => ((P i j).coeff (d j) : ℂ)).det *
          ∏ j, (r j : ℂ) ^ d j =
        ∑ z : Fin m → Fin Qgrid,
          (Matrix.of fun i j =>
            ((P i j).map (algebraMap ℝ ℂ)).eval
              ((r j : ℂ) * rootK Qgrid ^ (z j).val)).det *
            ∏ j, (rootK Qgrid ^ (-(d j : ℤ))) ^ (z j).val := by
    simpa [d, P] using hroot
  calc
    _ = (4 : ℂ)^m *
          ((Qgrid : ℂ)^m *
            (Matrix.of fun i j => ((P i j).coeff (d j) : ℂ)).det *
            ∏ j, (r j : ℂ) ^ d j) := by rw [hdet]; ring
    _ = _ := by rw [hroot']

/-- Grouped radial keyhole coefficient identity. It preserves support-group cancellation while
sampling each column on its own circle; the radial coefficient powers remain explicit. -/
theorem weighted_grouped_keyhole_matrix_root_grid_identity_columns_radial
    {m Qgrid L n J : ℕ} (hQ : 0 < Qgrid) (S : Finset (Fin n))
    (I : Fin m → ℕ) (r : Fin m → ℝ)
    (R : (Fin n → Option (Fin J)) → Fin m → Fin m → ℝ[X])
    (weight : (Fin n → Option (Fin J)) → ℂ)
    (hdeg : ∀ f i j, (R f i j).natDegree < L)
    (hgrid : ∀ f i j,
      ((R f i j) * keyholeCoefficientKernel L).natDegree < Qgrid)
    (hcoef : ∀ j, I j + 2 * (L - 1) < Qgrid) :
    (Qgrid : ℂ)^m *
        (∑ f ∈ Finset.univ.filter (fun f : Fin n → Option (Fin J) => atomSupport f = S),
          weight f * (Matrix.of fun i j =>
            (keyholeFunctional (I j) (R f i j) : ℂ)).det) *
        ∏ j, (r j : ℂ) ^ (I j + 2 * (L - 1)) =
      (4 : ℂ)^m * ∑ z : Fin m → Fin Qgrid,
        ∑ f ∈ Finset.univ.filter (fun f : Fin n → Option (Fin J) => atomSupport f = S),
          weight f * (((Matrix.of (fun i j =>
            (((R f i j * keyholeCoefficientKernel L).map (algebraMap ℝ ℂ)).eval
              ((r j : ℂ) * rootK Qgrid ^ (z j).val)))).det) *
            ∏ j, (rootK Qgrid ^ (-((I j + 2 * (L - 1) : ℕ) : ℤ))) ^ (z j).val) := by
  classical
  let F := Finset.univ.filter
    (fun f : Fin n → Option (Fin J) => atomSupport f = S)
  let d : Fin m → ℕ := fun j => I j + 2 * (L - 1)
  let G : (Fin n → Option (Fin J)) → (Fin m → Fin Qgrid) → ℂ := fun f z =>
    ((Matrix.of (fun i j =>
      (((R f i j * keyholeCoefficientKernel L).map (algebraMap ℝ ℂ)).eval
        ((r j : ℂ) * rootK Qgrid ^ (z j).val)))).det) *
      ∏ j, (rootK Qgrid ^ (-(d j : ℤ))) ^ (z j).val
  have hcomm :
      (∑ f ∈ F, weight f * ∑ z : Fin m → Fin Qgrid, G f z) =
        ∑ z : Fin m → Fin Qgrid, ∑ f ∈ F, weight f * G f z := by
    calc
      _ = ∑ f ∈ F, ∑ z : Fin m → Fin Qgrid, weight f * G f z := by
        apply sum_congr rfl
        intro f hf
        rw [Finset.mul_sum]
      _ = _ := by rw [Finset.sum_comm]
  calc
    _ = ∑ f ∈ F, weight f *
          ((Qgrid : ℂ)^m * (Matrix.of fun i j =>
            (keyholeFunctional (I j) (R f i j) : ℂ)).det *
            ∏ j, (r j : ℂ) ^ d j) := by
          rw [Finset.mul_sum, Finset.sum_mul]
          apply sum_congr rfl
          intro f hf
          ring
    _ = ∑ f ∈ F, weight f * ((4 : ℂ)^m * ∑ z : Fin m → Fin Qgrid, G f z) := by
          apply sum_congr rfl
          intro f hf
          congr 1
          exact keyhole_matrix_root_grid_identity_columns_radial hQ I r (R f)
            (hdeg f) (hgrid f) hcoef
    _ = (4 : ℂ)^m * ∑ f ∈ F, weight f * ∑ z : Fin m → Fin Qgrid, G f z := by
          rw [Finset.mul_sum]
          apply sum_congr rfl
          intro f hf
          ring
    _ = (4 : ℂ)^m * ∑ z : Fin m → Fin Qgrid, ∑ f ∈ F, weight f * G f z := by
          rw [hcomm]
    _ = _ := by
          congr 1

/-- Apply the column-dependent keyhole identity after first grouping the expansion by its
atom support. This keeps one full determinant per support tuple on the Fourier grid. -/
theorem grouped_keyhole_matrix_root_grid_identity_columns {m Qgrid L n J : ℕ}
    (hQ : 0 < Qgrid) (S : Finset (Fin n)) (I : Fin m → ℕ)
    (R : (Fin n → Option (Fin J)) → Fin m → Fin m → ℝ[X])
    (hdeg : ∀ f i j, (R f i j).natDegree < L)
    (hgrid : ∀ f i j,
      ((R f i j) * keyholeCoefficientKernel L).natDegree < Qgrid)
    (hcoef : ∀ j, I j + 2 * (L - 1) < Qgrid) :
    (Qgrid : ℂ)^m *
        (∑ f ∈ Finset.univ.filter (fun f : Fin n → Option (Fin J) => atomSupport f = S),
          (Matrix.of fun i j => (keyholeFunctional (I j) (R f i j) : ℂ)).det) =
      (4 : ℂ)^m * ∑ z : Fin m → Fin Qgrid,
        ∑ f ∈ Finset.univ.filter (fun f : Fin n → Option (Fin J) => atomSupport f = S),
          (Matrix.of fun i j =>
            (((R f i j) * keyholeCoefficientKernel L).map (algebraMap ℝ ℂ)).eval
              (rootK Qgrid ^ (z j).val)).det *
            ∏ j, (rootK Qgrid ^ (-((I j + 2 * (L - 1) : ℕ) : ℤ))) ^ (z j).val := by
  classical
  let F := Finset.univ.filter
    (fun f : Fin n → Option (Fin J) => atomSupport f = S)
  calc
    _ = ∑ f ∈ F, (Qgrid : ℂ)^m *
        (Matrix.of fun i j => (keyholeFunctional (I j) (R f i j) : ℂ)).det := by
      rw [Finset.mul_sum]
    _ = ∑ f ∈ F, (4 : ℂ)^m *
        ∑ z : Fin m → Fin Qgrid,
          (Matrix.of fun i j =>
            (((R f i j) * keyholeCoefficientKernel L).map (algebraMap ℝ ℂ)).eval
              (rootK Qgrid ^ (z j).val)).det *
            ∏ j, (rootK Qgrid ^ (-((I j + 2 * (L - 1) : ℕ) : ℤ))) ^ (z j).val := by
      apply sum_congr rfl
      intro f hf
      exact keyhole_matrix_root_grid_identity_columns hQ I (R f)
        (hdeg f) (hgrid f) hcoef
    _ = _ := by
      rw [← Finset.mul_sum]
      congr 1
      rw [Finset.sum_comm]

/-- The keyhole identity after grouping terms by atom support, retaining arbitrary complex
coefficients on the support choices. This allows cancellation within a support group before the
Fourier-grid determinant bound is applied. -/
theorem weighted_grouped_keyhole_matrix_root_grid_identity_columns {m Qgrid L n J : ℕ}
    (hQ : 0 < Qgrid) (S : Finset (Fin n)) (I : Fin m → ℕ)
    (R : (Fin n → Option (Fin J)) → Fin m → Fin m → ℝ[X])
    (weight : (Fin n → Option (Fin J)) → ℂ)
    (hdeg : ∀ f i j, (R f i j).natDegree < L)
    (hgrid : ∀ f i j,
      ((R f i j) * keyholeCoefficientKernel L).natDegree < Qgrid)
    (hcoef : ∀ j, I j + 2 * (L - 1) < Qgrid) :
    (Qgrid : ℂ)^m *
        (∑ f ∈ Finset.univ.filter (fun f : Fin n → Option (Fin J) => atomSupport f = S),
          weight f * (Matrix.of fun i j =>
            (keyholeFunctional (I j) (R f i j) : ℂ)).det) =
      (4 : ℂ)^m * ∑ z : Fin m → Fin Qgrid,
        (∑ f ∈ Finset.univ.filter (fun f : Fin n → Option (Fin J) => atomSupport f = S),
          weight f * (Matrix.of fun i j =>
            (((R f i j) * keyholeCoefficientKernel L).map (algebraMap ℝ ℂ)).eval
              (rootK Qgrid ^ (z j).val)).det) *
          ∏ j, (rootK Qgrid ^ (-((I j + 2 * (L - 1) : ℕ) : ℤ))) ^ (z j).val := by
  classical
  let F := Finset.univ.filter
    (fun f : Fin n → Option (Fin J) => atomSupport f = S)
  let G : (Fin n → Option (Fin J)) → (Fin m → Fin Qgrid) → ℂ := fun f z =>
    (Matrix.of fun i j =>
      (((R f i j) * keyholeCoefficientKernel L).map (algebraMap ℝ ℂ)).eval
        (rootK Qgrid ^ (z j).val)).det *
      ∏ j, (rootK Qgrid ^ (-((I j + 2 * (L - 1) : ℕ) : ℤ))) ^ (z j).val
  have hcomm :
      (∑ f ∈ F, weight f * ∑ z : Fin m → Fin Qgrid, G f z) =
        ∑ z : Fin m → Fin Qgrid, ∑ f ∈ F, weight f * G f z := by
    calc
      _ = ∑ f ∈ F, ∑ z : Fin m → Fin Qgrid, weight f * G f z := by
        apply sum_congr rfl
        intro f hf
        rw [Finset.mul_sum]
      _ = _ := by rw [Finset.sum_comm]
  calc
    _ = ∑ f ∈ F, weight f * ((4 : ℂ)^m * ∑ z : Fin m → Fin Qgrid, G f z) := by
      rw [Finset.mul_sum]
      apply sum_congr rfl
      intro f hf
      calc
        _ = weight f * ((Qgrid : ℂ)^m *
              (Matrix.of fun i j => (keyholeFunctional (I j) (R f i j) : ℂ)).det) := by ring
        _ = weight f * ((4 : ℂ)^m * ∑ z : Fin m → Fin Qgrid, G f z) := by
          rw [keyhole_matrix_root_grid_identity_columns hQ I (R f)
            (hdeg f) (hgrid f) hcoef]
    _ = (4 : ℂ)^m * ∑ f ∈ F, weight f * ∑ z : Fin m → Fin Qgrid, G f z := by
      rw [Finset.mul_sum]
      apply sum_congr rfl
      intro f hf
      ring
    _ = (4 : ℂ)^m * ∑ z : Fin m → Fin Qgrid, ∑ f ∈ F, weight f * G f z :=
      congrArg (fun x : ℂ => (4 : ℂ)^m * x) hcomm
    _ = _ := by
      congr 1
      apply sum_congr rfl
      intro z hz
      rw [Finset.sum_mul]
      apply sum_congr rfl
      intro f hf
      ring

/-- The weighted keyhole root-grid identity for the full degree-`degree` coefficient:
all atom assignments with that support cardinality are collected before the Fourier sum. -/
theorem weighted_degree_keyhole_matrix_root_grid_identity_columns
    {m Qgrid L n J : ℕ} (hQ : 0 < Qgrid) (degree : ℕ) (I : Fin m → ℕ)
    (R : (Fin n → Option (Fin J)) → Fin m → Fin m → ℝ[X])
    (weight : (Fin n → Option (Fin J)) → ℂ)
    (hdeg : ∀ f i j, (R f i j).natDegree < L)
    (hgrid : ∀ f i j,
      ((R f i j) * keyholeCoefficientKernel L).natDegree < Qgrid)
    (hcoef : ∀ j, I j + 2 * (L - 1) < Qgrid) :
    (Qgrid : ℂ)^m *
        (∑ f ∈ Finset.univ.filter
          (fun f : Fin n → Option (Fin J) => (atomSupport f).card = degree),
          weight f * (Matrix.of fun i j =>
            (keyholeFunctional (I j) (R f i j) : ℂ)).det) =
      (4 : ℂ)^m * ∑ z : Fin m → Fin Qgrid,
        (∑ f ∈ Finset.univ.filter
          (fun f : Fin n → Option (Fin J) => (atomSupport f).card = degree),
          weight f * (Matrix.of fun i j =>
            (((R f i j) * keyholeCoefficientKernel L).map (algebraMap ℝ ℂ)).eval
              (rootK Qgrid ^ (z j).val)).det) *
          ∏ j, (rootK Qgrid ^ (-((I j + 2 * (L - 1) : ℕ) : ℤ))) ^ (z j).val := by
  classical
  let F := Finset.univ.filter
    (fun f : Fin n → Option (Fin J) => (atomSupport f).card = degree)
  let G : (Fin n → Option (Fin J)) → (Fin m → Fin Qgrid) → ℂ := fun f z =>
    (Matrix.of fun i j =>
      (((R f i j) * keyholeCoefficientKernel L).map (algebraMap ℝ ℂ)).eval
        (rootK Qgrid ^ (z j).val)).det *
      ∏ j, (rootK Qgrid ^ (-((I j + 2 * (L - 1) : ℕ) : ℤ))) ^ (z j).val
  have hcomm :
      (∑ f ∈ F, weight f * ∑ z : Fin m → Fin Qgrid, G f z) =
        ∑ z : Fin m → Fin Qgrid, ∑ f ∈ F, weight f * G f z := by
    calc
      _ = ∑ f ∈ F, ∑ z : Fin m → Fin Qgrid, weight f * G f z := by
        apply sum_congr rfl
        intro f hf
        rw [Finset.mul_sum]
      _ = _ := by rw [Finset.sum_comm]
  calc
    _ = ∑ f ∈ F, weight f * ((4 : ℂ)^m * ∑ z : Fin m → Fin Qgrid, G f z) := by
      rw [Finset.mul_sum]
      apply sum_congr rfl
      intro f hf
      calc
        _ = weight f * ((Qgrid : ℂ)^m *
              (Matrix.of fun i j => (keyholeFunctional (I j) (R f i j) : ℂ)).det) := by ring
        _ = weight f * ((4 : ℂ)^m * ∑ z : Fin m → Fin Qgrid, G f z) := by
          rw [keyhole_matrix_root_grid_identity_columns hQ I (R f)
            (hdeg f) (hgrid f) hcoef]
    _ = (4 : ℂ)^m * ∑ f ∈ F, weight f * ∑ z : Fin m → Fin Qgrid, G f z := by
      rw [Finset.mul_sum]
      apply sum_congr rfl
      intro f hf
      ring
    _ = (4 : ℂ)^m * ∑ z : Fin m → Fin Qgrid, ∑ f ∈ F, weight f * G f z :=
      congrArg (fun x : ℂ => (4 : ℂ)^m * x) hcomm
    _ = _ := by
      congr 1
      apply sum_congr rfl
      intro z hz
      rw [Finset.sum_mul]
      apply sum_congr rfl
      intro f hf
      ring

/-- Evaluation commutes with the fixed-support row Cauchy--Binet identity. This supplies the
exact grouped Fourier-grid identity before any atom-assignment norm is taken. -/
theorem eval_weighted_row_atom_group_eq_selected_det {n J : ℕ}
    (A : Matrix (Fin n) (Fin n) ℝ[X]) (U : Fin n → Fin J → ℝ)
    (W : Fin J → Fin n → ℝ[X]) (S : Finset (Fin n)) (z : ℂ) :
    Polynomial.eval₂ (algebraMap ℝ ℂ) z
        (rowSelectedAtomMatrixRing A (fun r a => C (U r a)) W S).det =
      ∑ f ∈ Finset.univ.filter (fun f : Fin n → Option (Fin J) =>
          (Finset.univ.filter fun r : Fin n => (f r).isSome) = S),
        Polynomial.eval₂ (algebraMap ℝ ℂ) z
          ((∏ r, (f r).elim 1 (fun a => C (U r a))) *
            (rowAtomMatrixRing A W f).det) := by
  classical
  let ev : ℝ[X] →+* ℂ := Polynomial.eval₂RingHom (algebraMap ℝ ℂ) z
  let U' : Fin n → Fin J → ℝ[X] := fun r a => C (U r a)
  have hring := det_rowSelectedAtomMatrixRing_eq_sum_support A U' W S
  have hfilter :
      ∑ f ∈ Finset.univ.filter (fun f : Fin n → Option (Fin J) =>
          (Finset.univ.filter fun r : Fin n => (f r).isSome) = S),
        (∏ r, (f r).elim 1 (fun a => U' r a)) *
          (rowAtomMatrixRing A W f).det =
      ∑ f : Fin n → Option (Fin J),
        if (Finset.univ.filter fun r : Fin n => (f r).isSome) = S then
          (∏ r, (f r).elim 1 (fun a => U' r a)) *
            (rowAtomMatrixRing A W f).det else 0 := by
    rw [Finset.sum_filter]
  have heval := congrArg ev hring
  simp only [map_sum] at heval
  have hfilterEv := congrArg ev hfilter
  simp only [map_sum] at hfilterEv
  rw [← hfilterEv] at heval
  simpa [ev, U'] using heval

/-- Pointwise on a Fourier grid, the weighted sum over an assignment support is one
row-selected determinant. The column factors may vary with the Fourier coordinate. -/
theorem weighted_row_atom_group_det_eq_selected_column_scaled {n J : ℕ}
    (A : Matrix (Fin n) (Fin n) ℂ) (U : Fin n → Fin J → ℂ)
    (W : Fin J → Fin n → ℂ) (κ : Fin n → ℂ) (S : Finset (Fin n)) :
    ∑ f ∈ Finset.univ.filter (fun f : Fin n → Option (Fin J) =>
          (Finset.univ.filter fun r : Fin n => (f r).isSome = true) = S),
        (∏ r, (f r).elim 1 (fun a => U r a)) *
          (rowAtomMatrixRing
            (Matrix.of fun r k => A r k * κ k)
            (fun a k => W a k * κ k) f).det =
      (rowSelectedAtomMatrixRing
        (Matrix.of fun r k => A r k * κ k) U
        (fun a k => W a k * κ k) S).det := by
  classical
  have h := det_rowSelectedAtomMatrixRing_eq_sum_support
    (Matrix.of fun r k => A r k * κ k) U (fun a k => W a k * κ k) S
  rw [Finset.sum_filter]
  simpa using h.symm

/-- Polynomial keyhole entries specialize the row-group identity independently in each
Fourier-grid column. This is the direct pointwise form needed to replace an assignment sum by a
single determinant before applying a mixed Vandermonde bound. -/
theorem keyhole_root_grid_row_atom_group_eq_selected {n J Q : ℕ}
    (hQ : 0 < Q) (z : Fin n → Fin Q)
    (A : Matrix (Fin n) (Fin n) ℝ[X]) (U : Fin n → Fin J → ℝ)
    (W : Fin J → Fin n → ℝ[X]) (K : ℝ[X]) (S : Finset (Fin n)) :
    ∑ f ∈ Finset.univ.filter (fun f : Fin n → Option (Fin J) =>
          (Finset.univ.filter fun r : Fin n => (f r).isSome = true) = S),
        (∏ r, (f r).elim (1 : ℂ) (fun a => (U r a : ℂ))) *
          (Matrix.of fun i j =>
            ((((f i).elim (A i j) (fun a => W a j) * K).map
              (algebraMap ℝ ℂ)).eval (rootK Q ^ (z j).val))).det =
      (rowSelectedAtomMatrixRing
        (Matrix.of fun i j =>
          (((A i j).map (algebraMap ℝ ℂ)).eval (rootK Q ^ (z j).val)) *
            ((K.map (algebraMap ℝ ℂ)).eval (rootK Q ^ (z j).val)))
        (fun i a => (U i a : ℂ))
        (fun a j =>
          (((W a j).map (algebraMap ℝ ℂ)).eval (rootK Q ^ (z j).val)) *
            ((K.map (algebraMap ℝ ℂ)).eval (rootK Q ^ (z j).val))) S).det := by
  classical
  let ev : Fin n → ℝ[X] → ℂ := fun j p =>
    ((p.map (algebraMap ℝ ℂ)).eval (rootK Q ^ (z j).val))
  have h := weighted_row_atom_group_det_eq_selected_column_scaled
    (Matrix.of fun i j => ev j (A i j))
    (fun i a => (U i a : ℂ))
    (fun a j => ev j (W a j))
    (fun j => ev j K) S
  have hmat (f : Fin n → Option (Fin J)) :
      (Matrix.of fun i j => ev j ((f i).elim (A i j) (fun a => W a j) * K)) =
        rowAtomMatrixRing
          (Matrix.of fun i j => ev j (A i j) * ev j K)
          (fun a j => ev j (W a j) * ev j K) f := by
    ext i j
    cases hf : f i <;> simp [hf, ev, map_mul, rowAtomMatrixRing]
  calc
    _ = ∑ f ∈ Finset.univ.filter (fun f : Fin n → Option (Fin J) =>
          (Finset.univ.filter fun r : Fin n => (f r).isSome = true) = S),
          (∏ r, (f r).elim 1 (fun a => (U r a : ℂ))) *
            (rowAtomMatrixRing
              (Matrix.of fun i j => ev j (A i j) * ev j K)
              (fun a j => ev j (W a j) * ev j K) f).det := by
        apply sum_congr rfl
        intro f hf
        rw [hmat f]
    _ = _ := by simpa [ev] using h

/-- Radial specialization of the support-group identity: each determinant column may be
sampled on a different circle, as required by the stepped keyhole contour. -/
theorem keyhole_root_grid_row_atom_group_eq_selected_radial {n J Q : ℕ}
    (z : Fin n → Fin Q) (r : Fin n → ℝ)
    (A : Matrix (Fin n) (Fin n) ℝ[X]) (U : Fin n → Fin J → ℝ)
    (W : Fin J → Fin n → ℝ[X]) (K : ℝ[X]) (S : Finset (Fin n)) :
    ∑ f ∈ Finset.univ.filter (fun f : Fin n → Option (Fin J) =>
          (Finset.univ.filter fun i : Fin n => (f i).isSome = true) = S),
        (∏ i, (f i).elim (1 : ℂ) (fun a => (U i a : ℂ))) *
          (Matrix.of fun i j =>
            ((((f i).elim (A i j) (fun a => W a j) * K).map
              (algebraMap ℝ ℂ)).eval ((r j : ℂ) * rootK Q ^ (z j).val))).det =
      (rowSelectedAtomMatrixRing
        (Matrix.of fun i j =>
          (((A i j).map (algebraMap ℝ ℂ)).eval ((r j : ℂ) * rootK Q ^ (z j).val)) *
            ((K.map (algebraMap ℝ ℂ)).eval ((r j : ℂ) * rootK Q ^ (z j).val)))
        (fun i a => (U i a : ℂ))
        (fun a j =>
          (((W a j).map (algebraMap ℝ ℂ)).eval ((r j : ℂ) * rootK Q ^ (z j).val)) *
            ((K.map (algebraMap ℝ ℂ)).eval ((r j : ℂ) * rootK Q ^ (z j).val))) S).det := by
  classical
  let ev : Fin n → ℝ[X] → ℂ := fun j p =>
    ((p.map (algebraMap ℝ ℂ)).eval ((r j : ℂ) * (rootK Q) ^ (z j).val))
  have h := weighted_row_atom_group_det_eq_selected_column_scaled
    (Matrix.of fun i j => ev j (A i j))
    (fun i a => (U i a : ℂ))
    (fun a j => ev j (W a j))
    (fun j => ev j K) S
  have hmat (f : Fin n → Option (Fin J)) :
      (Matrix.of fun i j => ev j ((f i).elim (A i j) (fun a => W a j) * K)) =
        rowAtomMatrixRing
          (Matrix.of fun i j => ev j (A i j) * ev j K)
          (fun a j => ev j (W a j) * ev j K) f := by
    ext i j
    cases hf : f i <;> simp [hf, ev, map_mul, rowAtomMatrixRing]
  calc
    _ = ∑ f ∈ Finset.univ.filter (fun f : Fin n → Option (Fin J) =>
          (Finset.univ.filter fun i : Fin n => (f i).isSome = true) = S),
          (∏ i, (f i).elim (1 : ℂ) (fun a => (U i a : ℂ))) *
            (rowAtomMatrixRing
              (Matrix.of fun i j => ev j (A i j) * ev j K)
              (fun a j => ev j (W a j) * ev j K) f).det := by
        apply sum_congr rfl
        intro f hf
        rw [hmat f]
    _ = _ := by simpa [ev] using h

/-- Direct selected-row form of the grouped radial coefficient identity. It joins the two
exact algebraic bridges: support-grouping before radial Fourier extraction, then replacement of
the assignment sum by one selected-row determinant at each radial grid point. -/
theorem weighted_grouped_keyhole_selected_row_identity_radial
    {n Qgrid L J : ℕ} (hQ : 0 < Qgrid) (S : Finset (Fin n))
    (I : Fin n → ℕ) (r : Fin n → ℝ)
    (A : Matrix (Fin n) (Fin n) ℝ[X]) (U : Fin n → Fin J → ℝ)
    (W : Fin J → Fin n → ℝ[X]) (K : ℝ[X])
    (hdeg : ∀ (f : Fin n → Option (Fin J)) i j,
      (((f i).elim (A i j) (fun a => W a j)) * K).natDegree < L)
    (hgrid : ∀ (f : Fin n → Option (Fin J)) i j,
      ((((f i).elim (A i j) (fun a => W a j)) * K) *
        keyholeCoefficientKernel L).natDegree < Qgrid)
    (hcoef : ∀ j, I j + 2 * (L - 1) < Qgrid) :
    (Qgrid : ℂ)^n *
        (∑ f ∈ Finset.univ.filter (fun f : Fin n → Option (Fin J) => atomSupport f = S),
          (∏ i, (f i).elim (1 : ℂ) (fun a => (U i a : ℂ))) *
            (Matrix.of fun i j =>
              (keyholeFunctional (I j)
                (((f i).elim (A i j) (fun a => W a j)) * K) : ℂ)).det) *
        ∏ j, (r j : ℂ) ^ (I j + 2 * (L - 1)) =
      (4 : ℂ)^n * ∑ z : Fin n → Fin Qgrid,
        (rowSelectedAtomMatrixRing
          (Matrix.of fun i j =>
            (((A i j).map (algebraMap ℝ ℂ)).eval ((r j : ℂ) * rootK Qgrid ^ (z j).val)) *
              (((K * keyholeCoefficientKernel L).map (algebraMap ℝ ℂ)).eval
                ((r j : ℂ) * rootK Qgrid ^ (z j).val)))
          (fun i a => (U i a : ℂ))
          (fun a j =>
            (((W a j).map (algebraMap ℝ ℂ)).eval ((r j : ℂ) * rootK Qgrid ^ (z j).val)) *
              (((K * keyholeCoefficientKernel L).map (algebraMap ℝ ℂ)).eval
                ((r j : ℂ) * rootK Qgrid ^ (z j).val))) S).det *
          ∏ j, (rootK Qgrid ^ (-((I j + 2 * (L - 1) : ℕ) : ℤ))) ^ (z j).val := by
  classical
  let F := Finset.univ.filter
    (fun f : Fin n → Option (Fin J) => atomSupport f = S)
  let R : (Fin n → Option (Fin J)) → Fin n → Fin n → ℝ[X] := fun f i j =>
    ((f i).elim (A i j) (fun a => W a j)) * K
  let wt : (Fin n → Option (Fin J)) → ℂ := fun f =>
    ∏ i, (f i).elim (1 : ℂ) (fun a => (U i a : ℂ))
  have hrad := weighted_grouped_keyhole_matrix_root_grid_identity_columns_radial
    hQ S I r R wt (fun f i j => hdeg f i j) (fun f i j => hgrid f i j) hcoef
  have hfilter : F = Finset.univ.filter
      (fun f : Fin n → Option (Fin J) =>
        (Finset.univ.filter fun i : Fin n => (f i).isSome = true) = S) := by
    apply Finset.filter_congr
    intro f
    simp [F, atomSupport]
  calc
    _ = (Qgrid : ℂ)^n *
        (∑ f ∈ F, wt f * (Matrix.of fun i j =>
          (keyholeFunctional (I j) (R f i j) : ℂ)).det) *
        ∏ j, (r j : ℂ) ^ (I j + 2 * (L - 1)) := by
          simp [F, wt, R]
    _ = (4 : ℂ)^n * ∑ z : Fin n → Fin Qgrid,
        ∑ f ∈ F, wt f * (((Matrix.of (fun i j =>
          (((R f i j * keyholeCoefficientKernel L).map (algebraMap ℝ ℂ)).eval
            ((r j : ℂ) * rootK Qgrid ^ (z j).val)))).det) *
          ∏ j, (rootK Qgrid ^ (-((I j + 2 * (L - 1) : ℕ) : ℤ))) ^ (z j).val) := by
          simpa [F, R, wt] using hrad
    _ = _ := by
          congr 1
          apply sum_congr rfl
          intro z hz
          have hsel := keyhole_root_grid_row_atom_group_eq_selected_radial z r A U W
            (K * keyholeCoefficientKernel L) S
          rw [← hfilter] at hsel
          have hdet :
              ∑ f ∈ F, wt f * (Matrix.of fun i j =>
                (((R f i j * keyholeCoefficientKernel L).map
                  (algebraMap ℝ ℂ)).eval
                  ((r j : ℂ) * rootK Qgrid ^ (z j).val))).det =
                (rowSelectedAtomMatrixRing
                  (Matrix.of fun i j =>
                    (((A i j).map (algebraMap ℝ ℂ)).eval
                      ((r j : ℂ) * rootK Qgrid ^ (z j).val)) *
                    (((K * keyholeCoefficientKernel L).map (algebraMap ℝ ℂ)).eval
                      ((r j : ℂ) * rootK Qgrid ^ (z j).val)))
                  (fun i a => (U i a : ℂ))
                  (fun a j =>
                    (((W a j).map (algebraMap ℝ ℂ)).eval
                      ((r j : ℂ) * rootK Qgrid ^ (z j).val)) *
                    (((K * keyholeCoefficientKernel L).map (algebraMap ℝ ℂ)).eval
                      ((r j : ℂ) * rootK Qgrid ^ (z j).val))) S).det := by
                simpa [wt, R, map_mul, Polynomial.eval_map, mul_assoc] using hsel
          have hfactor :
              ∑ f ∈ F, wt f * ((Matrix.of fun i j =>
                (((R f i j * keyholeCoefficientKernel L).map
                  (algebraMap ℝ ℂ)).eval
                  ((r j : ℂ) * rootK Qgrid ^ (z j).val))).det *
                ∏ j, (rootK Qgrid ^ (-((I j + 2 * (L - 1) : ℕ) : ℤ))) ^
                  (z j).val) =
              (∑ f ∈ F, wt f * (Matrix.of fun i j =>
                (((R f i j * keyholeCoefficientKernel L).map
                  (algebraMap ℝ ℂ)).eval
                  ((r j : ℂ) * rootK Qgrid ^ (z j).val))).det) *
                ∏ j, (rootK Qgrid ^ (-((I j + 2 * (L - 1) : ℕ) : ℤ))) ^
                  (z j).val := by
            calc
              _ = ∑ f ∈ F, (wt f * (Matrix.of fun i j =>
                    (((R f i j * keyholeCoefficientKernel L).map
                      (algebraMap ℝ ℂ)).eval
                      ((r j : ℂ) * rootK Qgrid ^ (z j).val))).det) *
                    ∏ j, (rootK Qgrid ^ (-((I j + 2 * (L - 1) : ℕ) : ℤ))) ^
                      (z j).val := by
                    apply sum_congr rfl
                    intro f hf
                    ring
              _ = _ := by rw [Finset.sum_mul]
          calc
            _ = (∑ f ∈ F, wt f * (Matrix.of fun i j =>
                  (((R f i j * keyholeCoefficientKernel L).map
                    (algebraMap ℝ ℂ)).eval
                    ((r j : ℂ) * rootK Qgrid ^ (z j).val))).det) *
                  ∏ j, (rootK Qgrid ^ (-((I j + 2 * (L - 1) : ℕ) : ℤ))) ^
                    (z j).val := hfactor
            _ = _ := by rw [hdet]


/-- Joint Fourier-grid bound for a weighted support group. The pointwise hypothesis is on the
sum of the full root-grid determinants, not on individual support choices; this is the interface
needed to exploit the mixed Vandermonde estimate before taking absolute values. -/
theorem weighted_grouped_keyhole_matrix_det_norm_le_of_root_grid {m Qgrid L n J : ℕ}
    (hQ : 0 < Qgrid) (hmQ : m ≤ Qgrid) (S : Finset (Fin n)) (I : Fin m → ℕ)
    (R : (Fin n → Option (Fin J)) → Fin m → Fin m → ℝ[X])
    (weight : (Fin n → Option (Fin J)) → ℂ)
    (hdeg : ∀ f i j, (R f i j).natDegree < L)
    (hgrid : ∀ f i j,
      ((R f i j) * keyholeCoefficientKernel L).natDegree < Qgrid)
    (hcoef : ∀ j, I j + 2 * (L - 1) < Qgrid)
    (A : Fin Qgrid → ℝ) (hA : ∀ z, 0 ≤ A z) {C : ℝ} (hC : 0 ≤ C)
    (hpoint : ∀ z : Fin m → Fin Qgrid,
      ‖∑ f ∈ Finset.univ.filter
          (fun f : Fin n → Option (Fin J) => atomSupport f = S),
          weight f * (Matrix.of fun i j =>
            (((R f i j) * keyholeCoefficientKernel L).map (algebraMap ℝ ℂ)).eval
              (rootK Qgrid ^ (z j).val)).det‖ ≤
        C * (∏ j, A (z j)) * ‖singleRowDet (fourierL2F Qgrid m) z‖) :
    (Qgrid : ℝ)^m *
        ‖∑ f ∈ Finset.univ.filter
          (fun f : Fin n → Option (Fin J) => atomSupport f = S),
          weight f * (Matrix.of fun i j =>
            (keyholeFunctional (I j) (R f i j) : ℂ)).det‖ ≤
      (4 : ℝ)^m * C *
        Real.sqrt ((∑ z : Fin Qgrid, A z ^ 2)^m) *
        Real.sqrt ((Qgrid : ℝ)^m * m.factorial) := by
  classical
  let F := Finset.univ.filter
    (fun f : Fin n → Option (Fin J) => atomSupport f = S)
  let D : (Fin m → Fin Qgrid) → ℂ := fun z =>
    ∑ f ∈ F, weight f * (Matrix.of fun i j =>
      (((R f i j) * keyholeCoefficientKernel L).map (algebraMap ℝ ℂ)).eval
        (rootK Qgrid ^ (z j).val)).det
  let w : (Fin m → Fin Qgrid) → ℂ := fun z =>
    ∏ j, (rootK Qgrid ^ (-((I j + 2 * (L - 1) : ℕ) : ℤ))) ^ (z j).val
  have hrootNorm : ‖rootK Qgrid‖ = 1 := by
    simp [rootK, Complex.norm_exp, Complex.div_re]
  have hweight (z : Fin m → Fin Qgrid) : ‖w z‖ ≤ 1 := by
    change ‖∏ j : Fin m,
      (rootK Qgrid ^ (-((I j + 2 * (L - 1) : ℕ) : ℤ))) ^ (z j).val‖ ≤ 1
    rw [norm_prod]
    have hpow : ∀ j : Fin m,
        ‖rootK Qgrid ^ (-((I j + 2 * (L - 1) : ℕ) : ℤ))‖ = 1 := by
      intro j
      rw [norm_zpow, hrootNorm]
      simp
    have hprod : ∏ j : Fin m,
        ‖(rootK Qgrid ^ (-((I j + 2 * (L - 1) : ℕ) : ℤ))) ^ (z j).val‖ = 1 := by
      apply Finset.prod_eq_one
      intro j hj
      rw [norm_pow, hpow j]
      simp
    rw [hprod]
  have hid := weighted_grouped_keyhole_matrix_root_grid_identity_columns hQ S I R
    weight hdeg hgrid hcoef
  have hidNorm : (Qgrid : ℝ)^m *
      ‖∑ f ∈ F, weight f *
        (Matrix.of fun i j => (keyholeFunctional (I j) (R f i j) : ℂ)).det‖ =
      (4 : ℝ)^m * ‖∑ z : Fin m → Fin Qgrid, D z * w z‖ := by
    have h := congrArg (fun z : ℂ => ‖z‖) hid
    simpa [D, w, F, norm_mul, norm_pow] using h
  have hsumD : ∑ z : Fin m → Fin Qgrid, ‖D z‖ ≤
      C * (Real.sqrt ((∑ z : Fin Qgrid, A z ^ 2)^m) *
        Real.sqrt ((Qgrid : ℝ)^m * m.factorial)) := by
    calc
      _ ≤ ∑ z : Fin m → Fin Qgrid, C *
          ((∏ j, A (z j)) * ‖singleRowDet (fourierL2F Qgrid m) z‖) := by
        apply sum_le_sum
        intro z hz
        calc
          ‖D z‖ ≤ (C * ∏ j, A (z j)) *
              ‖singleRowDet (fourierL2F Qgrid m) z‖ := hpoint z
          _ = C * ((∏ j, A (z j)) *
              ‖singleRowDet (fourierL2F Qgrid m) z‖) := by ring
      _ = C * ∑ z : Fin m → Fin Qgrid,
          (∏ j, A (z j)) * ‖singleRowDet (fourierL2F Qgrid m) z‖ := by
        rw [Finset.mul_sum]
      _ ≤ _ := by
        have hfactor := sum_factorized_fourier_det_le hQ hmQ A hA
          (fun z : Fin m → Fin Qgrid =>
            (∏ j, A (z j)) * ‖singleRowDet (fourierL2F Qgrid m) z‖)
          (by intro z; rfl)
        exact mul_le_mul_of_nonneg_left hfactor hC
  have hsum : ∑ z : Fin m → Fin Qgrid, ‖D z * w z‖ ≤
      C * (Real.sqrt ((∑ z : Fin Qgrid, A z ^ 2)^m) *
        Real.sqrt ((Qgrid : ℝ)^m * m.factorial)) := by
    calc
      _ ≤ ∑ z : Fin m → Fin Qgrid, ‖D z‖ := by
        apply sum_le_sum
        intro z hz
        rw [norm_mul]
        have hn := norm_nonneg (D z)
        have hw := hweight z
        nlinarith
      _ ≤ _ := hsumD
  calc
    _ = (4 : ℝ)^m * ‖∑ z : Fin m → Fin Qgrid, D z * w z‖ := hidNorm
    _ ≤ (4 : ℝ)^m * ∑ z : Fin m → Fin Qgrid, ‖D z * w z‖ := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact norm_sum_le _ _
    _ ≤ (4 : ℝ)^m *
        (C * (Real.sqrt ((∑ z : Fin Qgrid, A z ^ 2)^m) *
          Real.sqrt ((Qgrid : ℝ)^m * m.factorial))) := by
      exact mul_le_mul_of_nonneg_left hsum (by positivity)
    _ = _ := by ring

/-- Fourier-grid estimate for an entire degree slice. Its analytic hypothesis bounds the
sum over all assignments of support cardinality `degree` at each grid point, so no absolute
values are taken before the full coefficient has been collected. -/
theorem weighted_degree_keyhole_matrix_det_norm_le_of_root_grid
    {m Qgrid L n J : ℕ} (hQ : 0 < Qgrid) (hmQ : m ≤ Qgrid) (degree : ℕ)
    (I : Fin m → ℕ)
    (R : (Fin n → Option (Fin J)) → Fin m → Fin m → ℝ[X])
    (weight : (Fin n → Option (Fin J)) → ℂ)
    (hdeg : ∀ f i j, (R f i j).natDegree < L)
    (hgrid : ∀ f i j,
      ((R f i j) * keyholeCoefficientKernel L).natDegree < Qgrid)
    (hcoef : ∀ j, I j + 2 * (L - 1) < Qgrid)
    (A : Fin Qgrid → ℝ) (hA : ∀ z, 0 ≤ A z) {C : ℝ} (hC : 0 ≤ C)
    (hpoint : ∀ z : Fin m → Fin Qgrid,
      ‖∑ f ∈ Finset.univ.filter
          (fun f : Fin n → Option (Fin J) => (atomSupport f).card = degree),
          weight f * (Matrix.of fun i j =>
            (((R f i j) * keyholeCoefficientKernel L).map (algebraMap ℝ ℂ)).eval
              (rootK Qgrid ^ (z j).val)).det‖ ≤
        C * (∏ j, A (z j)) * ‖singleRowDet (fourierL2F Qgrid m) z‖) :
    (Qgrid : ℝ)^m *
        ‖∑ f ∈ Finset.univ.filter
          (fun f : Fin n → Option (Fin J) => (atomSupport f).card = degree),
          weight f * (Matrix.of fun i j =>
            (keyholeFunctional (I j) (R f i j) : ℂ)).det‖ ≤
      (4 : ℝ)^m * C *
        Real.sqrt ((∑ z : Fin Qgrid, A z ^ 2)^m) *
        Real.sqrt ((Qgrid : ℝ)^m * m.factorial) := by
  classical
  let F := Finset.univ.filter
    (fun f : Fin n → Option (Fin J) => (atomSupport f).card = degree)
  let D : (Fin m → Fin Qgrid) → ℂ := fun z =>
    ∑ f ∈ F, weight f * (Matrix.of fun i j =>
      (((R f i j) * keyholeCoefficientKernel L).map (algebraMap ℝ ℂ)).eval
        (rootK Qgrid ^ (z j).val)).det
  let w : (Fin m → Fin Qgrid) → ℂ := fun z =>
    ∏ j, (rootK Qgrid ^ (-((I j + 2 * (L - 1) : ℕ) : ℤ))) ^ (z j).val
  have hrootNorm : ‖rootK Qgrid‖ = 1 := by
    simp [rootK, Complex.norm_exp, Complex.div_re]
  have hweight (z : Fin m → Fin Qgrid) : ‖w z‖ ≤ 1 := by
    change ‖∏ j : Fin m,
      (rootK Qgrid ^ (-((I j + 2 * (L - 1) : ℕ) : ℤ))) ^ (z j).val‖ ≤ 1
    rw [norm_prod]
    have hpow : ∀ j : Fin m,
        ‖rootK Qgrid ^ (-((I j + 2 * (L - 1) : ℕ) : ℤ))‖ = 1 := by
      intro j
      rw [norm_zpow, hrootNorm]
      simp
    have hprod : ∏ j : Fin m,
        ‖(rootK Qgrid ^ (-((I j + 2 * (L - 1) : ℕ) : ℤ))) ^ (z j).val‖ = 1 := by
      apply Finset.prod_eq_one
      intro j hj
      rw [norm_pow, hpow j]
      simp
    rw [hprod]
  have hid := weighted_degree_keyhole_matrix_root_grid_identity_columns
    hQ degree I R weight hdeg hgrid hcoef
  have hidNorm : (Qgrid : ℝ)^m *
      ‖∑ f ∈ F, weight f *
        (Matrix.of fun i j => (keyholeFunctional (I j) (R f i j) : ℂ)).det‖ =
      (4 : ℝ)^m * ‖∑ z : Fin m → Fin Qgrid, D z * w z‖ := by
    have h := congrArg (fun z : ℂ => ‖z‖) hid
    simpa [D, w, F, norm_mul, norm_pow] using h
  have hsumD : ∑ z : Fin m → Fin Qgrid, ‖D z‖ ≤
      C * (Real.sqrt ((∑ z : Fin Qgrid, A z ^ 2)^m) *
        Real.sqrt ((Qgrid : ℝ)^m * m.factorial)) := by
    calc
      _ ≤ ∑ z : Fin m → Fin Qgrid, C *
          ((∏ j, A (z j)) * ‖singleRowDet (fourierL2F Qgrid m) z‖) := by
        apply sum_le_sum
        intro z hz
        calc
          ‖D z‖ ≤ (C * ∏ j, A (z j)) *
              ‖singleRowDet (fourierL2F Qgrid m) z‖ := hpoint z
          _ = C * ((∏ j, A (z j)) *
              ‖singleRowDet (fourierL2F Qgrid m) z‖) := by ring
      _ = C * ∑ z : Fin m → Fin Qgrid,
          (∏ j, A (z j)) * ‖singleRowDet (fourierL2F Qgrid m) z‖ := by
        rw [Finset.mul_sum]
      _ ≤ _ := by
        have hfactor := sum_factorized_fourier_det_le hQ hmQ A hA
          (fun z : Fin m → Fin Qgrid =>
            (∏ j, A (z j)) * ‖singleRowDet (fourierL2F Qgrid m) z‖)
          (by intro z; rfl)
        exact mul_le_mul_of_nonneg_left hfactor hC
  have hsum : ∑ z : Fin m → Fin Qgrid, ‖D z * w z‖ ≤
      C * (Real.sqrt ((∑ z : Fin Qgrid, A z ^ 2)^m) *
        Real.sqrt ((Qgrid : ℝ)^m * m.factorial)) := by
    calc
      _ ≤ ∑ z : Fin m → Fin Qgrid, ‖D z‖ := by
        apply sum_le_sum
        intro z hz
        rw [norm_mul]
        have hn := norm_nonneg (D z)
        have hw := hweight z
        nlinarith
      _ ≤ _ := hsumD
  calc
    _ = (4 : ℝ)^m * ‖∑ z : Fin m → Fin Qgrid, D z * w z‖ := hidNorm
    _ ≤ (4 : ℝ)^m * ∑ z : Fin m → Fin Qgrid, ‖D z * w z‖ := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact norm_sum_le _ _
    _ ≤ (4 : ℝ)^m *
        (C * (Real.sqrt ((∑ z : Fin Qgrid, A z ^ 2)^m) *
          Real.sqrt ((Qgrid : ℝ)^m * m.factorial))) := by
      exact mul_le_mul_of_nonneg_left hsum (by positivity)
    _ = _ := by ring

/-- A common polynomial multiplier in the sampled columns factors out of the entire
selected-row determinant. This lets the Fourier kernel be removed after grouping assignments,
while preserving the determinant that carries the joint Vandermonde. -/
theorem det_rowSelected_eval_mul_common_column_kernel {n J : ℕ}
    (A : Matrix (Fin n) (Fin n) ℂ[X]) (U : Fin n → Fin J → ℂ)
    (W : Fin J → Fin n → ℂ[X]) (K : ℂ[X]) (S : Finset (Fin n))
    (z : Fin n → ℂ) :
    (rowSelectedAtomMatrixRing
      (Matrix.of fun i j => (A i j * K).eval (z j)) U
      (fun a j => (W a j * K).eval (z j)) S).det =
    (rowSelectedAtomMatrixRing
      (Matrix.of fun i j => (A i j).eval (z j)) U
      (fun a j => (W a j).eval (z j)) S).det *
      ∏ j, K.eval (z j) := by
  classical
  let M := rowSelectedAtomMatrixRing
    (Matrix.of fun i j => (A i j).eval (z j)) U
    (fun a j => (W a j).eval (z j)) S
  let D : Matrix (Fin n) (Fin n) ℂ := Matrix.diagonal fun j => K.eval (z j)
  have hmat : rowSelectedAtomMatrixRing
      (Matrix.of fun i j => (A i j * K).eval (z j)) U
      (fun a j => (W a j * K).eval (z j)) S = M * D := by
    ext i j
    by_cases hi : i ∈ S
    · simp [M, D, rowSelectedAtomMatrixRing, Matrix.mul_apply, Matrix.diagonal,
        Polynomial.eval_mul, hi]
      change (∑ x ∈ (Finset.univ : Finset (Fin J)),
          U i x * ((W x j).eval (z j) * K.eval (z j))) =
        (∑ a ∈ (Finset.univ : Finset (Fin J)), U i a * (W a j).eval (z j)) * K.eval (z j)
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro a ha
      ring
    · simp [M, D, rowSelectedAtomMatrixRing, Matrix.mul_apply, Matrix.diagonal,
        Polynomial.eval_mul, hi]
  rw [hmat, Matrix.det_mul, Matrix.det_diagonal]

/-- Norm version of the common-column-kernel factorization, suitable for the pointwise
Fourier-grid estimate. -/
theorem norm_det_rowSelected_eval_mul_common_column_kernel {n J : ℕ}
    (A : Matrix (Fin n) (Fin n) ℂ[X]) (U : Fin n → Fin J → ℂ)
    (W : Fin J → Fin n → ℂ[X]) (K : ℂ[X]) (S : Finset (Fin n))
    (z : Fin n → ℂ) :
    ‖(rowSelectedAtomMatrixRing
      (Matrix.of fun i j => (A i j * K).eval (z j)) U
      (fun a j => (W a j * K).eval (z j)) S).det‖ =
    ‖(rowSelectedAtomMatrixRing
      (Matrix.of fun i j => (A i j).eval (z j)) U
      (fun a j => (W a j).eval (z j)) S).det‖ *
      ∏ j, ‖K.eval (z j)‖ := by
  rw [det_rowSelected_eval_mul_common_column_kernel, norm_mul, norm_prod]

/-- Transfer a pointwise estimate for the kernel-free grouped determinant through a common
column kernel. Polynomially sized Fourier-kernel factors can therefore be charged separately
from the joint Vandermonde estimate. -/
theorem norm_det_rowSelected_eval_mul_common_column_kernel_le
    {n J : ℕ} (A : Matrix (Fin n) (Fin n) ℂ[X]) (U : Fin n → Fin J → ℂ)
    (W : Fin J → Fin n → ℂ[X]) (K : ℂ[X]) (S : Finset (Fin n))
    (z : Fin n → ℂ) {C κ P : ℝ} (hC : 0 ≤ C) (hκ : 0 ≤ κ) (hP : 0 ≤ P)
    (hbase : ‖(rowSelectedAtomMatrixRing
      (Matrix.of fun i j => (A i j).eval (z j)) U
      (fun a j => (W a j).eval (z j)) S).det‖ ≤ C * P)
    (hkernel : ∏ j, ‖K.eval (z j)‖ ≤ κ) :
    ‖(rowSelectedAtomMatrixRing
      (Matrix.of fun i j => (A i j * K).eval (z j)) U
      (fun a j => (W a j * K).eval (z j)) S).det‖ ≤ (C * κ) * P := by
  rw [norm_det_rowSelected_eval_mul_common_column_kernel]
  calc
    _ ≤ (C * P) * ∏ j, ‖K.eval (z j)‖ :=
      mul_le_mul_of_nonneg_right hbase (prod_nonneg fun j _ => norm_nonneg _)
    _ ≤ (C * P) * κ := mul_le_mul_of_nonneg_left hkernel (mul_nonneg hC hP)
    _ = (C * κ) * P := by ring

/-- The grouped coefficient theorem can consume the exact selected-row determinant from the
Fourier-grid identity. Thus its only analytic input is a pointwise estimate for the combined
selected determinant, not separate estimates for atom assignments. -/
theorem weighted_grouped_keyhole_matrix_det_norm_le_of_selected_row_grid
    {m Qgrid L J : ℕ} (hQ : 0 < Qgrid) (hmQ : m ≤ Qgrid)
    (S : Finset (Fin m)) (I : Fin m → ℕ)
    (A₀ : Matrix (Fin m) (Fin m) ℝ[X]) (U : Fin m → Fin J → ℝ)
    (W : Fin J → Fin m → ℝ[X])
    (hdegA : ∀ i j, (A₀ i j).natDegree < L)
    (hdegW : ∀ a j, (W a j).natDegree < L)
    (hgridA : ∀ i j, (A₀ i j * keyholeCoefficientKernel L).natDegree < Qgrid)
    (hgridW : ∀ a j, (W a j * keyholeCoefficientKernel L).natDegree < Qgrid)
    (hcoef : ∀ j, I j + 2 * (L - 1) < Qgrid)
    (A : Fin Qgrid → ℝ) (hA : ∀ z, 0 ≤ A z) {C : ℝ} (hC : 0 ≤ C)
    (hselected : ∀ z : Fin m → Fin Qgrid,
      ‖(rowSelectedAtomMatrixRing
        (Matrix.of fun i j =>
          (((A₀ i j * keyholeCoefficientKernel L).map (algebraMap ℝ ℂ)).eval
            (rootK Qgrid ^ (z j).val)))
        (fun i a => (U i a : ℂ))
        (fun a j =>
          (((W a j * keyholeCoefficientKernel L).map (algebraMap ℝ ℂ)).eval
            (rootK Qgrid ^ (z j).val))) S).det‖ ≤
        C * (∏ j, A (z j)) * ‖singleRowDet (fourierL2F Qgrid m) z‖) :
    (Qgrid : ℝ)^m *
        ‖∑ f ∈ Finset.univ.filter
          (fun f : Fin m → Option (Fin J) => atomSupport f = S),
          (∏ r, (f r).elim 1 (fun a => (U r a : ℂ))) *
            (Matrix.of fun i j =>
              (keyholeFunctional (I j)
                ((f i).elim (A₀ i j) (fun a => W a j)) : ℂ)).det‖ ≤
      (4 : ℝ)^m * C *
        Real.sqrt ((∑ z : Fin Qgrid, A z ^ 2)^m) *
        Real.sqrt ((Qgrid : ℝ)^m * m.factorial) := by
  classical
  let R : (Fin m → Option (Fin J)) → Fin m → Fin m → ℝ[X] :=
    fun f i j => (f i).elim (A₀ i j) (fun a => W a j)
  let weight : (Fin m → Option (Fin J)) → ℂ := fun f =>
    ∏ r, (f r).elim 1 (fun a => (U r a : ℂ))
  apply weighted_grouped_keyhole_matrix_det_norm_le_of_root_grid
    hQ hmQ S I R weight
  · intro f i j
    cases hf : f i <;> simp [R, hf] <;> first
      | exact hdegA i j
      | exact hdegW _ j
  · intro f i j
    cases hf : f i <;> simp [R, hf] <;> first
      | exact hgridA i j
      | exact hgridW _ j
  · exact hcoef
  · exact hA
  · exact hC
  · intro z
    have hgroup := keyhole_root_grid_row_atom_group_eq_selected
      hQ z A₀ U W (keyholeCoefficientKernel L) S
    have hrewrite :
        (∑ f ∈ Finset.univ.filter (fun f : Fin m → Option (Fin J) =>
          (Finset.univ.filter fun r : Fin m => (f r).isSome = true) = S),
          weight f * ((Matrix.of fun i j =>
            (((R f i j * keyholeCoefficientKernel L).map
              (algebraMap ℝ ℂ)).eval (rootK Qgrid ^ (z j).val))).det)) =
        (rowSelectedAtomMatrixRing
          (Matrix.of fun i j =>
            (((A₀ i j * keyholeCoefficientKernel L).map
              (algebraMap ℝ ℂ)).eval (rootK Qgrid ^ (z j).val)))
          (fun i a => (U i a : ℂ))
          (fun a j =>
            (((W a j * keyholeCoefficientKernel L).map
              (algebraMap ℝ ℂ)).eval (rootK Qgrid ^ (z j).val))) S).det := by
      simpa [R, weight] using hgroup
    have hfilter :
        Finset.univ.filter (fun f : Fin m → Option (Fin J) => atomSupport f = S) =
        Finset.univ.filter (fun f : Fin m → Option (Fin J) =>
          (Finset.univ.filter fun r : Fin m => (f r).isSome = true) = S) := by
      apply Finset.filter_congr
      intro f
      simp [atomSupport]
    have hrewrite' := hrewrite
    rw [← hfilter] at hrewrite'
    rw [hrewrite']
    exact hselected z

/-- A keyhole-functional determinant inherits any pointwise Fourier-grid factorization.
The common root-grid identity converts the determinant to a finite sum; Cauchy--Schwarz then
controls its Vandermonde factor without taking absolute values of individual matrix entries. -/
theorem keyhole_matrix_det_norm_le_of_root_grid {m Qgrid L : ℕ}
    (hQ : 0 < Qgrid) (hmQ : m ≤ Qgrid) (I : Fin m → ℕ)
    (R : Fin m → Fin m → ℝ[X])
    (hdeg : ∀ i j, (R i j).natDegree < L)
    (hgrid : ∀ i j,
      ((R i j) * keyholeCoefficientKernel L).natDegree < Qgrid)
    (hcoef : ∀ j, I j + 2 * (L - 1) < Qgrid)
    (A : Fin Qgrid → ℝ) (hA : ∀ z, 0 ≤ A z) {C : ℝ} (hC : 0 ≤ C)
    (hpoint : ∀ z : Fin m → Fin Qgrid,
      ‖(Matrix.of fun i j =>
        (((R i j) * keyholeCoefficientKernel L).map (algebraMap ℝ ℂ)).eval
          (rootK Qgrid ^ (z j).val)).det‖ ≤
        C * (∏ j, A (z j)) * ‖singleRowDet (fourierL2F Qgrid m) z‖) :
    (Qgrid : ℝ)^m *
        ‖(Matrix.of fun i j => (keyholeFunctional (I j) (R i j) : ℂ)).det‖ ≤
      (4 : ℝ)^m * C *
        Real.sqrt ((∑ z : Fin Qgrid, A z ^ 2)^m) *
        Real.sqrt ((Qgrid : ℝ)^m * m.factorial) := by
  classical
  let D : (Fin m → Fin Qgrid) → ℂ := fun z =>
    (Matrix.of fun i j =>
      (((R i j) * keyholeCoefficientKernel L).map (algebraMap ℝ ℂ)).eval
        (rootK Qgrid ^ (z j).val)).det
  let w : (Fin m → Fin Qgrid) → ℂ := fun z =>
    ∏ j, (rootK Qgrid ^ (-((I j + 2 * (L - 1) : ℕ) : ℤ))) ^ (z j).val
  have hrootNorm : ‖rootK Qgrid‖ = 1 := by
    simp [rootK, Complex.norm_exp, Complex.div_re]
  have hweight (z : Fin m → Fin Qgrid) : ‖w z‖ ≤ 1 := by
    change ‖∏ j : Fin m,
      (rootK Qgrid ^ (-((I j + 2 * (L - 1) : ℕ) : ℤ))) ^ (z j).val‖ ≤ 1
    rw [norm_prod]
    have hpow : ∀ j : Fin m,
        ‖rootK Qgrid ^ (-((I j + 2 * (L - 1) : ℕ) : ℤ))‖ = 1 := by
      intro j
      rw [norm_zpow, hrootNorm]
      simp
    have hprod : ∏ j : Fin m,
        ‖(rootK Qgrid ^ (-((I j + 2 * (L - 1) : ℕ) : ℤ))) ^ (z j).val‖ = 1 := by
      apply Finset.prod_eq_one
      intro j hj
      rw [norm_pow, hpow j]
      simp
    rw [hprod]
  have hid := keyhole_matrix_root_grid_identity_columns hQ I R hdeg hgrid hcoef
  have hidNorm : (Qgrid : ℝ)^m *
      ‖(Matrix.of fun i j => (keyholeFunctional (I j) (R i j) : ℂ)).det‖ =
      (4 : ℝ)^m * ‖∑ z : Fin m → Fin Qgrid, D z * w z‖ := by
    have h := congrArg (fun z : ℂ => ‖z‖) hid
    simpa [D, w, norm_mul, norm_pow] using h
  have hsumD : ∑ z : Fin m → Fin Qgrid, ‖D z‖ ≤
      C * (Real.sqrt ((∑ z : Fin Qgrid, A z ^ 2)^m) *
        Real.sqrt ((Qgrid : ℝ)^m * m.factorial)) := by
    calc
      _ ≤ ∑ z : Fin m → Fin Qgrid, C *
          ((∏ j, A (z j)) * ‖singleRowDet (fourierL2F Qgrid m) z‖) := by
        apply sum_le_sum
        intro z hz
        calc
          ‖D z‖ ≤ (C * ∏ j, A (z j)) *
              ‖singleRowDet (fourierL2F Qgrid m) z‖ := hpoint z
          _ = C * ((∏ j, A (z j)) *
              ‖singleRowDet (fourierL2F Qgrid m) z‖) := by ring
      _ = C * ∑ z : Fin m → Fin Qgrid,
          (∏ j, A (z j)) * ‖singleRowDet (fourierL2F Qgrid m) z‖ := by rw [Finset.mul_sum]
      _ ≤ _ := by
        have hfactor := sum_factorized_fourier_det_le hQ hmQ A hA
          (fun z : Fin m → Fin Qgrid =>
            (∏ j, A (z j)) * ‖singleRowDet (fourierL2F Qgrid m) z‖)
          (by intro z; rfl)
        exact mul_le_mul_of_nonneg_left hfactor hC
  have hsum : ∑ z : Fin m → Fin Qgrid, ‖D z * w z‖ ≤
      C * (Real.sqrt ((∑ z : Fin Qgrid, A z ^ 2)^m) *
        Real.sqrt ((Qgrid : ℝ)^m * m.factorial)) := by
    calc
      _ ≤ ∑ z : Fin m → Fin Qgrid, ‖D z‖ := by
        apply sum_le_sum
        intro z hz
        rw [norm_mul]
        have hn := norm_nonneg (D z)
        have hw := hweight z
        nlinarith
      _ ≤ _ := hsumD
  calc
    (Qgrid : ℝ)^m *
        ‖(Matrix.of fun i j => (keyholeFunctional (I j) (R i j) : ℂ)).det‖ =
      (4 : ℝ)^m * ‖∑ z : Fin m → Fin Qgrid, D z * w z‖ := hidNorm
    _ ≤ (4 : ℝ)^m * ∑ z : Fin m → Fin Qgrid, ‖D z * w z‖ := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact norm_sum_le _ _
    _ ≤ (4 : ℝ)^m *
        (C * (Real.sqrt ((∑ z : Fin Qgrid, A z ^ 2)^m) *
          Real.sqrt ((Qgrid : ℝ)^m * m.factorial))) := by
      exact mul_le_mul_of_nonneg_left hsum (by positivity)
    _ = _ := by ring

end CatalanMeasure

end
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
