/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
module

public import Submission.CatalanMeasure.GenD.Analytic.ShiftedBounds
public import Submission.CatalanMeasure.GenD.Signed.ShiftedKeyhole
public import Submission.CatalanMeasure.JointKeyholeCoefficient
public import Submission.CatalanMeasure.GenD.Signed.DesignConst

@[expose] public section

namespace CatalanMeasure.GenD.Analytic

open Polynomial Finset OAI.InternalCatalan CatalanMeasure.Parametric
open CatalanMeasure.GenD.Signed.Keyhole

noncomputable section

/-- Moving the common-kernel normalization from a selected atom weight into its atom-side
coefficient preserves the entire selected-row matrix, not just one entry. This is the scaling
needed to use the grouped coefficient/grid estimates without separating assignments. -/
theorem rowSelectedAtomMatrix_eq_of_common_coeff_scaling
    {n J : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (U : Fin n → Fin J → ℝ)
    (S : Finset (Fin n)) (d : Fin J → ℝ) (c : ℝ)
    (W C : Fin J → Fin n → ℝ)
    (hd : ∀ a, d a ≠ 0) (hscale : ∀ a k, d a * W a k = c * C a k) :
    rowSelectedAtomMatrix A U W S =
      rowSelectedAtomMatrix A (fun r a => c * U r a / d a) C S := by
  ext r k
  by_cases hr : r ∈ S
  · simp only [rowSelectedAtomMatrix, Matrix.of_apply, if_pos hr]
    apply Finset.sum_congr rfl
    intro a ha
    calc
      U r a * W a k = (U r a / d a) * (d a * W a k) := by
        field_simp [hd a]
      _ = (U r a / d a) * (c * C a k) := by rw [hscale]
      _ = (c * U r a / d a) * C a k := by ring
  · simp [rowSelectedAtomMatrix, Matrix.of_apply, hr]

/-- Each transformed shifted atom weight is a single coefficient of a polynomial with the
same finite keyhole kernel. This is the entrywise bridge from the actual selected atom matrix
to the common root-grid determinant identity. -/
theorem shiftedWeight_eq_common_kernel_coeff (P : Parameters) (N L J : ℕ)
    (τ : Fin J → ℝ) (a : Fin J) (k : Fin (P.n N))
    (hdeg : ∀ e, P.H N ≤ e →
      (rowCommonFactor P N * quadBasis τ a).coeff e = 0)
    (hcut : ((rowCommonFactor P N * quadBasis τ a * (X - 1) ^ (P.q N)) *
        (X - C (1/4 : ℝ)) ^ (P.n N - 1 - k.val)).natDegree < L) :
    shiftedWeight P N k.val τ a =
      4 * (((rowCommonFactor P N * quadBasis τ a * (X - 1) ^ (P.q N)) *
        (X - C (1/4 : ℝ)) ^ (P.n N - 1 - k.val) * keyholeCoefficientKernel L).coeff
        (P.b N + P.q N + (P.n N - 1) + 2 * (L - 1))) /
        (rowCommonFactor P N).eval (τ a) := by
  have hk : k.val < P.n N := k.isLt
  have hshift := CatalanMeasure.GenD.Signed.Keyhole.restrictedWeight_shiftedColumns
    P N (1/4) k τ a hdeg
  rw [shiftedWeight, dif_pos hk]
  rw [hshift]
  have hkernel := keyholeFunctional_eq_kernel_coeff_of_cutoff
    (P.b N + P.q N + (P.n N - 1)) L
    ((rowCommonFactor P N * quadBasis τ a * (X - 1) ^ (P.q N)) *
      (X - C (1/4 : ℝ)) ^ (P.n N - 1 - k.val)) hcut
  rw [hkernel]

/-- Denominator-cleared form of `shiftedWeight_eq_common_kernel_coeff`. This is the form needed
when inserting the atom row into a determinant: the common row factor is canceled against the
kernel coefficient without distributing the keyhole functional across its summands. -/
theorem shiftedWeight_mul_common_kernel_coeff (P : Parameters) (N L J : ℕ)
    (τ : Fin J → ℝ) (a : Fin J) (k : Fin (P.n N))
    (hdeg : ∀ e, P.H N ≤ e →
      (rowCommonFactor P N * quadBasis τ a).coeff e = 0)
    (hcut : ((rowCommonFactor P N * quadBasis τ a * (X - 1) ^ (P.q N)) *
        (X - C (1/4 : ℝ)) ^ (P.n N - 1 - k.val)).natDegree < L)
    (hne : (rowCommonFactor P N).eval (τ a) ≠ 0) :
    (rowCommonFactor P N).eval (τ a) * shiftedWeight P N k.val τ a =
      4 * (((rowCommonFactor P N * quadBasis τ a * (X - 1) ^ (P.q N)) *
        (X - C (1/4 : ℝ)) ^ (P.n N - 1 - k.val) * keyholeCoefficientKernel L).coeff
        (P.b N + P.q N + (P.n N - 1) + 2 * (L - 1))) := by
  rw [shiftedWeight_eq_common_kernel_coeff P N L J τ a k hdeg hcut]
  field_simp

/-- Concrete selected-row form of the common-kernel normalization. It moves the atom-dependent
row denominator and factor `4` into the atom-side coefficient, leaving a single shared kernel
coefficient matrix across every assignment on `S`. -/
theorem rowSelectedAtomMatrix_eq_shiftedWeight_common_kernel_coeff
    (P : Parameters) (N L J : ℕ) (τ : Fin J → ℝ)
    (A : Matrix (Fin (P.n N)) (Fin (P.n N)) ℝ)
    (U : Fin (P.n N) → Fin J → ℝ) (S : Finset (Fin (P.n N)))
    (hdeg : ∀ a e, P.H N ≤ e →
      (rowCommonFactor P N * quadBasis τ a).coeff e = 0)
    (hcut : ∀ a (k : Fin (P.n N)),
      ((rowCommonFactor P N * quadBasis τ a * (X - 1) ^ (P.q N)) *
        (X - C (1/4 : ℝ)) ^ (P.n N - 1 - k.val)).natDegree < L)
    (hne : ∀ a, (rowCommonFactor P N).eval (τ a) ≠ 0) :
    rowSelectedAtomMatrix A U (fun a k => shiftedWeight P N k.val τ a) S =
      rowSelectedAtomMatrix A
        (fun r a => 4 * U r a / (rowCommonFactor P N).eval (τ a))
        (fun a k =>
          (((rowCommonFactor P N * quadBasis τ a * (X - 1) ^ (P.q N)) *
            (X - C (1/4 : ℝ)) ^ (P.n N - 1 - k.val) * keyholeCoefficientKernel L).coeff
            (P.b N + P.q N + (P.n N - 1) + 2 * (L - 1)))) S := by
  apply rowSelectedAtomMatrix_eq_of_common_coeff_scaling
  · exact hne
  · intro a k
    exact shiftedWeight_mul_common_kernel_coeff P N L J τ a k
      (fun e he => hdeg a e he) (hcut a k) (hne a)

/-- The same selected-row identity with the common kernel left as a polynomial. This is the
form consumed by the grouped keyhole/Fourier-grid determinant theorem. -/
theorem rowSelectedAtomMatrix_eq_shiftedWeight_keyhole_functional
    (P : Parameters) (N L J : ℕ) (τ : Fin J → ℝ)
    (A : Matrix (Fin (P.n N)) (Fin (P.n N)) ℝ)
    (U : Fin (P.n N) → Fin J → ℝ) (S : Finset (Fin (P.n N)))
    (hdeg : ∀ a e, P.H N ≤ e →
      (rowCommonFactor P N * quadBasis τ a).coeff e = 0)
    (hcut : ∀ a (k : Fin (P.n N)),
      ((rowCommonFactor P N * quadBasis τ a * (X - 1) ^ (P.q N)) *
        (X - C (1/4 : ℝ)) ^ (P.n N - 1 - k.val)).natDegree < L)
    (hne : ∀ a, (rowCommonFactor P N).eval (τ a) ≠ 0) :
    rowSelectedAtomMatrix A U (fun a k => shiftedWeight P N k.val τ a) S =
      rowSelectedAtomMatrix A
        (fun r a => U r a / (rowCommonFactor P N).eval (τ a))
        (fun a k => keyholeFunctional (P.b N + P.q N + (P.n N - 1))
          ((rowCommonFactor P N * quadBasis τ a * (X - 1) ^ (P.q N)) *
            (X - C (1/4 : ℝ)) ^ (P.n N - 1 - k.val))) S := by
  convert rowSelectedAtomMatrix_eq_of_common_coeff_scaling A U S
    (fun a => (rowCommonFactor P N).eval (τ a)) 1
    (fun a k => shiftedWeight P N k.val τ a)
    (fun a k => keyholeFunctional (P.b N + P.q N + (P.n N - 1))
      ((rowCommonFactor P N * quadBasis τ a * (X - 1) ^ (P.q N)) *
        (X - C (1/4 : ℝ)) ^ (P.n N - 1 - k.val))) hne ?_ using 1
  · funext r a
    simp
  · intro a k
    rw [keyholeFunctional_eq_kernel_coeff_of_cutoff
      (P.b N + P.q N + (P.n N - 1)) L _ (hcut a k)]
    simpa using shiftedWeight_mul_common_kernel_coeff P N L J τ a k
      (fun e he => hdeg a e he) (hcut a k) (hne a)

/-- Determinant form of the shared-kernel coefficient normalization. The right-hand side now
has exactly the polynomial-coefficient matrix consumed by the grouped Fourier-grid bounds. -/
theorem det_rowSelectedAtomMatrix_eq_shiftedWeight_common_kernel_coeff
    (P : Parameters) (N L J : ℕ) (τ : Fin J → ℝ)
    (A : Matrix (Fin (P.n N)) (Fin (P.n N)) ℝ)
    (U : Fin (P.n N) → Fin J → ℝ) (S : Finset (Fin (P.n N)))
    (hdeg : ∀ a e, P.H N ≤ e →
      (rowCommonFactor P N * quadBasis τ a).coeff e = 0)
    (hcut : ∀ a (k : Fin (P.n N)),
      ((rowCommonFactor P N * quadBasis τ a * (X - 1) ^ (P.q N)) *
        (X - C (1/4 : ℝ)) ^ (P.n N - 1 - k.val)).natDegree < L)
    (hne : ∀ a, (rowCommonFactor P N).eval (τ a) ≠ 0) :
    (rowSelectedAtomMatrix A U
      (fun a k => shiftedWeight P N k.val τ a) S).det =
    (rowSelectedAtomMatrix A
      (fun r a => 4 * U r a / (rowCommonFactor P N).eval (τ a))
      (fun a k =>
        (((rowCommonFactor P N * quadBasis τ a * (X - 1) ^ (P.q N)) *
          (X - C (1/4 : ℝ)) ^ (P.n N - 1 - k.val) * keyholeCoefficientKernel L).coeff
          (P.b N + P.q N + (P.n N - 1) + 2 * (L - 1)))) S).det := by
  exact congrArg Matrix.det (rowSelectedAtomMatrix_eq_shiftedWeight_common_kernel_coeff
    P N L J τ A U S hdeg hcut hne)

/-- Determinant form of the selected-row normalization, ready to insert support by support
in the grouped perturbation expansion. -/
theorem det_rowSelectedAtomMatrix_eq_shiftedWeight_keyhole_functional
    (P : Parameters) (N L J : ℕ) (τ : Fin J → ℝ)
    (A : Matrix (Fin (P.n N)) (Fin (P.n N)) ℝ)
    (U : Fin (P.n N) → Fin J → ℝ) (S : Finset (Fin (P.n N)))
    (hdeg : ∀ a e, P.H N ≤ e →
      (rowCommonFactor P N * quadBasis τ a).coeff e = 0)
    (hcut : ∀ a (k : Fin (P.n N)),
      ((rowCommonFactor P N * quadBasis τ a * (X - 1) ^ (P.q N)) *
        (X - C (1/4 : ℝ)) ^ (P.n N - 1 - k.val)).natDegree < L)
    (hne : ∀ a, (rowCommonFactor P N).eval (τ a) ≠ 0) :
    (rowSelectedAtomMatrix A U
      (fun a k => shiftedWeight P N k.val τ a) S).det =
    (rowSelectedAtomMatrix A
      (fun r a => U r a / (rowCommonFactor P N).eval (τ a))
      (fun a k => keyholeFunctional (P.b N + P.q N + (P.n N - 1))
        ((rowCommonFactor P N * quadBasis τ a * (X - 1) ^ (P.q N)) *
          (X - C (1/4 : ℝ)) ^ (P.n N - 1 - k.val))) S).det := by
  exact congrArg Matrix.det (rowSelectedAtomMatrix_eq_shiftedWeight_keyhole_functional
    P N L J τ A U S hdeg hcut hne)

/-- The normalization preserves the full assignment sum on each support. This explicitly
connects the concrete shifted determinant to the grouped (rather than assignmentwise) contour
interface. -/
theorem shiftedWeight_grouped_support_sum_eq_keyhole_functional
    (P : Parameters) (N L J : ℕ) (τ : Fin J → ℝ)
    (A : Matrix (Fin (P.n N)) (Fin (P.n N)) ℝ)
    (U : Fin (P.n N) → Fin J → ℝ) (S : Finset (Fin (P.n N)))
    (hdeg : ∀ a e, P.H N ≤ e →
      (rowCommonFactor P N * quadBasis τ a).coeff e = 0)
    (hcut : ∀ a (k : Fin (P.n N)),
      ((rowCommonFactor P N * quadBasis τ a * (X - 1) ^ (P.q N)) *
        (X - C (1/4 : ℝ)) ^ (P.n N - 1 - k.val)).natDegree < L)
    (hne : ∀ a, (rowCommonFactor P N).eval (τ a) ≠ 0) :
    ∑ f ∈ Finset.univ.filter (fun f : Fin (P.n N) → Option (Fin J) =>
        CatalanMeasure.atomSupport f = S),
      (∏ r, (f r).elim 1 (fun a => U r a)) *
        (CatalanMeasure.rowAtomMatrix A
          (fun a k => shiftedWeight P N k.val τ a) f).det =
    ∑ f ∈ Finset.univ.filter (fun f : Fin (P.n N) → Option (Fin J) =>
        CatalanMeasure.atomSupport f = S),
      (∏ r, (f r).elim 1 (fun a => U r a /
        (rowCommonFactor P N).eval (τ a))) *
        (CatalanMeasure.rowAtomMatrix A
          (fun a k => keyholeFunctional (P.b N + P.q N + (P.n N - 1))
            ((rowCommonFactor P N * quadBasis τ a * (X - 1) ^ (P.q N)) *
              (X - C (1/4 : ℝ)) ^ (P.n N - 1 - k.val))) f).det := by
  let W₀ : Fin J → Fin (P.n N) → ℝ := fun a k => shiftedWeight P N k.val τ a
  let U₁ : Fin (P.n N) → Fin J → ℝ := fun r a =>
    U r a / (rowCommonFactor P N).eval (τ a)
  let W₁ : Fin J → Fin (P.n N) → ℝ := fun a k =>
    keyholeFunctional (P.b N + P.q N + (P.n N - 1))
      ((rowCommonFactor P N * quadBasis τ a * (X - 1) ^ (P.q N)) *
        (X - C (1/4 : ℝ)) ^ (P.n N - 1 - k.val))
  have hdet := det_rowSelectedAtomMatrix_eq_shiftedWeight_keyhole_functional
    P N L J τ A U S hdeg hcut hne
  have hleft := CatalanMeasure.det_rowSelectedAtomMatrix_eq_sum_support A U W₀ S
  have hright := CatalanMeasure.det_rowSelectedAtomMatrix_eq_sum_support A U₁ W₁ S
  have hleft' : (∑ f ∈ Finset.univ.filter (fun f : Fin (P.n N) → Option (Fin J) =>
      CatalanMeasure.atomSupport f = S),
      (∏ r, (f r).elim 1 (fun a => U r a)) *
        (CatalanMeasure.rowAtomMatrix A W₀ f).det) =
      (rowSelectedAtomMatrix A U W₀ S).det := by
    rw [Finset.sum_filter]
    exact hleft.symm
  have hright' : (∑ f ∈ Finset.univ.filter (fun f : Fin (P.n N) → Option (Fin J) =>
      CatalanMeasure.atomSupport f = S),
      (∏ r, (f r).elim 1 (fun a => U₁ r a)) *
        (CatalanMeasure.rowAtomMatrix A W₁ f).det) =
      (rowSelectedAtomMatrix A U₁ W₁ S).det := by
    rw [Finset.sum_filter]
    exact hright.symm
  calc
    _ = (rowSelectedAtomMatrix A U W₀ S).det := hleft'
    _ = (rowSelectedAtomMatrix A U₁ W₁ S).det := hdet
    _ = _ := hright'.symm

/-- Same identity expressed in the exact `R f i j` layout of the grouped keyhole theorem.
The physical polynomial entries need only realize the original physical matrix under the
columnwise keyhole functional. -/
theorem shiftedWeight_grouped_support_sum_eq_keyhole_polynomial_rows
    (P : Parameters) (N L J : ℕ) (τ : Fin J → ℝ)
    (A₀ : Matrix (Fin (P.n N)) (Fin (P.n N)) ℝ[X])
    (A : Matrix (Fin (P.n N)) (Fin (P.n N)) ℝ)
    (hA : ∀ r k, keyholeFunctional (P.b N + P.q N + (P.n N - 1))
      (A₀ r k) = A r k)
    (U : Fin (P.n N) → Fin J → ℝ) (S : Finset (Fin (P.n N)))
    (hdeg : ∀ a e, P.H N ≤ e →
      (rowCommonFactor P N * quadBasis τ a).coeff e = 0)
    (hcut : ∀ a (k : Fin (P.n N)),
      ((rowCommonFactor P N * quadBasis τ a * (X - 1) ^ (P.q N)) *
        (X - C (1/4 : ℝ)) ^ (P.n N - 1 - k.val)).natDegree < L)
    (hne : ∀ a, (rowCommonFactor P N).eval (τ a) ≠ 0) :
    ∑ f ∈ Finset.univ.filter (fun f : Fin (P.n N) → Option (Fin J) =>
        CatalanMeasure.atomSupport f = S),
      (∏ r, (f r).elim 1 (fun a => U r a)) *
        (CatalanMeasure.rowAtomMatrix A
          (fun a k => shiftedWeight P N k.val τ a) f).det =
    ∑ f ∈ Finset.univ.filter (fun f : Fin (P.n N) → Option (Fin J) =>
        CatalanMeasure.atomSupport f = S),
      (∏ r, (f r).elim 1 (fun a => U r a /
        (rowCommonFactor P N).eval (τ a))) *
        (Matrix.of fun r k => keyholeFunctional (P.b N + P.q N + (P.n N - 1))
          ((f r).elim (A₀ r k) (fun a =>
            (rowCommonFactor P N * quadBasis τ a * (X - 1) ^ (P.q N)) *
              (X - C (1/4 : ℝ)) ^ (P.n N - 1 - k.val)))).det := by
  let W₁ : Fin J → Fin (P.n N) → ℝ := fun a k =>
    keyholeFunctional (P.b N + P.q N + (P.n N - 1))
      ((rowCommonFactor P N * quadBasis τ a * (X - 1) ^ (P.q N)) *
        (X - C (1/4 : ℝ)) ^ (P.n N - 1 - k.val))
  have hmat (f : Fin (P.n N) → Option (Fin J)) :
      (Matrix.of fun r k => keyholeFunctional (P.b N + P.q N + (P.n N - 1))
        ((f r).elim (A₀ r k) (fun a =>
          (rowCommonFactor P N * quadBasis τ a * (X - 1) ^ (P.q N)) *
            (X - C (1/4 : ℝ)) ^ (P.n N - 1 - k.val)))) =
      CatalanMeasure.rowAtomMatrix A W₁ f := by
    ext r k
    cases hf : f r <;> simp [CatalanMeasure.rowAtomMatrix, hf, W₁, hA]
  rw [shiftedWeight_grouped_support_sum_eq_keyhole_functional
    P N L J τ A U S hdeg hcut hne]
  apply Finset.sum_congr rfl
  intro f hf
  rw [hmat f]

/-- The monomial encoding used to turn an arbitrary physical scalar entry into a
keyhole-functional polynomial row. -/
theorem keyhole_monomial_realizes_scalar_local (I : ℕ) (a : ℝ) :
    keyholeFunctional I (C (a / 4) * X ^ I) = a := by
  by_cases ha : a = 0
  · simp [ha, keyholeFunctional]
  have hc : a / 4 ≠ 0 := div_ne_zero ha (by norm_num)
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

/-- On a polynomial of exact degree `I`, the keyhole functional only sees its leading
coefficient. This also permits physical scalar rows to be encoded after multiplying by a
column-dependent monic shift factor. -/
theorem keyholeFunctional_eq_four_mul_coeff_of_natDegree_eq (I : ℕ) (P : ℝ[X])
    (hdeg : P.natDegree = I) :
    keyholeFunctional I P = 4 * P.coeff I := by
  unfold keyholeFunctional
  rw [hdeg]
  have hterm (l : ℕ) (hl : l ∈ range (I + 1)) :
      centralR l * P.coeff (I + 2 * l) = if l = 0 then P.coeff I else 0 := by
    by_cases h : l = 0
    · subst l
      simp [centralR]
    · have hlt : I < I + 2 * l := by omega
      have hc : P.coeff (I + 2 * l) = 0 :=
        coeff_eq_zero_of_natDegree_lt (by omega)
      simp [h, hc]
  have hsum : (∑ l ∈ range (I + 1), centralR l * P.coeff (I + 2 * l)) =
      P.coeff I := by
    calc
      _ = ∑ l ∈ range (I + 1), (if l = 0 then P.coeff I else 0) := by
        apply sum_congr rfl
        intro l hl
        exact hterm l hl
      _ = P.coeff I := by simp
  rw [hsum]

theorem keyholeFunctional_realizes_leading_coeff (I : ℕ) (a : ℝ) (P : ℝ[X])
    (hdeg : P.natDegree = I) (hcoeff : P.coeff I = a / 4) :
    keyholeFunctional I P = a := by
  rw [keyholeFunctional_eq_four_mul_coeff_of_natDegree_eq I P hdeg, hcoeff]
  ring

theorem keyholeFunctional_realizes_scalar_mul_monic (I d e : ℕ) (a : ℝ) (K : ℝ[X])
    (hde : d + e = I) (hKdeg : K.natDegree = e) (hKcoeff : K.coeff e = 1) :
    keyholeFunctional I (C (a / 4) * X ^ d * K) = a := by
  by_cases ha : a = 0
  · simp [ha, keyholeFunctional]
  have hc : a / 4 ≠ 0 := div_ne_zero ha (by norm_num)
  have hC : (C (a / 4) : ℝ[X]) ≠ 0 := C_ne_zero.mpr hc
  have hX : (X : ℝ[X]) ^ d ≠ 0 := pow_ne_zero _ X_ne_zero
  have hK : K ≠ 0 := by
    intro h
    rw [h] at hKcoeff
    simp at hKcoeff
  have hCX : C (a / 4) * X ^ d ≠ 0 := mul_ne_zero hC hX
  have hdeg : (C (a / 4) * X ^ d * K).natDegree = I := by
    rw [natDegree_mul hCX hK, natDegree_mul hC hX]
    simp only [natDegree_C, natDegree_X_pow, hKdeg]
    omega
  have hlc : K.leadingCoeff = 1 := by
    have htemp := hKcoeff
    rw [← hKdeg, coeff_natDegree] at htemp
    exact htemp
  have hcoeff : (C (a / 4) * X ^ d * K).coeff I = a / 4 := by
    rw [← hdeg, coeff_natDegree, leadingCoeff_mul, leadingCoeff_mul]
    simp [hlc]
  exact keyholeFunctional_realizes_leading_coeff I a _ hdeg hcoeff

/-- The scalar-row encoding remains valid after inserting the same shifted monic factor
`(X-C(1/4))^e` used by the atom columns. -/
theorem keyhole_shifted_monomial_realizes_scalar (I d e : ℕ) (a : ℝ)
    (hde : d + e = I) :
    keyholeFunctional I (C (a / 4) * X ^ d * (X - C (1/4 : ℝ)) ^ e) = a := by
  have hKdeg : ((X - C (1/4 : ℝ)) ^ e).natDegree = e := by
    simp [natDegree_pow, natDegree_X_sub_C]
  apply keyholeFunctional_realizes_scalar_mul_monic I d e a _ hde hKdeg
  simpa [hKdeg] using (monic_X_sub_C (1 / 4 : ℝ)).pow e |>.coeff_natDegree

/-- Concrete specialization of the polynomial-row support bridge: encode each scalar physical
matrix entry by the standard monomial realized by `keyholeFunctional`. -/
theorem shiftedWeight_grouped_support_sum_eq_keyhole_monomial_rows
    (P : Parameters) (N L J : ℕ) (τ : Fin J → ℝ)
    (A : Matrix (Fin (P.n N)) (Fin (P.n N)) ℝ)
    (U : Fin (P.n N) → Fin J → ℝ) (S : Finset (Fin (P.n N)))
    (hdeg : ∀ a e, P.H N ≤ e →
      (rowCommonFactor P N * quadBasis τ a).coeff e = 0)
    (hcut : ∀ a (k : Fin (P.n N)),
      ((rowCommonFactor P N * quadBasis τ a * (X - 1) ^ (P.q N)) *
        (X - C (1/4 : ℝ)) ^ (P.n N - 1 - k.val)).natDegree < L)
    (hne : ∀ a, (rowCommonFactor P N).eval (τ a) ≠ 0) :
    ∑ f ∈ Finset.univ.filter (fun f : Fin (P.n N) → Option (Fin J) =>
        CatalanMeasure.atomSupport f = S),
      (∏ r, (f r).elim 1 (fun a => U r a)) *
        (CatalanMeasure.rowAtomMatrix A
          (fun a k => shiftedWeight P N k.val τ a) f).det =
    ∑ f ∈ Finset.univ.filter (fun f : Fin (P.n N) → Option (Fin J) =>
        CatalanMeasure.atomSupport f = S),
      (∏ r, (f r).elim 1 (fun a => U r a /
        (rowCommonFactor P N).eval (τ a))) *
        (Matrix.of fun r k => keyholeFunctional (P.b N + P.q N + (P.n N - 1))
          ((f r).elim (C (A r k / 4) * X ^ (P.b N + P.q N + (P.n N - 1)))
            (fun a => (rowCommonFactor P N * quadBasis τ a * (X - 1) ^ (P.q N)) *
              (X - C (1/4 : ℝ)) ^ (P.n N - 1 - k.val)))).det := by
  let I := P.b N + P.q N + (P.n N - 1)
  let A₀ : Matrix (Fin (P.n N)) (Fin (P.n N)) ℝ[X] :=
    Matrix.of fun r k => C (A r k / 4) * X ^ I
  have hA : ∀ r k, keyholeFunctional I (A₀ r k) = A r k := by
    intro r k
    exact keyhole_monomial_realizes_scalar_local I (A r k)
  simpa [I, A₀] using shiftedWeight_grouped_support_sum_eq_keyhole_polynomial_rows
    P N L J τ A₀ A hA U S hdeg hcut hne

end
/-- The physical row can share the dc58 common zero `(X-1)^(6N)` with the
shifted atom rows without changing its keyhole-functional value. The exponent budget is
`I = 70N-1`, leaving the physical monomial degree `64N-1`. -/
theorem dc58_keyhole_common_unit_factor_realizes_scalar (N : ℕ) (hN : 0 < N) (a : ℝ) :
    keyholeFunctional
      (CatalanMeasure.GenD.Signed.dc58.toParameters.b N +
        CatalanMeasure.GenD.Signed.dc58.toParameters.q N +
        (CatalanMeasure.GenD.Signed.dc58.toParameters.n N - 1))
      (C (a / 4) * X ^ (64 * N - 1) * (X - C (1 : ℝ)) ^ (6 * N)) = a := by
  let P := CatalanMeasure.GenD.Signed.dc58.toParameters
  let I := P.b N + P.q N + (P.n N - 1)
  have hde : (64 * N - 1) + 6 * N = I := by
    dsimp [I, P, Parameters.b, Parameters.q, Parameters.n,
      CatalanMeasure.GenD.Signed.dc58]
    omega
  have hKdeg : ((X - C (1 : ℝ) : ℝ[X]) ^ (6 * N)).natDegree = 6 * N := by
    rw [natDegree_pow, natDegree_X_sub_C]
    simp
  have hKcoeff : ((X - C (1 : ℝ) : ℝ[X]) ^ (6 * N)).coeff (6 * N) = 1 := by
    have hKm : Monic ((X - C (1 : ℝ) : ℝ[X]) ^ (6 * N)) :=
      (monic_X_sub_C (1 : ℝ)).pow _
    have hkc := hKm.coeff_natDegree
    rw [hKdeg] at hkc
    exact hkc
  simpa [I, P] using keyholeFunctional_realizes_scalar_mul_monic I (64 * N - 1)
    (6 * N) a _ hde hKdeg hKcoeff

/-- The grouped support expansion can use dc58 physical rows carrying the same
`(X-1)^(6N)` factor as the shifted atom rows. This puts the scalar encoding directly into
the selected-row/keyhole interface rather than leaving it as an isolated entrywise lemma. -/
theorem dc58_grouped_support_sum_eq_common_unit_factor_rows
    (N L J : ℕ) (hN : 0 < N) (τ : Fin J → ℝ)
    (A : Matrix (Fin (CatalanMeasure.GenD.Signed.dc58.toParameters.n N))
      (Fin (CatalanMeasure.GenD.Signed.dc58.toParameters.n N)) ℝ)
    (U : Fin (CatalanMeasure.GenD.Signed.dc58.toParameters.n N) → Fin J → ℝ)
    (S : Finset (Fin (CatalanMeasure.GenD.Signed.dc58.toParameters.n N)))
    (hdeg : ∀ a e, CatalanMeasure.GenD.Signed.dc58.toParameters.H N ≤ e →
      (rowCommonFactor CatalanMeasure.GenD.Signed.dc58.toParameters N * quadBasis τ a).coeff e = 0)
    (hcut : ∀ a (k : Fin (CatalanMeasure.GenD.Signed.dc58.toParameters.n N)),
      ((rowCommonFactor CatalanMeasure.GenD.Signed.dc58.toParameters N * quadBasis τ a *
        (X - 1) ^ (CatalanMeasure.GenD.Signed.dc58.toParameters.q N)) *
        (X - C (1/4 : ℝ)) ^ (CatalanMeasure.GenD.Signed.dc58.toParameters.n N - 1 - k.val)).natDegree < L)
    (hne : ∀ a, (rowCommonFactor CatalanMeasure.GenD.Signed.dc58.toParameters N).eval (τ a) ≠ 0) :
    ∑ f ∈ Finset.univ.filter (fun f : Fin (CatalanMeasure.GenD.Signed.dc58.toParameters.n N) → Option (Fin J) =>
        CatalanMeasure.atomSupport f = S),
      (∏ r, (f r).elim 1 (fun a => U r a)) *
        (CatalanMeasure.rowAtomMatrix A
          (fun a k => shiftedWeight CatalanMeasure.GenD.Signed.dc58.toParameters N k.val τ a) f).det =
    ∑ f ∈ Finset.univ.filter (fun f : Fin (CatalanMeasure.GenD.Signed.dc58.toParameters.n N) → Option (Fin J) =>
        CatalanMeasure.atomSupport f = S),
      (∏ r, (f r).elim 1 (fun a => U r a /
        (rowCommonFactor CatalanMeasure.GenD.Signed.dc58.toParameters N).eval (τ a))) *
        (Matrix.of fun r k => keyholeFunctional
          (CatalanMeasure.GenD.Signed.dc58.toParameters.b N +
            CatalanMeasure.GenD.Signed.dc58.toParameters.q N +
            (CatalanMeasure.GenD.Signed.dc58.toParameters.n N - 1))
          ((f r).elim
            (C (A r k / 4) * X ^ (64 * N - 1) * (X - C (1 : ℝ)) ^ (6 * N))
            (fun a => (rowCommonFactor CatalanMeasure.GenD.Signed.dc58.toParameters N *
              quadBasis τ a * (X - 1) ^ (CatalanMeasure.GenD.Signed.dc58.toParameters.q N)) *
              (X - C (1/4 : ℝ)) ^
                (CatalanMeasure.GenD.Signed.dc58.toParameters.n N - 1 - k.val)))).det := by
  let P := CatalanMeasure.GenD.Signed.dc58.toParameters
  let I := P.b N + P.q N + (P.n N - 1)
  let A₀ : Fin (P.n N) → Fin (P.n N) → ℝ[X] :=
    fun r k => C (A r k / 4) * X ^ (64 * N - 1) * (X - C (1 : ℝ)) ^ (6 * N)
  have hA : ∀ r k, keyholeFunctional I (A₀ r k) = A r k := by
    intro r k
    exact dc58_keyhole_common_unit_factor_realizes_scalar N hN (A r k)
  simpa [P, I, A₀, Matrix.of_apply] using shiftedWeight_grouped_support_sum_eq_keyhole_polynomial_rows
    P N L J τ A₀ A hA U S hdeg hcut hne

end CatalanMeasure.GenD.Analytic

end
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
