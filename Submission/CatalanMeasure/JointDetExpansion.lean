/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
module
public import Mathlib.Algebra.Polynomial.Inductions
public import Submission.CatalanMeasure.DetExpansion
public import Submission.CatalanMeasure.GroupedRowCauchyBinet
public import Submission.CatalanMeasure.MixedArbitraryAtoms
@[expose] public section
namespace CatalanMeasure
open MeasureTheory Finset Polynomial
open scoped BigOperators

/-- Preserve joint atom weights instead of estimating each separately. -/
theorem abs_det_add_atoms_sub_le_joint {n J : ℕ}
    (A : Matrix (Fin n) (Fin n) ℝ) (Φ : Fin n → Fin J → ℝ)
    (β : Fin J → Fin n → ℝ) (δ : ℝ) {M c : ℝ} (hM : 0 ≤ M) (hc : 0 ≤ c)
    (hD : ∀ f : Fin n → Option (Fin J),
      (∏ k,(f k).elim 1 (fun a =>|β a k|))*|(atomMatrix A Φ f).det| ≤
        M*∏ k,(f k).elim 1 (fun _ =>c)) :
    |(Matrix.of fun r k =>A r k+δ*∑ a,Φ r a*β a k).det-A.det| ≤
      M*((1+J*(|δ| *c))^n-1) :=by
  classical
  set y : ℝ :=|δ| *c with hy
  have hy0 : 0 ≤ y :=by positivity
  let u : Option (Fin J) → ℝ :=fun o =>o.elim 1 (fun _ =>y)
  let T : (Fin n → Option (Fin J)) → ℝ :=fun f =>
    (∏ k,atomWeight β δ (f k) k)*(atomMatrix A Φ f).det
  have hT : ∀ f,|T f| ≤ M*∏ k,u (f k) :=by
    intro f
    have hw (k : Fin n) : |atomWeight β δ (f k) k|=
        (f k).elim 1 (fun _ =>|δ|)*(f k).elim 1 (fun a =>|β a k|) :=by
      rcases f k with _ | a <;> simp [atomWeight,abs_mul]
    calc
      |T f|=(∏ k,(f k).elim 1 (fun _ =>|δ|))*
          ((∏ k,(f k).elim 1 (fun a =>|β a k|))*|(atomMatrix A Φ f).det|) :=by
        simp only [T,abs_mul,abs_prod,hw,prod_mul_distrib,mul_assoc]
      _ ≤ (∏ k,(f k).elim 1 (fun _ =>|δ|))*(M*∏ k,(f k).elim 1 (fun _ =>c)) :=by
        apply mul_le_mul_of_nonneg_left (hD f)
        apply prod_nonneg
        intro k _
        rcases f k with _ | a <;> simp [abs_nonneg]
      _ = M*∏ k,u (f k) :=by
        rw [mul_left_comm,← prod_mul_distrib]
        congr 1
        apply prod_congr rfl
        intro k _
        rcases f k with _ | a <;> simp [u,y]
  let f₀ : Fin n → Option (Fin J) := fun _ => none
  have hT₀ : T f₀ = A.det := by
    simp only [T, f₀, atomWeight, Option.elim, prod_const_one, one_mul]
    congr 1
  have hsum : ∑ f : Fin n → Option (Fin J), ∏ k, u (f k) = (1 + J * y) ^ n := by
    rw [← Fintype.prod_sum (fun _ o => u o)]
    simp only [Fintype.sum_option, u, Option.elim, sum_const, card_univ, Fintype.card_fin,
      nsmul_eq_mul, prod_const]
  have hu₀ : ∏ k, u (f₀ k) = 1 := by simp [u, f₀]
  rw [det_add_atoms A Φ β δ]
  change |∑ f, T f - A.det| ≤ _
  rw [← add_sum_erase _ _ (mem_univ f₀), hT₀, add_sub_cancel_left]
  calc |∑ f ∈ univ.erase f₀, T f| ≤ ∑ f ∈ univ.erase f₀, |T f| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ f ∈ univ.erase f₀, M * ∏ k, u (f k) := sum_le_sum fun f _ => hT f
    _ = M * (∑ f : Fin n → Option (Fin J), ∏ k, u (f k) - ∏ k, u (f₀ k)) := by
        rw [← mul_sum, ← sum_erase_add univ (fun f : Fin n → Option (Fin J) => ∏ k, u (f k)) (mem_univ f₀)]
        ring
    _ = M * ((1 + J * y) ^ n - 1) := by rw [hsum, hu₀]


/-- The atom-column determinants, summed with their row-selection weights on one fixed
support, are exactly one selected-row determinant after transposition. This is the bridge needed
to retain cancellation among atom assignments within a support. -/
theorem sum_atomMatrix_assignments_eq_rowSelected_det {n J : ℕ}
    (A : Matrix (Fin n) (Fin n) ℝ) (Φ : Fin n → Fin J → ℝ)
    (U : Fin n → Fin J → ℝ) (S : Finset (Fin n)) :
    ∑ f ∈ Finset.univ.filter (fun f : Fin n → Option (Fin J) => atomSupport f = S),
      (∏ k, (f k).elim 1 (fun a => U k a)) * (atomMatrix A Φ f).det =
      (rowSelectedAtomMatrix A.transpose U (fun a k => Φ k a) S).det := by
  classical
  have hdet (f : Fin n → Option (Fin J)) :
      (rowAtomMatrix A.transpose (fun a k => Φ k a) f).det =
        (atomMatrix A Φ f).det := by
    have hmat : (rowAtomMatrix A.transpose (fun a k => Φ k a) f).transpose =
        atomMatrix A Φ f := by
      ext r k
      cases hf : f k <;> simp [rowAtomMatrix, atomMatrix, hf, Matrix.transpose_apply]
    rw [← hmat, Matrix.det_transpose]
  rw [det_rowSelectedAtomMatrix_eq_sum_support]
  simp_rw [hdet]
  rw [Finset.sum_filter]

/-- Exact support expansion of a finite-rank determinant perturbation. Unlike the usual
columnwise expansion, each support contributes one selected-row determinant, so estimates can
retain cancellation among assignments on that support. -/
theorem det_add_atoms_eq_sum_rowSelected {n J : ℕ}
    (A : Matrix (Fin n) (Fin n) ℝ) (Φ : Fin n → Fin J → ℝ)
    (β : Fin J → Fin n → ℝ) (δ : ℝ) :
    (Matrix.of fun r k => A r k + δ * ∑ a, Φ r a * β a k).det =
      ∑ S ∈ (Finset.univ : Finset (Fin n)).powerset,
        δ ^ S.card *
          (rowSelectedAtomMatrix A.transpose (fun k a => β a k)
            (fun a r => Φ r a) S).det := by
  classical
  let U : Fin n → Fin J → ℝ := fun k a => β a k
  let W : Fin J → Fin n → ℝ := fun a r => Φ r a
  have hprod (f : Fin n → Option (Fin J)) :
      (∏ k, atomWeight β δ (f k) k) =
        δ ^ (atomSupport f).card *
          ∏ k, (f k).elim 1 (fun a => β a k) := by
    have hfac (k : Fin n) : atomWeight β δ (f k) k =
        (f k).elim 1 (fun _ => δ) * (f k).elim 1 (fun a => β a k) := by
      cases f k <;> simp [atomWeight]
    rw [show (∏ k, atomWeight β δ (f k) k) =
      (∏ k, (f k).elim 1 (fun _ => δ)) *
        ∏ k, (f k).elim 1 (fun a => β a k) by
          rw [← Finset.prod_mul_distrib]
          apply Finset.prod_congr rfl
          intro k hk
          exact hfac k]
    have hδ : (∏ k, (f k).elim 1 (fun _ => δ)) = δ ^ (atomSupport f).card := by
      calc
        (∏ k, (f k).elim 1 (fun _ => δ)) =
            ∏ k, if (f k).isSome then δ else 1 := by
          apply Finset.prod_congr rfl
          intro k hk
          cases f k <;> simp
        _ = ∏ k ∈ atomSupport f, δ := by
          rw [← Finset.prod_filter]
          simp [atomSupport]
        _ = δ ^ (atomSupport f).card := by simp
    rw [hδ]
  let T : (Fin n → Option (Fin J)) → ℝ := fun f =>
    (∏ k, atomWeight β δ (f k) k) * (atomMatrix A Φ f).det
  have hpow : (Finset.univ.filter
      (fun f : Fin n → Option (Fin J) => atomSupport f ∈ Finset.univ.powerset)) =
      (Finset.univ : Finset (Fin n → Option (Fin J))) := by
    ext f
    simp
  calc
    _ = ∑ f : Fin n → Option (Fin J), T f := det_add_atoms A Φ β δ
    _ = ∑ f ∈ Finset.univ.filter
        (fun f : Fin n → Option (Fin J) => atomSupport f ∈ Finset.univ.powerset), T f := by
      rw [hpow]
    _ = ∑ S ∈ Finset.univ.powerset,
        ∑ f ∈ Finset.univ.filter (fun f : Fin n → Option (Fin J) => atomSupport f = S), T f :=
      (Finset.sum_fiberwise_eq_sum_filter Finset.univ Finset.univ.powerset atomSupport T).symm
    _ = ∑ S ∈ Finset.univ.powerset,
        δ ^ S.card * (rowSelectedAtomMatrix A.transpose U W S).det := by
      apply Finset.sum_congr rfl
      intro S hS
      rw [show (∑ f ∈ Finset.univ.filter
          (fun f : Fin n → Option (Fin J) => atomSupport f = S), T f) =
          δ ^ S.card * (rowSelectedAtomMatrix A.transpose U W S).det by
        calc
          _ = δ ^ S.card * ∑ f ∈ Finset.univ.filter
              (fun f : Fin n → Option (Fin J) => atomSupport f = S),
              (∏ k, (f k).elim 1 (fun a => U k a)) * (atomMatrix A Φ f).det := by
            rw [Finset.mul_sum]
            apply Finset.sum_congr rfl
            intro f hf
            have hfs := (Finset.mem_filter.mp hf).2
            simp only [T]
            rw [hprod f, hfs]
            simp only [U]
            ring
          _ = δ ^ S.card * (rowSelectedAtomMatrix A.transpose U W S).det := by
            rw [sum_atomMatrix_assignments_eq_rowSelected_det]]

/-- The perturbation error is bounded by the sum of grouped support determinants, rather than by
separate atom assignments. This is the estimate needed to preserve cancellation on each support. -/
theorem abs_det_add_atoms_sub_le_support_sum {n J : ℕ}
    (A : Matrix (Fin n) (Fin n) ℝ) (Φ : Fin n → Fin J → ℝ)
    (β : Fin J → Fin n → ℝ) (δ : ℝ) :
    |(Matrix.of fun r k => A r k + δ * ∑ a, Φ r a * β a k).det - A.det| ≤
      ∑ S ∈ ((Finset.univ : Finset (Fin n)).powerset.erase ∅),
        |δ| ^ S.card *
          |(rowSelectedAtomMatrix A.transpose (fun k a => β a k)
            (fun a r => Φ r a) S).det| := by
  classical
  let P := (Finset.univ : Finset (Fin n)).powerset
  let F : Finset (Fin n) → ℝ := fun S =>
    δ ^ S.card * (rowSelectedAtomMatrix A.transpose (fun k a => β a k)
      (fun a r => Φ r a) S).det
  have hempty : ∅ ∈ P := Finset.mem_powerset.mpr (Finset.empty_subset _)
  have hzero : F ∅ = A.det := by
    simp [F, rowSelectedAtomMatrix]
    exact Matrix.det_transpose A
  rw [det_add_atoms_eq_sum_rowSelected]
  change |(∑ S ∈ P, F S) - A.det| ≤ _
  rw [← Finset.add_sum_erase P F hempty, hzero, add_sub_cancel_left]
  calc
    |∑ S ∈ P.erase ∅, F S| ≤ ∑ S ∈ P.erase ∅, |F S| := abs_sum_le_sum_abs _ _
    _ = ∑ S ∈ P.erase ∅,
        |δ| ^ S.card *
          |(rowSelectedAtomMatrix A.transpose (fun k a => β a k)
            (fun a r => Φ r a) S).det| := by
      apply Finset.sum_congr rfl
      intro S hS
      simp [F, abs_mul, abs_pow]

/-- The sum of a cardinality-only weight over all nonempty subsets is the binomial growth
factor. -/
theorem sum_nonempty_powerset_card_pow {n : ℕ} (x : ℝ) :
    (∑ S ∈ ((Finset.univ : Finset (Fin n)).powerset.erase ∅), x ^ S.card) =
      (1 + x) ^ n - 1 := by
  classical
  let U : Finset (Fin n) := Finset.univ
  have htotal : (∑ S ∈ U.powerset, x ^ S.card) = (1 + x) ^ n := by
    rw [Finset.sum_powerset]
    simp only [Finset.sum_powersetCard, U, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]
    rw [show (1 + x) ^ n = (x + 1) ^ n by congr 1 <;> ring, add_pow]
    simp only [one_pow, mul_one]
    apply Finset.sum_congr rfl
    intro j hj
    ring
  have he : (∅ : Finset (Fin n)) ∈ U.powerset :=
    Finset.mem_powerset.mpr (Finset.empty_subset _)
  have hsplit := htotal
  rw [← Finset.add_sum_erase U.powerset (fun S => x ^ S.card) he] at hsplit
  simp only [Finset.card_empty, pow_zero] at hsplit
  linarith

/-- A uniform support-cardinality estimate turns the exact grouped perturbation bound into a
single finite support-growth factor. The hypothesis is on grouped determinants, not individual
atom assignments. -/
theorem abs_det_add_atoms_sub_le_support_card_bound {n J : ℕ}
    (A : Matrix (Fin n) (Fin n) ℝ) (Φ : Fin n → Fin J → ℝ)
    (β : Fin J → Fin n → ℝ) (δ M c : ℝ)
    (hD : ∀ S ∈ (Finset.univ : Finset (Fin n)).powerset.erase ∅,
      |(rowSelectedAtomMatrix A.transpose (fun k a => β a k)
        (fun a r => Φ r a) S).det| ≤ M * c ^ S.card) :
    |(Matrix.of fun r k => A r k + δ * ∑ a, Φ r a * β a k).det - A.det| ≤
      M * ∑ S ∈ ((Finset.univ : Finset (Fin n)).powerset.erase ∅),
        (|δ| * c) ^ S.card := by
  classical
  let P := (Finset.univ : Finset (Fin n)).powerset
  have hsupport := abs_det_add_atoms_sub_le_support_sum A Φ β δ
  calc
    |(Matrix.of fun r k => A r k + δ * ∑ a, Φ r a * β a k).det - A.det| ≤
        ∑ S ∈ P.erase ∅, |δ| ^ S.card *
          |(rowSelectedAtomMatrix A.transpose (fun k a => β a k)
            (fun a r => Φ r a) S).det| := hsupport
    _ ≤ ∑ S ∈ P.erase ∅, |δ| ^ S.card * (M * c ^ S.card) := by
      apply Finset.sum_le_sum
      intro S hS
      exact mul_le_mul_of_nonneg_left (hD S hS) (pow_nonneg (abs_nonneg δ) _)
    _ = M * ∑ S ∈ P.erase ∅, (|δ| * c) ^ S.card := by
      calc
        _ = ∑ S ∈ P.erase ∅, M * ((|δ| * c) ^ S.card) := by
          apply Finset.sum_congr rfl
          intro S hS
          rw [mul_pow]
          ring
        _ = _ := by rw [← Finset.mul_sum]

/-- Binomial-form grouped perturbation estimate. A bound on each selected-row determinant can
replace the assignmentwise determinant majorant when proving a small perturbation estimate. -/
theorem abs_det_add_atoms_sub_le_support_card_bound_pow {n J : ℕ}
    (A : Matrix (Fin n) (Fin n) ℝ) (Φ : Fin n → Fin J → ℝ)
    (β : Fin J → Fin n → ℝ) (δ M c : ℝ)
    (hD : ∀ S ∈ (Finset.univ : Finset (Fin n)).powerset.erase ∅,
      |(rowSelectedAtomMatrix A.transpose (fun k a => β a k)
        (fun a r => Φ r a) S).det| ≤ M * c ^ S.card) :
    |(Matrix.of fun r k => A r k + δ * ∑ a, Φ r a * β a k).det - A.det| ≤
      M * ((1 + |δ| * c) ^ n - 1) := by
  have h := abs_det_add_atoms_sub_le_support_card_bound A Φ β δ M c hD
  rw [sum_nonempty_powerset_card_pow] at h
  exact h

/-- Row-oriented counterpart of the grouped perturbation bound. This is useful when the
analytic estimate is naturally expressed in terms of selected rows rather than selected columns.
It follows by applying the column-oriented bound to the transpose. -/
theorem abs_det_add_atoms_sub_le_support_card_bound_pow_rows {n J : ℕ}
    (A : Matrix (Fin n) (Fin n) ℝ) (U : Fin n → Fin J → ℝ)
    (W : Fin J → Fin n → ℝ) (δ M c : ℝ)
    (hD : ∀ S ∈ (Finset.univ : Finset (Fin n)).powerset.erase ∅,
      |(rowSelectedAtomMatrix A U W S).det| ≤ M * c ^ S.card) :
    |(Matrix.of fun r k => A r k + δ * ∑ a, U r a * W a k).det - A.det| ≤
      M * ((1 + |δ| * c) ^ n - 1) := by
  have h := abs_det_add_atoms_sub_le_support_card_bound_pow
    A.transpose (fun k a => W a k) (fun a r => U r a) δ M c hD
  have hmatrix :
      (Matrix.of fun r k => A.transpose r k + δ * ∑ a, W a r * U k a) =
        (Matrix.of fun r k => A r k + δ * ∑ a, U r a * W a k).transpose := by
    ext r k
    simp only [Matrix.transpose_apply, Matrix.of_apply]
    rw [Finset.mul_sum, Finset.mul_sum]
    congr 1
    apply sum_congr rfl
    intro a ha
    ring
  rw [hmatrix, Matrix.det_transpose, Matrix.det_transpose] at h
  exact h

/-- The degree-`m` coefficient of a rank-finite perturbation is a sum of one determinant per
selected-row support. This collects all atom assignments on a support before any estimates are
taken, which is the algebraic form needed by the joint contour argument. -/
theorem coeff_det_add_atoms_poly_rows_order_eq_sum_support_det {n J : ℕ}
    (A : Matrix (Fin n) (Fin n) ℝ) (U : Fin n → Fin J → ℝ)
    (W : Fin J → Fin n → ℝ) (m : ℕ) :
    ((Matrix.of fun r k => C (A r k) + X * C (∑ a, U r a * W a k)).det).coeff m =
      ∑ S ∈ Finset.univ.powerset,
        if S.card = m then (rowSelectedAtomMatrix A U W S).det else 0 := by
  classical
  rw [coeff_det_add_atoms_poly_rows_order_grouped_support]
  apply sum_congr rfl
  intro S hS
  by_cases hcard : S.card = m
  · simp only [hcard, true_and]
    have hgroup :
        (∑ f ∈ Finset.univ.filter
          (fun f : Fin n → Option (Fin J) => atomSupport f = S),
          if rowAtomLabelsInjective f then
            (∏ r, (f r).elim 1 (fun a => U r a)) * (rowAtomMatrix A W f).det else 0) =
          (rowSelectedAtomMatrix A U W S).det := by
      calc
        _ = ∑ f ∈ Finset.univ.filter
              (fun f : Fin n → Option (Fin J) => atomSupport f = S),
              (∏ r, (f r).elim 1 (fun a => U r a)) * (rowAtomMatrix A W f).det := by
          apply sum_congr rfl
          intro f hf
          by_cases hi : rowAtomLabelsInjective f
          · simp [hi]
          · have hdup : ∃ r s a, r ≠ s ∧ f r = some a ∧ f s = some a := by
              unfold rowAtomLabelsInjective at hi
              push_neg at hi
              rcases hi with ⟨r, s, a, hr, hs, hrs⟩
              exact ⟨r, s, a, hrs, hr, hs⟩
            obtain ⟨r, s, a, hrs, hr, hs⟩ := hdup
            have hdet := rowAtomMatrix_det_eq_zero_of_duplicate A W f hrs hr hs
            simp [hi, hdet]
        _ = (rowSelectedAtomMatrix A U W S).det := by
          rw [det_rowSelectedAtomMatrix_eq_sum_support]
          rw [Finset.sum_filter]
    rw [hgroup]
    rfl
  · simp only [hcard, false_and, ↓reduceIte]
    apply sum_eq_zero
    intro f hf
    have hfs : atomSupport f = S := (Finset.mem_filter.mp hf).2
    simp [hfs, hcard]


/-- The degree-`m` coefficient as an actual sum over `m`-row supports. This filtered form is
convenient when applying a supportwise mixed-integral identity: no zero terms or cardinality
condition remain inside the summand. -/
theorem coeff_det_add_atoms_poly_rows_order_eq_sum_card_support {n J : ℕ}
    (A : Matrix (Fin n) (Fin n) ℝ) (U : Fin n → Fin J → ℝ)
    (W : Fin J → Fin n → ℝ) (m : ℕ) :
    ((Matrix.of fun r k => C (A r k) + X * C (∑ a, U r a * W a k)).det).coeff m =
      ∑ S ∈ ((Finset.univ : Finset (Fin n)).powerset.filter (fun S => S.card = m)),
        (rowSelectedAtomMatrix A U W S).det := by
  rw [coeff_det_add_atoms_poly_rows_order_eq_sum_support_det]
  rw [← Finset.sum_filter]

/-- A support-dependent bound for the selected-row determinants gives a coefficient bound
without separating atom assignments inside a support. This is the form needed when the joint
contour cost depends on the selected support. -/
theorem abs_coeff_det_add_atoms_poly_rows_order_le_support_dependent {n J : ℕ}
    (A : Matrix (Fin n) (Fin n) ℝ) (U : Fin n → Fin J → ℝ)
    (W : Fin J → Fin n → ℝ) (m : ℕ) (B : Finset (Fin n) → ℝ)
    (hdet : ∀ S ∈ (Finset.univ : Finset (Fin n)).powerset, S.card = m →
      |(rowSelectedAtomMatrix A U W S).det| ≤ B S) :
    |((Matrix.of fun r k => C (A r k) + X * C (∑ a, U r a * W a k)).det).coeff m| ≤
      ∑ S ∈ ((Finset.univ : Finset (Fin n)).powerset.filter (fun S => S.card = m)), B S := by
  rw [coeff_det_add_atoms_poly_rows_order_eq_sum_card_support]
  calc
    |∑ S ∈ Finset.univ.powerset.filter (fun S => S.card = m),
        (rowSelectedAtomMatrix A U W S).det| ≤
      ∑ S ∈ Finset.univ.powerset.filter (fun S => S.card = m),
        |(rowSelectedAtomMatrix A U W S).det| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ S ∈ Finset.univ.powerset.filter (fun S => S.card = m), B S := by
      apply sum_le_sum
      intro S hS
      exact hdet S (Finset.mem_filter.mp hS).1 (Finset.mem_filter.mp hS).2

/-- A uniform bound for the selected-row determinants gives a coefficient bound without
separating atom assignments inside any support. -/
theorem abs_coeff_det_add_atoms_poly_rows_order_le_support_sum {n J : ℕ}
    (A : Matrix (Fin n) (Fin n) ℝ) (U : Fin n → Fin J → ℝ)
    (W : Fin J → Fin n → ℝ) (m : ℕ) {B : ℝ}
    (hdet : ∀ S ∈ (Finset.univ : Finset (Fin n)).powerset, S.card = m →
      |(rowSelectedAtomMatrix A U W S).det| ≤ B) :
    |((Matrix.of fun r k => C (A r k) + X * C (∑ a, U r a * W a k)).det).coeff m| ≤
      ∑ S ∈ (Finset.univ : Finset (Fin n)).powerset,
        if S.card = m then B else 0 := by
  rw [coeff_det_add_atoms_poly_rows_order_eq_sum_support_det]
  calc
    |∑ S ∈ Finset.univ.powerset,
        if S.card = m then (rowSelectedAtomMatrix A U W S).det else 0| ≤
      ∑ S ∈ Finset.univ.powerset,
        |if S.card = m then (rowSelectedAtomMatrix A U W S).det else 0| :=
      abs_sum_le_sum_abs _ _
    _ ≤ ∑ S ∈ (Finset.univ : Finset (Fin n)).powerset,
        if S.card = m then B else 0 := by
      apply sum_le_sum
      intro S hS
      by_cases hm : S.card = m
      · simpa [hm] using hdet S hS hm
      · simp [hm]


/-- A coefficientwise majorant controls the nonconstant part of a polynomial evaluation.
The quotient by `X` aligns its coefficient `k` with the original coefficient `k + 1`. -/
theorem abs_eval_sub_coeff_zero_le_divX {P : ℝ[X]} (B : ℕ → ℝ)
    (hcoeff : ∀ m, |P.coeff m| ≤ B m) (δ : ℝ) :
    |P.eval δ - P.coeff 0| ≤
      |δ| * ∑ k ∈ (P.divX).support, B (k + 1) * |δ| ^ k := by
  have hdecomp := congrArg (fun Q : ℝ[X] => Q.eval δ) (Polynomial.X_mul_divX_add P)
  have heval : P.eval δ - P.coeff 0 = δ * (P.divX).eval δ := by
    simp only [eval_add, eval_mul, eval_X, eval_C] at hdecomp
    linarith
  have hdiv : |(P.divX).eval δ| ≤
      ∑ k ∈ (P.divX).support, |(P.divX).coeff k| * |δ| ^ k := by
    rw [Polynomial.eval_eq_sum]
    change |∑ k ∈ (P.divX).support,
      (P.divX).coeff k * δ ^ k| ≤ _
    calc
      _ ≤ ∑ k ∈ (P.divX).support, |(P.divX).coeff k * δ ^ k| :=
        abs_sum_le_sum_abs _ _
      _ = _ := by simp_rw [abs_mul, abs_pow]
  have hcoeff' : ∀ k ∈ (P.divX).support,
      |(P.divX).coeff k| ≤ B (k + 1) := by
    intro k hk
    rw [Polynomial.coeff_divX]
    exact hcoeff (k + 1)
  rw [heval]
  calc
    _ = |δ| * |(P.divX).eval δ| := by rw [abs_mul]
    _ ≤ |δ| * ∑ k ∈ (P.divX).support,
        |(P.divX).coeff k| * |δ| ^ k :=
      mul_le_mul_of_nonneg_left hdiv (abs_nonneg _)
    _ ≤ |δ| * ∑ k ∈ (P.divX).support, B (k + 1) * |δ| ^ k := by
      apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
      apply sum_le_sum
      intro k hk
      exact mul_le_mul_of_nonneg_right (hcoeff' k hk) (pow_nonneg (abs_nonneg _) _)

/-- Evaluating the determinant polynomial at `δ` gives the finite-rank perturbation
 determinant. This connects the order-by-order support estimates to the actual Catalan
 perturbation parameter. -/
theorem det_add_atoms_eq_eval_poly {n J : ℕ}
    (A : Matrix (Fin n) (Fin n) ℝ) (U : Fin n → Fin J → ℝ)
    (W : Fin J → Fin n → ℝ) (δ : ℝ) :
    (Matrix.of fun r k => A r k + δ * ∑ a, U r a * W a k).det =
      ((Matrix.of fun r k => C (A r k) + X * C (∑ a, U r a * W a k)).det).eval δ := by
  let M : Matrix (Fin n) (Fin n) ℝ[X] :=
    Matrix.of fun r k => C (A r k) + X * C (∑ a, U r a * W a k)
  have hmap : M.map (Polynomial.evalRingHom δ) =
      Matrix.of fun r k => A r k + δ * ∑ a, U r a * W a k := by
    ext r k
    simp only [Matrix.map_apply, Matrix.of_apply]
    change (C (A r k) + X * C (∑ a, U r a * W a k)).eval δ = _
    simp only [eval_add, eval_C, eval_mul, eval_X]
  calc
    _ = (M.map (Polynomial.evalRingHom δ)).det := (congrArg Matrix.det hmap).symm
    _ = (Polynomial.evalRingHom δ) M.det := (RingHom.map_det _ _).symm
    _ = M.det.eval δ := by rw [Polynomial.coe_evalRingHom]
    _ = _ := rfl


/-- There are `choose n m` supports of size `m`; hence the supportwise determinant estimate
immediately yields the usual binomial coefficient bound. -/
theorem sum_support_card_eq_choose_mul (n m : ℕ) (B : ℝ) :
    (∑ S ∈ (Finset.univ : Finset (Fin n)).powerset,
      if S.card = m then B else 0) = (Nat.choose n m : ℝ) * B := by
  calc
    _ = ∑ S ∈ ((Finset.univ : Finset (Fin n)).powerset).filter
          (fun S => S.card = m), B := by
        rw [← Finset.sum_filter]
    _ = ∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard m, B := by
        rw [← Finset.powersetCard_eq_filter]
    _ = ((Finset.univ : Finset (Fin n)).powersetCard m).card * B := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ = (Nat.choose n m : ℝ) * B := by
        rw [Finset.card_powersetCard]
        simp

/-- Supportwise Hadamard/contour estimates pass to the coefficient with only the expected
binomial multiplicity. -/
theorem abs_coeff_det_add_atoms_poly_rows_order_le_choose {n J : ℕ}
    (A : Matrix (Fin n) (Fin n) ℝ) (U : Fin n → Fin J → ℝ)
    (W : Fin J → Fin n → ℝ) (m : ℕ) {B : ℝ}
    (hdet : ∀ S ∈ (Finset.univ : Finset (Fin n)).powerset, S.card = m →
      |(rowSelectedAtomMatrix A U W S).det| ≤ B) :
    |((Matrix.of fun r k => C (A r k) + X * C (∑ a, U r a * W a k)).det).coeff m| ≤
      (Nat.choose n m : ℝ) * B := by
  calc
    _ ≤ ∑ S ∈ (Finset.univ : Finset (Fin n)).powerset,
          if S.card = m then B else 0 :=
      abs_coeff_det_add_atoms_poly_rows_order_le_support_sum A U W m hdet
    _ = _ := sum_support_card_eq_choose_mul n m B

/-- The nonconstant quotient of the determinant polynomial has finite support in degrees at
most `n`. This makes coefficientwise joint-contour estimates a finite sum with no
assignment-dependent truncation. -/
theorem det_add_atoms_poly_divX_support_subset_range {n J : ℕ}
    (A : Matrix (Fin n) (Fin n) ℝ) (U : Fin n → Fin J → ℝ)
    (W : Fin J → Fin n → ℝ) :
    (((Matrix.of fun r k => C (A r k) + X * C (∑ a, U r a * W a k)).det).divX).support ⊆
      Finset.range (n + 1) := by
  let B : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun r k => ∑ a, U r a * W a k
  have hA : Matrix.of (fun r k => C (A r k)) = A.map C := by
    ext r k
    rfl
  have hB : Matrix.of (fun r k => C (∑ a, U r a * W a k)) = B.map C := by
    ext r k
    rfl
  have hpoly : Matrix.of (fun r k => C (A r k) + X * C (∑ a, U r a * W a k)) =
      (X : ℝ[X]) • B.map C + A.map C := by
    ext r k
    simp [B, hA, hB, Matrix.smul_apply, smul_eq_mul, add_comm]
  apply Polynomial.supp_subset_range
  calc
    _ ≤ (((Matrix.of fun r k => C (A r k) + X * C (∑ a, U r a * W a k)).det).natDegree) :=
      Polynomial.natDegree_divX_le
    _ ≤ n := by
      rw [hpoly]
      simpa using Polynomial.natDegree_det_X_add_C_le B A
    _ < n + 1 := Nat.lt_succ_self _

/-- A supportwise bound on each degree of the row-selected determinant expansion controls the
full perturbation determinant after evaluation. The only multiplicity at order `m` is the
number `choose n m` of row supports; no atom assignment is separated. -/
theorem abs_det_add_atoms_sub_le_coefficients {n J : ℕ}
    (A : Matrix (Fin n) (Fin n) ℝ) (U : Fin n → Fin J → ℝ)
    (W : Fin J → Fin n → ℝ) (δ : ℝ) (B : ℕ → ℝ)
    (hdet : ∀ m, ∀ S ∈ (Finset.univ : Finset (Fin n)).powerset,
      S.card = m → |(rowSelectedAtomMatrix A U W S).det| ≤ B m) :
    |(Matrix.of fun r k => A r k + δ * ∑ a, U r a * W a k).det - A.det| ≤
      |δ| * ∑ k ∈ (((Matrix.of fun r k =>
        C (A r k) + X * C (∑ a, U r a * W a k)).det).divX).support,
          (Nat.choose n (k + 1) : ℝ) * B (k + 1) * |δ| ^ k := by
  let P : ℝ[X] := Matrix.of (fun r k =>
    C (A r k) + X * C (∑ a, U r a * W a k)) |>.det
  have hcoeff : ∀ m, |P.coeff m| ≤ (Nat.choose n m : ℝ) * B m := by
    intro m
    simpa [P] using abs_coeff_det_add_atoms_poly_rows_order_le_choose A U W m
      (fun S hS hm => hdet m S hS hm)
  have hpert : (Matrix.of fun r k => A r k + δ * ∑ a, U r a * W a k).det = P.eval δ := by
    simpa [P] using det_add_atoms_eq_eval_poly A U W δ
  have hconst : P.coeff 0 = A.det := by
    rw [Polynomial.coeff_zero_eq_eval_zero]
    rw [← det_add_atoms_eq_eval_poly A U W (0 : ℝ)]
    have hA : Matrix.of (fun r k => A r k + 0 * ∑ a, U r a * W a k) = A := by
      ext r k
      simp
    exact congrArg Matrix.det hA
  calc
    _ = |P.eval δ - P.coeff 0| := by rw [hpert, hconst]
    _ ≤ |δ| * ∑ k ∈ (P.divX).support,
        ((Nat.choose n (k + 1) : ℝ) * B (k + 1)) * |δ| ^ k :=
      abs_eval_sub_coeff_zero_le_divX (fun m => (Nat.choose n m : ℝ) * B m)
        hcoeff δ

/-- A support-dependent joint estimate propagates from each row-selected determinant to the
whole perturbation. It keeps the finite support sum at every degree instead of replacing it by
`choose n m` times a uniform bound. -/
theorem abs_det_add_atoms_sub_le_support_coefficients {n J : ℕ}
    (A : Matrix (Fin n) (Fin n) ℝ) (U : Fin n → Fin J → ℝ)
    (W : Fin J → Fin n → ℝ) (δ : ℝ) (B : ℕ → Finset (Fin n) → ℝ)
    (hdet : ∀ m, ∀ S ∈ (Finset.univ : Finset (Fin n)).powerset,
      S.card = m → |(rowSelectedAtomMatrix A U W S).det| ≤ B m S) :
    |(Matrix.of fun r k => A r k + δ * ∑ a, U r a * W a k).det - A.det| ≤
      |δ| * ∑ k ∈ (((Matrix.of fun r k =>
        C (A r k) + X * C (∑ a, U r a * W a k)).det).divX).support,
          (∑ S ∈ ((Finset.univ : Finset (Fin n)).powerset.filter
            (fun S => S.card = k + 1)), B (k + 1) S) * |δ| ^ k := by
  let P : ℝ[X] := Matrix.of (fun r k =>
    C (A r k) + X * C (∑ a, U r a * W a k)) |>.det
  let Cb : ℕ → ℝ := fun m =>
    ∑ S ∈ ((Finset.univ : Finset (Fin n)).powerset.filter (fun S => S.card = m)), B m S
  have hcoeff : ∀ m, |P.coeff m| ≤ Cb m := by
    intro m
    simpa [P, Cb] using
      abs_coeff_det_add_atoms_poly_rows_order_le_support_dependent A U W m (B m)
        (hdet m)
  have hpert : (Matrix.of fun r k => A r k + δ * ∑ a, U r a * W a k).det = P.eval δ := by
    simpa [P] using det_add_atoms_eq_eval_poly A U W δ
  have hconst : P.coeff 0 = A.det := by
    rw [Polynomial.coeff_zero_eq_eval_zero]
    rw [← det_add_atoms_eq_eval_poly A U W (0 : ℝ)]
    have hA : Matrix.of (fun r k => A r k + 0 * ∑ a, U r a * W a k) = A := by
      ext r k
      simp
    exact congrArg Matrix.det hA
  calc
    _ = |P.eval δ - P.coeff 0| := by rw [hpert, hconst]
    _ ≤ |δ| * ∑ k ∈ (P.divX).support, Cb (k + 1) * |δ| ^ k :=
      abs_eval_sub_coeff_zero_le_divX Cb hcoeff δ

/-- Finite-range form of the support-dependent grouped perturbation estimate. This keeps
supportwise contour bounds intact while removing the polynomial support from the asymptotic sum. -/
theorem abs_det_add_atoms_sub_le_support_range {n J : ℕ}
    (A : Matrix (Fin n) (Fin n) ℝ) (U : Fin n → Fin J → ℝ)
    (W : Fin J → Fin n → ℝ) (δ : ℝ) (B : ℕ → Finset (Fin n) → ℝ)
    (hB : ∀ m S, 0 ≤ B m S)
    (hdet : ∀ m, ∀ S ∈ (Finset.univ : Finset (Fin n)).powerset,
      S.card = m → |(rowSelectedAtomMatrix A U W S).det| ≤ B m S) :
    |(Matrix.of fun r k => A r k + δ * ∑ a, U r a * W a k).det - A.det| ≤
      |δ| * ∑ k ∈ Finset.range (n + 1),
        (∑ S ∈ ((Finset.univ : Finset (Fin n)).powerset.filter
          (fun S => S.card = k + 1)), B (k + 1) S) * |δ| ^ k := by
  let Cb : ℕ → ℝ := fun m =>
    ∑ S ∈ ((Finset.univ : Finset (Fin n)).powerset.filter (fun S => S.card = m)), B m S
  have hsupport := abs_det_add_atoms_sub_le_support_coefficients A U W δ B hdet
  calc
    _ ≤ |δ| * ∑ k ∈ (((Matrix.of fun r k =>
        C (A r k) + X * C (∑ a, U r a * W a k)).det).divX).support,
        Cb (k + 1) * |δ| ^ k := by simpa [Cb] using hsupport
    _ ≤ |δ| * ∑ k ∈ Finset.range (n + 1), Cb (k + 1) * |δ| ^ k := by
      apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
      apply Finset.sum_le_sum_of_subset_of_nonneg
        (det_add_atoms_poly_divX_support_subset_range A U W)
      intro k hk hkRange
      have hCb : 0 ≤ Cb (k + 1) := by
        dsimp [Cb]
        apply Finset.sum_nonneg
        intro S hS
        exact hB (k + 1) S
      exact mul_nonneg hCb (pow_nonneg (abs_nonneg _) _)

/-- Finite-range form of the grouped perturbation estimate. The determinant polynomial has
`n+1` potentially relevant degrees, so coefficient contour estimates can be inserted without
carrying a polynomial support through the asymptotic argument. -/
theorem abs_det_add_atoms_sub_le_range {n J : ℕ}
    (A : Matrix (Fin n) (Fin n) ℝ) (U : Fin n → Fin J → ℝ)
    (W : Fin J → Fin n → ℝ) (δ : ℝ) (B : ℕ → ℝ)
    (hB : ∀ m, 0 ≤ B m)
    (hdet : ∀ m, ∀ S ∈ (Finset.univ : Finset (Fin n)).powerset,
      S.card = m → |(rowSelectedAtomMatrix A U W S).det| ≤ B m) :
    |(Matrix.of fun r k => A r k + δ * ∑ a, U r a * W a k).det - A.det| ≤
      |δ| * ∑ k ∈ Finset.range (n + 1),
        ((Nat.choose n (k + 1) : ℝ) * B (k + 1)) * |δ| ^ k := by
  calc
    _ ≤ |δ| * ∑ k ∈ (((Matrix.of fun r k =>
        C (A r k) + X * C (∑ a, U r a * W a k)).det).divX).support,
        ((Nat.choose n (k + 1) : ℝ) * B (k + 1)) * |δ| ^ k :=
      abs_det_add_atoms_sub_le_coefficients A U W δ B hdet
    _ ≤ |δ| * ∑ k ∈ Finset.range (n + 1),
        ((Nat.choose n (k + 1) : ℝ) * B (k + 1)) * |δ| ^ k := by
      apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
      apply Finset.sum_le_sum_of_subset_of_nonneg
        (det_add_atoms_poly_divX_support_subset_range A U W)
      intro k hk hkRange
      exact mul_nonneg
        (mul_nonneg (Nat.cast_nonneg _) (hB (k + 1)))
        (pow_nonneg (abs_nonneg _) _)


/-- A uniform geometric bound on selected-row determinants can be summed over supports
without expanding the atom assignments. Only the number `2^n` of row supports remains. -/
theorem abs_det_add_atoms_sub_le_support_uniform_power {n J : ℕ}
    (A : Matrix (Fin n) (Fin n) ℝ) (U : Fin n → Fin J → ℝ)
    (W : Fin J → Fin n → ℝ) (δ M D : ℝ) (hM : 0 ≤ M) (hD : 0 ≤ D)
    (hdet : ∀ S ∈ (Finset.univ : Finset (Fin n)).powerset,
      |(rowSelectedAtomMatrix A U W S).det| ≤ M * D ^ S.card) :
    |(Matrix.of fun r k => A r k + δ * ∑ a, U r a * W a k).det - A.det| ≤
      |δ| * ∑ k ∈ Finset.range (n + 1),
        ((2 : ℝ)^n * M * D^(k+1)) * |δ|^k := by
  let B : ℕ → Finset (Fin n) → ℝ := fun m S => M * D ^ S.card
  have hB : ∀ m S, 0 ≤ B m S := by
    intro m S
    dsimp [B]
    positivity
  have hdet' : ∀ m, ∀ S ∈ (Finset.univ : Finset (Fin n)).powerset,
      S.card = m → |(rowSelectedAtomMatrix A U W S).det| ≤ B m S := by
    intro m S hS hm
    simpa [B, hm] using hdet S hS
  have hbase := abs_det_add_atoms_sub_le_support_range A U W δ B hB hdet'
  have hsum (k : ℕ) :
      (∑ S ∈ ((Finset.univ : Finset (Fin n)).powerset.filter
        (fun S => S.card = k+1)), B (k+1) S) ≤ (2:ℝ)^n * M * D^(k+1) := by
    have heq : (∑ S ∈ ((Finset.univ : Finset (Fin n)).powerset.filter
        (fun S => S.card = k+1)), B (k+1) S) =
        ∑ S ∈ ((Finset.univ : Finset (Fin n)).powerset.filter
          (fun S => S.card = k+1)), M * D^(k+1) := by
      apply sum_congr rfl
      intro S hS
      simp [B, (mem_filter.mp hS).2]
    rw [heq]
    calc
      _ ≤ ∑ S ∈ (Finset.univ : Finset (Fin n)).powerset, M * D^(k+1) := by
        apply sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
        intro S hS _
        positivity
      _ = (2:ℝ)^n * M * D^(k+1) := by simp [Finset.sum_const]; ring
  calc
    _ ≤ |δ| * ∑ k ∈ Finset.range (n+1),
        (∑ S ∈ ((Finset.univ : Finset (Fin n)).powerset.filter
          (fun S => S.card = k+1)), B (k+1) S) * |δ|^k := hbase
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
      apply sum_le_sum
      intro k hk
      exact mul_le_mul_of_nonneg_right (hsum k) (pow_nonneg (abs_nonneg _) _)

/-- A support consisting of the final `m` rows becomes the `m` fixed columns of a mixed
Andreief matrix after transposition. This is the algebraic interface needed to apply
`integral_mixedDoubleWithAtoms` to a selected-row coefficient term. -/
theorem rowSelectedAtomMatrix_transpose_eq_mixedMatrixWithAtoms
    {p m J : ℕ} (μ ν : Measure ℝ) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (F : Fin (p + m) → ℝ → ℝ) (G : Fin p → ℝ → ℝ) (K : ℝ → ℝ → ℝ)
    (U : Fin (p + m) → Fin J → ℝ) (W : Fin J → Fin (p + m) → ℝ)
    (S : Finset (Fin (p + m))) (A : Matrix (Fin (p + m)) (Fin (p + m)) ℝ)
    (V : Fin (p + m) → Fin m → ℝ)
    (hphys : ∀ i : Fin p, Fin.castAdd m i ∉ S)
    (hatom : ∀ j : Fin m, Fin.natAdd p j ∈ S)
    (hA : ∀ r i, A (Fin.castAdd m i) r =
      ∫ z : ℝ × ℝ, F r z.1 * (G i z.2 * K z.1 z.2) ∂(μ.prod ν))
    (hV : ∀ r j, V r j = ∑ a, U (Fin.natAdd p j) a * W a r) :
    Matrix.transpose (rowSelectedAtomMatrix A U W S) =
      mixedMatrixWithAtoms μ ν F V G K := by
  ext r c
  refine Fin.addCases (fun i => ?_) (fun j => ?_) c
  · simp only [Matrix.transpose_apply, rowSelectedAtomMatrix, Matrix.of_apply,
      mixedMatrixWithAtoms, Matrix.of_apply, Fin.addCases_left]
    rw [if_neg (hphys i), hA r i]
  · simp only [Matrix.transpose_apply, rowSelectedAtomMatrix, Matrix.of_apply,
      mixedMatrixWithAtoms, Matrix.of_apply, Fin.addCases_right]
    rw [if_pos (hatom j), hV r j]

theorem rowSelectedAtomMatrix_det_eq_mixedMatrixWithAtoms
    {p m J : ℕ} (μ ν : Measure ℝ) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (F : Fin (p + m) → ℝ → ℝ) (G : Fin p → ℝ → ℝ) (K : ℝ → ℝ → ℝ)
    (U : Fin (p + m) → Fin J → ℝ) (W : Fin J → Fin (p + m) → ℝ)
    (S : Finset (Fin (p + m))) (A : Matrix (Fin (p + m)) (Fin (p + m)) ℝ)
    (V : Fin (p + m) → Fin m → ℝ)
    (hphys : ∀ i : Fin p, Fin.castAdd m i ∉ S)
    (hatom : ∀ j : Fin m, Fin.natAdd p j ∈ S)
    (hA : ∀ r i, A (Fin.castAdd m i) r =
      ∫ z : ℝ × ℝ, F r z.1 * (G i z.2 * K z.1 z.2) ∂(μ.prod ν))
    (hV : ∀ r j, V r j = ∑ a, U (Fin.natAdd p j) a * W a r) :
    (rowSelectedAtomMatrix A U W S).det =
      (mixedMatrixWithAtoms μ ν F V G K).det := by
  rw [← Matrix.det_transpose (rowSelectedAtomMatrix A U W S),
    rowSelectedAtomMatrix_transpose_eq_mixedMatrixWithAtoms μ ν F G K U W S A V
      hphys hatom hA hV]


/-- Reindexing both axes lets the fixed-column Andreief interface handle any row support
that has been equipped with a bijection to the canonical physical/atom split. -/
theorem rowSelectedAtomMatrix_det_eq_mixedMatrixWithAtoms_of_reindex
    {p m J : ℕ} (μ ν : Measure ℝ) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (e : Fin (p + m) ≃ Fin (p + m))
    (F : Fin (p + m) → ℝ → ℝ) (G : Fin p → ℝ → ℝ) (K : ℝ → ℝ → ℝ)
    (U : Fin (p + m) → Fin J → ℝ) (W : Fin J → Fin (p + m) → ℝ)
    (S : Finset (Fin (p + m))) (A : Matrix (Fin (p + m)) (Fin (p + m)) ℝ)
    (V : Fin (p + m) → Fin m → ℝ)
    (hphys : ∀ i : Fin p, e (Fin.castAdd m i) ∉ S)
    (hatom : ∀ j : Fin m, e (Fin.natAdd p j) ∈ S)
    (hA : ∀ r i, A (e (Fin.castAdd m i)) (e r) =
      ∫ z : ℝ × ℝ, F r z.1 * (G i z.2 * K z.1 z.2) ∂(μ.prod ν))
    (hV : ∀ r j, V r j = ∑ a, U (e (Fin.natAdd p j)) a * W a (e r)) :
    (rowSelectedAtomMatrix A U W S).det =
      (mixedMatrixWithAtoms μ ν F V G K).det := by
  let S' : Finset (Fin (p + m)) := Finset.univ.filter (fun r => e r ∈ S)
  let A' : Matrix (Fin (p + m)) (Fin (p + m)) ℝ := A.reindex e.symm e.symm
  let U' : Fin (p + m) → Fin J → ℝ := fun r a => U (e r) a
  let W' : Fin J → Fin (p + m) → ℝ := fun a r => W a (e r)
  have hmatrix : (rowSelectedAtomMatrix A U W S).reindex e.symm e.symm =
      rowSelectedAtomMatrix A' U' W' S' := by
    ext r c
    simp [rowSelectedAtomMatrix, A', U', W', S', Matrix.reindex_apply]
  have hdet : (rowSelectedAtomMatrix A U W S).det =
      (rowSelectedAtomMatrix A' U' W' S').det := by
    calc
      _ = ((rowSelectedAtomMatrix A U W S).reindex e.symm e.symm).det :=
        (Matrix.det_reindex_self e.symm _).symm
      _ = _ := congrArg Matrix.det hmatrix
  have hphys' : ∀ i : Fin p, Fin.castAdd m i ∉ S' := by
    intro i hi
    exact hphys i (Finset.mem_filter.mp hi).2
  have hatom' : ∀ j : Fin m, Fin.natAdd p j ∈ S' := by
    intro j
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hatom j⟩
  have hA' : ∀ r i, A' (Fin.castAdd m i) r =
      ∫ z : ℝ × ℝ, F r z.1 * (G i z.2 * K z.1 z.2) ∂(μ.prod ν) := by
    intro r i
    simpa [A', Matrix.reindex_apply] using hA r i
  have hV' : ∀ r j, V r j = ∑ a, U' (Fin.natAdd p j) a * W' a r := by
    intro r j
    exact hV r j
  rw [hdet]
  exact rowSelectedAtomMatrix_det_eq_mixedMatrixWithAtoms μ ν F G K U' W' S' A' V
    hphys' hatom' hA' hV'

/-- Every support of cardinality `m` admits a reindexing that places its rows in the
canonical atom block. This removes the combinatorial placement condition from the mixed
Andreief adapter. -/
theorem exists_rowSupport_reindex {p m : ℕ} (S : Finset (Fin (p + m)))
    (hcard : S.card = m) :
    ∃ e : Fin (p + m) ≃ Fin (p + m),
      (∀ i : Fin p, e (Fin.castAdd m i) ∉ S) ∧
      (∀ j : Fin m, e (Fin.natAdd p j) ∈ S) := by
  classical
  have hS : Fintype.card {k : Fin (p + m) // k ∈ S} = m := by
    simpa only [Fintype.card_coe] using hcard
  have hdouble : Fintype.card {k : Fin (p + m) // ¬ k ∉ S} = m := by
    simpa using hS
  have hnot : Fintype.card {k : Fin (p + m) // k ∉ S} = p := by
    rw [Fintype.card_subtype_compl, Fintype.card_fin, hS]
    omega
  let e : Fin (p + m) ≃ Fin (p + m) :=
    (finSumFinEquiv.symm.trans
      (Equiv.sumCongr (Fintype.equivFinOfCardEq hnot).symm
        (Fintype.equivFinOfCardEq hdouble).symm)).trans
      (Equiv.sumCompl (fun k : Fin (p + m) => k ∉ S))
  refine ⟨e, ?_, ?_⟩
  · intro i
    have he : e (Fin.castAdd m i) =
        ((Fintype.equivFinOfCardEq hnot).symm i).val := by
      simp [e, Equiv.trans_apply, finSumFinEquiv_symm_apply_castAdd]
    rw [he]
    exact ((Fintype.equivFinOfCardEq hnot).symm i).property
  · intro j
    have he : e (Fin.natAdd p j) =
        ((Fintype.equivFinOfCardEq hdouble).symm j).val := by
      simp [e, Equiv.trans_apply, finSumFinEquiv_symm_apply_natAdd]
    rw [he]
    simpa using ((Fintype.equivFinOfCardEq hdouble).symm j).property

/-- Weighted mixed-Andréief estimate for an arbitrary support after reindexing its
physical and atomic rows. -/
theorem abs_rowSelectedAtomMatrix_det_mul_weight_le_of_reindex
    {p m J : ℕ} (μ ν : Measure ℝ) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    [NullSingletonClass μ]
    (e : Fin (p + m) ≃ Fin (p + m))
    (F : Fin (p + m) → ℝ → ℝ) (G : Fin p → ℝ → ℝ) (K : ℝ → ℝ → ℝ)
    (U : Fin (p + m) → Fin J → ℝ) (W : Fin J → Fin (p + m) → ℝ)
    (S : Finset (Fin (p + m))) (A : Matrix (Fin (p + m)) (Fin (p + m)) ℝ)
    (V : Fin (p + m) → Fin m → ℝ) (weight : ℝ) (hweight : 0 ≤ weight)
    (hphys : ∀ i : Fin p, e (Fin.castAdd m i) ∉ S)
    (hatom : ∀ j : Fin m, e (Fin.natAdd p j) ∈ S)
    (hA : ∀ r i, A (e (Fin.castAdd m i)) (e r) =
      ∫ z : ℝ × ℝ, F r z.1 * (G i z.2 * K z.1 z.2) ∂(μ.prod ν))
    (hV : ∀ r j, V r j = ∑ a, U (e (Fin.natAdd p j)) a * W a (e r))
    (hint : ∀ r i, Integrable
      (fun z : ℝ × ℝ => F r z.1 * (G i z.2 * K z.1 z.2)) (μ.prod ν))
    {Bd : ℝ}
    (hBd : ∀ᵐ w ∂pairMeasure μ ν p,
      |mixedDoubleWithAtoms F V G K w.1 w.2| * weight ≤ Bd) :
    |(rowSelectedAtomMatrix A U W S).det| * weight ≤
      Bd * (pairMeasure μ ν p).real Set.univ := by
  classical
  let S' : Finset (Fin (p + m)) := Finset.univ.filter (fun r => e r ∈ S)
  let A' : Matrix (Fin (p + m)) (Fin (p + m)) ℝ := A.reindex e.symm e.symm
  let U' : Fin (p + m) → Fin J → ℝ := fun r a => U (e r) a
  let W' : Fin J → Fin (p + m) → ℝ := fun a r => W a (e r)
  have hmatrix : (rowSelectedAtomMatrix A U W S).reindex e.symm e.symm =
      rowSelectedAtomMatrix A' U' W' S' := by
    ext r c
    simp [rowSelectedAtomMatrix, A', U', W', S', Matrix.reindex_apply]
  have hdet : (rowSelectedAtomMatrix A U W S).det =
      (rowSelectedAtomMatrix A' U' W' S').det := by
    calc
      _ = ((rowSelectedAtomMatrix A U W S).reindex e.symm e.symm).det :=
        (Matrix.det_reindex_self e.symm _).symm
      _ = _ := congrArg Matrix.det hmatrix
  have hphys' : ∀ i : Fin p, Fin.castAdd m i ∉ S' := by
    intro i hi
    exact hphys i (Finset.mem_filter.mp hi).2
  have hatom' : ∀ j : Fin m, Fin.natAdd p j ∈ S' := by
    intro j
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hatom j⟩
  have hA' : ∀ r i, A' (Fin.castAdd m i) r =
      ∫ z : ℝ × ℝ, F r z.1 * (G i z.2 * K z.1 z.2) ∂(μ.prod ν) := by
    intro r i
    simpa [A', Matrix.reindex_apply] using hA r i
  have hV' : ∀ r j, V r j = ∑ a, U' (Fin.natAdd p j) a * W' a r := by
    intro r j
    exact hV r j
  rw [hdet, rowSelectedAtomMatrix_det_eq_mixedMatrixWithAtoms μ ν F G K U' W' S' A' V
    hphys' hatom' hA' hV']
  exact abs_det_mixedMatrixWithAtoms_mul_weight_le μ ν F V G K hweight hint hBd

theorem abs_rowSelectedAtomMatrix_det_mul_weight_le
    {p m J : ℕ} (μ ν : Measure ℝ) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    [NullSingletonClass μ]
    (F : Fin (p + m) → ℝ → ℝ) (G : Fin p → ℝ → ℝ) (K : ℝ → ℝ → ℝ)
    (U : Fin (p + m) → Fin J → ℝ) (W : Fin J → Fin (p + m) → ℝ)
    (S : Finset (Fin (p + m))) (A : Matrix (Fin (p + m)) (Fin (p + m)) ℝ)
    (V : Fin (p + m) → Fin m → ℝ) (weight : ℝ) (hweight : 0 ≤ weight)
    (hphys : ∀ i : Fin p, Fin.castAdd m i ∉ S)
    (hatom : ∀ j : Fin m, Fin.natAdd p j ∈ S)
    (hA : ∀ r i, A (Fin.castAdd m i) r =
      ∫ z : ℝ × ℝ, F r z.1 * (G i z.2 * K z.1 z.2) ∂(μ.prod ν))
    (hV : ∀ r j, V r j = ∑ a, U (Fin.natAdd p j) a * W a r)
    (hint : ∀ r i, Integrable
      (fun z : ℝ × ℝ => F r z.1 * (G i z.2 * K z.1 z.2)) (μ.prod ν))
    {Bd : ℝ}
    (hBd : ∀ᵐ w ∂pairMeasure μ ν p,
      |mixedDoubleWithAtoms F V G K w.1 w.2| * weight ≤ Bd) :
    |(rowSelectedAtomMatrix A U W S).det| * weight ≤
      Bd * (pairMeasure μ ν p).real Set.univ := by
  rw [rowSelectedAtomMatrix_det_eq_mixedMatrixWithAtoms μ ν F G K U W S A V
    hphys hatom hA hV]
  exact abs_det_mixedMatrixWithAtoms_mul_weight_le μ ν F V G K hweight hint hBd

end CatalanMeasure
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
