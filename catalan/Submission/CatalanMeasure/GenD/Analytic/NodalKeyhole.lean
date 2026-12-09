/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
module

public import Submission.CatalanMeasure.GenD.Analytic.CardinalGreen
public import Submission.CatalanMeasure.GenD.Signed.Davis.GeneralNodalWeights
public import Submission.CatalanMeasure.GenD.Analytic.WeightedAtom
public import Submission.CatalanMeasure.JointKeyholeLagrange
public import Submission.CatalanMeasure.GroupedRowCauchyBinet
public import Submission.CatalanMeasure.GroupedRowCauchyBinetRing

@[expose] public section
namespace CatalanMeasure.GenD.Analytic
open Polynomial Finset OAI.InternalCatalan CatalanMeasure.Parametric
noncomputable section

def scaledNodalPhi (P : Parameters) (N k : ℕ) (g : ℂ → ℝ) (z : ℂ) : ℝ :=
  (2 * (P.g N : ℝ) - (k : ℝ)) * Real.log ‖z‖ +
    ((P.h N + P.q N : ℕ) : ℝ) * Real.log ‖(1 : ℂ) - z‖ +
    (((P.n0 - P.g0) * N : ℕ) : ℝ) * g z

theorem filtered_basis_norm_eq (P : Parameters) (N : ℕ) (R : ℝ[X]) (z : ℂ) :
    ‖((((rowCommonFactor P N * R) * (X - 1) ^ (P.q N)).map (algebraMap ℝ ℂ))).eval z‖ =
      ‖z‖ ^ (P.A N) * ‖(1 : ℂ) - z‖ ^ (P.h N + P.q N) *
        ‖(R.map (algebraMap ℝ ℂ)).eval z‖ := by
  simp only [rowCommonFactor, Polynomial.map_mul, Polynomial.map_pow,
    Polynomial.map_sub, Polynomial.map_one, Polynomial.map_X, eval_mul,
    eval_pow, eval_sub, eval_one, eval_X, norm_mul, norm_pow]
  rw [norm_sub_rev z 1, pow_add]
  ring

theorem filtered_basis_le_scaled_phi (P : Parameters) (N k : ℕ) (R : ℝ[X])
    (g : ℂ → ℝ) {z : ℂ} {B : ℝ} (hB : 0 ≤ B)
    (hz : ‖z‖ ≠ 0) (hfilter : ‖(1 : ℂ) - z‖ ≠ 0)
    (hcard : ‖(R.map (algebraMap ℝ ℂ)).eval z‖ ≤
      B * Real.exp ((((P.n0 - P.g0) * N : ℕ) : ℝ) * g z)) :
    ‖((((rowCommonFactor P N * R) * (X - 1) ^ (P.q N)).map (algebraMap ℝ ℂ))).eval z‖ ≤
      B * Real.exp (scaledNodalPhi P N k g z) *
        ‖z‖ ^ (P.b N + k + P.q N) := by
  have hzpos : 0 < ‖z‖ := (norm_nonneg _).lt_of_ne' hz
  have hfpos : 0 < ‖(1 : ℂ) - z‖ := (norm_nonneg _).lt_of_ne' hfilter
  have hp : ∀ (x : ℝ), 0 < x → ∀ j : ℕ, x ^ j = Real.exp ((j : ℝ) * Real.log x) := by
    intro x hx j
    rw [Real.exp_nat_mul, Real.exp_log hx]
  have he : ‖z‖ ^ P.A N * ‖(1 : ℂ) - z‖ ^ (P.h N + P.q N) *
      Real.exp ((((P.n0 - P.g0) * N : ℕ) : ℝ) * g z) =
      Real.exp (scaledNodalPhi P N k g z) * ‖z‖ ^ (P.b N + k + P.q N) := by
    rw [hp _ hzpos, hp _ hfpos, hp _ hzpos, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
    congr 1
    unfold scaledNodalPhi Parameters.A
    push_cast
    ring
  rw [filtered_basis_norm_eq]
  calc
    _ ≤ (‖z‖ ^ P.A N * ‖(1 : ℂ) - z‖ ^ (P.h N + P.q N)) *
        (B * Real.exp ((((P.n0 - P.g0) * N : ℕ) : ℝ) * g z)) :=
      mul_le_mul_of_nonneg_left hcard (by positivity)
    _ = B * (‖z‖ ^ P.A N * ‖(1 : ℂ) - z‖ ^ (P.h N + P.q N) *
        Real.exp ((((P.n0 - P.g0) * N : ℕ) : ℝ) * g z)) := by ring
    _ = _ := by rw [he]; ring

theorem filtered_basis_eval_one (P : Parameters) {N : ℕ} (hfilter : 0 < P.h N + P.q N)
    (R : ℝ[X]) :
    (((rowCommonFactor P N * R) * (X - 1) ^ (P.q N))).eval (1 : ℝ) = 0 := by
  by_cases hq : P.q N = 0
  · have hh : P.h N ≠ 0 := by omega
    simp [rowCommonFactor, hq, hh]
  · simp [hq]

theorem filtered_basis_le_scaled_phi_all (P : Parameters) (N k : ℕ) (R : ℝ[X])
    (g : ℂ → ℝ) {z : ℂ} {B : ℝ} (hB : 0 ≤ B) (hz : ‖z‖ ≠ 0)
    (hHQ : 0 < P.h N + P.q N)
    (hcard : ‖(R.map (algebraMap ℝ ℂ)).eval z‖ ≤
      B * Real.exp ((((P.n0 - P.g0) * N : ℕ) : ℝ) * g z)) :
    ‖((((rowCommonFactor P N * R) * (X - 1) ^ (P.q N)).map (algebraMap ℝ ℂ))).eval z‖ ≤
      B * Real.exp (scaledNodalPhi P N k g z) * ‖z‖ ^ (P.b N + k + P.q N) := by
  by_cases hf : ‖(1 : ℂ) - z‖ = 0
  · rw [filtered_basis_norm_eq, hf, zero_pow hHQ.ne', mul_zero, zero_mul]
    positivity
  · exact filtered_basis_le_scaled_phi P N k R g hB hz hf hcard

theorem nodal_functional_le_of_scaled_phi (P : Parameters) (hg : P.g0 ≤ P.n0)
    {N : ℕ} {τ : Fin ((P.n0 - P.g0) * N) → ℝ} (hτ : Function.Injective τ)
    (k : ℕ) (i : Fin ((P.n0 - P.g0) * N)) (g : ℂ → ℝ) {r B F : ℝ}
    (hr0 : 0 < r) (hr1 : r ≤ 1) (hB : 0 ≤ B) (hHQ : 0 < P.h N + P.q N)
    (hcard : ∀ z : ℂ, ‖z‖ ≤ 1 →
      ‖((quadBasis τ i).map (algebraMap ℝ ℂ)).eval z‖ ≤
        B * Real.exp ((((P.n0 - P.g0) * N : ℕ) : ℝ) * g z))
    (hcirc : ∀ z : ℂ, ‖z‖ = r → scaledNodalPhi P N k g z ≤ F)
    (hseg : ∀ x : ℝ, r ≤ |x| → |x| ≤ 1 → scaledNodalPhi P N k g (x : ℂ) ≤ F) :
    |polynomialFunctional P N k (rowCommonFactor P N * quadBasis τ i)| ≤
      4 * (1 + ((P.b N + k + P.q N - P.A N : ℕ) : ℝ)) * (B * Real.exp F) := by
  have hpoint : ∀ z : ℂ, 0 < ‖z‖ → ‖z‖ ≤ 1 → scaledNodalPhi P N k g z ≤ F →
      ‖((((rowCommonFactor P N * quadBasis τ i) * (X - 1) ^ (P.q N)).map
        (algebraMap ℝ ℂ))).eval z‖ ≤ B * Real.exp F * ‖z‖ ^ (P.b N + k + P.q N) := by
    intro z hz0 hz1 hphi
    exact (filtered_basis_le_scaled_phi_all P N k _ g hB hz0.ne' hHQ (hcard z hz1)).trans
      (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hphi) hB) (by positivity))
  have hfun := Signed.Keyhole.polynomialFunctional_keyhole_le P N k (quadBasis τ i)
    (general_common_basis_coeff_zero P hg N hτ i) hr0 hr1
    (fun z hz => by simpa only [hz] using hpoint z (by rwa [hz]) (hz.trans_le hr1) (hcirc z hz))
    (fun x hx hx1 => by
      let Q : ℝ[X] := (rowCommonFactor P N * quadBasis τ i) * (X - 1) ^ (P.q N)
      have hx0 : 0 < |x| := hr0.trans_le hx
      have ht := hpoint (x : ℂ) (by simpa using hx0) (by simpa using hx1) (hseg x hx hx1)
      have he : (Q.map (algebraMap ℝ ℂ)).eval (x : ℂ) = ((Q.eval x : ℝ) : ℂ) := by
        rw [Polynomial.eval_map, show (x : ℂ) = algebraMap ℝ ℂ x from rfl, Polynomial.eval₂_at_apply]
        rfl
      change ‖(Q.map (algebraMap ℝ ℂ)).eval (x : ℂ)‖ ≤ _ at ht
      rw [he, Complex.norm_real, Real.norm_eq_abs, Complex.norm_real, Real.norm_eq_abs] at ht
      exact ht)
  simpa only [max_self] using hfun

theorem restrictedWeight_joint_le_functional (P : Parameters) (N k : ℕ)
    {J : ℕ} (τ : Fin J → ℝ) (i : Fin J) :
    |(rowCommonFactor P N).eval (τ i)| * |restrictedWeight P N k τ i| ≤
      |polynomialFunctional P N k (rowCommonFactor P N * quadBasis τ i)| := by
  unfold restrictedWeight
  rw [abs_div]
  by_cases hc : (rowCommonFactor P N).eval (τ i) = 0
  · simp [hc]
  · have hca := abs_ne_zero.mpr hc
    have he : |(rowCommonFactor P N).eval (τ i)| *
        (|polynomialFunctional P N k (rowCommonFactor P N * quadBasis τ i)| /
          |(rowCommonFactor P N).eval (τ i)|) =
        |polynomialFunctional P N k (rowCommonFactor P N * quadBasis τ i)| := by field_simp
    exact he.le

/-- Exact keyhole representation of a nodal restricted weight. This preserves the signed
functional (rather than only its absolute-value bound), which is needed when several atom rows
are combined inside one determinant. -/
theorem restrictedWeight_eq_keyhole_div (P : Parameters) (hg : P.g0 ≤ P.n0)
    {N : ℕ} {τ : Fin ((P.n0 - P.g0) * N) → ℝ}
    (hτ : Function.Injective τ) (k : ℕ) (i : Fin ((P.n0 - P.g0) * N)) :
    restrictedWeight P N k τ i =
      CatalanMeasure.GenD.Signed.Keyhole.keyholeFunctional
        (P.b N + k + P.q N)
        ((rowCommonFactor P N * quadBasis τ i) * (X - 1) ^ (P.q N)) /
        (rowCommonFactor P N).eval (τ i) := by
  unfold restrictedWeight
  rw [CatalanMeasure.GenD.Signed.Keyhole.polynomialFunctional_eq_keyhole P N k _
    (general_common_basis_coeff_zero P hg N hτ i)]

/-- The common row factor cancels exactly against the nodal-weight denominator. This is the
signed, pointwise form needed to preserve the full mixed determinant before taking norms. -/
theorem rowCommonFactor_mul_restrictedWeight_eq_keyhole (P : Parameters) (hg : P.g0 ≤ P.n0)
    {N : ℕ} {τ : Fin ((P.n0 - P.g0) * N) → ℝ}
    (hτ : Function.Injective τ) (k : ℕ) (i : Fin ((P.n0 - P.g0) * N)) (hi : τ i < 0) :
    (rowCommonFactor P N).eval (τ i) * restrictedWeight P N k τ i =
      CatalanMeasure.GenD.Signed.Keyhole.keyholeFunctional
        (P.b N + k + P.q N)
        ((rowCommonFactor P N * quadBasis τ i) * (X - 1) ^ (P.q N)) := by
  rw [restrictedWeight_eq_keyhole_div P hg hτ k i]
  have hne := rowCommonFactor_eval_ne_zero P N hi
  field_simp

/-- After interpolating an original row, its nodal value cancels the shared factor in the
restricted-weight denominator exactly, leaving the residual-row value times the keyhole
functional. This is the algebraic atom-row identity used before forming a grouped determinant. -/
theorem rowP_eval_mul_restrictedWeight_eq_keyhole {P : Parameters} (hP : Admissible P)
    (hg : P.g0 ≤ P.n0) {N r : ℕ} (hN : 0 < N) (hr : r < P.n N)
    {τ : Fin ((P.n0 - P.g0) * N) → ℝ} (hτ : Function.Injective τ)
    (k : ℕ) (i : Fin ((P.n0 - P.g0) * N)) (hi : τ i < 0) :
    (OAI.InternalCatalan.realPoly (rowP P N r)).eval (τ i) *
        restrictedWeight P N k τ i =
      (OAI.InternalCatalan.realPoly (rowResidualP P N r)).eval (τ i) *
        CatalanMeasure.GenD.Signed.Keyhole.keyholeFunctional
          (P.b N + k + P.q N)
          ((rowCommonFactor P N * quadBasis τ i) * (X - 1) ^ (P.q N)) := by
  have hpoly : OAI.InternalCatalan.realPoly (rowP P N r) =
      rowCommonFactor P N * OAI.InternalCatalan.realPoly (rowResidualP P N r) := by
    rw [rowP_common_factor hP hN hr]
    simp [OAI.InternalCatalan.realPoly, rowCommonFactor]
  rw [show (OAI.InternalCatalan.realPoly (rowP P N r)).eval (τ i) =
      (rowCommonFactor P N).eval (τ i) *
        (OAI.InternalCatalan.realPoly (rowResidualP P N r)).eval (τ i) by
        rw [hpoly, Polynomial.eval_mul]]
  calc
    _ = (OAI.InternalCatalan.realPoly (rowResidualP P N r)).eval (τ i) *
        ((rowCommonFactor P N).eval (τ i) * restrictedWeight P N k τ i) := by ring
    _ = _ := by rw [rowCommonFactor_mul_restrictedWeight_eq_keyhole P
      hg hτ k i hi]

/-- Exact rowwise rescaling of an atom-assignment determinant. It replaces the original nodal
weights by their keyhole-functional polynomials while changing the outside atom product from
original-row values to residual-row values. Thus assignment grouping can occur before taking
absolute values. -/
theorem atom_assignment_keyhole_rescaling {P : Parameters} (hP : Admissible P)
    (hg : P.g0 ≤ P.n0) {N : ℕ} (hN : 0 < N)
    {τ : Fin ((P.n0 - P.g0) * N) → ℝ} (hτ : Function.Injective τ)
    (hτneg : ∀ a, τ a < 0)
    (A : Matrix (Fin (P.n N)) (Fin (P.n N)) ℝ)
    (f : Fin (P.n N) → Option (Fin ((P.n0 - P.g0) * N))) :
    (∏ r, (f r).elim 1 (fun a =>
        (OAI.InternalCatalan.realPoly (rowP P N r.val)).eval (τ a))) *
        Matrix.det (Matrix.of (fun r k => (f r).elim (A r k)
          (fun a => restrictedWeight P N k.val τ a))) =
      (∏ r, (f r).elim 1 (fun a =>
        (OAI.InternalCatalan.realPoly (rowResidualP P N r.val)).eval (τ a))) *
        Matrix.det (Matrix.of (fun r k => (f r).elim (A r k) (fun a =>
          CatalanMeasure.GenD.Signed.Keyhole.keyholeFunctional
            (P.b N + k.val + P.q N)
            ((rowCommonFactor P N * quadBasis τ a) * (X - 1) ^ (P.q N))))) := by
  let Wmat : Matrix (Fin (P.n N)) (Fin (P.n N)) ℝ := Matrix.of fun r k =>
    (f r).elim (A r k) (fun a => restrictedWeight P N k.val τ a)
  let Qmat : Matrix (Fin (P.n N)) (Fin (P.n N)) ℝ := Matrix.of fun r k =>
    (f r).elim (A r k) (fun a =>
      CatalanMeasure.GenD.Signed.Keyhole.keyholeFunctional
        (P.b N + k.val + P.q N)
        ((rowCommonFactor P N * quadBasis τ a) * (X - 1) ^ (P.q N)))
  let Cmat : Matrix (Fin (P.n N)) (Fin (P.n N)) ℝ := Matrix.of fun r k =>
    (f r).elim (A r k) (fun a =>
      (OAI.InternalCatalan.realPoly (rowP P N r.val)).eval (τ a) *
        restrictedWeight P N k.val τ a)
  let du : Fin (P.n N) → ℝ := fun r =>
    (f r).elim 1 (fun a => (OAI.InternalCatalan.realPoly (rowP P N r.val)).eval (τ a))
  let dr : Fin (P.n N) → ℝ := fun r =>
    (f r).elim 1 (fun a =>
      (OAI.InternalCatalan.realPoly (rowResidualP P N r.val)).eval (τ a))
  have hCu : Cmat = Matrix.diagonal du * Wmat := by
    ext r k
    cases hf : f r <;> simp [Cmat, Wmat, du, hf, Matrix.diagonal_mul]
  have hCr : Cmat = Matrix.diagonal dr * Qmat := by
    ext r k
    cases hf : f r with
    | none => simp [Cmat, Qmat, dr, hf, Matrix.diagonal_mul]
    | some a =>
      rw [Matrix.diagonal_mul]
      simpa [Cmat, Matrix.of_apply, hf, dr, Qmat] using
        rowP_eval_mul_restrictedWeight_eq_keyhole hP hg hN r.isLt hτ k.val a (hτneg a)
  have hdetu : Cmat.det = (∏ r, du r) * Wmat.det := by
    rw [hCu, Matrix.det_mul, Matrix.det_diagonal]
  have hdetr : Cmat.det = (∏ r, dr r) * Qmat.det := by
    rw [hCr, Matrix.det_mul, Matrix.det_diagonal]
  have hdet := hdetu.symm.trans hdetr
  simpa [du, dr, Wmat, Qmat] using hdet

/-- For each fixed selected-row support, the original assignment expansion is exactly the
residual-row selected determinant with keyhole-functional atom columns. This bridges the
coefficient expansion to the joint contour determinant without taking assignmentwise norms. -/
theorem nodal_support_sum_eq_selected_keyhole_det {P : Parameters} (hP : Admissible P)
    (hg : P.g0 ≤ P.n0) {N : ℕ} (hN : 0 < N)
    {τ : Fin ((P.n0 - P.g0) * N) → ℝ} (hτ : Function.Injective τ)
    (hτneg : ∀ a, τ a < 0)
    (A : Matrix (Fin (P.n N)) (Fin (P.n N)) ℝ)
    (S : Finset (Fin (P.n N))) :
    ∑ f ∈ Finset.univ.filter (fun f : Fin (P.n N) → Option (Fin ((P.n0 - P.g0) * N)) =>
        atomSupport f = S),
      (∏ r, (f r).elim 1 (fun a =>
        (OAI.InternalCatalan.realPoly (rowP P N r.val)).eval (τ a))) *
        (Matrix.of fun r k => (f r).elim (A r k)
          (fun a => restrictedWeight P N k.val τ a)).det =
    (rowSelectedAtomMatrix A
      (fun r a => (OAI.InternalCatalan.realPoly (rowResidualP P N r.val)).eval (τ a))
      (fun a k => CatalanMeasure.GenD.Signed.Keyhole.keyholeFunctional
        (P.b N + k.val + P.q N)
        ((rowCommonFactor P N * quadBasis τ a) * (X - 1) ^ (P.q N))) S).det := by
  classical
  let U : Fin (P.n N) → Fin ((P.n0 - P.g0) * N) → ℝ := fun r a =>
    (OAI.InternalCatalan.realPoly (rowResidualP P N r.val)).eval (τ a)
  let W : Fin ((P.n0 - P.g0) * N) → Fin (P.n N) → ℝ := fun a k =>
    CatalanMeasure.GenD.Signed.Keyhole.keyholeFunctional
      (P.b N + k.val + P.q N)
      ((rowCommonFactor P N * quadBasis τ a) * (X - 1) ^ (P.q N))
  have hrescale (f : Fin (P.n N) → Option (Fin ((P.n0 - P.g0) * N))) :
      (∏ r, (f r).elim 1 (fun a =>
        (OAI.InternalCatalan.realPoly (rowP P N r.val)).eval (τ a))) *
        (Matrix.of fun r k => (f r).elim (A r k)
          (fun a => restrictedWeight P N k.val τ a)).det =
      (∏ r, (f r).elim 1 (fun a => U r a)) *
        (rowAtomMatrix A W f).det := by
    simpa [U, W, rowAtomMatrix] using
      atom_assignment_keyhole_rescaling hP hg hN hτ hτneg A f
  calc
    _ = ∑ f ∈ Finset.univ.filter (fun f : Fin (P.n N) → Option (Fin ((P.n0 - P.g0) * N)) =>
          atomSupport f = S),
        (∏ r, (f r).elim 1 (fun a => U r a)) * (rowAtomMatrix A W f).det := by
      apply Finset.sum_congr rfl
      intro f hf
      exact hrescale f
    _ = (rowSelectedAtomMatrix A U W S).det := by
      have hgroup := det_rowSelectedAtomMatrix_eq_sum_support A U W S
      rw [Finset.sum_filter]
      simpa [U, W] using hgroup.symm

/-- The degree-`m` coefficient of the original nodal perturbation is a sum of selected
keyhole determinants. This is the exact coefficient-level bridge: all assignments on each support
are rescaled and grouped before any contour estimate or absolute value is applied. -/
theorem nodal_coeff_eq_sum_selected_keyhole_dets {P : Parameters} (hP : Admissible P)
    (hg : P.g0 ≤ P.n0) {N : ℕ} (hN : 0 < N)
    {τ : Fin ((P.n0 - P.g0) * N) → ℝ} (hτ : Function.Injective τ)
    (hτneg : ∀ a, τ a < 0)
    (A : Matrix (Fin (P.n N)) (Fin (P.n N)) ℝ) (m : ℕ) :
    ((Matrix.of fun r k => C (A r k) + X * C (∑ a,
      (OAI.InternalCatalan.realPoly (rowP P N r.val)).eval (τ a) *
        restrictedWeight P N k.val τ a)).det).coeff m =
    ∑ S ∈ (Finset.univ : Finset (Fin (P.n N))).powerset,
      if S.card = m then
        (rowSelectedAtomMatrix A
          (fun r a => (OAI.InternalCatalan.realPoly (rowResidualP P N r.val)).eval (τ a))
          (fun a k => CatalanMeasure.GenD.Signed.Keyhole.keyholeFunctional
            (P.b N + k.val + P.q N)
            ((rowCommonFactor P N * quadBasis τ a) * (X - 1) ^ (P.q N))) S).det
      else 0 := by
  classical
  let U₀ : Fin (P.n N) → Fin ((P.n0 - P.g0) * N) → ℝ := fun r a =>
    (OAI.InternalCatalan.realPoly (rowP P N r.val)).eval (τ a)
  let W₀ : Fin ((P.n0 - P.g0) * N) → Fin (P.n N) → ℝ := fun a k =>
    restrictedWeight P N k.val τ a
  let U₁ : Fin (P.n N) → Fin ((P.n0 - P.g0) * N) → ℝ := fun r a =>
    (OAI.InternalCatalan.realPoly (rowResidualP P N r.val)).eval (τ a)
  let W₁ : Fin ((P.n0 - P.g0) * N) → Fin (P.n N) → ℝ := fun a k =>
    CatalanMeasure.GenD.Signed.Keyhole.keyholeFunctional
      (P.b N + k.val + P.q N)
      ((rowCommonFactor P N * quadBasis τ a) * (X - 1) ^ (P.q N))
  have hcoeff := coeff_det_add_atoms_poly_rows_order_eq_sum_support_det A U₀ W₀ m
  calc
    _ = ∑ S ∈ (Finset.univ : Finset (Fin (P.n N))).powerset,
        if S.card = m then (rowSelectedAtomMatrix A U₀ W₀ S).det else 0 := by
      simpa [U₀, W₀] using hcoeff
    _ = _ := by
      apply Finset.sum_congr rfl
      intro S hS
      by_cases hm : S.card = m
      · simp only [hm, ↓reduceIte]
        have hsource := det_rowSelectedAtomMatrix_eq_sum_support A U₀ W₀ S
        have hsource' : (rowSelectedAtomMatrix A U₀ W₀ S).det =
            ∑ f ∈ Finset.univ.filter (fun f : Fin (P.n N) →
              Option (Fin ((P.n0 - P.g0) * N)) => atomSupport f = S),
              (∏ r, (f r).elim 1 (fun a => U₀ r a)) * (rowAtomMatrix A W₀ f).det := by
          rw [Finset.sum_filter]
          exact hsource
        have htarget := nodal_support_sum_eq_selected_keyhole_det
          hP hg hN hτ hτneg A S
        calc
          (rowSelectedAtomMatrix A U₀ W₀ S).det = _ := hsource'
          _ = _ := by simpa [U₀, W₀, rowAtomMatrix] using htarget
          _ = (rowSelectedAtomMatrix A U₁ W₁ S).det := by rfl
      · simp [hm]

/-- The nodal coefficient is supported only on row supports of cardinality `m`.
This filtered form is convenient for applying a supportwise determinant estimate. -/
theorem nodal_coeff_eq_sum_selected_keyhole_dets_filter {P : Parameters} (hP : Admissible P)
    (hg : P.g0 ≤ P.n0) {N : ℕ} (hN : 0 < N)
    {τ : Fin ((P.n0 - P.g0) * N) → ℝ} (hτ : Function.Injective τ)
    (hτneg : ∀ a, τ a < 0)
    (A : Matrix (Fin (P.n N)) (Fin (P.n N)) ℝ) (m : ℕ) :
    ((Matrix.of fun r k => C (A r k) + X * C (∑ a,
      (OAI.InternalCatalan.realPoly (rowP P N r.val)).eval (τ a) *
        restrictedWeight P N k.val τ a)).det).coeff m =
    ∑ S ∈ ((Finset.univ : Finset (Fin (P.n N))).powerset.filter (fun S => S.card = m)),
      (rowSelectedAtomMatrix A
        (fun r a => (OAI.InternalCatalan.realPoly (rowResidualP P N r.val)).eval (τ a))
        (fun a k => CatalanMeasure.GenD.Signed.Keyhole.keyholeFunctional
          (P.b N + k.val + P.q N)
          ((rowCommonFactor P N * quadBasis τ a) * (X - 1) ^ (P.q N))) S).det := by
  rw [nodal_coeff_eq_sum_selected_keyhole_dets hP hg hN hτ hτneg A m,
    Finset.sum_filter]

/-- The polynomial-valued atom sum in a selected keyhole row is exactly the filtered
residual Catalan row. This identifies the row polynomial before taking any determinant or
absolute value, and exposes the full row polynomial available for the joint Vandermonde step. -/
theorem residual_row_keyhole_polynomial_eq {P : Parameters} (hP : Admissible P)
    {N J : ℕ} (hN : 0 < N) (hJ : P.n N - P.g N ≤ J)
    (τ : Fin J → ℝ) (hτ : Function.Injective τ) (r : ℕ) :
    (∑ a, Polynomial.C
      ((OAI.InternalCatalan.realPoly (rowResidualP P N r)).eval (τ a)) *
      ((rowCommonFactor P N * quadBasis τ a) * (X - 1) ^ (P.q N))) =
      (rowCommonFactor P N * OAI.InternalCatalan.realPoly (rowResidualP P N r)) *
        (X - 1) ^ (P.q N) := by
  have hinterp := rowResidual_interpolate hP hN hJ hτ r
  conv_rhs => rw [hinterp]
  rw [mul_sum, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro a ha
  ring

/-- The filtered residual row interpolation identity also holds after reduction modulo the
contour-node polynomial. Thus selected remainder coefficient rows remain grouped as mixtures of
the common remainder basis rows. -/
theorem residual_row_keyhole_remainder_eq_basis_sum {P : Parameters} (hP : Admissible P)
    {N J : ℕ} (hN : 0 < N) (hJ : P.n N - P.g N ≤ J)
    (τ : Fin J → ℝ) (hτ : Function.Injective τ) (r : ℕ)
    (z : Fin (P.n N) → ℂ) :
    let D : ℂ[X] := ∏ j : Fin (P.n N), (X - C (z j))
    let U : Fin J → ℂ := fun a =>
      (((OAI.InternalCatalan.realPoly (rowResidualP P N r)).eval (τ a) : ℝ) : ℂ)
    let W : Fin J → ℂ[X] := fun a =>
      (((rowCommonFactor P N * quadBasis τ a) * (X - 1) ^ (P.q N)).map
        (algebraMap ℝ ℂ))
    let Q : ℂ[X] :=
      (((rowCommonFactor P N * OAI.InternalCatalan.realPoly (rowResidualP P N r)) *
        (X - 1) ^ (P.q N)).map (algebraMap ℝ ℂ))
    Q %ₘ D = ∑ a, C (U a) * (W a %ₘ D) := by
  let D : ℂ[X] := ∏ j : Fin (P.n N), (X - C (z j))
  let U : Fin J → ℂ := fun a =>
    (((OAI.InternalCatalan.realPoly (rowResidualP P N r)).eval (τ a) : ℝ) : ℂ)
  let W : Fin J → ℂ[X] := fun a =>
    (((rowCommonFactor P N * quadBasis τ a) * (X - 1) ^ (P.q N)).map
      (algebraMap ℝ ℂ))
  let Q : ℂ[X] :=
    (((rowCommonFactor P N * OAI.InternalCatalan.realPoly (rowResidualP P N r)) *
      (X - 1) ^ (P.q N)).map (algebraMap ℝ ℂ))
  have hrow : (∑ a, C (U a) * W a) = Q := by
    have h := congrArg (Polynomial.map (algebraMap ℝ ℂ))
      (residual_row_keyhole_polynomial_eq hP hN hJ τ hτ r)
    simpa [U, W, Q, Polynomial.map_sum, Polynomial.map_mul, Polynomial.map_C] using h
  have hDmono : D.Monic := by
    dsimp [D]
    exact monic_prod_X_sub_C (fun j : Fin (P.n N) => z j) Finset.univ
  have hDdeg : D.natDegree = P.n N := by
    dsimp [D]
    rw [natDegree_finsetProd_X_sub_C_eq_card]
    simp
  have hDpos : 0 < degree D := by
    rw [degree_eq_natDegree hDmono.ne_zero, hDdeg]
    exact_mod_cast n_pos hP hN
  change Q %ₘ D = ∑ a, C (U a) * (W a %ₘ D)
  rw [← hrow]
  simpa [D] using modByMonic_sum_C_mul
    (s := Finset.univ) U W D hDmono hDpos

/-- Coefficientwise, the reduced residual row is the same mixture of reduced common-basis
rows. This is the exact row-level identity needed before forming the remainder determinant. -/
theorem residual_row_keyhole_remainder_coeff_eq_basis_sum {P : Parameters} (hP : Admissible P)
    {N J : ℕ} (hN : 0 < N) (hJ : P.n N - P.g N ≤ J)
    (τ : Fin J → ℝ) (hτ : Function.Injective τ) (r k : ℕ)
    (z : Fin (P.n N) → ℂ) :
    let D : ℂ[X] := ∏ j : Fin (P.n N), (X - C (z j))
    let U : Fin J → ℂ := fun a =>
      (((OAI.InternalCatalan.realPoly (rowResidualP P N r)).eval (τ a) : ℝ) : ℂ)
    let W : Fin J → ℂ[X] := fun a =>
      (((rowCommonFactor P N * quadBasis τ a) * (X - 1) ^ (P.q N)).map
        (algebraMap ℝ ℂ))
    let Q : ℂ[X] :=
      (((rowCommonFactor P N * OAI.InternalCatalan.realPoly (rowResidualP P N r)) *
        (X - 1) ^ (P.q N)).map (algebraMap ℝ ℂ))
    (Q %ₘ D).coeff k = ∑ a, U a * (W a %ₘ D).coeff k := by
  let D : ℂ[X] := ∏ j : Fin (P.n N), (X - C (z j))
  let U : Fin J → ℂ := fun a =>
    (((OAI.InternalCatalan.realPoly (rowResidualP P N r)).eval (τ a) : ℝ) : ℂ)
  let W : Fin J → ℂ[X] := fun a =>
    (((rowCommonFactor P N * quadBasis τ a) * (X - 1) ^ (P.q N)).map
      (algebraMap ℝ ℂ))
  let Q : ℂ[X] :=
    (((rowCommonFactor P N * OAI.InternalCatalan.realPoly (rowResidualP P N r)) *
      (X - 1) ^ (P.q N)).map (algebraMap ℝ ℂ))
  have h := congrArg (fun p : ℂ[X] => p.coeff k)
    (residual_row_keyhole_remainder_eq_basis_sum hP hN hJ τ hτ r z)
  simpa [D, U, W, Q, coeff_sum, coeff_C_mul] using h

/-- The exact remainder coefficient matrix in the selected-row Vandermonde factorization is
itself a row-selected atom matrix, with every atom column replaced by its contour-node
remainder. This identifies the missing bound with the existing grouped determinant interface. -/
theorem residual_selected_keyhole_remainder_coeff_matrix_eq_rowSelectedAtomMatrixRing
    {P : Parameters} (hP : Admissible P) {N J : ℕ} (hN : 0 < N)
    (hJ : P.n N - P.g N ≤ J) (τ : Fin J → ℝ) (hτ : Function.Injective τ)
    (A : Fin (P.n N) → ℂ[X]) (S : Finset (Fin (P.n N)))
    (z : Fin (P.n N) → ℂ) :
    let D : ℂ[X] := ∏ j : Fin (P.n N), (X - C (z j))
    let U : Fin (P.n N) → Fin J → ℂ := fun i a =>
      (((OAI.InternalCatalan.realPoly (rowResidualP P N i.val)).eval (τ a) : ℝ) : ℂ)
    let W : Fin J → ℂ[X] := fun a =>
      (((rowCommonFactor P N * quadBasis τ a) * (X - 1) ^ (P.q N)).map
        (algebraMap ℝ ℂ))
    rowSelectedAtomMatrixRing
      (Matrix.of fun i k => (A i %ₘ D).coeff k) U
      (fun a k => (W a %ₘ D).coeff k) S =
    Matrix.of fun (i k : Fin (P.n N)) =>
      ((if i ∈ S then
        (((rowCommonFactor P N * OAI.InternalCatalan.realPoly
          (rowResidualP P N i.val)) * (X - 1) ^ (P.q N)).map (algebraMap ℝ ℂ))
       else A i) %ₘ D).coeff k := by
  let D : ℂ[X] := ∏ j : Fin (P.n N), (X - C (z j))
  let U : Fin (P.n N) → Fin J → ℂ := fun i a =>
    (((OAI.InternalCatalan.realPoly (rowResidualP P N i.val)).eval (τ a) : ℝ) : ℂ)
  let W : Fin J → ℂ[X] := fun a =>
    (((rowCommonFactor P N * quadBasis τ a) * (X - 1) ^ (P.q N)).map
      (algebraMap ℝ ℂ))
  ext i k
  by_cases hi : i ∈ S
  · have hcoeff := residual_row_keyhole_remainder_coeff_eq_basis_sum
      hP hN hJ τ hτ i.val k z
    simpa [D, U, W, rowSelectedAtomMatrixRing, hi, coeff_C_mul] using hcoeff.symm
  · simp [D, rowSelectedAtomMatrixRing, hi]

/-- For every selected row support, the nodal keyhole polynomial rows factor into the
coefficient determinant and the contour-node Vandermonde. The atom polynomial combination is
replaced by the filtered residual Catalan row using exact Lagrange interpolation. -/
theorem residual_selected_keyhole_eval_det_eq_coeff_mul_vandermonde
    {P : Parameters} (hP : Admissible P) {N J : ℕ} (hN : 0 < N)
    (hJ : P.n N - P.g N ≤ J) (τ : Fin J → ℝ) (hτ : Function.Injective τ)
    (A : Fin (P.n N) → ℂ[X]) (S : Finset (Fin (P.n N))) (z : Fin (P.n N) → ℂ)
    (hdeg : ∀ i,
      (if i ∈ S then
        (((rowCommonFactor P N * OAI.InternalCatalan.realPoly
          (rowResidualP P N i.val)) * (X - 1) ^ (P.q N)).map (algebraMap ℝ ℂ))
       else A i).natDegree < P.n N) :
    (Matrix.of fun i j => if i ∈ S then
      ∑ a, (((OAI.InternalCatalan.realPoly (rowResidualP P N i.val)).eval (τ a) : ℝ) : ℂ) *
        (((((rowCommonFactor P N * quadBasis τ a) * (X - 1) ^ (P.q N)).map
          (algebraMap ℝ ℂ))).eval (z j))
      else (A i).eval (z j)).det =
      (Matrix.of fun (i k : Fin (P.n N)) =>
        (if i ∈ S then
          (((rowCommonFactor P N * OAI.InternalCatalan.realPoly
            (rowResidualP P N i.val)) * (X - 1) ^ (P.q N)).map (algebraMap ℝ ℂ))
        else A i).coeff k).det * (Matrix.vandermonde z).det := by
  let U : Fin (P.n N) → Fin J → ℂ := fun i a =>
    (((OAI.InternalCatalan.realPoly (rowResidualP P N i.val)).eval (τ a) : ℝ) : ℂ)
  let W : Fin J → ℂ[X] := fun a =>
    (((rowCommonFactor P N * quadBasis τ a) * (X - 1) ^ (P.q N)).map
      (algebraMap ℝ ℂ))
  let Q : Fin (P.n N) → ℂ[X] := fun i =>
    (((rowCommonFactor P N * OAI.InternalCatalan.realPoly
      (rowResidualP P N i.val)) * (X - 1) ^ (P.q N)).map (algebraMap ℝ ℂ))
  have hrow (i : Fin (P.n N)) :
      (∑ a, Polynomial.C (U i a) * W a) = Q i := by
    have h := congrArg (Polynomial.map (algebraMap ℝ ℂ))
      (residual_row_keyhole_polynomial_eq hP hN hJ τ hτ i.val)
    simpa [U, W, Q, Polynomial.map_sum, Polynomial.map_mul, Polynomial.map_C] using h
  have hdeg' : ∀ i,
      (if i ∈ S then ∑ a, Polynomial.C (U i a) * W a else A i).natDegree < P.n N := by
    intro i
    by_cases hi : i ∈ S
    · simpa [hi, hrow i, Q] using hdeg i
    · simpa [hi, Q] using hdeg i
  have hcoeff :
      (Matrix.of fun (i k : Fin (P.n N)) =>
        (if i ∈ S then ∑ a, Polynomial.C (U i a) * W a else A i).coeff k) =
      (Matrix.of fun (i k : Fin (P.n N)) =>
        (if i ∈ S then Q i else A i).coeff k) := by
    ext i k
    by_cases hi : i ∈ S
    · simp [hi, hrow i]
    · simp [hi]
  have hdet := det_eval_selected_poly_rows_eq_coeff_mul_vandermonde A U W S z hdeg'
  rw [hcoeff] at hdet
  simpa [U, W, Q, Polynomial.map_mul, Polynomial.map_pow,
    Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C] using hdet

/-- A coefficient-determinant bound for the explicit residual rows gives the corresponding
contour evaluation bound while retaining the entire Vandermonde factor. -/
theorem residual_selected_keyhole_eval_det_norm_le_of_coeff
    {P : Parameters} (hP : Admissible P) {N J : ℕ} (hN : 0 < N)
    (hJ : P.n N - P.g N ≤ J) (τ : Fin J → ℝ) (hτ : Function.Injective τ)
    (A : Fin (P.n N) → ℂ[X]) (S : Finset (Fin (P.n N))) (z : Fin (P.n N) → ℂ)
    (hdeg : ∀ i,
      (if i ∈ S then
        (((rowCommonFactor P N * OAI.InternalCatalan.realPoly
          (rowResidualP P N i.val)) * (X - 1) ^ (P.q N)).map (algebraMap ℝ ℂ))
       else A i).natDegree < P.n N)
    {B : ℝ}
    (hB : ‖(Matrix.of fun (i k : Fin (P.n N)) =>
      (if i ∈ S then
        (((rowCommonFactor P N * OAI.InternalCatalan.realPoly
          (rowResidualP P N i.val)) * (X - 1) ^ (P.q N)).map (algebraMap ℝ ℂ))
       else A i).coeff k).det‖ ≤ B) :
    ‖(Matrix.of fun i j => if i ∈ S then
      ∑ a, (((OAI.InternalCatalan.realPoly (rowResidualP P N i.val)).eval (τ a) : ℝ) : ℂ) *
        (((((rowCommonFactor P N * quadBasis τ a) * (X - 1) ^ (P.q N)).map
          (algebraMap ℝ ℂ))).eval (z j))
      else (A i).eval (z j)).det‖ ≤ B * ‖(Matrix.vandermonde z).det‖ := by
  rw [residual_selected_keyhole_eval_det_eq_coeff_mul_vandermonde
    hP hN hJ τ hτ A S z hdeg, norm_mul]
  exact mul_le_mul_of_nonneg_right hB (norm_nonneg _)

/-- The same selected-row identity without a degree hypothesis: reduce each selected residual
row modulo the contour-node polynomial before taking its coefficient determinant. This keeps
all actual high-degree rows and isolates the node-dependent quotient factor explicitly. -/
theorem residual_selected_keyhole_eval_det_eq_remainder_coeff_mul_vandermonde
    {P : Parameters} (hP : Admissible P) {N J : ℕ} (hN : 0 < N)
    (hJ : P.n N - P.g N ≤ J) (τ : Fin J → ℝ) (hτ : Function.Injective τ)
    (A : Fin (P.n N) → ℂ[X]) (S : Finset (Fin (P.n N))) (z : Fin (P.n N) → ℂ) :
    (Matrix.of fun i j => if i ∈ S then
      ∑ a, (((OAI.InternalCatalan.realPoly (rowResidualP P N i.val)).eval (τ a) : ℝ) : ℂ) *
        (((((rowCommonFactor P N * quadBasis τ a) * (X - 1) ^ (P.q N)).map
          (algebraMap ℝ ℂ))).eval (z j))
      else (A i).eval (z j)).det =
      (Matrix.of fun (i k : Fin (P.n N)) =>
        ((if i ∈ S then
          (((rowCommonFactor P N * OAI.InternalCatalan.realPoly
            (rowResidualP P N i.val)) * (X - 1) ^ (P.q N)).map (algebraMap ℝ ℂ))
        else A i) %ₘ ∏ j : Fin (P.n N), (X - C (z j))).coeff k).det *
        (Matrix.vandermonde z).det := by
  let U : Fin (P.n N) → Fin J → ℂ := fun i a =>
    (((OAI.InternalCatalan.realPoly (rowResidualP P N i.val)).eval (τ a) : ℝ) : ℂ)
  let W : Fin J → ℂ[X] := fun a =>
    (((rowCommonFactor P N * quadBasis τ a) * (X - 1) ^ (P.q N)).map
      (algebraMap ℝ ℂ))
  let Q : Fin (P.n N) → ℂ[X] := fun i =>
    (((rowCommonFactor P N * OAI.InternalCatalan.realPoly
      (rowResidualP P N i.val)) * (X - 1) ^ (P.q N)).map (algebraMap ℝ ℂ))
  have hrow (i : Fin (P.n N)) : (∑ a, Polynomial.C (U i a) * W a) = Q i := by
    have h := congrArg (Polynomial.map (algebraMap ℝ ℂ))
      (residual_row_keyhole_polynomial_eq hP hN hJ τ hτ i.val)
    simpa [U, W, Q, Polynomial.map_sum, Polynomial.map_mul, Polynomial.map_C] using h
  have heval : Matrix.of (fun i j => if i ∈ S then
      (∑ a, Polynomial.C (U i a) * W a).eval (z j) else (A i).eval (z j)) =
      Matrix.of (fun i j => (if i ∈ S then Q i else A i).eval (z j)) := by
    ext i j
    by_cases hi : i ∈ S
    · simp [hi, hrow i]
    · simp [hi]
  have hfactor := det_eval_poly_rows_eq_remainder_coeff_mul_vandermonde
    (n := P.n N) (n_pos hP hN)
    (fun i => if i ∈ S then Q i else A i) z
  rw [← heval] at hfactor
  simpa [U, W, Q, Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C] using hfactor

/-- A bound on the node-polynomial remainder coefficient determinant transfers directly to
an evaluation determinant bound, with the full contour-node Vandermonde still factored out. -/
theorem residual_selected_keyhole_eval_det_norm_le_of_remainder_coeff
    {P : Parameters} (hP : Admissible P) {N J : ℕ} (hN : 0 < N)
    (hJ : P.n N - P.g N ≤ J) (τ : Fin J → ℝ) (hτ : Function.Injective τ)
    (A : Fin (P.n N) → ℂ[X]) (S : Finset (Fin (P.n N))) (z : Fin (P.n N) → ℂ)
    {B : ℝ}
    (hB : ‖(Matrix.of fun (i k : Fin (P.n N)) =>
      ((if i ∈ S then
        (((rowCommonFactor P N * OAI.InternalCatalan.realPoly
          (rowResidualP P N i.val)) * (X - 1) ^ (P.q N)).map (algebraMap ℝ ℂ))
       else A i) %ₘ ∏ j : Fin (P.n N), (X - C (z j))).coeff k).det‖ ≤ B) :
    ‖(Matrix.of fun i j => if i ∈ S then
      ∑ a, (((OAI.InternalCatalan.realPoly (rowResidualP P N i.val)).eval (τ a) : ℝ) : ℂ) *
        (((((rowCommonFactor P N * quadBasis τ a) * (X - 1) ^ (P.q N)).map
          (algebraMap ℝ ℂ))).eval (z j))
      else (A i).eval (z j)).det‖ ≤ B * ‖(Matrix.vandermonde z).det‖ := by
  rw [residual_selected_keyhole_eval_det_eq_remainder_coeff_mul_vandermonde
    hP hN hJ τ hτ A S z, norm_mul]
  exact mul_le_mul_of_nonneg_right hB (norm_nonneg _)

/-- The residual-row combination of the atom Lagrange polynomials carries the full nodal
Vandermonde after multiplication by the common filter. This is the atom-only interpolation
factor needed when the grouped rows are evaluated on the Fourier contour grid. -/
theorem residual_atom_row_vandermonde {P : Parameters} {N J : ℕ}
    (τ : Fin J → ℝ) (hτ : Function.Injective τ) (z : Fin J → ℂ)
    (A : Matrix (Fin J) (Fin J) ℂ) :
    (Matrix.of fun i j =>
      (((rowCommonFactor P N * (X - 1) ^ (P.q N)).map (algebraMap ℝ ℂ)) *
        ∑ k, Polynomial.C (A i k) *
          (quadBasis τ k).map (algebraMap ℝ ℂ)).eval (z j)).det *
        (Matrix.vandermonde (fun i => (τ i : ℂ))).det =
      (∏ j, (((rowCommonFactor P N * (X - 1) ^ (P.q N)).map
        (algebraMap ℝ ℂ)).eval (z j))) * A.det *
        (Matrix.vandermonde z).det := by
  exact det_common_mul_row_combination_quadBasis_eval_mul_vandermonde
    τ z hτ ((rowCommonFactor P N * (X - 1) ^ (P.q N)).map
      (algebraMap ℝ ℂ)) A

/-- Specialization of `residual_atom_row_vandermonde` to the actual residual Catalan rows.
It exposes their nodal evaluation determinant as the only row-dependent factor. -/
theorem residual_catalan_rows_atom_vandermonde {P : Parameters} {N J : ℕ}
    (τ : Fin J → ℝ) (hτ : Function.Injective τ) (z : Fin J → ℂ) :
    (Matrix.of fun i j =>
      (((rowCommonFactor P N * (X - 1) ^ (P.q N)).map (algebraMap ℝ ℂ)) *
        ∑ k, Polynomial.C
          (((OAI.InternalCatalan.realPoly (rowResidualP P N i.val)).eval (τ k) : ℝ) : ℂ) *
          (quadBasis τ k).map (algebraMap ℝ ℂ)).eval (z j)).det *
        (Matrix.vandermonde (fun i => (τ i : ℂ))).det =
      (∏ j, (((rowCommonFactor P N * (X - 1) ^ (P.q N)).map
        (algebraMap ℝ ℂ)).eval (z j))) *
        (Matrix.of fun i k =>
          (((OAI.InternalCatalan.realPoly (rowResidualP P N i.val)).eval (τ k) : ℝ) : ℂ)).det *
        (Matrix.vandermonde z).det := by
  simpa [Matrix.of_apply] using residual_atom_row_vandermonde τ hτ z
    (Matrix.of fun i k =>
      (((OAI.InternalCatalan.realPoly (rowResidualP P N i.val)).eval (τ k) : ℝ) : ℂ))

theorem nodal_weight_joint_le_of_scaled_phi (P : Parameters) (hg : P.g0 ≤ P.n0)
    {N : ℕ} {τ : Fin ((P.n0 - P.g0) * N) → ℝ} (hτ : Function.Injective τ)
    (k : ℕ) (i : Fin ((P.n0 - P.g0) * N)) (g : ℂ → ℝ) {r B F : ℝ}
    (hr0 : 0 < r) (hr1 : r ≤ 1) (hB : 0 ≤ B) (hHQ : 0 < P.h N + P.q N)
    (hcard : ∀ z : ℂ, ‖z‖ ≤ 1 →
      ‖((quadBasis τ i).map (algebraMap ℝ ℂ)).eval z‖ ≤
        B * Real.exp ((((P.n0 - P.g0) * N : ℕ) : ℝ) * g z))
    (hcirc : ∀ z : ℂ, ‖z‖ = r → scaledNodalPhi P N k g z ≤ F)
    (hseg : ∀ x : ℝ, r ≤ |x| → |x| ≤ 1 → scaledNodalPhi P N k g (x : ℂ) ≤ F) :
    |(rowCommonFactor P N).eval (τ i)| * |restrictedWeight P N k τ i| ≤
      4 * (1 + ((P.b N + k + P.q N - P.A N : ℕ) : ℝ)) * (B * Real.exp F) := by
  exact (restrictedWeight_joint_le_functional P N k τ i).trans
    (nodal_functional_le_of_scaled_phi P hg hτ k i g hr0 hr1 hB hHQ hcard hcirc hseg)

def nodalPhi (P : Parameters) (g : ℂ → ℝ) (κ : ℝ) (z : ℂ) : ℝ :=
  (2 * (P.g0 : ℝ) - (P.n0 : ℝ) * κ) * Real.log ‖z‖ +
    ((P.h0 + P.q0 : ℕ) : ℝ) * Real.log ‖(1 : ℂ) - z‖ +
    ((P.n0 - P.g0 : ℕ) : ℝ) * g z

theorem scaledNodalPhi_eq (P : Parameters) (g : ℂ → ℝ) (hn0 : 0 < P.n0)
    {N : ℕ} (hN : 0 < N) (k : ℕ) (z : ℂ) :
    scaledNodalPhi P N k g z = (N : ℝ) * nodalPhi P g ((k : ℝ) / P.n N) z := by
  have hnR : (0 : ℝ) < P.n0 := by exact_mod_cast hn0
  have hNR : (0 : ℝ) < N := by exact_mod_cast hN
  unfold scaledNodalPhi nodalPhi Parameters.n Parameters.g Parameters.h Parameters.q
  push_cast
  field_simp
  <;> ring

/-- Exact hW producer for the accepted unscaled Phi contour inputs. -/
theorem nodal_hW_of_cardinal_and_phi (P : Parameters) (hg : P.g0 ≤ P.n0) (hn0 : 0 < P.n0)
    (τ : ∀ N : ℕ, Fin ((P.n0 - P.g0) * N) → ℝ) (g : ℂ → ℝ)
    {r C : ℝ} (hr0 : 0 < r) (hr1 : r ≤ 1) (hC : 0 ≤ C) (power : ℕ) (ω : ℝ → ℝ)
    (hdata : ∀ᶠ N : ℕ in Filter.atTop,
      Function.Injective (τ N) ∧ 0 < P.h N + P.q N ∧
      ∀ i z, ‖z‖ ≤ 1 → ‖((quadBasis (τ N) i).map (algebraMap ℝ ℂ)).eval z‖ ≤
        (C * (N : ℝ) ^ power) * Real.exp ((((P.n0 - P.g0) * N : ℕ) : ℝ) * g z))
    (hcirc : ∀ κ ∈ Set.Icc (0 : ℝ) 1, ∀ z : ℂ, ‖z‖ = r →
      nodalPhi P g κ z ≤ (P.n0 : ℝ) * ω κ)
    (hseg : ∀ κ ∈ Set.Icc (0 : ℝ) 1, ∀ x : ℝ, r ≤ |x| → |x| ≤ 1 →
      nodalPhi P g κ (x : ℂ) ≤ (P.n0 : ℝ) * ω κ) :
    ∃ C0 : ℝ, 0 ≤ C0 ∧ ∀ᶠ N : ℕ in Filter.atTop,
      ∀ k : ℕ, k < P.n N → ∀ i : Fin ((P.n0 - P.g0) * N),
        |(rowCommonFactor P N).eval (τ N i)| * |restrictedWeight P N k (τ N) i| ≤
          C0 * (N : ℝ) ^ (power + 1) *
            Real.exp ((P.n N : ℝ) * ω ((k : ℝ) / P.n N)) := by
  let D : ℕ := 1 + P.b0 + P.n0 + P.q0
  let C0 : ℝ := 4 * (D : ℝ) * C
  refine ⟨C0, by dsimp [C0]; positivity, ?_⟩
  filter_upwards [hdata, Filter.eventually_gt_atTop (0 : ℕ)] with N hdataN hN k hk i
  obtain ⟨hτ, hHQ, hcard⟩ := hdataN
  have hNR : (0 : ℝ) < N := by exact_mod_cast hN
  have hn : (0 : ℝ) < P.n N := by
    exact_mod_cast Nat.mul_pos hn0 hN
  have hκ : (k : ℝ) / P.n N ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨by positivity, (div_le_one hn).mpr (by exact_mod_cast hk.le)⟩
  have he : (N : ℝ) * ((P.n0 : ℝ) * ω ((k : ℝ) / P.n N)) =
      (P.n N : ℝ) * ω ((k : ℝ) / P.n N) := by
    simp only [Parameters.n, Nat.cast_mul]
    ring
  have hcircle : ∀ z : ℂ, ‖z‖ = r →
      scaledNodalPhi P N k g z ≤ (P.n N : ℝ) * ω ((k : ℝ) / P.n N) := by
    intro z hz
    rw [scaledNodalPhi_eq P g hn0 hN k z, ← he]
    exact mul_le_mul_of_nonneg_left (hcirc _ hκ z hz) hNR.le
  have hsegment : ∀ x : ℝ, r ≤ |x| → |x| ≤ 1 →
      scaledNodalPhi P N k g (x : ℂ) ≤ (P.n N : ℝ) * ω ((k : ℝ) / P.n N) := by
    intro x hx hx1
    rw [scaledNodalPhi_eq P g hn0 hN k (x : ℂ), ← he]
    exact mul_le_mul_of_nonneg_left (hseg _ hκ x hx hx1) hNR.le
  have hweight := nodal_weight_joint_le_of_scaled_phi P hg hτ k i g hr0 hr1
    (show 0 ≤ C * (N : ℝ) ^ power by positivity) hHQ (hcard i) hcircle hsegment
  have hcount : 1 + (P.b N + k + P.q N - P.A N) ≤ D * N := by
    have hsub := Nat.sub_le (P.b N + k + P.q N) (P.A N)
    dsimp [D]
    simp only [Nat.add_mul, Nat.one_mul]
    simp only [Parameters.b, Parameters.q, Parameters.n] at hk hsub ⊢
    omega
  have hcountR : 4 * (1 + ((P.b N + k + P.q N - P.A N : ℕ) : ℝ)) ≤
      4 * (D : ℝ) * N := by
    have ht : (1 : ℝ) + ((P.b N + k + P.q N - P.A N : ℕ) : ℝ) ≤ (D : ℝ) * N := by
      exact_mod_cast hcount
    nlinarith
  calc
    _ ≤ 4 * (1 + ((P.b N + k + P.q N - P.A N : ℕ) : ℝ)) *
        (C * (N : ℝ) ^ power * Real.exp ((P.n N : ℝ) * ω ((k : ℝ) / P.n N))) := hweight
    _ ≤ (4 * (D : ℝ) * N) *
        (C * (N : ℝ) ^ power * Real.exp ((P.n N : ℝ) * ω ((k : ℝ) / P.n N))) :=
      mul_le_mul_of_nonneg_right hcountR (by positivity)
    _ = _ := by rw [pow_succ]; dsimp [C0]; ring

end
end CatalanMeasure.GenD.Analytic
#print axioms CatalanMeasure.GenD.Analytic.scaledNodalPhi
#print axioms CatalanMeasure.GenD.Analytic.filtered_basis_norm_eq
#print axioms CatalanMeasure.GenD.Analytic.filtered_basis_le_scaled_phi
#print axioms CatalanMeasure.GenD.Analytic.filtered_basis_eval_one

#print axioms CatalanMeasure.GenD.Analytic.filtered_basis_le_scaled_phi_all

#print axioms CatalanMeasure.GenD.Analytic.nodal_functional_le_of_scaled_phi

#print axioms CatalanMeasure.GenD.Analytic.restrictedWeight_joint_le_functional

#print axioms CatalanMeasure.GenD.Analytic.nodal_weight_joint_le_of_scaled_phi

#print axioms CatalanMeasure.GenD.Analytic.nodalPhi

#print axioms CatalanMeasure.GenD.Analytic.scaledNodalPhi_eq

#print axioms CatalanMeasure.GenD.Analytic.nodal_hW_of_cardinal_and_phi
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
