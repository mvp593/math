/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import Mathlib.FieldTheory.KummerPolynomial
import Mathlib.NumberTheory.Real.Irrational
import Mathlib.Algebra.CharP.Algebra
import Mathlib.RingTheory.Trace.Basic

namespace Quartic
open Polynomial
noncomputable section

/-- The quadratic polynomial defining the source field `Q(√2)`. -/
def sourceQuadraticPolynomial : ℚ[X] := X ^ 2 - C (2 : ℚ)

theorem sourceQuadraticPolynomial_irreducible :
    Irreducible sourceQuadraticPolynomial := by
  rw [sourceQuadraticPolynomial]
  apply irreducible_X_pow_sub_C_of_prime Nat.prime_two
  intro b hb
  have hs : IsSquare (2 : ℚ) := ⟨b, by simpa [pow_two] using hb.symm⟩
  have hs' : IsSquare (2 : ℕ) := Rat.isSquare_natCast_iff.mp hs
  exact Nat.prime_two.not_isSquare hs'

instance sourceQuadraticPolynomial_fact : Fact (Irreducible sourceQuadraticPolynomial) :=
  ⟨sourceQuadraticPolynomial_irreducible⟩

/-- A concrete field model for `Q(√2)`. -/
abbrev SourceField := AdjoinRoot sourceQuadraticPolynomial

instance sourceFieldCharZero : CharZero SourceField :=
  charZero_of_injective_algebraMap
    (AdjoinRoot.of.injective_of_degree_ne_zero
      (degree_pos_of_irreducible sourceQuadraticPolynomial_irreducible).ne')

/-- The power basis of the quadratic source field. -/
noncomputable def sourceFieldPowerBasis : PowerBasis ℚ SourceField :=
  AdjoinRoot.powerBasis sourceQuadraticPolynomial_irreducible.ne_zero

theorem sourceFieldPowerBasis_dim : sourceFieldPowerBasis.dim = 2 := by
  simp [sourceFieldPowerBasis, sourceQuadraticPolynomial, AdjoinRoot.powerBasis]

instance sourceIsQuadraticExtension : Algebra.IsQuadraticExtension ℚ SourceField where
  finrank_eq_two' := by
    rw [sourceFieldPowerBasis.finrank, sourceFieldPowerBasis_dim]

/-- The distinguished square root of two in the source field. -/
noncomputable def sourceRho : SourceField := AdjoinRoot.root sourceQuadraticPolynomial

/-- Coordinates of elements of the quadratic field in the checked power basis. -/
noncomputable def sourceFieldCoordinates :
    SourceField ≃ₗ[ℚ] (Fin sourceFieldPowerBasis.dim →₀ ℚ) :=
  sourceFieldPowerBasis.basis.repr

theorem sourceFieldCoordinates_basis (i : Fin sourceFieldPowerBasis.dim) :
    sourceFieldCoordinates (sourceFieldPowerBasis.basis i) = Finsupp.single i 1 := by
  exact sourceFieldPowerBasis.basis.repr_self i

theorem sourceFieldPowerBasis_basis_zero :
    sourceFieldPowerBasis.basis ⟨0, by rw [sourceFieldPowerBasis_dim]; omega⟩ = 1 := by
  rw [sourceFieldPowerBasis.basis_eq_pow]
  simp [sourceFieldPowerBasis]

theorem sourceFieldPowerBasis_basis_one :
    sourceFieldPowerBasis.basis ⟨1, by rw [sourceFieldPowerBasis_dim]; omega⟩ = sourceRho := by
  rw [sourceFieldPowerBasis.basis_eq_pow]
  simp [sourceFieldPowerBasis, sourceRho]

theorem sourceFieldCoordinates_rat (a : ℚ) :
    sourceFieldCoordinates (algebraMap ℚ SourceField a) =
      Finsupp.single ⟨0, by rw [sourceFieldPowerBasis_dim]; omega⟩ a := by
  rw [show algebraMap ℚ SourceField a = a • (1 : SourceField) by simp]
  rw [← sourceFieldPowerBasis_basis_zero, map_smul, sourceFieldCoordinates_basis]
  simp

theorem sourceFieldCoordinates_rho :
    sourceFieldCoordinates sourceRho =
      Finsupp.single ⟨1, by rw [sourceFieldPowerBasis_dim]; omega⟩ 1 := by
  rw [← sourceFieldPowerBasis_basis_one]
  exact sourceFieldCoordinates_basis _

theorem sourceFieldCoordinates_chart (a b : ℚ) :
    sourceFieldCoordinates (a • (1 : SourceField) + b • sourceRho) =
      Finsupp.single ⟨0, by rw [sourceFieldPowerBasis_dim]; omega⟩ a +
        Finsupp.single ⟨1, by rw [sourceFieldPowerBasis_dim]; omega⟩ b := by
  simp only [map_add, map_smul, ← sourceFieldPowerBasis_basis_zero,
    ← sourceFieldPowerBasis_basis_one, sourceFieldCoordinates_basis]
  simp

/-- Nonvanishing of the quadratic chart element is equivalent to at least one
of its rational coordinates being nonzero. -/
theorem sourceField_chart_ne_zero_iff (a b : ℚ) :
    (algebraMap ℚ SourceField a + b • sourceRho ≠ 0) ↔ a ≠ 0 ∨ b ≠ 0 := by
  constructor
  · intro hx
    by_contra h
    have ha : a = 0 := by
      by_contra hne
      exact h (Or.inl hne)
    have hb : b = 0 := by
      by_contra hne
      exact h (Or.inr hne)
    rw [ha, hb] at hx
    simp at hx
  · intro hab hz
    have hc := congrArg sourceFieldCoordinates hz
    rw [show algebraMap ℚ SourceField a = a • (1 : SourceField) by simp,
      sourceFieldCoordinates_chart] at hc
    have h0 := congrArg (fun f : Fin sourceFieldPowerBasis.dim →₀ ℚ =>
      f ⟨0, by rw [sourceFieldPowerBasis_dim]; omega⟩) hc
    have h1 := congrArg (fun f : Fin sourceFieldPowerBasis.dim →₀ ℚ =>
      f ⟨1, by rw [sourceFieldPowerBasis_dim]; omega⟩) hc
    simp at h0 h1
    rcases hab with ha | hb
    · exact ha h0
    · exact hb h1

theorem sourceRho_sq : sourceRho ^ 2 = (2 : SourceField) := by
  have h := root_X_pow_sub_C_pow (n := 2) (a := (2 : ℚ))
  change AdjoinRoot.root (X ^ 2 - C (2 : ℚ)) ^ 2 =
    AdjoinRoot.of (X ^ 2 - C (2 : ℚ)) (2 : ℚ)
  exact h

/-- The field trace of the chosen quadratic generator is zero. -/
theorem sourceTrace_rho : Algebra.trace ℚ SourceField sourceRho = 0 := by
  have hgen : sourceFieldPowerBasis.gen = sourceRho := by
    have h := sourceFieldPowerBasis_basis_one
    simpa [sourceFieldPowerBasis.basis_eq_pow] using h
  rw [← hgen, PowerBasis.trace_gen_eq_nextCoeff_minpoly]
  have hmin : minpoly ℚ sourceRho = sourceQuadraticPolynomial := by
    change minpoly ℚ (AdjoinRoot.root sourceQuadraticPolynomial) = _
    calc
      _ = sourceQuadraticPolynomial * C sourceQuadraticPolynomial.leadingCoeff⁻¹ :=
        AdjoinRoot.minpoly_root (f := sourceQuadraticPolynomial)
          (show sourceQuadraticPolynomial ≠ 0 by
            intro hz
            have hdeg := congrArg Polynomial.natDegree hz
            simp [sourceQuadraticPolynomial] at hdeg)
      _ = sourceQuadraticPolynomial := by simp [sourceQuadraticPolynomial]
  rw [hgen, hmin]
  simp [sourceQuadraticPolynomial, Polynomial.nextCoeff]

/-- The trace on the quadratic field sends `a + b√2` to `2a`. -/
theorem sourceTrace_chart (a b : ℚ) :
    Algebra.trace ℚ SourceField (algebraMap ℚ SourceField a + b • sourceRho) = 2 * a := by
  rw [map_add, Algebra.trace_algebraMap, map_smul, sourceTrace_rho]
  rw [sourceFieldPowerBasis.finrank, sourceFieldPowerBasis_dim]
  norm_num

set_option maxHeartbeats 1000000

/-- Multiplication by the quadratic conjugate gives the rational norm. -/
theorem sourceField_chart_product (a b : ℚ) :
    (algebraMap ℚ SourceField a + b • sourceRho) *
      (algebraMap ℚ SourceField a - b • sourceRho) =
      algebraMap ℚ SourceField (a ^ 2 - 2 * b ^ 2) := by
  simp only [Algebra.smul_def]
  calc
    _ = (algebraMap ℚ SourceField a) ^ 2 -
        (algebraMap ℚ SourceField b) ^ 2 * sourceRho ^ 2 := by
          ring_nf
          exact congrArg (fun z => (algebraMap ℚ SourceField a) ^ 2 - z)
            (mul_comm ((algebraMap ℚ SourceField b) ^ 2) (sourceRho ^ 2))
    _ = algebraMap ℚ SourceField (a ^ 2 - 2 * b ^ 2) := by
      rw [sourceRho_sq]
      simp [map_sub, map_pow, map_mul]
      rw [mul_comm]

/-- The conjugate divided by the rational norm is the scalar multiple of the
conjugate chart used in the source system. -/
theorem sourceField_chart_conjugate_ratio (a b : ℚ)
    (hD : a ^ 2 - 2 * b ^ 2 ≠ 0) :
    algebraMap ℚ SourceField (a / (a ^ 2 - 2 * b ^ 2)) +
      (-b / (a ^ 2 - 2 * b ^ 2)) • sourceRho =
      algebraMap ℚ SourceField ((a ^ 2 - 2 * b ^ 2)⁻¹) *
        (algebraMap ℚ SourceField a - b • sourceRho) := by
  have ha : a / (a ^ 2 - 2 * b ^ 2) =
      (a ^ 2 - 2 * b ^ 2)⁻¹ * a := by field_simp [hD]
  have hb : -b / (a ^ 2 - 2 * b ^ 2) =
      (a ^ 2 - 2 * b ^ 2)⁻¹ * (-b) := by field_simp [hD]
  rw [ha, hb]
  simp only [map_mul, map_neg, Algebra.smul_def]
  ring_nf
  rfl

/-- The source's explicit conjugate-over-norm chart is the field inverse. -/
theorem sourceField_chart_inverse (a b : ℚ)
    (hD : a ^ 2 - 2 * b ^ 2 ≠ 0) :
    (algebraMap ℚ SourceField a + b • sourceRho)⁻¹ =
      algebraMap ℚ SourceField (a / (a ^ 2 - 2 * b ^ 2)) +
        (-b / (a ^ 2 - 2 * b ^ 2)) • sourceRho := by
  have hp := sourceField_chart_product a b
  rw [Algebra.smul_def] at hp
  have hx : (algebraMap ℚ SourceField (a / (a ^ 2 - 2 * b ^ 2)) +
      (-b / (a ^ 2 - 2 * b ^ 2)) • sourceRho) *
      (algebraMap ℚ SourceField a + b • sourceRho) = 1 := by
    rw [sourceField_chart_conjugate_ratio a b hD]
    simp only [Algebra.smul_def]
    rw [mul_assoc]
    calc
      algebraMap ℚ SourceField ((a ^ 2 - 2 * b ^ 2)⁻¹) *
          ((algebraMap ℚ SourceField a - algebraMap ℚ SourceField b * sourceRho) *
            (algebraMap ℚ SourceField a + algebraMap ℚ SourceField b * sourceRho)) =
          algebraMap ℚ SourceField ((a ^ 2 - 2 * b ^ 2)⁻¹) *
            ((algebraMap ℚ SourceField a + algebraMap ℚ SourceField b * sourceRho) *
              (algebraMap ℚ SourceField a - algebraMap ℚ SourceField b * sourceRho)) := by
        rw [mul_comm (algebraMap ℚ SourceField a - algebraMap ℚ SourceField b * sourceRho)
          (algebraMap ℚ SourceField a + algebraMap ℚ SourceField b * sourceRho)]
      _ = algebraMap ℚ SourceField ((a ^ 2 - 2 * b ^ 2)⁻¹) *
          algebraMap ℚ SourceField (a ^ 2 - 2 * b ^ 2) :=
            congrArg (fun z => algebraMap ℚ SourceField ((a ^ 2 - 2 * b ^ 2)⁻¹) * z) hp
      _ = 1 := by rw [← map_mul]; simp [hD]
  exact (eq_inv_of_mul_eq_one_left hx).symm

set_option maxHeartbeats 200000

/-- In this quadratic field, a nonzero element has nonzero algebra norm. -/
theorem sourceField_norm_ne_zero (x : SourceField) (hx : x ≠ 0) :
    Algebra.norm ℚ x ≠ 0 := by
  intro hn
  have hchar := Algebra.IsQuadraticExtension.sq_sub_trace_smul_add_norm_eq_zero ℚ x
  rw [hn, map_zero, add_zero] at hchar
  rw [Algebra.smul_def] at hchar
  change x ^ 2 - (algebraMap ℚ SourceField (Algebra.trace ℚ SourceField x)) * x = 0 at hchar
  have hf : x * (x - algebraMap ℚ SourceField (Algebra.trace ℚ SourceField x)) = 0 := by
    calc
      x * (x - algebraMap ℚ SourceField (Algebra.trace ℚ SourceField x)) =
          x ^ 2 - algebraMap ℚ SourceField (Algebra.trace ℚ SourceField x) * x := by ring
      _ = 0 := hchar
  rcases mul_eq_zero.mp hf with hx0 | heq
  · exact hx hx0
  · have heq' : x = algebraMap ℚ SourceField (Algebra.trace ℚ SourceField x) :=
      sub_eq_zero.mp heq
    have htEq := congrArg (Algebra.trace ℚ SourceField) heq'
    rw [Algebra.trace_algebraMap, sourceFieldPowerBasis.finrank,
      sourceFieldPowerBasis_dim] at htEq
    change Algebra.trace ℚ SourceField x = 2 * Algebra.trace ℚ SourceField x at htEq
    have ht0 : Algebra.trace ℚ SourceField x = 0 := by linarith
    rw [ht0] at heq'
    simp at heq'
    exact hx heq'

/-- The first cleared trace equation forces both scalar factors to be nonzero
whenever the quadratic-field element `w₀ + w₁√2` is nonzero. -/
theorem sourceTraceEquation_nonzero (w₀ w₁ τ : ℚ)
    (hW : w₀ ≠ 0 ∨ w₁ ≠ 0)
    (htrace : w₀ ^ 2 - 2 * w₀ * τ - 2 * w₁ ^ 2 = 0) :
    w₀ ≠ 0 ∧ τ ≠ 0 := by
  constructor
  · intro hw₀
    have hw₁ : w₁ = 0 := by rw [hw₀] at htrace; nlinarith
    rcases hW with h | h
    · exact (h hw₀).elim
    · exact (h hw₁).elim
  · intro hτ
    have hsq : w₀ ^ 2 = 2 * w₁ ^ 2 := by rw [hτ] at htrace; nlinarith
    have hw₁ : w₁ ≠ 0 := by
      intro hw₁
      have hw₀ : w₀ = 0 := by rw [hw₁] at hsq; nlinarith
      rcases hW with h | h
      · exact h hw₀
      · exact h hw₁
    have hnotSquare : ¬ IsSquare (2 : ℚ) := by
      intro hs
      have hsNat : IsSquare (2 : ℕ) := Rat.isSquare_natCast_iff.mp hs
      exact Nat.prime_two.not_isSquare hsNat
    apply hnotSquare
    refine ⟨w₀ / w₁, ?_⟩
    field_simp
    nlinarith [hsq]

/-- A nonzero quadratic chart vector has nonzero field norm. -/
theorem sourceQuadraticNorm_ne_zero (w₀ w₁ : ℚ)
    (hW : w₀ ≠ 0 ∨ w₁ ≠ 0) : w₀ ^ 2 - 2 * w₁ ^ 2 ≠ 0 := by
  intro hN
  have hnotSquare : ¬ IsSquare (2 : ℚ) := by
    intro hs
    exact Nat.prime_two.not_isSquare (Rat.isSquare_natCast_iff.mp hs)
  by_cases hw₁ : w₁ = 0
  · have hw₀ : w₀ = 0 := by rw [hw₁] at hN; nlinarith
    rcases hW with h | h
    · exact h hw₀
    · exact h hw₁
  · apply hnotSquare
    refine ⟨w₀ / w₁, ?_⟩
    field_simp
    nlinarith

/-- The rational identity encoded by the cleared trace equation: the scalar
`τ` is inverse to the quadratic trace `2w₀/(w₀²−2w₁²)`. -/
theorem sourceTraceEquation_inverseTrace (w₀ w₁ τ : ℚ)
    (hW : w₀ ≠ 0 ∨ w₁ ≠ 0)
    (htrace : w₀ ^ 2 - 2 * w₀ * τ - 2 * w₁ ^ 2 = 0) :
    τ * (2 * w₀) / (w₀ ^ 2 - 2 * w₁ ^ 2) = 1 := by
  have hnonzero := sourceTraceEquation_nonzero w₀ w₁ τ hW htrace
  have hden : w₀ ^ 2 - 2 * w₁ ^ 2 = 2 * w₀ * τ := by nlinarith
  rw [hden]
  field_simp [hnonzero.1, hnonzero.2]

/-- The cleared trace scalar is inverse to the Mathlib trace of the
explicit conjugate-over-norm element. -/
theorem sourceTraceEquation_actualTrace (w₀ w₁ τ : ℚ)
    (hW : w₀ ≠ 0 ∨ w₁ ≠ 0)
    (htrace : w₀ ^ 2 - 2 * w₀ * τ - 2 * w₁ ^ 2 = 0) :
    τ * Algebra.trace ℚ SourceField
      (algebraMap ℚ SourceField (w₀ / (w₀ ^ 2 - 2 * w₁ ^ 2)) +
        (-w₁ / (w₀ ^ 2 - 2 * w₁ ^ 2)) • sourceRho) = 1 := by
  rw [sourceTrace_chart]
  calc
    _ = τ * (2 * w₀) / (w₀ ^ 2 - 2 * w₁ ^ 2) := by ring
    _ = 1 := sourceTraceEquation_inverseTrace w₀ w₁ τ hW htrace

/-- Equivalent reciprocal-trace form of the source scalar relation. -/
theorem sourceTraceEquation_tau_eq_inv_actualTrace (w₀ w₁ τ : ℚ)
    (hW : w₀ ≠ 0 ∨ w₁ ≠ 0)
    (htrace : w₀ ^ 2 - 2 * w₀ * τ - 2 * w₁ ^ 2 = 0) :
    τ = (Algebra.trace ℚ SourceField
      (algebraMap ℚ SourceField (w₀ / (w₀ ^ 2 - 2 * w₁ ^ 2)) +
        (-w₁ / (w₀ ^ 2 - 2 * w₁ ^ 2)) • sourceRho))⁻¹ := by
  exact eq_inv_of_mul_eq_one_left
    (sourceTraceEquation_actualTrace w₀ w₁ τ hW htrace)

/-- The cleared source trace equation is the reciprocal of the trace of the
actual inverse of its quadratic chart element. -/
theorem sourceTraceEquation_tau_eq_inverseTrace (w₀ w₁ τ : ℚ)
    (hW : w₀ ≠ 0 ∨ w₁ ≠ 0)
    (htrace : w₀ ^ 2 - 2 * w₀ * τ - 2 * w₁ ^ 2 = 0) :
    τ = (Algebra.trace ℚ SourceField
      (algebraMap ℚ SourceField w₀ + w₁ • sourceRho)⁻¹)⁻¹ := by
  have hD := sourceQuadraticNorm_ne_zero w₀ w₁ hW
  have hactual := sourceTraceEquation_actualTrace w₀ w₁ τ hW htrace
  rw [← sourceField_chart_inverse w₀ w₁ hD] at hactual
  exact eq_inv_of_mul_eq_one_left hactual

/-- In a quadratic field, the trace of an inverse is trace divided by norm. -/
theorem sourceField_trace_inv_formula (x : SourceField) (hx : x ≠ 0) :
    Algebra.trace ℚ SourceField x⁻¹ =
      Algebra.trace ℚ SourceField x / Algebra.norm ℚ x := by
  have hN := sourceField_norm_ne_zero x hx
  have hchar := Algebra.IsQuadraticExtension.sq_sub_trace_smul_add_norm_eq_zero ℚ x
  rw [Algebra.smul_def] at hchar
  have hrel : x - algebraMap ℚ SourceField (Algebra.trace ℚ SourceField x) +
      algebraMap ℚ SourceField (Algebra.norm ℚ x) * x⁻¹ = 0 := by
    calc
      x - algebraMap ℚ SourceField (Algebra.trace ℚ SourceField x) +
          algebraMap ℚ SourceField (Algebra.norm ℚ x) * x⁻¹ =
        (x ^ 2 - algebraMap ℚ SourceField (Algebra.trace ℚ SourceField x) * x +
          algebraMap ℚ SourceField (Algebra.norm ℚ x)) * x⁻¹ := by
            simp only [pow_two, sub_mul, add_mul]
            rw [show x * x * x⁻¹ = x by rw [mul_assoc, mul_inv_cancel₀ hx, mul_one]]
            rw [show (algebraMap ℚ SourceField (Algebra.trace ℚ SourceField x) * x) * x⁻¹ =
              algebraMap ℚ SourceField (Algebra.trace ℚ SourceField x) by
                rw [mul_assoc, mul_inv_cancel₀ hx, mul_one]]
      _ = 0 := by
        have hh := congrArg (fun y : SourceField => y * x⁻¹) hchar
        simpa using hh
  have hmulTrace : Algebra.trace ℚ SourceField
      (algebraMap ℚ SourceField (Algebra.norm ℚ x) * x⁻¹) =
      Algebra.norm ℚ x * Algebra.trace ℚ SourceField x⁻¹ := by
    rw [← Algebra.smul_def, map_smul]
    rfl
  have ht := congrArg (Algebra.trace ℚ SourceField) hrel
  rw [map_add, map_sub, Algebra.trace_algebraMap, sourceFieldPowerBasis.finrank,
    sourceFieldPowerBasis_dim, hmulTrace] at ht
  simp only [map_zero] at ht
  change Algebra.trace ℚ SourceField x - 2 * Algebra.trace ℚ SourceField x +
    Algebra.norm ℚ x * Algebra.trace ℚ SourceField x⁻¹ = 0 at ht
  apply (eq_div_iff hN).2
  nlinarith [ht]

/-- The algebra norm of a chart `a+bρ` agrees with the familiar quadratic
expression whenever its rational coordinate `a` is nonzero. -/
theorem sourceField_norm_chart_of_left_nonzero (a b : ℚ) (ha : a ≠ 0) :
    Algebra.norm ℚ (algebraMap ℚ SourceField a + b • sourceRho) = a ^ 2 - 2 * b ^ 2 := by
  have hx : algebraMap ℚ SourceField a + b • sourceRho ≠ 0 := by
    intro hz
    have ht := congrArg (Algebra.trace ℚ SourceField) hz
    rw [sourceTrace_chart, map_zero] at ht
    have h2 : (2 : ℚ) * a = 0 := by simpa using ht
    rcases mul_eq_zero.mp h2 with htwo | ha0
    · norm_num at htwo
    · exact ha ha0
  have hD := sourceQuadraticNorm_ne_zero a b (Or.inl ha)
  have htraceInv : Algebra.trace ℚ SourceField
      (algebraMap ℚ SourceField a + b • sourceRho)⁻¹ =
      2 * a / (a ^ 2 - 2 * b ^ 2) := by
    rw [sourceField_chart_inverse a b hD]
    calc
      _ = 2 * (a / (a ^ 2 - 2 * b ^ 2)) :=
        sourceTrace_chart (a / (a ^ 2 - 2 * b ^ 2))
          (-b / (a ^ 2 - 2 * b ^ 2))
      _ = 2 * a / (a ^ 2 - 2 * b ^ 2) := by ring
  have htraceNorm := sourceField_trace_inv_formula
    (algebraMap ℚ SourceField a + b • sourceRho) hx
  rw [sourceTrace_chart a b] at htraceNorm
  have heq : 2 * a / (a ^ 2 - 2 * b ^ 2) =
      2 * a / Algebra.norm ℚ (algebraMap ℚ SourceField a + b • sourceRho) := by
    rw [← htraceInv, htraceNorm]
  have hN := sourceField_norm_ne_zero
    (algebraMap ℚ SourceField a + b • sourceRho) hx
  field_simp [hD, hN] at heq
  exact heq

/-- The source trace equation expresses its scalar as the quadratic norm
of the chart element divided by its field trace. -/
theorem sourceTraceEquation_tau_eq_norm_div_trace (w₀ w₁ τ : ℚ)
    (hW : w₀ ≠ 0 ∨ w₁ ≠ 0)
    (htrace : w₀ ^ 2 - 2 * w₀ * τ - 2 * w₁ ^ 2 = 0) :
    τ = Algebra.norm ℚ (algebraMap ℚ SourceField w₀ + w₁ • sourceRho) /
      Algebra.trace ℚ SourceField (algebraMap ℚ SourceField w₀ + w₁ • sourceRho) := by
  have hn := sourceTraceEquation_nonzero w₀ w₁ τ hW htrace
  have hden : w₀ ^ 2 - 2 * w₁ ^ 2 = 2 * w₀ * τ := by nlinarith
  rw [sourceField_norm_chart_of_left_nonzero w₀ w₁ hn.1,
    sourceTrace_chart w₀ w₁, hden]
  field_simp [hn.1]

/-- The source trace/norm expression under the paper's intrinsic
nonzero-chart-element assumption. -/
theorem sourceTraceEquation_tau_eq_norm_div_trace_of_nonzero (w₀ w₁ τ : ℚ)
    (hW : algebraMap ℚ SourceField w₀ + w₁ • sourceRho ≠ 0)
    (htrace : w₀ ^ 2 - 2 * w₀ * τ - 2 * w₁ ^ 2 = 0) :
    τ = Algebra.norm ℚ (algebraMap ℚ SourceField w₀ + w₁ • sourceRho) /
      Algebra.trace ℚ SourceField (algebraMap ℚ SourceField w₀ + w₁ • sourceRho) := by
  apply sourceTraceEquation_tau_eq_norm_div_trace w₀ w₁ τ
    (sourceField_chart_ne_zero_iff w₀ w₁ |>.mp hW) htrace

/-- Substituting the trace equation into the second cleared source equation
replaces the scalar by the intrinsic norm-to-trace quotient of `W`. -/
theorem sourceTraceSystem_second_eq_norm_trace (w₀ w₁ τ q b γ : ℚ)
    (hW : algebraMap ℚ SourceField w₀ + w₁ • sourceRho ≠ 0)
    (htrace : w₀ ^ 2 - 2 * w₀ * τ - 2 * w₁ ^ 2 = 0)
    (hsecond : (1 + q) * b = γ ^ 2 * τ ^ 2) :
    (1 + q) * b = γ ^ 2 *
      (Algebra.norm ℚ (algebraMap ℚ SourceField w₀ + w₁ • sourceRho) /
        Algebra.trace ℚ SourceField (algebraMap ℚ SourceField w₀ + w₁ • sourceRho)) ^ 2 := by
  rw [sourceTraceEquation_tau_eq_norm_div_trace_of_nonzero
    w₀ w₁ τ hW htrace] at hsecond
  exact hsecond

/-- The second cleared equation in the paper is equivalently expressed using
`Tr(W⁻¹)` without divisions by the potentially vanishing coefficient `1+q`. -/
theorem sourceTraceSystem_second_eq_invTraceSq (w₀ w₁ τ q b γ : ℚ)
    (hW : algebraMap ℚ SourceField w₀ + w₁ • sourceRho ≠ 0)
    (htrace : w₀ ^ 2 - 2 * w₀ * τ - 2 * w₁ ^ 2 = 0)
    (hsecond : (1 + q) * b = γ ^ 2 * τ ^ 2) :
    (1 + q) * b *
      (Algebra.trace ℚ SourceField
        (algebraMap ℚ SourceField w₀ + w₁ • sourceRho)⁻¹) ^ 2 = γ ^ 2 := by
  have hnonzero := sourceField_chart_ne_zero_iff w₀ w₁ |>.mp hW
  have hτ0 := (sourceTraceEquation_nonzero w₀ w₁ τ hnonzero htrace).2
  have hτ := sourceTraceEquation_tau_eq_inverseTrace w₀ w₁ τ hnonzero htrace
  have hT : Algebra.trace ℚ SourceField
      (algebraMap ℚ SourceField w₀ + w₁ • sourceRho)⁻¹ ≠ 0 := by
    intro hT
    apply hτ0
    rw [hτ, hT]
    simp
  have hprod : τ * Algebra.trace ℚ SourceField
      (algebraMap ℚ SourceField w₀ + w₁ • sourceRho)⁻¹ = 1 := by
    rw [hτ]
    exact inv_mul_cancel₀ hT
  calc
    (1 + q) * b *
        (Algebra.trace ℚ SourceField
          (algebraMap ℚ SourceField w₀ + w₁ • sourceRho)⁻¹) ^ 2 =
        γ ^ 2 * τ ^ 2 *
          (Algebra.trace ℚ SourceField
            (algebraMap ℚ SourceField w₀ + w₁ • sourceRho)⁻¹) ^ 2 := by
              rw [hsecond]
    _ = γ ^ 2 * (τ * Algebra.trace ℚ SourceField
        (algebraMap ℚ SourceField w₀ + w₁ • sourceRho)⁻¹) ^ 2 := by ring
    _ = γ ^ 2 := by rw [hprod]; ring

theorem sourceRho_ne_zero : sourceRho ≠ 0 := by
  intro h
  have h2 := sourceRho_sq
  rw [h] at h2
  norm_num at h2

end
end Quartic
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
