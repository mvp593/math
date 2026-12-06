/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import Quartic.SourcePadic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp

/-!
# Prepared-pole realization: the second conic, square classes, and chart data

The prepared realization premise of the source
(`Quartic.sourcePolePreparedRealizationPremise`) asks, for a pole input
`0 < b < 17` with square reduced denominator and prescribed square classes and
valuation depths at `2, 3, 17`, for rationals `e p₀ q s` satisfying the two
zero-preparation equations

* `p₀ ^ 2 = B * (1 - e) * (1 + 3 * e)`, where `B = 17 * b`,
  and
* `B * q ^ 2 = (s ^ 2 - B * h₀) * (s ^ 2 + 3 * B * h₀)`,
  where `h₀ = e * (B - b ^ 2)`.

The first of these is a conic in `(e, p₀)` and is parametrized in
`Quartic/SourcePadic.lean`. The present file parametrizes the *second*
equation, which is a conic in `(s, q)` for fixed value of `d = B * h₀`, and
combines the two parametrizations into a square-class criterion:

* `sourcePreparation_secondConic_iff_param`: `∃ s q, B q² = (s²-d)(s²+3d)` iff
  either `d` is a rational square (the degenerate point `q = 0`), or there is
  `lam` with `lam² ≠ B` and `d * (lam²+3B) * (lam²-B)` a rational square. The second
  alternative says that the quadratic form `x ↦ (x - B)(x + 3B)` takes a square
  value `d` times a square at `x = lam²`.
* `sourcePolePreparedRealization_iff_square_class`: prepared coordinates exist
  iff `17 * b` is a rational square, or there is a nondegenerate preparation
  parameter `e ≠ 0` satisfying the first conic equation together with one of the
  two square-class alternatives for `d = B (B - b²) e`.
* `sourcePreparedRealizationResidual`: the same statement cut down to the exact
  hypothesis set of the source premise, and
  `sourcePolePreparedRealizationPremise_iff_residual`: the premise is equivalent
  to this residual (the `17 * b`-square branch is excluded by the local square
  class hypothesis at `17`, `sourceSeventeenMul_not_isSquare`).
* `sourcePreparedChartSquare_iff_lambda_branch`: on the `lam`-branch, the residual
  is equivalent to the existence of chart parameters `τ, lam` making
  `sourcePreparedChartValue b τ lam` a rational square, where
  `sourcePreparedChartValue b τ lam =
    B (B - b²) (τ² - B) (τ² + 3B) (lam² - B) (lam² + 3B)`.
* `sourcePreparedCoordinates_of_chart_square` and
  `sourcePolePreparedRealizationPremise_of_chart_realization`: such chart data
  is *sufficient* for prepared coordinates and for the source premise.
* `sourceZeroPreparationEquations_of_seventeen_sub_square`: the exceptional
  preparation parameter `e = 1` gives the explicit solution `p₀ = q = 0`,
  `s² = B (B - b²) = (b w)²` whenever `17 * (17 - b) = w²`, so the square
  condition on `b` alone yields prepared coordinates; accordingly
  `sourcePolePreparedRealizationPremise_of_seventeen_sub_square` derives the
  source premise from that condition on the admissible inputs. In particular
  prepared coordinates exist unconditionally at `b = (204/53)²`
  (`sourceZeroPreparationEquations_at_204_over_53_sq`).

Accordingly the entire arithmetic content of prepared realization is isolated
as a simultaneous square-class condition for the quadratic form
`x ↦ x² + 2 B x - 3 B²` at the two rational arguments `τ²` and `lam²`. Nothing in
this file asserts that this condition holds: it is the residual content of the
premise, and is recorded in explicit form so that it can be attacked (or
circumvented) independently.
-/

namespace Quartic

local instance : Fact (Nat.Prime 2) := ⟨by decide⟩

local instance : Fact (Nat.Prime 3) := ⟨by decide⟩

local instance : Fact (Nat.Prime 17) := ⟨by decide⟩

/-- The prepared zero-preparation equations, unfolded to their two quadratic
constraints. This is the shape in which the equations are used below. -/
theorem sourceZeroPreparationEquations_iff_raw (b e p₀ q s : ℚ) :
    sourceZeroPreparationEquations b e p₀ q s ↔
      p₀ ^ 2 = 17 * b * (1 - e) * (1 + 3 * e) ∧
        17 * b * q ^ 2 =
          (s ^ 2 - 17 * b * (e * (17 * b - b ^ 2))) *
            (s ^ 2 + 3 * (17 * b) * (e * (17 * b - b ^ 2))) := by
  dsimp [sourceZeroPreparationEquations]
  exact Iff.rfl

/-! ### Parametrizing the second preparation equation -/

/-- The second zero-preparation equation `B q² = (s² - d)(s² + 3d)` is a conic
in `(s, q)`. Its rational parametrization: either the degenerate point `q = 0`
with `d` a rational square, or the conic point with parameter `lam`: for
`d ≠ 0` the alternatives are exhaustive and each yields a solution.

The parameter `lam` is the slope of the line through the point at infinity, i.e.
`lam = (s² + 3d)/q`; it satisfies `lam² ≠ B` and
`d (lam² + 3B)(lam² - B)` is a rational square. -/
theorem sourcePreparation_secondConic_iff_param
    (B d : ℚ) (hB : B ≠ 0) (hd : d ≠ 0) :
    (∃ s q : ℚ, B * q ^ 2 = (s ^ 2 - d) * (s ^ 2 + 3 * d)) ↔
      IsSquare d ∨
        ∃ lam : ℚ, lam ^ 2 ≠ B ∧ IsSquare (d * (lam ^ 2 + 3 * B) * (lam ^ 2 - B)) := by
  constructor
  · rintro ⟨s, q, hq⟩
    by_cases hq0 : q = 0
    · have hprod : (s ^ 2 - d) * (s ^ 2 + 3 * d) = 0 := by
        rw [← hq, hq0]
        ring
      rcases mul_eq_zero.mp hprod with h | h
      · exact Or.inl ⟨s, by nlinarith [h]⟩
      · refine Or.inr ⟨0, by simpa using hB.symm, ⟨s * B, ?_⟩⟩
        linear_combination (-(B ^ 2)) * h
    · set lam : ℚ := (s ^ 2 + 3 * d) / q with hlam
      have hlamq : lam * q = s ^ 2 + 3 * d := by
        rw [hlam]
        field_simp
      have hkey : q * (lam ^ 2 - B) = 4 * d * lam := by
        have e1 : (lam * q) ^ 2 = (s ^ 2 + 3 * d) ^ 2 := by rw [hlamq]
        have e3 : 4 * d * (lam * q) = 4 * d * (s ^ 2 + 3 * d) := by rw [hlamq]
        have h1 : q ^ 2 * (lam ^ 2 - B) = 4 * d * (lam * q) := by nlinarith [e1, hq, e3]
        have h2 : q * (q * (lam ^ 2 - B)) = q * (4 * d * lam) := by
          linear_combination h1
        exact mul_left_cancel₀ hq0 h2
      have hlam0 : lam ≠ 0 := by
        intro h0
        rw [h0] at hkey
        have hz : q * (-B) = 0 := by simpa using hkey
        rcases mul_eq_zero.mp hz with h' | h'
        · exact hq0 h'
        · exact hB (by linarith)
      have hlamB : lam ^ 2 ≠ B := by
        intro hB2
        have hz : 4 * d * lam = 0 := by
          rw [hB2, sub_self, mul_zero] at hkey
          exact hkey.symm
        rcases mul_eq_zero.mp hz with h' | h'
        · exact hd (by linarith)
        · exact hlam0 h'
      have e5 : (s ^ 2 + 3 * d) * (lam ^ 2 - B) = 4 * d * lam ^ 2 := by
        calc (s ^ 2 + 3 * d) * (lam ^ 2 - B) = lam * q * (lam ^ 2 - B) := by rw [hlamq]
          _ = lam * (q * (lam ^ 2 - B)) := by ring
          _ = lam * (4 * d * lam) := by rw [hkey]
          _ = 4 * d * lam ^ 2 := by ring
      have hs2 : s ^ 2 * (lam ^ 2 - B) = d * (lam ^ 2 + 3 * B) := by linarith [e5]
      refine Or.inr ⟨lam, hlamB, ⟨s * (lam ^ 2 - B), ?_⟩⟩
      linear_combination -((lam ^ 2 - B)) * hs2
  · rintro (⟨w, hw⟩ | ⟨lam, hlamB, w, hw⟩)
    · exact ⟨w, 0, by rw [hw]; ring⟩
    · have hD : lam ^ 2 - B ≠ 0 := sub_ne_zero.mpr hlamB
      refine ⟨w / (lam ^ 2 - B), 4 * d * lam / (lam ^ 2 - B), ?_⟩
      have hs : (w / (lam ^ 2 - B)) ^ 2 = d * (lam ^ 2 + 3 * B) / (lam ^ 2 - B) := by
        field_simp
        nlinarith [hw]
      have h1 : (w / (lam ^ 2 - B)) ^ 2 - d = 4 * d * B / (lam ^ 2 - B) := by
        rw [hs]
        field_simp
        ring
      have h2 : (w / (lam ^ 2 - B)) ^ 2 + 3 * d = 4 * d * lam ^ 2 / (lam ^ 2 - B) := by
        rw [hs]
        field_simp
        ring
      rw [h1, h2]
      field_simp

/-! ### The prepared equations as a square-class condition -/

/-- **Square-class form of prepared realization.** Rational prepared
coordinates exist exactly when either `17 * b` is a rational square, or there
is a nondegenerate preparation parameter `e ≠ 0` solving the first conic
equation together with one of the two second-equation square-class
alternatives of `sourcePreparation_secondConic_iff_param`. -/
theorem sourcePolePreparedRealization_iff_square_class
    (b : ℚ) (hb : b ≠ 0) (hb17 : b ≠ 17) :
    (∃ e p₀ q s : ℚ, sourceZeroPreparationEquations b e p₀ q s) ↔
      IsSquare (17 * b) ∨
        ∃ e p₀ : ℚ, e ≠ 0 ∧
          p₀ ^ 2 = 17 * b * (1 - e) * (1 + 3 * e) ∧
            (IsSquare (17 * b * (17 * b - b ^ 2) * e) ∨
              ∃ lam : ℚ, lam ^ 2 ≠ 17 * b ∧
                IsSquare (17 * b * (17 * b - b ^ 2) * e *
                  (lam ^ 2 + 3 * (17 * b)) * (lam ^ 2 - 17 * b))) := by
  have hB : 17 * b ≠ 0 := mul_ne_zero (by norm_num) hb
  have hβ : 17 * b - b ^ 2 ≠ 0 := by
    have h : (17 : ℚ) * b - b ^ 2 = b * (17 - b) := by ring
    rw [h]
    exact mul_ne_zero hb (sub_ne_zero.mpr hb17.symm)
  constructor
  · rintro ⟨e, p₀, q, s, hprep⟩
    by_cases he : e = 0
    · exact Or.inl (sourceZeroPreparation_isSquare_of_e_zero b e p₀ q s he hprep)
    · have hraw := (sourceZeroPreparationEquations_iff_raw b e p₀ q s).mp hprep
      have hd : 17 * b * (17 * b - b ^ 2) * e ≠ 0 :=
        mul_ne_zero (mul_ne_zero hB hβ) he
      have hconic :
          ∃ s q : ℚ, 17 * b * q ^ 2 =
            (s ^ 2 - 17 * b * (17 * b - b ^ 2) * e) *
              (s ^ 2 + 3 * (17 * b * (17 * b - b ^ 2) * e)) := by
        refine ⟨s, q, ?_⟩
        rw [hraw.2]
        ring
      exact Or.inr ⟨e, p₀, he, hraw.1,
        (sourcePreparation_secondConic_iff_param (17 * b)
          (17 * b * (17 * b - b ^ 2) * e) hB hd).mp hconic⟩
  · rintro (hsq | ⟨e, p₀, he, hconic, hbranch⟩)
    · exact sourceZeroPreparation_of_isSquare b hsq
    · have hd : 17 * b * (17 * b - b ^ 2) * e ≠ 0 :=
        mul_ne_zero (mul_ne_zero hB hβ) he
      obtain ⟨s, q, hq⟩ :=
        (sourcePreparation_secondConic_iff_param (17 * b)
          (17 * b * (17 * b - b ^ 2) * e) hB hd).mpr hbranch
      exact ⟨e, p₀, q, s,
        (sourceZeroPreparationEquations_iff_raw b e p₀ q s).mpr
          ⟨hconic, by rw [hq]; ring⟩⟩

/-! ### The residual content of the source premise -/

/-- The residual arithmetic content of prepared realization, stated on exactly
the hypothesis set of `sourcePolePreparedRealizationPremise`: for each
admissible pole input one must exhibit a nondegenerate preparation parameter
solving the first conic equation together with one of the two second-equation
square-class alternatives. -/
def sourcePreparedRealizationResidual : Prop :=
  ∀ b : ℚ, 0 < b → b < 17 → (∃ k : ℕ, b.den = k ^ 2) →
    IsSquare (algebraMap ℚ ℚ_[2] b) → IsSquare (algebraMap ℚ ℚ_[3] b) →
    IsSquare (algebraMap ℚ ℚ_[17] b) →
    3 ≤ padicValRat 2 b → 1 ≤ padicValRat 3 b → 2 ≤ padicValRat 17 b →
    ∃ e p₀ : ℚ, e ≠ 0 ∧ p₀ ^ 2 = 17 * b * (1 - e) * (1 + 3 * e) ∧
      (IsSquare (17 * b * (17 * b - b ^ 2) * e) ∨
        ∃ lam : ℚ, lam ^ 2 ≠ 17 * b ∧
          IsSquare (17 * b * (17 * b - b ^ 2) * e *
            (lam ^ 2 + 3 * (17 * b)) * (lam ^ 2 - 17 * b)))

/-- The source's prepared realization premise is exactly the residual
square-class statement: the `17 * b`-square branch of
`sourcePolePreparedRealization_iff_square_class` is impossible under the local
square class hypothesis at `17` (`sourceSeventeenMul_not_isSquare`), so the
premise is equivalent to the nondegenerate preparation branch. -/
theorem sourcePolePreparedRealizationPremise_iff_residual :
    sourcePolePreparedRealizationPremise ↔ sourcePreparedRealizationResidual := by
  constructor
  · intro h b hb0 hb17 hden hsq2 hsq3 hsq17 hv2 hv3 hv17
    obtain ⟨e, p₀, q, s, hprep⟩ := h b hb0 hb17 hden hsq2 hsq3 hsq17 hv2 hv3 hv17
    rcases (sourcePolePreparedRealization_iff_square_class b (ne_of_gt hb0)
      (ne_of_lt hb17)).mp ⟨e, p₀, q, s, hprep⟩ with hsq | hrest
    · exact absurd hsq (sourceSeventeenMul_not_isSquare b (ne_of_gt hb0) hsq17)
    · exact hrest
  · intro h b hb0 hb17 hden hsq2 hsq3 hsq17 hv2 hv3 hv17
    obtain ⟨e, p₀, he, hconic, hbranch⟩ :=
      h b hb0 hb17 hden hsq2 hsq3 hsq17 hv2 hv3 hv17
    exact (sourcePolePreparedRealization_iff_square_class b (ne_of_gt hb0)
      (ne_of_lt hb17)).mpr (Or.inr ⟨e, p₀, he, hconic, hbranch⟩)

/-! ### Chart form of the `lam`-branch -/

/-- The quadratic-form value attached to chart parameters `τ, lam`: the value of
`(x - B)(x + 3B) = x² + 2Bx - 3B²` at `x = τ²` times its value at `x = lam²`,
scaled by `B (B - b²)`. A prepared solution with chart parameter `τ` (i.e.
preparation parameter `e = (τ² - B)/(τ² + 3B)`) and conic parameter `lam` exists
exactly when this value is a rational square. -/
def sourcePreparedChartValue (b τ lam : ℚ) : ℚ :=
  17 * b * (17 * b - b ^ 2) * (τ ^ 2 - 17 * b) * (lam ^ 2 - 17 * b) *
    (τ ^ 2 + 3 * (17 * b)) * (lam ^ 2 + 3 * (17 * b))

/-- The chart value as a product of the two values of the quadratic form
`x ↦ (x - B)(x + 3B)`. -/
theorem sourcePreparedChartValue_eq (b τ lam : ℚ) :
    sourcePreparedChartValue b τ lam =
      17 * b * (17 * b - b ^ 2) * ((τ ^ 2 - 17 * b) * (τ ^ 2 + 3 * (17 * b))) *
        ((lam ^ 2 - 17 * b) * (lam ^ 2 + 3 * (17 * b))) := by
  unfold sourcePreparedChartValue
  ring

/-- The chart value is `(x² + 2Bx - 3B²)` evaluated at `τ²` and `lam²`, scaled by
`B (B - b²)`. -/
theorem sourcePreparedChartValue_quadratic (b τ lam : ℚ) :
    sourcePreparedChartValue b τ lam =
      17 * b * (17 * b - b ^ 2) *
        ((τ ^ 2) ^ 2 + 2 * (17 * b) * τ ^ 2 - 3 * (17 * b) ^ 2) *
          ((lam ^ 2) ^ 2 + 2 * (17 * b) * lam ^ 2 - 3 * (17 * b) ^ 2) := by
  unfold sourcePreparedChartValue
  ring

/-- **Chart form of the `lam`-branch.** Away from the exceptional preparation
parameter `e = 1`, the square-class alternative given by the conic parameter
`lam` is equivalent to the single square condition `IsSquare (sourcePreparedChartValue b τ lam)`
at suitable chart parameters `τ, lam`: the first conic is parametrized by `τ` and
the square classes multiply, the factor `(τ² + 3B)²` being a square. -/
theorem sourcePreparedChartSquare_iff_lambda_branch
    (b : ℚ) (hb : b ≠ 0) :
    (∃ e p₀ lam : ℚ, e ≠ 0 ∧ e ≠ 1 ∧
        p₀ ^ 2 = 17 * b * (1 - e) * (1 + 3 * e) ∧ lam ^ 2 ≠ 17 * b ∧
        IsSquare (17 * b * (17 * b - b ^ 2) * e *
          (lam ^ 2 + 3 * (17 * b)) * (lam ^ 2 - 17 * b))) ↔
      ∃ τ lam : ℚ, τ ^ 2 + 3 * (17 * b) ≠ 0 ∧ τ ^ 2 ≠ 17 * b ∧ lam ^ 2 ≠ 17 * b ∧
        IsSquare (sourcePreparedChartValue b τ lam) := by
  have hB : 17 * b ≠ 0 := mul_ne_zero (by norm_num) hb
  constructor
  · rintro ⟨e, p₀, lam, he, he1, hconic, hlamB, ⟨w, hw⟩⟩
    obtain ⟨ε, τ, hD, heτ, -⟩ :=
      sourcePreparation_firstConic_chart (17 * b) e p₀ hB hconic
    cases ε with
    | true =>
        exact absurd (show e = 1 from by
          rw [heτ]
          norm_num
          exact hD) he1
    | false =>
        have heτ' : e = (τ ^ 2 - 17 * b) / (τ ^ 2 + 3 * (17 * b)) := by
          rw [heτ]
          norm_num
          ring_nf
        have hτB : τ ^ 2 ≠ 17 * b := by
          intro hτ
          apply he
          rw [heτ', hτ]
          simp
        have hval : sourcePreparedChartValue b τ lam =
            17 * b * (17 * b - b ^ 2) * e * (lam ^ 2 + 3 * (17 * b)) *
              (lam ^ 2 - 17 * b) * (τ ^ 2 + 3 * (17 * b)) ^ 2 := by
          rw [sourcePreparedChartValue, heτ']
          field_simp
        exact ⟨τ, lam, hD, hτB, hlamB,
          ⟨w * (τ ^ 2 + 3 * (17 * b)), by rw [hval, hw]; ring⟩⟩
  · rintro ⟨τ, lam, hD, hτB, hlamB, ⟨w, hw⟩⟩
    have hDn : τ ^ 2 + 3 * (17 * b) ≠ 0 := hD
    refine ⟨(τ ^ 2 - 17 * b) / (τ ^ 2 + 3 * (17 * b)),
      -4 * (17 * b) * τ / (τ ^ 2 + 3 * (17 * b)), lam, ?_, ?_, ?_, hlamB, ?_⟩
    · exact div_ne_zero (sub_ne_zero.mpr hτB) hDn
    · intro h1
      rw [div_eq_iff hDn] at h1
      have hz : (17 : ℚ) * b = 0 := by linarith
      exact hB hz
    · set D : ℚ := τ ^ 2 + 3 * (17 * b) with hDdef
      have hDn : D ≠ 0 := by rw [hDdef]; exact hD
      field_simp
      ring
    · have hval : 17 * b * (17 * b - b ^ 2) *
            ((τ ^ 2 - 17 * b) / (τ ^ 2 + 3 * (17 * b))) *
              (lam ^ 2 + 3 * (17 * b)) * (lam ^ 2 - 17 * b) =
          sourcePreparedChartValue b τ lam / (τ ^ 2 + 3 * (17 * b)) ^ 2 := by
        rw [sourcePreparedChartValue]
        field_simp
      refine ⟨w / (τ ^ 2 + 3 * (17 * b)), ?_⟩
      rw [hval, hw]
      field_simp

/-! ### Sufficient explicit realization data -/

/-- Chart data satisfying the square condition yields prepared coordinates:
this is the explicit sufficient condition for the source's zero-preparation
realization step. -/
theorem sourcePreparedCoordinates_of_chart_square
    (b τ lam : ℚ) (hb : b ≠ 0) (hb17 : b ≠ 17)
    (hD : τ ^ 2 + 3 * (17 * b) ≠ 0) (hτB : τ ^ 2 ≠ 17 * b)
    (hlamB : lam ^ 2 ≠ 17 * b) (hsq : IsSquare (sourcePreparedChartValue b τ lam)) :
    ∃ e p₀ q s : ℚ, sourceZeroPreparationEquations b e p₀ q s := by
  obtain ⟨e, p₀, lam', he, -, hconic, hlamB', hsq'⟩ :=
    (sourcePreparedChartSquare_iff_lambda_branch b hb).mpr ⟨τ, lam, hD, hτB, hlamB, hsq⟩
  exact (sourcePolePreparedRealization_iff_square_class b hb hb17).mpr
    (Or.inr ⟨e, p₀, he, hconic, Or.inr ⟨lam', hlamB', hsq'⟩⟩)

/-- If every admissible pole input admits chart parameters whose chart value is
a rational square, then the source's prepared realization premise holds. The
remaining arithmetic content is thereby reduced to a simultaneous square-class
realization for the quadratic form `x ↦ x² + 2Bx - 3B²` at two rational
arguments. -/
theorem sourcePolePreparedRealizationPremise_of_chart_realization
    (h : ∀ b : ℚ, 0 < b → b < 17 → (∃ k : ℕ, b.den = k ^ 2) →
      IsSquare (algebraMap ℚ ℚ_[2] b) → IsSquare (algebraMap ℚ ℚ_[3] b) →
      IsSquare (algebraMap ℚ ℚ_[17] b) →
      3 ≤ padicValRat 2 b → 1 ≤ padicValRat 3 b → 2 ≤ padicValRat 17 b →
      ∃ τ lam : ℚ, τ ^ 2 + 3 * (17 * b) ≠ 0 ∧ τ ^ 2 ≠ 17 * b ∧
        IsSquare (sourcePreparedChartValue b τ lam)) :
    sourcePolePreparedRealizationPremise := by
  intro b hb0 hb17 hden hsq2 hsq3 hsq17 hv2 hv3 hv17
  obtain ⟨τ, lam, hD, hτB, hsq⟩ := h b hb0 hb17 hden hsq2 hsq3 hsq17 hv2 hv3 hv17
  have hlamB : lam ^ 2 ≠ 17 * b := by
    intro hcontra
    exact sourceSeventeenMul_not_isSquare b (ne_of_gt hb0) hsq17
      (hcontra ▸ ⟨lam, by ring⟩)
  exact sourcePreparedCoordinates_of_chart_square b τ lam (ne_of_gt hb0)
    (ne_of_lt hb17) hD hτB hlamB hsq
/-! ### The exceptional preparation `e = 1` and the square class of `17 (17 - b)` -/

/-- The exceptional preparation parameter `e = 1` is allowed by the first conic
(it forces `p₀ = 0`), and it makes the second preparation equation solvable with
`q = 0` and `s² = d = B (B - b²)`, hence as soon as `d` is a rational square.
Since `B (B - b²) = b² * (17 * (17 - b))` and `b²` is itself a square, this is
exactly the single condition that `17 * (17 - b)` be a rational square. -/
theorem sourceZeroPreparationEquations_of_seventeen_sub_square
    (b : ℚ) (hsq : IsSquare (17 * (17 - b))) :
    ∃ e p₀ q s : ℚ, sourceZeroPreparationEquations b e p₀ q s := by
  obtain ⟨w, hw⟩ := hsq
  refine ⟨1, 0, 0, b * w,
    (sourceZeroPreparationEquations_iff_raw b 1 0 0 (b * w)).mpr ⟨by ring, ?_⟩⟩
  have hw' : w * w = 17 * (17 - b) := hw.symm
  have hs : (b * w) ^ 2 = 17 * b * (17 * b - b ^ 2) * 1 := by
    calc (b * w) ^ 2 = b ^ 2 * (w * w) := by ring
      _ = b ^ 2 * (17 * (17 - b)) := by rw [hw']
      _ = 17 * b * (17 * b - b ^ 2) * 1 := by ring
  rw [hs]
  ring

/-- The exceptional branch `e = 1` supplies the residual square-class conclusion
of prepared realization at `b` whenever `17 * (17 - b)` is a rational square. -/
theorem sourcePreparedResidual_branch_of_seventeen_sub_square
    (b : ℚ) (hsq : IsSquare (17 * (17 - b))) :
    ∃ e p₀ : ℚ, e ≠ 0 ∧ p₀ ^ 2 = 17 * b * (1 - e) * (1 + 3 * e) ∧
      (IsSquare (17 * b * (17 * b - b ^ 2) * e) ∨
        ∃ lam : ℚ, lam ^ 2 ≠ 17 * b ∧
          IsSquare (17 * b * (17 * b - b ^ 2) * e *
            (lam ^ 2 + 3 * (17 * b)) * (lam ^ 2 - 17 * b))) := by
  obtain ⟨w, hw⟩ := hsq
  have hw' : w * w = 17 * (17 - b) := hw.symm
  refine ⟨1, 0, one_ne_zero, by ring, Or.inl ⟨b * w, ?_⟩⟩
  calc 17 * b * (17 * b - b ^ 2) * 1 = b ^ 2 * (17 * (17 - b)) := by ring
    _ = b ^ 2 * (w * w) := by rw [hw']
    _ = b * w * (b * w) := by ring

/-- Consequently the source's prepared realization premise follows from the
single square condition `IsSquare (17 * (17 - b))` on each admissible pole
input, with the explicit realization `e = 1`, `p₀ = q = 0`,
`s = b * w` where `w² = 17 * (17 - b)`. -/
theorem sourcePolePreparedRealizationPremise_of_seventeen_sub_square
    (h : ∀ b : ℚ, 0 < b → b < 17 → (∃ k : ℕ, b.den = k ^ 2) →
      IsSquare (algebraMap ℚ ℚ_[2] b) → IsSquare (algebraMap ℚ ℚ_[3] b) →
      IsSquare (algebraMap ℚ ℚ_[17] b) →
      3 ≤ padicValRat 2 b → 1 ≤ padicValRat 3 b → 2 ≤ padicValRat 17 b →
      IsSquare (17 * (17 - b))) :
    sourcePolePreparedRealizationPremise := by
  intro b hb0 hb17 hden hsq2 hsq3 hsq17 hv2 hv3 hv17
  exact (sourcePolePreparedRealization_iff_square_class b (ne_of_gt hb0)
    (ne_of_lt hb17)).mpr (Or.inr (sourcePreparedResidual_branch_of_seventeen_sub_square b
      (h b hb0 hb17 hden hsq2 hsq3 hsq17 hv2 hv3 hv17)))

/-- A concrete unconditional instance of the prepared equations, at the admissible
pole input `b = (204/53)² = 41616/2809`: `0 < b < 17`, the reduced denominator is
the square `53²`, `b` is a rational square (hence a square in `ℚ_2, ℚ_3, ℚ_17`),
and its valuation depths are `4, 2, 2` at `2, 3, 17`. The realization uses the
exceptional preparation `e = 1`, `p₀ = q = 0`. -/
theorem sourceZeroPreparationEquations_at_204_over_53_sq :
    ∃ e p₀ q s : ℚ, sourceZeroPreparationEquations (((204 : ℚ) / 53) ^ 2) e p₀ q s :=
  sourceZeroPreparationEquations_of_seventeen_sub_square _
    ⟨323 / 53, by norm_num⟩
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
