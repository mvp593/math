/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import Quartic.SourcePreparedSquarefreeData

/-!
# The global realization step: what a conic point can and cannot supply

`arithmetic_dependencies_20261108_v8`, §“Pole realization with zero
preparation”, closes the zero-preparation pole realization by asserting that
“the source simultaneous-realization lemma therefore applies without an
additional hypothesis”, citing the pinned source lemmas
`lem:original-seven-simultaneous-realization` and `v5:preparation-zero-bridge`
together with their “deep restricted-converse and rank dependencies”.  The Lean
residual isolating the arithmetic content of that step is
`Quartic.sourceSquarefreePoleRealizationResidual` (equivalently
`Quartic.sourcePolePreparedRealizationPremise`).

This file audits the *shape* of the global step, in particular the question
whether local–global (Hasse–Minkowski) reasoning for a conic can discharge it.
The findings, each formalized below:

* **The first preparation conic is always solvable, and solvability of it is
  literally a square-class condition.**  `p₀ ^ 2 = B (1 - e)(1 + 3e)` has the
  rational point `e = 1`, `p₀ = 0` for *every* `B`
  (`sourceGlobalFirstConic_trivial`), and the conic equation at a fixed `e` is
  equivalent to `IsSquare (B (1 - e)(1 + 3e))`
  (`sourceGlobalFirstConic_iff_square`).  Hence no local–global input about that
  conic can supply anything: the entire arithmetic content of the residual sits
  in the square-class alternative for the second equation.

* **The second equation is a conic plus a descent condition, and the conic part
  is again trivially solvable.**  `B q² = (s² - d)(s² + 3d)` is equivalent to
  the *norm-conic* equation `x² - B q² = 4 d²` for `x = s² + d` together with
  `x - d ∈ ℚ²` (`sourceGlobalSecondEquation_iff_norm_descent`).  The conic
  `x² - B q² = 4 d²` has the rational point `(2d, 0)` for every `B` and `d`
  (`sourceGlobalNormConic_always_solvable`), so a Hasse–Minkowski or local
  solubility argument for it is vacuous; worse, the universal point `(2d, 0)`
  descends exactly when `d` is already a square
  (`sourceGlobalNormConic_trivialPoint_descent`), i.e. it reproduces only the
  degenerate branch of the residual.  Other conic points need not descend at
  all: `sourceGlobalConicPoint_not_descending` exhibits a rational point of
  `x² - 3 q² = 4` whose `x - 1` is negative.

* **A genuine one-variable sufficient condition.**  The residual's degenerate
  square-class branch is equivalent to a *single* square condition in a *single*
  parameter `τ`:
  `17 (17 - b) (τ² - 17b)(τ² + 3 · 17b) ∈ ℚ²`
  (`sourceZeroPreparationEquations_of_singleQuarticSquare` and
  `sourcePolePreparedRealizationPremise_of_singleQuarticSquare`).  This is the
  existence of a rational point on the quartic curve
  `y² = 17 (17 - b) (τ² - B)(τ² + 3B)`, i.e. on a `2`-cover of the twist
  `y² = x (x - B)(x + 3B)` at a square abscissa — a genus-`1` condition, not a
  conic condition.  It is strictly weaker in form than the two-parameter chart
  condition `IsSquare (sourcePreparedChartValue b τ lam)` of
  `Quartic/SourcePreparedRealization.lean`: only one square is required, and
  only one free parameter.  Nothing here is a simultaneous two-square
  statement, and the local hypotheses at `2, 3, 17` are not used to obtain it.

* **Exact characterization.**  The nonexceptional (`e ≠ 1`), `q = 0` part of the
  residual is *equivalent* to that one-variable condition
  (`sourceGlobalTauCondition_iff_nonexceptional_q_zero`), so the remaining
  arithmetic content is a `2`-cover/Selmer-type condition on the twist
  `y² = x(x - B)(x + 3B)`, together with the exceptional `e = 1` branch
  `IsSquare (17 (17 - b))` and the `q ≠ 0` chart — neither of which is a
  local–global statement about a conic.

Nothing in this file proves `sourceSquarefreePoleRealizationResidual`; the
`τ`-condition of §4 is retained as an explicit hypothesis wherever it is used.
-/

namespace Quartic

local instance : Fact (Nat.Prime 2) := ⟨by decide⟩

local instance : Fact (Nat.Prime 3) := ⟨by decide⟩

local instance : Fact (Nat.Prime 17) := ⟨by decide⟩

/-! ## §1. The first preparation conic is solvable for every `B`

The exceptional preparation parameter `e = 1` is a rational point of the first
conic for *every* pole input, with `p₀ = 0`.  Consequently the first conic
carries no arithmetic information: an appeal to local solubility or to
Hasse–Minkowski for this conic yields a point that is available unconditionally
and says nothing about the second equation. -/

/-- The first zero-preparation conic `p₀² = B (1 - e)(1 + 3e)` has a rational
point with nonzero preparation parameter for every `B`. -/
theorem sourceGlobalFirstConic_trivial (B : ℚ) :
    ∃ e p₀ : ℚ, e ≠ 0 ∧ p₀ ^ 2 = B * (1 - e) * (1 + 3 * e) :=
  ⟨1, 0, one_ne_zero, by ring⟩

/-- The first conic at the pole input `B = 17 b`, in the exact shape in which
`sourcePreparedRealizationResidual` uses it. -/
theorem sourceGlobalFirstConic_trivial_pole (b : ℚ) :
    ∃ e p₀ : ℚ, e ≠ 0 ∧ p₀ ^ 2 = 17 * b * (1 - e) * (1 + 3 * e) :=
  sourceGlobalFirstConic_trivial (17 * b)

/-- **Solvability of the first conic in `p₀` is exactly a square condition.**
Consequently every statement of the form “the conic `p₀² = B (1 - e)(1 + 3e)`
is locally solvable at all places, hence by Hasse–Minkowski it has a rational
point” collapses into “`B (1 - e)(1 + 3e)` is a rational square”, which is a
condition on the *parameter* `e`, not a condition about the conic.  Local
solubility of the conic at places therefore cannot be the arithmetic input that
the pole-realization step needs. -/
theorem sourceGlobalFirstConic_iff_square (B e : ℚ) :
    (∃ p₀ : ℚ, p₀ ^ 2 = B * (1 - e) * (1 + 3 * e)) ↔
      IsSquare (B * (1 - e) * (1 + 3 * e)) :=
  ⟨fun ⟨p, hp⟩ => ⟨p, by rw [← hp, pow_two]⟩, fun ⟨p, hp⟩ => ⟨p, by rw [hp, pow_two]⟩⟩

/-! ## §2. The second equation: norm conic plus a descent condition

Completing the square turns the second preparation equation into a norm-form
conic equation together with the requirement that the conic's `x`-coordinate
itself be a square.  The conic part is solvable unconditionally, so all of the
content is in the descent condition. -/

/-- The elementary polynomial identity behind the descent step. -/
theorem sourceGlobalNormValue_identity (s d : ℚ) :
    (s ^ 2 + d) ^ 2 - 4 * d ^ 2 = (s ^ 2 - d) * (s ^ 2 + 3 * d) := by
  ring

/-- Completing the square: the second preparation equation in the parameter `d`
is the norm equation `(s² + d)² - B q² = 4 d²`.  (This is
`Quartic.sourcePreparation_secondEquation_iff_norm` with `B h = d`, recorded in
the parameter `d` used below.) -/
theorem sourceGlobalSecondEquation_iff_norm (B d q s : ℚ) :
    B * q ^ 2 = (s ^ 2 - d) * (s ^ 2 + 3 * d) ↔
      (s ^ 2 + d) ^ 2 - B * q ^ 2 = 4 * d ^ 2 := by
  constructor <;> intro h <;>
    nlinarith [h, sourceGlobalNormValue_identity s d]

/-- **The second equation as a conic with a descent condition.**  A solution of
`B q² = (s² - d)(s² + 3d)` is the same thing as a rational point `(x, q)` of the
norm conic `x² - B q² = 4 d²` whose `x`-coordinate satisfies `x - d ∈ ℚ²`. -/
theorem sourceGlobalSecondEquation_iff_norm_descent (B d : ℚ) :
    (∃ s q : ℚ, B * q ^ 2 = (s ^ 2 - d) * (s ^ 2 + 3 * d)) ↔
      ∃ x q : ℚ, x ^ 2 - B * q ^ 2 = 4 * d ^ 2 ∧ IsSquare (x - d) := by
  constructor
  · rintro ⟨s, q, hq⟩
    exact ⟨s ^ 2 + d, q, by nlinarith [hq, sourceGlobalNormValue_identity s d],
      ⟨s, by ring⟩⟩
  · rintro ⟨x, q, hq, ⟨s, hs⟩⟩
    have h1 : s ^ 2 - d = x - 2 * d := by nlinarith [hs]
    have h2 : s ^ 2 + 3 * d = x + 2 * d := by nlinarith [hs]
    refine ⟨s, q, ?_⟩
    rw [h1, h2]
    nlinarith [hq]

/-- The norm conic `x² - B q² = 4 d²` has the rational point `(2d, 0)` for every
`B` and `d`.  Hence local solubility, Hasse–Minkowski and every local–global
input about *this conic* are vacuous: no local obstruction can exist. -/
theorem sourceGlobalNormConic_trivialPoint (B d : ℚ) :
    (2 * d) ^ 2 - B * 0 ^ 2 = 4 * d ^ 2 := by
  ring

/-- Statement form of `sourceGlobalNormConic_trivialPoint`: the norm conic is
solvable for every `B` and `d`, with no hypothesis at all. -/
theorem sourceGlobalNormConic_always_solvable (B d : ℚ) :
    ∃ x q : ℚ, x ^ 2 - B * q ^ 2 = 4 * d ^ 2 :=
  ⟨2 * d, 0, sourceGlobalNormConic_trivialPoint B d⟩

/-- The universal conic point `(2d, 0)` satisfies the descent condition exactly
when `d` is already a rational square.  Thus “the conic has a rational point”
reproduces, at best, the degenerate square-class branch of the residual: the
`s`-coordinate it supplies is `s = 0`, which forces `d = 0` in the second
preparation equation. -/
theorem sourceGlobalNormConic_trivialPoint_descent (d : ℚ) :
    IsSquare ((2 * d) - d) ↔ IsSquare d := by
  rw [show (2 * d) - d = d by ring]

/-- The remaining rational points of the norm conic, parametrized through
`(2d, 0)` with slope `t`.  For `t² ≠ B` the point is
`(2d (B + t²)/(B - t²), 4dt/(B - t²))`, and its descent quantity is
`x - d = d (B + 3t²)/(B - t²)`, whose square class is that of
`d (t² + 3B)(t² - B)` — precisely the `lam`-branch of
`Quartic.sourcePreparation_secondConic_iff_param`. -/
theorem sourceGlobalNormConic_chart (B d t : ℚ) (ht : B - t ^ 2 ≠ 0) :
    ∃ x q : ℚ, x ^ 2 - B * q ^ 2 = 4 * d ^ 2 ∧
      x - d = d * (B + 3 * t ^ 2) / (B - t ^ 2) := by
  refine ⟨2 * d * (B + t ^ 2) / (B - t ^ 2), 4 * d * t / (B - t ^ 2), ?_, ?_⟩
  · field_simp
    ring
  · field_simp
    ring

/-- **Conic points need not descend.**  For `B = 3`, `d = 1` the norm conic
`x² - 3 q² = 4` has the rational point `(-14, -8)`, for which `x - d = -15` is
not a square.  So the passage “conic point ⟹ solution of the second equation”
genuinely requires the extra descent condition; it is not supplied by the
existence of a rational point. -/
theorem sourceGlobalConicPoint_not_descending :
    ∃ x q : ℚ, x ^ 2 - 3 * q ^ 2 = 4 * 1 ^ 2 ∧ ¬ IsSquare (x - 1) := by
  refine ⟨-14, -8, by norm_num, ?_⟩
  rintro ⟨s, hs⟩
  nlinarith [hs, sq_nonneg s]

/-! ## §3. The residual's degenerate branch as a single quartic square

The square-class branch `IsSquare (17 b (17b - b²) e)` of the residual is
nothing but `IsSquare (17 (17 - b) e)` (the factor `b²` is a square).
Parametrizing the first conic by `e = (τ² - B)/(τ² + 3B)` clears the denominator
and yields the single condition `IsSquare (17 (17 - b)(τ² - B)(τ² + 3B))`.

This condition asks for a rational point on the quartic curve
`y² = 17 (17 - b) (τ² - B)(τ² + 3B)`: a double cover of `ℙ¹` branched at four
points, i.e. a `2`-cover of the twist `y² = x (x - B)(x + 3B)` restricted to a
square abscissa.  It is a genus-`1` (Selmer-type) condition, not a conic
condition, and one square condition in one variable — no simultaneity is
involved. -/

/-- Dividing by a nonzero square does not change the square class. -/
theorem sourceIsSquare_div_sq_iff {A D : ℚ} (hD : D ≠ 0) :
    IsSquare (A / D ^ 2) ↔ IsSquare A := by
  constructor
  · rintro ⟨r, hr⟩
    refine ⟨r * D, ?_⟩
    have hD2 : D ^ 2 ≠ 0 := pow_ne_zero 2 hD
    field_simp at hr ⊢
    nlinarith [hr]
  · rintro ⟨r, hr⟩
    refine ⟨r / D, ?_⟩
    have hD2 : D ^ 2 ≠ 0 := pow_ne_zero 2 hD
    field_simp
    nlinarith [hr]

/-- Multiplying by a nonzero rational square does not change the square class. -/
theorem sourceIsSquare_mul_sq_iff {b X : ℚ} (hb : b ≠ 0) :
    IsSquare (b ^ 2 * X) ↔ IsSquare X := by
  constructor
  · rintro ⟨r, hr⟩
    refine ⟨r / b, ?_⟩
    field_simp at hr ⊢
    nlinarith [hr]
  · rintro ⟨r, hr⟩
    exact ⟨b * r, by rw [hr]; ring⟩

/-- The degenerate branch of the residual, rewritten with the `b²` factor
removed from the square class. -/
theorem sourceGlobalBranch_aux_class (b e : ℚ) (hb : b ≠ 0) :
    IsSquare (17 * b * (17 * b - b ^ 2) * e) ↔ IsSquare (17 * (17 - b) * e) := by
  have hfac : 17 * b * (17 * b - b ^ 2) * e = b ^ 2 * (17 * (17 - b) * e) := by
    ring
  rw [hfac]
  exact sourceIsSquare_mul_sq_iff hb

/-- The one-variable product attached to the chart parameter `τ`: the value of
`17 (17 - b) (x - B)(x + 3B)` at `x = τ²`. -/
def sourceGlobalTauValue (b τ : ℚ) : ℚ :=
  17 * (17 - b) * (τ ^ 2 - 17 * b) * (τ ^ 2 + 3 * (17 * b))

/-- The two square-class branches of the one-variable condition: rational points
on the quartic curves `y² = 17 (17 - b)(τ² - B)(τ² + 3B)` and
`y² = -3 · 17 (17 - b)(τ² - B)(τ² + 3B)`. -/
def sourceGlobalTauCondition (b τ : ℚ) : Prop :=
  IsSquare (sourceGlobalTauValue b τ) ∨ IsSquare (-3 * sourceGlobalTauValue b τ)

/-- Clearing the chart denominator: the chart value
`17 b (17b - b²) (τ² - B)/(τ² + 3B)` differs from
`17 (17 - b)(τ² - B)(τ² + 3B)` by the rational square `(b (τ² + 3B))²`. -/
theorem sourceGlobalChartClearing (b τ : ℚ) (hb : b ≠ 0)
    (hD : τ ^ 2 + 3 * (17 * b) ≠ 0) :
    IsSquare (17 * b * (17 * b - b ^ 2) * (τ ^ 2 - 17 * b) /
        (τ ^ 2 + 3 * (17 * b))) ↔
      IsSquare (sourceGlobalTauValue b τ) := by
  have hkey : 17 * b * (17 * b - b ^ 2) * (τ ^ 2 - 17 * b) /
        (τ ^ 2 + 3 * (17 * b)) =
      b ^ 2 * sourceGlobalTauValue b τ / (τ ^ 2 + 3 * (17 * b)) ^ 2 := by
    rw [sourceGlobalTauValue]
    field_simp
  rw [hkey, sourceIsSquare_div_sq_iff hD, sourceIsSquare_mul_sq_iff hb]

/-- Clearing the chart denominator on the second (`-3`-twisted) branch. -/
theorem sourceGlobalChartClearing_neg (b τ : ℚ) (hb : b ≠ 0)
    (hD : τ ^ 2 + 3 * (17 * b) ≠ 0) :
    IsSquare (-3 * (17 * b) * (17 * b - b ^ 2) * (τ ^ 2 - 17 * b) /
        (τ ^ 2 + 3 * (17 * b))) ↔
      IsSquare (-3 * sourceGlobalTauValue b τ) := by
  have hkey : -3 * (17 * b) * (17 * b - b ^ 2) * (τ ^ 2 - 17 * b) /
        (τ ^ 2 + 3 * (17 * b)) =
      b ^ 2 * (-3 * sourceGlobalTauValue b τ) / (τ ^ 2 + 3 * (17 * b)) ^ 2 := by
    rw [sourceGlobalTauValue]
    field_simp
  rw [hkey, sourceIsSquare_div_sq_iff hD, sourceIsSquare_mul_sq_iff hb]

/-- **The one-variable condition is sufficient.**  If for a pole input `b` with
`0 < b < 17` there is a rational `τ` with `τ² + 3B ≠ 0` satisfying either
quartic square condition of `sourceGlobalTauCondition`, then the
zero-preparation equations are solvable with `q = 0` and `e ≠ 1`
(`Quartic.sourceZeroPreparation_nonexceptional_q_zero_of_chart_square`).

Only one square class is required, and the local data at `2, 3, 17` is not
used. -/
theorem sourceNonexceptional_q_zero_of_tauCondition
    (b τ : ℚ) (hb0 : 0 < b) (hb17 : b < 17)
    (hD : τ ^ 2 + 3 * (17 * b) ≠ 0) (h : sourceGlobalTauCondition b τ) :
    ∃ e p₀ s : ℚ, e ≠ 1 ∧ sourceZeroPreparationEquations b e p₀ 0 s := by
  have hb : b ≠ 0 := ne_of_gt hb0
  refine sourceZeroPreparation_nonexceptional_q_zero_of_chart_square b τ hb0 hb17 hD ?_
  rcases h with h | h
  · exact Or.inl ((sourceGlobalChartClearing b τ hb hD).mpr h)
  · exact Or.inr ((sourceGlobalChartClearing_neg b τ hb hD).mpr h)

/-- The one-variable condition is sufficient for prepared coordinates. -/
theorem sourceZeroPreparationEquations_of_tauCondition
    (b τ : ℚ) (hb0 : 0 < b) (hb17 : b < 17)
    (hD : τ ^ 2 + 3 * (17 * b) ≠ 0) (h : sourceGlobalTauCondition b τ) :
    ∃ e p₀ q s : ℚ, sourceZeroPreparationEquations b e p₀ q s := by
  obtain ⟨e, p₀, s, -, hprep⟩ :=
    sourceNonexceptional_q_zero_of_tauCondition b τ hb0 hb17 hD h
  exact ⟨e, p₀, 0, s, hprep⟩

/-- **The one-variable sufficient condition, degenerate branch.**  If for a pole
input `b` with `0 < b < 17` there is a rational `τ` with `τ² + 3B ≠ 0` and
`17 (17 - b)(τ² - B)(τ² + 3B)` a rational square, then the zero-preparation
equations are solvable with `q = 0` and `e ≠ 1`. -/
theorem sourceZeroPreparationEquations_of_singleQuarticSquare
    (b τ : ℚ) (hb0 : 0 < b) (hb17 : b < 17)
    (hD : τ ^ 2 + 3 * (17 * b) ≠ 0)
    (hsq : IsSquare (sourceGlobalTauValue b τ)) :
    ∃ e p₀ q s : ℚ, sourceZeroPreparationEquations b e p₀ q s :=
  sourceZeroPreparationEquations_of_tauCondition b τ hb0 hb17 hD (Or.inl hsq)

/-! ## §4. The sufficient condition supplies the source premise and the
squarefree residual

The one-variable condition of §3 is used only through its `∀`-form on admissible
pole inputs.  `sourcePolePreparedRealizationPremise` and
`sourceSquarefreePoleRealizationResidual` follow from it, which locates the
remaining global arithmetic input precisely. -/

/-- If every admissible pole input admits a chart parameter `τ` satisfying the
one-variable quartic square condition, then the source's prepared-realization
premise holds. -/
theorem sourcePolePreparedRealizationPremise_of_singleQuarticSquare
    (h : ∀ b : ℚ, 0 < b → b < 17 → (∃ k : ℕ, b.den = k ^ 2) →
      IsSquare (algebraMap ℚ ℚ_[2] b) → IsSquare (algebraMap ℚ ℚ_[3] b) →
      IsSquare (algebraMap ℚ ℚ_[17] b) →
      3 ≤ padicValRat 2 b → 1 ≤ padicValRat 3 b → 2 ≤ padicValRat 17 b →
      ∃ τ : ℚ, τ ^ 2 + 3 * (17 * b) ≠ 0 ∧
        IsSquare (sourceGlobalTauValue b τ)) :
    sourcePolePreparedRealizationPremise := by
  intro b hb0 hb17 hden hsq2 hsq3 hsq17 hv2 hv3 hv17
  obtain ⟨τ, hD, hsq⟩ := h b hb0 hb17 hden hsq2 hsq3 hsq17 hv2 hv3 hv17
  exact sourceZeroPreparationEquations_of_singleQuarticSquare b τ hb0 hb17 hD hsq

/-- If every admissible pole input admits a chart parameter `τ` satisfying the
one-variable quartic square condition, then the squarefree residual
`Quartic.sourceSquarefreePoleRealizationResidual` holds. -/
theorem sourceSquarefreePoleRealizationResidual_of_singleQuarticSquare
    (h : ∀ b : ℚ, SourcePoleAdmissible b →
      ∃ τ : ℚ, τ ^ 2 + 3 * (17 * b) ≠ 0 ∧
        IsSquare (sourceGlobalTauValue b τ)) :
    sourceSquarefreePoleRealizationResidual :=
  sourceSquarefreePoleRealizationResidual_of_prepared
    (fun b hAdm => by
      obtain ⟨τ, hD, hsq⟩ := h b hAdm
      exact sourceZeroPreparationEquations_of_singleQuarticSquare b τ
        hAdm.b_pos hAdm.b_lt hD hsq)

/-! ## §5. Consistency: squaring the two factors separately

The known exceptional case is `IsSquare (17 (17 - b))`
(`Quartic.sourceZeroPreparationEquations_of_seventeen_sub_square`).  The
one-variable condition of §3 is implied by *simultaneously* squaring
`17 (17 - b)` and `(τ² - B)(τ² + 3B)`; this is only a sanity check that the
condition of §3 is not accidentally empty in that case, and shows that the
`τ`-condition is a strictly weaker requirement than having both factors square.
-/

/-- If both factors of the one-variable product are squares then so is the
product. -/
theorem sourceGlobalSingleClass_of_mul_squares
    (b τ : ℚ) (hbase : IsSquare (17 * (17 - b)))
    (hmid : IsSquare ((τ ^ 2 - 17 * b) * (τ ^ 2 + 3 * (17 * b)))) :
    IsSquare (17 * (17 - b) * (τ ^ 2 - 17 * b) * (τ ^ 2 + 3 * (17 * b))) := by
  obtain ⟨u, hu⟩ := hbase
  obtain ⟨v, hv⟩ := hmid
  refine ⟨u * v, ?_⟩
  rw [show 17 * (17 - b) * (τ ^ 2 - 17 * b) * (τ ^ 2 + 3 * (17 * b)) =
      (17 * (17 - b)) * ((τ ^ 2 - 17 * b) * (τ ^ 2 + 3 * (17 * b))) by ring,
    hu, hv]
  ring

/-- The two-factor square condition implies the one-variable condition of §3. -/
theorem sourceGlobalTauCondition_of_mul_squares
    (b τ : ℚ) (hbase : IsSquare (17 * (17 - b)))
    (hmid : IsSquare ((τ ^ 2 - 17 * b) * (τ ^ 2 + 3 * (17 * b)))) :
    sourceGlobalTauCondition b τ := by
  refine Or.inl ?_
  simpa [sourceGlobalTauValue] using
    sourceGlobalSingleClass_of_mul_squares b τ hbase hmid

/-! ## §6. Exact characterization of the nonexceptional, `q = 0` branch

`Quartic.sourceZeroPreparation_nonexceptional_q_zero_square_conditions` splits a
nonexceptional (`e ≠ 1`) zero-preparation solution with `q = 0` into the two
square-class conditions on the chart value at `τ` which, by §3, are exactly the
two branches of `sourceGlobalTauCondition b τ`.  Hence the nonexceptional,
`q = 0` part of the residual is *equivalent* to the existence of a rational `τ`
satisfying the one-variable condition: no simultaneity, no second parameter, and
no local input at `2, 3, 17` is involved.  This is the precise sense in which the
obstruction is a `2`-cover (Selmer-type) condition rather than the
conic/local–global step. -/

/-- Conversely, every nonexceptional (`e ≠ 1`) prepared solution with `q = 0`
produces a chart parameter `τ` satisfying the one-variable condition. -/
theorem sourceGlobalTauCondition_of_nonexceptional_q_zero
    (b e p₀ s : ℚ) (hb0 : 0 < b) (he1 : e ≠ 1)
    (hprep : sourceZeroPreparationEquations b e p₀ 0 s) :
    ∃ τ : ℚ, τ ^ 2 + 3 * (17 * b) ≠ 0 ∧ sourceGlobalTauCondition b τ := by
  obtain ⟨τ, hsq⟩ :=
    sourceZeroPreparation_nonexceptional_q_zero_square_conditions b e p₀ s hb0 he1 hprep
  have hb : b ≠ 0 := ne_of_gt hb0
  have hD : τ ^ 2 + 3 * (17 * b) ≠ 0 := by positivity
  refine ⟨τ, hD, ?_⟩
  rcases hsq with h | h
  · exact Or.inl ((sourceGlobalChartClearing b τ hb hD).mp h)
  · exact Or.inr ((sourceGlobalChartClearing_neg b τ hb hD).mp h)

/-- **Exact characterization of the nonexceptional, `q = 0` branch.**  Prepared
zero-preparation coordinates with `e ≠ 1` and `q = 0` exist at a pole input
`0 < b < 17` if and only if some rational `τ` satisfies the one-variable
condition `sourceGlobalTauCondition b τ`. -/
theorem sourceGlobalTauCondition_iff_nonexceptional_q_zero (b : ℚ)
    (hb0 : 0 < b) (hb17 : b < 17) :
    (∃ τ : ℚ, τ ^ 2 + 3 * (17 * b) ≠ 0 ∧ sourceGlobalTauCondition b τ) ↔
      ∃ e p₀ s : ℚ, e ≠ 1 ∧ sourceZeroPreparationEquations b e p₀ 0 s := by
  constructor
  · rintro ⟨τ, hD, h⟩
    exact sourceNonexceptional_q_zero_of_tauCondition b τ hb0 hb17 hD h
  · rintro ⟨e, p₀, s, he1, hprep⟩
    exact sourceGlobalTauCondition_of_nonexceptional_q_zero b e p₀ s hb0 he1 hprep

/-! ## §7. The one-variable condition is nondegenerate at admissible inputs

The one-variable condition is satisfied *trivially* when `τ² = 17 b`, the point
where the chart parameter degenerates and `e = 0`: then
`sourceGlobalTauValue b τ = 0`.  That loophole is exactly the condition that
`17 b` be a rational square, which is excluded at every admissible input by the
`17`-adic local square hypothesis (`Quartic.sourceSeventeenMul_not_isSquare`).
Hence at admissible inputs the one-variable condition produces a *nonzero*
preparation parameter `e`, i.e. a genuine branch of the residual. -/

/-- At `τ² = 17 b` the one-variable product vanishes, so both branches of the
one-variable condition hold.  This is the degenerate chart point `e = 0`. -/
theorem sourceGlobalTauCondition_tau_sq_eq (b τ : ℚ) (hτ : τ ^ 2 = 17 * b) :
    sourceGlobalTauCondition b τ := by
  have hzero : sourceGlobalTauValue b τ = 0 := by
    rw [sourceGlobalTauValue, hτ]
    ring
  exact Or.inl ⟨0, by rw [hzero]; ring⟩

/-- If `17 b` is not a rational square — in particular at every admissible pole
input, by `Quartic.sourceSeventeenMul_not_isSquare` — then `τ² ≠ 17 b` for every
rational `τ`: the degenerate chart point `e = 0` is unreachable. -/
theorem sourceGlobalTau_sq_ne_of_not_isSquare (b τ : ℚ) (hB : ¬ IsSquare (17 * b)) :
    τ ^ 2 ≠ 17 * b := by
  intro hτ
  exact hB ⟨τ, by rw [← hτ]; ring⟩

/-- Consequently, at an admissible pole input the chart parameter
`e = (τ² - B)/(τ² + 3B)` attached to the one-variable condition is nonzero: the
realization supplied by `sourceZeroPreparationEquations_of_tauCondition` is a
genuine (nondegenerate) branch of the residual. -/
theorem sourceGlobalTauCondition_e_ne_zero (b τ : ℚ)
    (hB : ¬ IsSquare (17 * b)) (hD : τ ^ 2 + 3 * (17 * b) ≠ 0) :
    (τ ^ 2 - 17 * b) / (τ ^ 2 + 3 * (17 * b)) ≠ 0 :=
  div_ne_zero (sub_ne_zero.mpr (sourceGlobalTau_sq_ne_of_not_isSquare b τ hB)) hD

end Quartic
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
