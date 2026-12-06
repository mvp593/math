/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import Quartic.SourcePreparedGlobalRealization

/-!
# The pole-realization residual as a rational-point condition on two quadratic twists

## What this file does

`Quartic.SourcePreparedGlobalRealization` reduces the source's zero-preparation
step at a pole input `b` to a one-variable square condition
`sourceGlobalTauCondition b τ`, i.e. to `IsSquare (sourceGlobalTauValue b τ)` or
`IsSquare (-3 * sourceGlobalTauValue b τ)`.  That condition is still phrased as
a square class of a *quartic* value in `τ`; it does not by itself identify the
arithmetic object it is asking about.

This file identifies it.  With the *twist parameter*

  `sourcePoleTwistParam b = 17 * (17 - b)`

and the source curve `E_B : y² = x (x - B)(x + 3B)` at `B = 17 b`, the two
square conditions of `sourceGlobalTauCondition b τ` are exactly the
rational-point conditions for an abscissa that is a nonzero rational square on
the two quadratic twists

  `T_D   : y² =  D · x (x - B)(x + 3B)`,   `D = 17 (17 - b)`,
  `T_-3D : y² = -3 D · x (x - B)(x + 3B)`.

The dictionary is `sourcePoleTwistSquarePoint_iff_isSquare`: a rational point
with abscissa `ρ²` (`ρ ≠ 0`) on `y² = d · x (x - B)(x + 3B)` exists iff
`d (ρ² - B)(ρ² + 3B)` is a rational square, i.e. iff the quartic curve
`y² = d (τ² - B)(τ² + 3B)` has a rational point with `τ = ρ ≠ 0`.  Both
implications are elementary and are proved here; no local or global input is
used.

The headline consequence is an *exact* characterization of the `q = 0` part of
the source's zero-preparation system in the source interval `0 < b < 17`:

  `sourceZeroPreparationEquations b e p₀ 0 s` is solvable for some `e, p₀, s`
  **iff** either `17 (17 - b)` is a rational square (the twist `T_D` is split,
  which is the source's exceptional `e = 1` chart
  `Quartic.sourceZeroPreparation_exceptional_q_zero_iff`) or one of the two
  twists `T_D`, `T_-3D` carries a rational point whose abscissa is a nonzero
  rational square.

So the residual is a statement of *rational-point existence on explicit
elliptic curves* — a `2`-cover / Selmer-type statement — and not a statement
about conics, local solubility, or Hasse–Minkowski.  Combined with
`Quartic.sourceGlobalFirstConic_trivial` and
`Quartic.sourceGlobalNormConic_always_solvable` (the conic steps of the
preparation are unconditionally solvable) this pins down the residual input.

Further facts recorded here:

* `sourceSquarefreePoleRealizationResidual_of_twistRealizationPremise`: the
  twist condition at every admissible pole input implies the source's
  squarefree pole-realization residual.
* `sourcePoleTwistSquarePoint_y_ne_zero`: at a pole input with `B ≠ 0` and `B`
  not a rational square, such a point is never `2`-torsion, so the condition is
  a condition on `E(ℚ)/2E(ℚ)` beyond the rational `2`-torsion — the shape in
  which the source's restricted converse (`corank_{ℤ₂} Sel_{2^∞}(E_ℓ/ℚ) = 1`
  implies `ord_{s=1} L(E_ℓ, s) = 1`) enters.
* `sourceZeroPreparationEquations_of_twoPointData`: the manuscript's
  `preparation-zero-bridge` conversion, verified as an algebraic identity: two
  rational points with abscissas `B` and `B s²` (`s ≠ 0`) on `E_{e₀}` and
  `E_{e₀V}` (with the manuscript's normalization `e₀V = B² h`) produce prepared
  coordinates, necessarily with `q ≠ 0`.  So the source's own construction lands
  in the `q ≠ 0` branch, which the `q = 0` characterization above does not
  cover; the `q ≠ 0` branch is where the source's simultaneous realization
  (two points on two curves) is consumed.
* `sourceReducedSymbolMatrix_nonsingular`: the finite `𝔽₂` step of the source's
  proof of `lem:original-seven-simultaneous-realization` — nonsingularity of the
  reduced symbol matrix `[[D, C], [Cᵗ, 0]]` with `1ᵗ D 1 = 1` — proved from the
  matrix-theoretic hypotheses `col C = 1^⊥`, `C` injective.  This is the one
  part of the source's proof of that lemma which does not use Selmer groups, so
  it is the part that can be discharged here without the restricted converse.

## What this file does *not* do

The restricted converse itself, the Mordell–Weil rank input, and the
Cassels–Tate parity input are *not* formalized: they involve Selmer groups
`Sel_{2^∞}`, the Mordell–Weil theorem, and the order of vanishing of
`L(E_ℓ, s)` at `s = 1`, none of which is available in the current library, and
none of which is a statement about the pole data `b`.  Nothing in this file
replaces those inputs by an assumption of the same name: the file proves an
equivalence for the `q = 0` branch, and reduces the source's `q ≠ 0` branch to
its two-point data.

The `q ≠ 0` branch of `sourceZeroPreparationEquations` is *not* characterized
here.  Geometrically it is one further layer: after the chart substitution the
second preparation equation is the conic `x² - B q² = 4 (B h)²` in
`x = s² + B h` (see `Quartic.sourceGlobalSecondEquation_iff_norm`), which
always has the point `q = 0`, `x = 2 B h`; the `q ≠ 0` solutions are the
remaining points of that conic, subject to the descent condition that
`x - B h = s²` be a rational square.  That composite condition is a second
`2`-cover, of the same shape as the one characterized for `q = 0`.
-/

open Finset

namespace Quartic

/-! ## §1. The twist parameter `D = 17 (17 - b)` of a pole input -/

/-- The Kummer class through which the source's zero-preparation step asks for a
rational point: at the pole input `b` (with `0 < b < 17`) the source curve is
`E : y² = x (x - 17b)(x + 51b)` and the preparation step produces the quadratic
twist parameter `D = 17 (17 - b)` (the exceptional chart requires `D` itself to
be a square, see `Quartic.sourceZeroPreparation_exceptional_q_zero_iff`). -/
def sourcePoleTwistParam (b : ℚ) : ℚ := 17 * (17 - b)

/-- In the source interval the twist parameter is strictly positive. -/
theorem sourcePoleTwistParam_pos {b : ℚ} (hb0 : 0 < b) (hb17 : b < 17) :
    0 < sourcePoleTwistParam b := by
  have h17 : (0 : ℚ) < 17 := lt_trans hb0 hb17
  have h : 0 < 17 - b := by linarith
  exact mul_pos h17 h

/-- In the source interval the twist parameter is nonzero, so the twists below
are honest quadratic twists. -/
theorem sourcePoleTwistParam_ne_zero {b : ℚ} (hb0 : 0 < b) (hb17 : b < 17) :
    sourcePoleTwistParam b ≠ 0 := ne_of_gt (sourcePoleTwistParam_pos hb0 hb17)

/-- The second twist parameter `-3 D` is nonzero in the source interval. -/
theorem sourcePoleNegThreeTwistParam_ne_zero {b : ℚ} (hb0 : 0 < b) (hb17 : b < 17) :
    -3 * sourcePoleTwistParam b ≠ 0 :=
  mul_ne_zero (by norm_num) (sourcePoleTwistParam_ne_zero hb0 hb17)

/-- A negative rational is never a rational square. -/
theorem sourcePoleNot_isSquare_of_neg {x : ℚ} (hx : x < 0) : ¬ IsSquare x := by
  rintro ⟨r, hr⟩
  nlinarith [sq_nonneg r]

/-! ## §2. Points on the twists `y² = d · x (x - B)(x + 3B)` with square abscissa

The chart value of the residual is `d (τ² - B)(τ² + 3B)` with `d = D`; its
square class is exactly the obstruction “the twist of `E_B : y² = x (x - B)(x +
3B)` by the Kummer class `d` has a rational point whose abscissa is a rational
square”.  This is the same *shape* of condition as the source's “rational point
whose abscissa lies in `β ℚ^{×2}`” (with the twist class `D` playing the role of
`β`); §6 below records how the source's own normalization, which puts the
abscissas at `B` and `B s²`, feeds the preparation equations.

(The twist model `y² = d x (x - B)(x + 3B)` is isomorphic over `ℚ(√d)` to `E_B`,
and is isomorphic over `ℚ` to the model `d y² = x (x - B)(x + 3B)` by
`y ↦ d y`.  Multiplying `d` by a rational square does not change the square
class of `d (ρ² - B)(ρ² + 3B)`, so the condition is a condition on the twist
class only.) -/

/-- A rational point on the quadratic twist `y² = d · x (x - B)(x + 3B)` of the
source curve whose abscissa is a nonzero rational square `ρ²`. -/
def SourcePoleTwistSquarePoint (B d : ℚ) : Prop :=
  ∃ ρ y : ℚ, ρ ≠ 0 ∧ y ^ 2 = d * (ρ ^ 2 * (ρ ^ 2 - B) * (ρ ^ 2 + 3 * B))

/-- **Twist / square-class dictionary.**  A rational point with nonzero square
abscissa on the twist `y² = d · x (x - B)(x + 3B)` exists if and only if
`d (ρ² - B)(ρ² + 3B)` is a rational square for some `ρ ≠ 0`, i.e. if and only
if the quartic curve `y² = d (τ² - B)(τ² + 3B)` has a rational point with
`τ ≠ 0`.

Both directions are elementary ("divide or multiply by `ρ`"); no local or
global arithmetic input is used. -/
theorem sourcePoleTwistSquarePoint_iff_isSquare (B d : ℚ) :
    SourcePoleTwistSquarePoint B d ↔
      ∃ ρ : ℚ, ρ ≠ 0 ∧ IsSquare (d * ((ρ ^ 2 - B) * (ρ ^ 2 + 3 * B))) := by
  constructor
  · rintro ⟨ρ, y, hρ, hy⟩
    refine ⟨ρ, hρ, ⟨y / ρ, ?_⟩⟩
    have hρ2 : ρ * ρ ≠ 0 := mul_ne_zero hρ hρ
    have hy' : y * y = d * (ρ * ρ * (ρ * ρ - B) * (ρ * ρ + 3 * B)) := by
      simpa [pow_two, mul_assoc] using hy
    field_simp
    nlinarith [hy']
  · rintro ⟨ρ, hρ, ⟨w, hw⟩⟩
    refine ⟨ρ, ρ * w, hρ, ?_⟩
    have hw' : d * ((ρ ^ 2 - B) * (ρ ^ 2 + 3 * B)) = w * w := hw
    nlinarith [hw']

/-- A point on the twist which is not `2`-torsion: if `d ≠ 0`, `B > 0` and `B` is
not a rational square, then a point of the twist with nonzero square abscissa
has nonzero ordinate.  (If the ordinate vanished, the abscissa would be `0`, `B`
or `-3B`; the first is excluded by `ρ ≠ 0`, the second would make `B` a square,
and the third is negative.)

Consequently such a point is not a rational `2`-torsion point, and the twist
condition is a condition on rational points modulo `2 E(ℚ)`, i.e. on the
`2`-Selmer type invariant of the twist rather than on its torsion. -/
theorem sourcePoleTwistSquarePoint_y_ne_zero {B d ρ y : ℚ} (hd : d ≠ 0)
    (hB0 : 0 < B) (hB : ¬ IsSquare B) (hρ : ρ ≠ 0)
    (hy : y ^ 2 = d * (ρ ^ 2 * (ρ ^ 2 - B) * (ρ ^ 2 + 3 * B))) : y ≠ 0 := by
  intro hy0
  have hzero : d * (ρ ^ 2 * (ρ ^ 2 - B) * (ρ ^ 2 + 3 * B)) = 0 := by
    rw [← hy, hy0]; norm_num
  have hprod : ρ ^ 2 * (ρ ^ 2 - B) * (ρ ^ 2 + 3 * B) = 0 :=
    (mul_eq_zero.mp hzero).resolve_left hd
  rcases mul_eq_zero.mp hprod with h | h
  · rcases mul_eq_zero.mp h with h | h
    · have hsq : ρ * ρ = 0 := by rw [← pow_two]; exact h
      exact hρ (mul_self_eq_zero.mp hsq)
    · exact hB ⟨ρ, by nlinarith [h]⟩
  · nlinarith [sq_nonneg ρ, hB0, h]

/-! ## §3. The twist parameter is the one-variable condition's parameter

`sourceGlobalTauValue b τ = 17 (17 - b)(τ² - 17b)(τ² + 3 · 17b)`, which is
`D · (τ² - B)(τ² + 3B)` with `D = 17 (17 - b)` and `B = 17 b`.  Hence the two
branches of `sourceGlobalTauCondition` are exactly the twist-point conditions
of §2 for the parameters `D` and `-3 D`. -/

/-- The one-variable value is `D (τ² - B)(τ² + 3B)`. -/
theorem sourceGlobalTauValue_eq_twistParam (b τ : ℚ) :
    sourceGlobalTauValue b τ =
      sourcePoleTwistParam b * ((τ ^ 2 - 17 * b) * (τ ^ 2 + 3 * (17 * b))) := by
  rw [sourceGlobalTauValue, sourcePoleTwistParam]
  ring

/-- The one-variable value at `τ = 0`: `-3 B² D`. -/
theorem sourceGlobalTauValue_zero (b : ℚ) :
    sourceGlobalTauValue b 0 = -3 * (17 * b) ^ 2 * sourcePoleTwistParam b := by
  rw [sourceGlobalTauValue, sourcePoleTwistParam]
  ring

/-- **The degenerate chart point `τ = 0` reads off the twist parameter itself.**
In the source interval `0 < b < 17` the one-variable condition at `τ = 0` is
equivalent to `D = 17 (17 - b)` being a rational square: the first branch
`IsSquare (D (0 - B)(0 + 3B)) = IsSquare (-3 B² D)` is impossible because the
value is negative, and the second branch
`IsSquare (-3 · (-3 B² D)) = IsSquare ((3B)² D)` is equivalent to `IsSquare D`
because `(3B)² = (51 b)²` is a square and `b ≠ 0`.

This is the branch in which the twist `T_D` is split (`D` is a square), and it
is exactly the source's exceptional chart `e = 1`
(`Quartic.sourceZeroPreparation_exceptional_q_zero_iff`); the chart value at
`τ = 0` is `e = -1/3 ≠ 1`, so it goes to the nonexceptional chart instead, and
the two descriptions agree (see
`sourcePoleTwistCondition_iff_q_zero`). -/
theorem sourceGlobalTauCondition_zero_iff (b : ℚ) (hb0 : 0 < b) (hb17 : b < 17) :
    sourceGlobalTauCondition b 0 ↔ IsSquare (sourcePoleTwistParam b) := by
  have hb : b ≠ 0 := ne_of_gt hb0
  have hD := sourcePoleTwistParam_pos hb0 hb17
  have hB : 0 < 17 * b := by positivity
  have hneg : -3 * (17 * b) ^ 2 * sourcePoleTwistParam b < 0 := by
    have : 0 < (17 * b) ^ 2 := by positivity
    nlinarith
  constructor
  · intro h
    rcases h with h | h
    · rw [sourceGlobalTauValue_zero] at h
      exact absurd h (sourcePoleNot_isSquare_of_neg hneg)
    · have hval : -3 * sourceGlobalTauValue b 0 =
          (3 * 17 * b) ^ 2 * sourcePoleTwistParam b := by
        rw [sourceGlobalTauValue_zero]; ring
      rw [hval] at h
      exact (sourceIsSquare_mul_sq_iff (b := 3 * 17 * b)
        (X := sourcePoleTwistParam b) (by positivity)).mp h
  · rintro h
    refine Or.inr ?_
    have hval : -3 * sourceGlobalTauValue b 0 =
        (3 * 17 * b) ^ 2 * sourcePoleTwistParam b := by
      rw [sourceGlobalTauValue_zero]; ring
    rw [hval]
    exact (sourceIsSquare_mul_sq_iff (b := 3 * 17 * b)
      (X := sourcePoleTwistParam b) (by positivity)).mpr h

/-- **Main dictionary: the one-variable condition is a twist-point condition.**
In the source interval `0 < b < 17`, some rational `τ` satisfies
`sourceGlobalTauCondition b τ` if and only if either `D = 17 (17 - b)` is a
rational square (the twist `T_D` is split), or the twist
`y² = D x (x - 17b)(x + 51b)` or the twist
`y² = -3 D x (x - 17b)(x + 51b)` has a rational point whose abscissa is a
nonzero rational square.

No simultaneity, no second parameter and no local input is involved: this is a
condition on one explicit elliptic curve at a time, i.e. a `2`-cover
(Selmer-type) condition. -/
theorem sourceGlobalTauCondition_iff_twistSquarePoint (b : ℚ) (hb0 : 0 < b)
    (hb17 : b < 17) :
    (∃ τ : ℚ, sourceGlobalTauCondition b τ) ↔
      IsSquare (sourcePoleTwistParam b) ∨
        SourcePoleTwistSquarePoint (17 * b) (sourcePoleTwistParam b) ∨
        SourcePoleTwistSquarePoint (17 * b) (-3 * sourcePoleTwistParam b) := by
  have hD := sourcePoleTwistParam_ne_zero hb0 hb17
  constructor
  · rintro ⟨τ, hτ⟩
    by_cases hτ0 : τ = 0
    · exact Or.inl ((sourceGlobalTauCondition_zero_iff b hb0 hb17).mp (hτ0 ▸ hτ))
    · rcases hτ with h | h
      · refine Or.inr (Or.inl ?_)
        refine (sourcePoleTwistSquarePoint_iff_isSquare (17 * b)
          (sourcePoleTwistParam b)).mpr ⟨τ, hτ0, ?_⟩
        rwa [← sourceGlobalTauValue_eq_twistParam]
      · refine Or.inr (Or.inr ?_)
        refine (sourcePoleTwistSquarePoint_iff_isSquare (17 * b)
          (-3 * sourcePoleTwistParam b)).mpr ⟨τ, hτ0, ?_⟩
        have hval : -3 * sourceGlobalTauValue b τ =
            -3 * sourcePoleTwistParam b * ((τ ^ 2 - 17 * b) *
              (τ ^ 2 + 3 * (17 * b))) := by
          rw [sourceGlobalTauValue_eq_twistParam]; ring
        rw [← hval]
        exact h
  · rintro (hD0 | h | h)
    · exact ⟨0, (sourceGlobalTauCondition_zero_iff b hb0 hb17).mpr hD0⟩
    · obtain ⟨ρ, hρ, hsq⟩ :=
        (sourcePoleTwistSquarePoint_iff_isSquare (17 * b)
          (sourcePoleTwistParam b)).mp h
      exact ⟨ρ, Or.inl (by rwa [sourceGlobalTauValue_eq_twistParam])⟩
    · obtain ⟨ρ, hρ, hsq⟩ :=
        (sourcePoleTwistSquarePoint_iff_isSquare (17 * b)
          (-3 * sourcePoleTwistParam b)).mp h
      refine ⟨ρ, Or.inr ?_⟩
      have hval : -3 * sourceGlobalTauValue b ρ =
          -3 * sourcePoleTwistParam b * ((ρ ^ 2 - 17 * b) *
            (ρ ^ 2 + 3 * (17 * b))) := by
        rw [sourceGlobalTauValue_eq_twistParam]; ring
      rw [hval]
      exact hsq

/-! ## §4. Consequences for the zero-preparation system and the residual -/

/-- The chart denominator `τ² + 3B` is positive in the source interval, so it is
never zero: the chart parametrization is never degenerate at the pole inputs. -/
theorem sourcePoleChartDenom_pos (b τ : ℚ) (hb0 : 0 < b) :
    0 < τ ^ 2 + 3 * (17 * b) := by
  nlinarith [sq_nonneg τ, hb0]

/-- The twist condition supplies prepared zero-preparation coordinates. -/
theorem sourceZeroPreparationEquations_of_twistCondition (b : ℚ) (hb0 : 0 < b)
    (hb17 : b < 17)
    (h : IsSquare (sourcePoleTwistParam b) ∨
      SourcePoleTwistSquarePoint (17 * b) (sourcePoleTwistParam b) ∨
      SourcePoleTwistSquarePoint (17 * b) (-3 * sourcePoleTwistParam b)) :
    ∃ e p₀ q s : ℚ, sourceZeroPreparationEquations b e p₀ q s := by
  obtain ⟨τ, hτ⟩ :=
    (sourceGlobalTauCondition_iff_twistSquarePoint b hb0 hb17).mpr h
  exact sourceZeroPreparationEquations_of_tauCondition b τ hb0 hb17
    (ne_of_gt (sourcePoleChartDenom_pos b τ hb0)) hτ

open SourcePoleAdmissible in
/-- **The twist form of the pole-realization premise.**  At every admissible
pole input, either the twist parameter is a rational square or one of the two
twists `T_D`, `T_-3D` carries a rational point with nonzero square abscissa. -/
def SourcePoleTwistRealizationPremise : Prop :=
  ∀ b : ℚ, SourcePoleAdmissible b →
    IsSquare (sourcePoleTwistParam b) ∨
      SourcePoleTwistSquarePoint (17 * b) (sourcePoleTwistParam b) ∨
      SourcePoleTwistSquarePoint (17 * b) (-3 * sourcePoleTwistParam b)

/-- The twist form of the premise implies the source's squarefree pole
realization residual.  (So the residual is implied by `2`-cover / rational-point
conditions on the two explicit twists, and any formalization of the source's
restricted-converse route only has to produce those points.) -/
theorem sourceSquarefreePoleRealizationResidual_of_twistRealizationPremise
    (h : SourcePoleTwistRealizationPremise) :
    sourceSquarefreePoleRealizationResidual :=
  sourceSquarefreePoleRealizationResidual_of_prepared fun b hAdm =>
    sourceZeroPreparationEquations_of_twistCondition b hAdm.b_pos hAdm.b_lt (h b hAdm)

/-- **Exact characterization of the `q = 0` zero-preparation system.**  In the
source interval `0 < b < 17`, prepared zero-preparation coordinates with `q = 0`
exist if and only if the twist parameter `17 (17 - b)` is a rational square or
one of the two twists `T_D`, `T_-3D` has a rational point with nonzero square
abscissa.

This is an equivalence of the source's constraint with a rational-point
condition on two explicit quadratic twists of `E : y² = x (x - 17b)(x + 51b)`,
obtained by combining the source's own `q = 0` case split
(`Quartic.sourceZeroPreparation_q_zero_iff`) with the twist dictionary of §2–§3.
The `q ≠ 0` solutions of the prepared system are not covered by this statement. -/
theorem sourcePoleTwistCondition_iff_q_zero (b : ℚ) (hb0 : 0 < b) (hb17 : b < 17) :
    (∃ e p₀ s : ℚ, sourceZeroPreparationEquations b e p₀ 0 s) ↔
      IsSquare (sourcePoleTwistParam b) ∨
        SourcePoleTwistSquarePoint (17 * b) (sourcePoleTwistParam b) ∨
        SourcePoleTwistSquarePoint (17 * b) (-3 * sourcePoleTwistParam b) := by
  have hb : b ≠ 0 := ne_of_gt hb0
  have hD := sourcePoleTwistParam_ne_zero hb0 hb17
  constructor
  · rintro ⟨e, p₀, s, hprep⟩
    have h0 := (sourceZeroPreparation_q_zero_iff b hb0 hb17).mp ⟨e, p₀, s, hprep⟩
    rcases h0 with hex | ⟨τ, hτD, hsq⟩
    · exact Or.inl hex
    · have hτ : sourceGlobalTauCondition b τ := by
        rcases hsq with h | h
        · exact Or.inl ((sourceGlobalChartClearing b τ hb hτD).mp h)
        · exact Or.inr ((sourceGlobalChartClearing_neg b τ hb hτD).mp h)
      exact (sourceGlobalTauCondition_iff_twistSquarePoint b hb0 hb17).mp
        ⟨τ, hτ⟩
  · rintro (hD0 | h | h)
    · obtain ⟨s, hprep⟩ :=
        (sourceZeroPreparation_exceptional_q_zero_iff b hb0 hb17).mpr hD0
      exact ⟨1, 0, s, hprep⟩
    · obtain ⟨ρ, hρ, hsq⟩ :=
        (sourcePoleTwistSquarePoint_iff_isSquare (17 * b)
          (sourcePoleTwistParam b)).mp h
      obtain ⟨e, p₀, s, _, hprep⟩ := sourceNonexceptional_q_zero_of_tauCondition
        b ρ hb0 hb17 (ne_of_gt (sourcePoleChartDenom_pos b ρ hb0))
        (Or.inl (by rwa [sourceGlobalTauValue_eq_twistParam]))
      exact ⟨e, p₀, s, hprep⟩
    · obtain ⟨ρ, hρ, hsq⟩ :=
        (sourcePoleTwistSquarePoint_iff_isSquare (17 * b)
          (-3 * sourcePoleTwistParam b)).mp h
      have hval : -3 * sourceGlobalTauValue b ρ =
          -3 * sourcePoleTwistParam b * ((ρ ^ 2 - 17 * b) *
            (ρ ^ 2 + 3 * (17 * b))) := by
        rw [sourceGlobalTauValue_eq_twistParam]; ring
      obtain ⟨e, p₀, s, _, hprep⟩ := sourceNonexceptional_q_zero_of_tauCondition
        b ρ hb0 hb17 (ne_of_gt (sourcePoleChartDenom_pos b ρ hb0))
        (Or.inr (by rw [hval]; exact hsq))
      exact ⟨e, p₀, s, hprep⟩

/-! ## §5. The condition is not vacuous at a non-admissible input

The twist dictionary is an equivalence, so it can be evaluated at concrete
inputs.  At `b = 1` (which lies in the source interval but is not admissible)
the degenerate chart point `τ = 0` does not satisfy the one-variable condition:
`sourceGlobalTauValue 1 0 = -14739` is negative, and
`-3 · sourceGlobalTauValue 1 0 = 204² · 17` has odd `17`-adic valuation.  So the
`τ = 0` branch of `sourceGlobalTauCondition` is genuinely restricted by the
arithmetic of `D = 17 (17 - b)`, not automatic. -/

/-- At `b = 1` the first branch at `τ = 0` fails for a sign reason. -/
theorem sourceGlobalTauValue_one_zero_neg :
    ¬ IsSquare (sourceGlobalTauValue 1 0) := by
  have h : sourceGlobalTauValue 1 0 = -(235824 : ℚ) := by
    norm_num [sourceGlobalTauValue]
  rw [h]
  exact sourcePoleNot_isSquare_of_neg (by norm_num)

/-- At `b = 1` the second branch at `τ = 0` fails: the value is
`204² · 17`, and `17` is not a rational square because its `17`-adic valuation
is odd. -/
theorem sourceGlobalNegThreeTauValue_one_zero_not_isSquare :
    ¬ IsSquare (-3 * sourceGlobalTauValue 1 0) := by
  have h : -3 * sourceGlobalTauValue 1 0 = (204 : ℚ) ^ 2 * 17 := by
    norm_num [sourceGlobalTauValue]
  rw [h]
  intro hsq
  have h17 : IsSquare (17 * (1 : ℚ)) := by
    simpa using
      (sourceIsSquare_mul_sq_iff (b := 204) (X := (17 : ℚ)) (by norm_num)).mp hsq
  exact sourceSeventeenMul_not_isSquare 1 (by norm_num) ⟨1, by norm_num⟩ h17

/-- Hence the degenerate chart point `τ = 0` is not a solution at `b = 1`. -/
theorem sourceGlobalTauCondition_one_zero :
    ¬ sourceGlobalTauCondition 1 0 := by
  rintro (h | h)
  · exact sourceGlobalTauValue_one_zero_neg h
  · exact sourceGlobalNegThreeTauValue_one_zero_not_isSquare h


/-! ## §6. The source's `preparation-zero-bridge` conversion

The manuscript (`lem:original-seven-simultaneous-realization`, Glazer *quartic*
v9/v11, in the paragraph beginning “To make the conversion explicit”)
normalizes a pair of realization points to abscissas `B` and `B s²` with
`s ≠ 0`, on the curves `E_{e₀} : y² = x (x - e₀)(x + 3e₀)` and `E_{e₀V}`
respectively, and then sets

  `e = e₀ / B`,  `p = y₁ / B`,  `q = y₂ / (B² s)`,  `h = e (B - b²)`

and observes that the two curve equations become

  `p² = B (1 - e)(1 + 3e)`   and   `B q² = (s² - B h)(s² + 3 B h)`,

i.e. exactly `Quartic.sourceZeroPreparationEquations b e p q s` at `B = 17 b`.
The manuscript uses `e₀ V = B² h` in the second computation; in the statement
below that hypothesis is written out as
`e₀ V = B² · ((e₀ / B) · (B - b²))`.

The lemma verifies this conversion as an algebraic identity, i.e. it produces
prepared coordinates from the source's two-point data.  Two remarks:

* the source's points have nonzero abscissa, so `y₂ ≠ 0`, so `q ≠ 0`: the
  source's construction lands in the `q ≠ 0` branch of the prepared system,
  which the `q = 0` characterization of §4 does not cover.  (That is why §4
  alone does not discharge the residual, and why `q ≠ 0` is the branch that
  carries the source's actual simultaneous-realization content.)
* the only arithmetic content of the source's step is the existence of the two
  points; the passage from them to the preparation equations is the identity
  proved here. -/

/-- **The source's `preparation-zero-bridge` conversion.**  Two rational points
of the source's curve family, with abscissas `B = 17 b` and `B s²` (`s ≠ 0`),
on `E_{e₀} : y² = x (x - e₀)(x + 3e₀)` and `E_{e₀V}`, together with the
normalization `e₀ V = B² h` (`h = e (B - b²)`, `e = e₀ / B` of the source),
produce prepared zero-preparation coordinates
`(e, p₀, q, s) = (e₀/B, y₁/B, y₂/(B² s), s)`, with `q ≠ 0`. -/
theorem sourceZeroPreparationEquations_of_twoPointData (b e₀ V s y₁ y₂ : ℚ)
    (hb : b ≠ 0) (hs : s ≠ 0) (hy₂ : y₂ ≠ 0)
    (h1 : y₁ ^ 2 = (17 * b) * ((17 * b) - e₀) * ((17 * b) + 3 * e₀))
    (h2 : y₂ ^ 2 = ((17 * b) * s ^ 2) * (((17 * b) * s ^ 2) - e₀ * V) *
      (((17 * b) * s ^ 2) + 3 * (e₀ * V)))
    (hV : e₀ * V = (17 * b) ^ 2 * ((e₀ / (17 * b)) * ((17 * b) - b ^ 2))) :
    ∃ e p₀ q : ℚ, q ≠ 0 ∧ sourceZeroPreparationEquations b e p₀ q s := by
  have hB : (17 : ℚ) * b ≠ 0 := by
    have h17 : (17 : ℚ) ≠ 0 := by norm_num
    exact mul_ne_zero h17 hb
  have hB2 : ((17 : ℚ) * b) ^ 2 * s ≠ 0 := mul_ne_zero (pow_ne_zero 2 hB) hs
  have hq : y₂ / ((17 * b) ^ 2 * s) ≠ 0 := div_ne_zero hy₂ hB2
  refine ⟨e₀ / (17 * b), y₁ / (17 * b), y₂ / ((17 * b) ^ 2 * s), hq, ?_⟩
  have hVs : e₀ * V = (17 * b) * ((17 * b) * ((e₀ / (17 * b)) * ((17 * b) - b ^ 2))) := by
    rw [hV]; field_simp
  have hstep : (17 * b) * (y₂ / ((17 * b) ^ 2 * s)) ^ 2 * (17 * b) ^ 2 =
      ((17 * b) * s ^ 2 - e₀ * V) * ((17 * b) * s ^ 2 + 3 * (e₀ * V)) := by
    field_simp
    nlinarith [h2]
  have hq2 : (17 * b) * (y₂ / ((17 * b) ^ 2 * s)) ^ 2 =
      ((17 * b) * s ^ 2 - e₀ * V) * ((17 * b) * s ^ 2 + 3 * (e₀ * V)) /
        (17 * b) ^ 2 := by
    rw [eq_div_iff (pow_ne_zero 2 hB)]
    linarith [hstep]
  have hexpand : ((17 * b) * s ^ 2 - e₀ * V) * ((17 * b) * s ^ 2 + 3 * (e₀ * V)) /
        (17 * b) ^ 2 =
      (s ^ 2 - (17 * b) * ((e₀ / (17 * b)) * ((17 * b) - b ^ 2))) *
        (s ^ 2 + 3 * ((17 * b) * ((e₀ / (17 * b)) * ((17 * b) - b ^ 2)))) := by
    rw [hVs]
    field_simp
  dsimp [sourceZeroPreparationEquations]
  rw [hq2, hexpand]
  constructor
  · field_simp
    nlinarith [h1]
  · ring


/-! ## §7. The finite part of the source's simultaneous-realization descent

`lem:original-seven-simultaneous-realization` (Glazer *quartic* v11, lines
7780-7880) is proved in the manuscript by an `𝔽₂` symbol-matrix descent.  Its
only inputs outside Selmer-group theory are the following three facts about the
reduced symbol matrix

  `M₀ = [[D, C], [Cᵗ, 0]]`,   `1ᵗ D 1 = 1`,

where `C` is the symbol matrix between the support `B₀` of `β` and the `d - 1`
extra prime slots (whose columns are `eᵢ + e_d`, so even-sum), and `D` is the
`B₀`-by-`B₀` block after deleting `q₀`:

* the columns of `C` span the even-sum hyperplane (so `Cᵗ 1 = 0` and
  `ker Cᵗ = span 1`),
* `C` is injective (its columns are linearly independent),
* `1ᵗ D 1 = 1`.

The manuscript then argues: if `M₀ (x, y)ᵗ = 0`, the second block row gives
`Cᵗ x = 0`, hence `x = c · 1`; the first block row dotted with `1` then gives
`c = 0`; injectivity of `C` gives `y = 0`.  This is pure finite `𝔽₂` linear
algebra, and it is proved below under exactly those three hypotheses (plus the
two block-row equations), with no Selmer theory, no local conditions, and no
hidden assumption: the lemma is *not* a restatement of the conclusion, since
its hypotheses are the matrix-theoretic content `col C = 1^⊥`, `C` injective,
`1ᵗ D 1 = 1`.  It is the `det M₀ = 1` input to the manuscript's multilinear
determinant argument (the remaining step, "each free `q₀`-`J` bit toggles one
diagonal entry, so some Boolean choice makes the enlarged determinant nonzero",
is a separate multilinear-algebra step that is not formalized here).

Note that this is a step of the *source's* simultaneous-realization proof.  The
step of *that* proof which is not available here — passing from a two-Selmer
class to an actual rational point — is exactly where `hyp:RC` is used in the
manuscript (via `r + dim Ш[2] = 1`, Cassels–Tate, and `r + t = 1`). -/

/-- **`𝔽₂` nonsingularity of the reduced symbol matrix.**  Let `C` be an
`n × m` matrix over `ZMod 2` whose columns all have even sum (`Cᵗ 1 = 0`) and
whose transpose has kernel the constant vectors (`ker Cᵗ = span 1`), and which
is injective; let `D` be `n × n` with `1ᵗ D 1 = 1`.  Then the block matrix
`[[D, C], [Cᵗ, 0]]` is nonsingular: its kernel is trivial.

The hypotheses are those of `col C = 1^⊥` with `C` injective -- the shape
produced by the manuscript's `Cᵗ = ` columns `eᵢ + e_d`. -/
theorem sourceReducedSymbolMatrix_nonsingular {n m : ℕ}
    (D : Fin n → Fin n → ZMod 2) (C : Fin n → Fin m → ZMod 2)
    (hC_inj : ∀ y : Fin m → ZMod 2, (∀ i, ∑ j, C i j * y j = 0) → ∀ j, y j = 0)
    (hC_sums : ∀ j, ∑ i, C i j = 0)
    (hC_ker : ∀ x : Fin n → ZMod 2, (∀ j, ∑ i, C i j * x i = 0) → ∃ c, ∀ i, x i = c)
    (hD : ∑ i, ∑ j, D i j = 1)
    (x : Fin n → ZMod 2) (y : Fin m → ZMod 2)
    (h1 : ∀ i, (∑ j, D i j * x j) + (∑ j, C i j * y j) = 0)
    (h2 : ∀ j, ∑ i, C i j * x i = 0) :
    (∀ i, x i = 0) ∧ ∀ j, y j = 0 := by
  obtain ⟨c, hc⟩ := hC_ker x h2
  have hA : ∑ i, ∑ j, D i j * x j = c := by
    calc ∑ i, ∑ j, D i j * x j = ∑ i, ∑ j, D i j * c := by
          refine sum_congr rfl ?_; intro i _; refine sum_congr rfl ?_; intro j _
          rw [hc j]
      _ = ∑ i, (∑ j, D i j) * c := by
          refine sum_congr rfl ?_; intro i _; rw [sum_mul]
      _ = (∑ i, ∑ j, D i j) * c := by rw [sum_mul]
      _ = c := by rw [hD, one_mul]
  have hB : ∑ i, ∑ j, C i j * y j = 0 := by
    rw [sum_comm]
    have hzero : ∀ j, (∑ i, C i j * y j) = 0 := by
      intro j
      rw [← sum_mul, hC_sums j, zero_mul]
    simp [hzero]
  have htot : (∑ i, (∑ j, D i j * x j)) + (∑ i, ∑ j, C i j * y j) = 0 := by
    rw [← sum_add_distrib]
    simp [h1]
  rw [hA, hB, add_zero] at htot
  have hc0 : c = 0 := htot
  refine ⟨fun i => ?_, ?_⟩
  · rw [hc i, hc0]
  · apply hC_inj
    intro i
    have hx0 : ∑ j, D i j * x j = 0 := by simp [hc, hc0]
    have hi := h1 i
    rw [hx0, zero_add] at hi
    exact hi
end Quartic
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
