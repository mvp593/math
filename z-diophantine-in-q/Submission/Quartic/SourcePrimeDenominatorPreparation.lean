/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import Quartic.SourcePrimeDetectorRealization
import Quartic.SourceDetectorContacts
import Quartic.SourceDetectorPoleInputPreparation

/-!
# Denominator preparation for the three detector scales

The quartic's simultaneous-completeness section
(`quartic262_20261110_v21.tex`, lines 860–885) fixes a positive integer `D₀`
before selecting primes:

> Choose a fixed positive integer `D₀` clearing all contact coefficients
> `D₀²θ/a_*` and sufficiently divisible at the prepared primes, including `Σ`,
> and the prime divisors of the scales. In the prime pattern write
> `λ = u/(D₀²w²)`. … Thus `v_p(λ) ≤ -2v_p(D₀)` there. Make this upper bound
> low enough that `t_* = a_* λ` has valuation below zero and all nonzero
> contacts. Then `v_p(δ) = v_p(t_*)`.

The prime-selection manuscript supplies the finite combinatorial statement
(`prime_selection_20261109_v12.tex`, Lemma `lem:denominator`): for a finite set
`S` of primes and fixed nonzero rationals `a_1, …, a_s` there is a positive
integer `D`, also satisfying any prescribed finite set of divisibility
conditions, such that for every prime `u ∉ S` and every positive integer `w`
the numbers `λ = u/(D²w²)`, `t_i = a_i λ`, `δ_i = t_i - 1` satisfy
`v_p(δ_i) = v_p(t_i) < 0` for all `p ∈ S` and all `i`.

`Quartic/SourcePadic.lean` already proves the general finite-set existence
(`sourceCommonDenominator_exists`,
`sourceCommonDenominator_nat_of_valuation_bound`,
`sourceCommonDenominator_nat_with_factors`) and the single-place valuation
conclusion (`sourceDenominatorPrepared_local_valuation`,
`sourceDenominatorPrepared_finite_places`,
`sourceDenominatorPrepared_exists`) for *one* coefficient `a` and the strict
bound `2 v_p D > v_p a`. That gives `v_p(t) < 0` but **not** the *quantitative
depth* the v21 finite preparation needs: the exact thresholds

`v₂ δ ≤ -4`, `v₃ δ ≤ -1`, `v₁₇ δ ≤ -1`

(`Quartic/SourceDetectorWitnessPreparation.lean`,
`Quartic/SourceDetectorPoleInputPreparation.lean`), which are precisely the
hypotheses of `sourceDetectorPreparation_two_three_seventeen` and
`sourceDetectorPoleInput_admissible`.

This file constructs the denominator with the required *margin* and proves the
depth thresholds unconditionally for the three detector scales.

## Content

* **Marginal denominator existence.** `sourceValuationBoundShift` gives a
  uniform integer bound for `v_p a + m p` over a finite coefficient set.
  `sourceCommonDenominator_scale` records
  `sourceCommonDenominator_nat_of_valuation_bound` to record the *numerical*
  output `B ≤ v_p d` (not only the strict inequality against `v_p a`), and
  `sourceCommonDenominator_scale_with_factors` additionally imposes any
  prescribed finite set of natural divisibility conditions — the
  “prescribed divisibility conditions” clause of the selection lemma.
  `sourcePrimeDenominator_exists` is the resulting preparation:
  `v_p a + m p < 2 v_p D` for every `p ∈ S` and `a ∈ A`, i.e. the stage is set
  for a valuation *at most* `-m p`.

* **One place at a time.** `sourcePrimeDenominator_valuation` turns the margin
  `v_p a + m < 2 v_p D`, together with `v_p u = 0` (the prime `u` itself) and
  `0 ≤ v_p w` (a positive integer second coordinate), into
  `v_p δ = v_p t ≤ -m`. These are the v12 conclusions (`< 0`, equality of
  valuations) *plus* the quantitative depth.

* **The three detector scales at `2, 3, 17`.**
  `sourceThreeDetectorScale_depths` produces a single `D` such that for every
  prime `u` outside `S` and every positive integer `w`, all three scales
  `a 0, a 1, a 2` satisfy `v_p δ_j ≤ -m p` at every `p ∈ S`, and in particular
  the thresholds `-4, -1, -1` at `2, 3, 17`.
  `sourceThreeDetectorScale_prepared` adds the square-unit conclusion: the
  normalized detector weight `R` of every scale is simultaneously a local
  square and a local unit at `2`, `3`, `17`.
  `sourceThreeDetectorScale_prepared_with_factors` also imposes prescribed
  divisibility conditions on `D` (the prime divisors of the scales, `Σ`),
  and `sourceThreeScalePrepared_of_margin` is the same package at an arbitrary
  denominator carrying the margin.  `sourceThreeDetectorScale_nonvacuous`
  records that the avoidance condition `u ∉ S` is satisfiable for every `w`.

* **The quartic instance.** The manuscript's three positive square scales
  `a₀ = 1`, `a₁ = S₀²`, `a₂ = (S₀ + S₁)²` are `sourceManuscriptScales S₀ S₁`,
  and `sourceManuscriptScales_prepared` spells the preparation out for them.
  The stored detector contact arguments
  `Detector.contactArgument x = (x 33, x 151, x 216)` are the same three scales
  up to the common factor `θ₀ = x 33`
  (`contactArgument_eq_mul_manuscriptScales`, from
  `Detector.contactArgument_scale`).

* **Unit rescaling.** `sourceDetectorPerturbation_unit_mul` shows that
  multiplying the scale by a `p`-adic unit does not change the depth of `δ`
  (once `v_p δ < 0`), and `SourceDetectorDepths.of_unit_mul` transfers the
  three thresholds.  `sourceContactArgument_depths` therefore carries the
  thresholds from the manuscript scales to the stored contact arguments
  themselves, assuming only that `θ₀` is a unit at `2, 3, 17`.  (The local
  *square class* of `sourceContactWeight` is **not** transferred: the weight
  depends on the contact offsets `D²θ/a`, which change under rescaling of `a`.)

* **Admissibility without depth hypotheses.**
  `sourceDetectorPoleInput_admissible_of_preparedScales` is
  `sourceDetectorPoleInput_admissible` with the three depth hypotheses
  `hδ2, hδ3, hδ17` *removed*: they are derived from the constructed `D` and the
  prime-pattern data (`u` a prime outside `S`, `w > 0`). The remaining displayed
  inputs of that theorem (real size `0 < R`, `R ≤ 16`, `1 ≤ Tr(W⁻¹)`, the exact
  trace orders, the positivity at contact primes, and the row bridge `hbridge`)
  are retained unchanged.

## What is not proved here

* **The prime selection.** The analytic weighted-sieve input producing the
  primes `u, w` is still not formalized; only the *avoidance* conditions are
  used: `u` is a prime outside the finite prepared set `S` (so `v_p u = 0`
  there) and `w` is a positive integer (so `v_p w ≥ 0`). This is exactly the
  shape in which the selection theorem outputs its data.
* **The reciprocal-trace orders `v₂(Tr W⁻¹) = 1`,
  `v₃(Tr W⁻¹) = v₁₇(Tr W⁻¹) = 0`, the real-size bounds and the contact
  positivity `hpos`.** These are not consequences of the denominator
  preparation and stay explicit hypotheses. In particular the trace is only
  available through the *real-valued* packed factors of
  `Quartic/SourceDetectorRealPreparation.lean` (`packedFactor`,
  `packedProduct`, `reciprocalTrace` are `ℝ`-valued and enter through
  `supNorm` bounds), so no `p`-adic trace order follows from them; the `p`-adic
  replacement `sourceTrace_lower_bound_of_two_places` of
  `Quartic/SourcePadic.lean` takes the two local places as hypotheses.
* **`OldRows`, `SourceRowsComplete`, `SourceRowsSound` and
  `sourcePolePreparedRealizationPremise`.** Nothing here constructs a witness
  or concludes the prepared realization.
-/

namespace Quartic

open Quartic.Detector

/-! ## 1. Integer arguments and their valuations -/

/-- A natural number has nonnegative `p`-adic valuation.  This is the `w ≥ 0`
hypothesis of the denominator-preparation lemma: the second coordinate of the
prime pattern is a positive *integer*. -/
theorem padicValRat_nat_nonneg (p n : ℕ) [Fact p.Prime] :
    0 ≤ padicValRat p ((n : ℚ)) := by
  rw [padicValRat.of_nat]
  exact Int.natCast_nonneg _

/-- A prime outside the prepared set is a unit at every prime of that set.  This
is the `u ∉ S` hypothesis of the denominator-preparation lemma in the form the
valuation computation consumes. -/
theorem padicValRat_nat_prime_unit_of_not_mem {S : Finset ℕ} {p u : ℕ}
    [Fact p.Prime] (hu : u.Prime) (hpS : p ∈ S) (huS : u ∉ S) :
    padicValRat p ((u : ℚ)) = 0 :=
  padicValRat_nat_prime_unit (p := p) hu fun h => huS (h ▸ hpS)

/-! ## 2. A denominator with a prescribed valuation margin -/

/-- A finite family of rational coefficients has a uniform integer upper bound
for `v_p a + m p`.  This is `sourceFiniteValuationBound` of
`Quartic/SourcePadic.lean` with the prescribed depths `m p` added. -/
theorem sourceValuationBoundShift (S : Finset ℕ) (A : Finset ℚ) (m : ℕ → ℕ) :
    ∃ B : ℕ, ∀ p ∈ S, ∀ a ∈ A, padicValRat p a + ((m p : ℕ) : ℤ) < (B : ℤ) := by
  obtain ⟨B₀, hB₀⟩ := sourceFiniteValuationBound S A
  refine ⟨B₀ + S.sup m + 1, ?_⟩
  intro p hp a ha
  have h1 : padicValRat p a < (B₀ : ℤ) := hB₀ p hp a ha
  have h2 : m p ≤ S.sup m := Finset.le_sup (f := m) hp
  have h3 : ((m p : ℕ) : ℤ) ≤ ((S.sup m : ℕ) : ℤ) := by exact_mod_cast h2
  have h4 : ((B₀ + S.sup m + 1 : ℕ) : ℤ) = (B₀ : ℤ) + ((S.sup m : ℕ) : ℤ) + 1 := by
    push_cast
    ring
  rw [h4]
  linarith

set_option linter.style.haveILetI false in
/-- **A common denominator with a numerical `p`-adic scale.**  The factorial
`(∑ p ∈ S, p) ^ B` has valuation at least `B` at every prime `p ∈ S`.

This is the numerical core of `sourceCommonDenominator_nat_of_valuation_bound`
of `Quartic/SourcePadic.lean`: that theorem uses the single inequality
`v_p a < B ≤ v_p d` to conclude `v_p a < 2 v_p d`, whereas the quantitative
margin `v_p a + m < 2 v_p d` needed for the fixed depths `m` needs the *value*
`B` of the valuation of the denominator, not just the strict comparison. -/
theorem sourceCommonDenominator_scale (S : Finset ℕ) (B : ℕ)
    (hprime : ∀ p ∈ S, Nat.Prime p) :
    ∃ d : ℕ, 0 < d ∧ ∀ p ∈ S, (B : ℤ) ≤ padicValRat p ((d : ℚ)) := by
  let M : ℕ := ∑ p ∈ S, p
  let d : ℕ := M.factorial ^ B
  refine ⟨d, by positivity, ?_⟩
  intro p hp
  letI : Fact (Nat.Prime p) := ⟨hprime p hp⟩
  have hpM : p ≤ M := by
    dsimp [M]
    exact Finset.single_le_sum (fun q _ => Nat.zero_le q) hp
  have hpdvd : p ∣ M.factorial := Nat.dvd_factorial (Nat.Prime.pos (hprime p hp)) hpM
  have hMpos : M.factorial ≠ 0 := Nat.factorial_ne_zero _
  have hmult : 1 ≤ multiplicity p M.factorial :=
    one_le_multiplicity_of_dvd hMpos hpdvd
  rw [padicValRat.of_nat, Nat.multiplicity_pow]
  exact_mod_cast (Nat.le_mul_of_pos_right B hmult)

set_option linter.style.haveILetI false in
/-- The marginal denominator can also satisfy any prescribed finite set of
natural divisibility conditions: multiply by the factorial of the sum of the
prescribed divisors, which does not decrease any valuation.  This is the
“prescribed divisibility conditions” clause of
`prime_selection_20261109_v12.tex`, Lemma `lem:denominator`. -/
theorem sourceCommonDenominator_scale_with_factors (S T : Finset ℕ) (B : ℕ)
    (hprime : ∀ p ∈ S, Nat.Prime p) (hT : ∀ t ∈ T, 0 < t) :
    ∃ d : ℕ, 0 < d ∧ (∀ t ∈ T, t ∣ d) ∧
      ∀ p ∈ S, (B : ℤ) ≤ padicValRat p ((d : ℚ)) := by
  obtain ⟨d₀, hd₀, hval₀⟩ := sourceCommonDenominator_scale S B hprime
  let M : ℕ := ∑ t ∈ T, t
  let f : ℕ := M.factorial
  let d : ℕ := d₀ * f
  refine ⟨d, Nat.mul_pos hd₀ (Nat.factorial_pos _), ?_, ?_⟩
  · intro t ht
    have htM : t ≤ M := by
      dsimp [M]
      exact Finset.single_le_sum (fun u hu => Nat.zero_le u) ht
    have htf : t ∣ f := Nat.dvd_factorial (hT t ht) htM
    exact dvd_mul_of_dvd_right htf d₀
  · intro p hp
    letI : Fact (Nat.Prime p) := ⟨hprime p hp⟩
    have hd₀q : (d₀ : ℚ) ≠ 0 := by exact_mod_cast hd₀.ne'
    have hfq : (f : ℚ) ≠ 0 := by exact_mod_cast (Nat.factorial_ne_zero M)
    have hfdval_nonneg : 0 ≤ padicValRat p ((f : ℚ)) := padicValRat_nat_nonneg p f
    have hvalD : padicValRat p ((d : ℚ)) =
        padicValRat p ((d₀ : ℚ)) + padicValRat p ((f : ℚ)) := by
      rw [show (d : ℚ) = (d₀ : ℚ) * (f : ℚ) by simp [d],
        padicValRat.mul hd₀q hfq]
    have hbase := hval₀ p hp
    rw [hvalD]
    linarith

/-- **Denominator preparation with prescribed depth.**  For a finite set `S` of
primes, a finite set `A` of rational coefficients and prescribed depths
`m : ℕ → ℕ` there is a positive integer `D` with

`v_p a + m p < 2 v_p D`  for every `p ∈ S` and `a ∈ A`.

This is Lemma `lem:denominator` of `prime_selection_20261109_v12.tex` with the
quantity the v21 preparation actually uses: not merely a negative valuation of
`t = a u/(D²w²)`, but one of depth at least `m p`. -/
theorem sourcePrimeDenominator_exists (S : Finset ℕ) (A : Finset ℚ) (m : ℕ → ℕ)
    (hprime : ∀ p ∈ S, Nat.Prime p) :
    ∃ D : ℕ, 0 < D ∧ ∀ p ∈ S, ∀ a ∈ A,
      padicValRat p a + ((m p : ℕ) : ℤ) < 2 * padicValRat p ((D : ℚ)) := by
  obtain ⟨B, hB⟩ := sourceValuationBoundShift S A m
  obtain ⟨d, hd, hval⟩ := sourceCommonDenominator_scale S B hprime
  refine ⟨d, hd, fun p hp a ha => ?_⟩
  have hBle := hval p hp
  have hshift := hB p hp a ha
  have hB0 : (0 : ℤ) ≤ (B : ℤ) := Int.natCast_nonneg _
  linarith

/-- The same preparation with prescribed finite divisibility conditions on the
denominator. -/
theorem sourcePrimeDenominator_exists_with_factors (S T : Finset ℕ) (A : Finset ℚ)
    (m : ℕ → ℕ) (hprime : ∀ p ∈ S, Nat.Prime p) (hT : ∀ t ∈ T, 0 < t) :
    ∃ D : ℕ, 0 < D ∧ (∀ t ∈ T, t ∣ D) ∧ ∀ p ∈ S, ∀ a ∈ A,
      padicValRat p a + ((m p : ℕ) : ℤ) < 2 * padicValRat p ((D : ℚ)) := by
  obtain ⟨B, hB⟩ := sourceValuationBoundShift S A m
  obtain ⟨d, hd, hdiv, hval⟩ :=
    sourceCommonDenominator_scale_with_factors S T B hprime hT
  refine ⟨d, hd, hdiv, fun p hp a ha => ?_⟩
  have hBle := hval p hp
  have hshift := hB p hp a ha
  have hB0 : (0 : ℤ) ≤ (B : ℤ) := Int.natCast_nonneg _
  linarith

/-! ## 3. The valuation conclusion at one prepared prime -/

/-- **The single-place conclusion, with depth.**  Let `u` be a prime outside the
prepared set (so `v_p u = 0`) and `w` a positive integer (so `v_p w ≥ 0`).  If
the denominator carries the margin `v_p a + m < 2 v_p D`, then

`t = a · (u / (D² w²))` has `v_p t ≤ -m`, and `δ = t - 1` has
`v_p δ = v_p t ≤ -m`.

The equality `v_p δ = v_p t` is the v12 conclusion
(`padicValRat_sub_one_of_neg`, once `v_p t < 0` is known); the *depth* `-m`
comes from the margin in the choice of `D`. -/
theorem sourcePrimeDenominator_valuation {p : ℕ} [Fact p.Prime] {D : ℕ} {a u w : ℚ} {m : ℕ}
    (hD : D ≠ 0) (ha : a ≠ 0) (hu : u ≠ 0) (hw : w ≠ 0)
    (huv : padicValRat p u = 0) (hwv : 0 ≤ padicValRat p w)
    (hDv : padicValRat p a + ((m : ℕ) : ℤ) < 2 * padicValRat p ((D : ℚ))) :
    padicValRat p (a * (u / ((D : ℚ) ^ 2 * w ^ 2))) ≤ -((m : ℕ) : ℤ) ∧
      padicValRat p (a * (u / ((D : ℚ) ^ 2 * w ^ 2)) - 1) =
        padicValRat p (a * (u / ((D : ℚ) ^ 2 * w ^ 2))) ∧
      padicValRat p (a * (u / ((D : ℚ) ^ 2 * w ^ 2)) - 1) ≤ -((m : ℕ) : ℤ) := by
  have hDq : (D : ℚ) ≠ 0 := by exact_mod_cast hD
  have hD2 : (D : ℚ) ^ 2 ≠ 0 := pow_ne_zero 2 hDq
  have hw2 : w ^ 2 ≠ 0 := pow_ne_zero 2 hw
  have hden : (D : ℚ) ^ 2 * w ^ 2 ≠ 0 := mul_ne_zero hD2 hw2
  have hval : padicValRat p (a * (u / ((D : ℚ) ^ 2 * w ^ 2))) =
      padicValRat p a - 2 * padicValRat p ((D : ℚ)) - 2 * padicValRat p w := by
    rw [padicValRat.mul ha (div_ne_zero hu hden), padicValRat.div hu hden,
      padicValRat.mul hD2 hw2, padicValRat.pow, padicValRat.pow, huv]
    ring
  have hneg : padicValRat p (a * (u / ((D : ℚ) ^ 2 * w ^ 2))) < 0 := by
    rw [hval]
    linarith
  refine ⟨?_, padicValRat_sub_one_of_neg p _ hneg, ?_⟩
  · rw [hval]
    linarith
  · rw [padicValRat_sub_one_of_neg p _ hneg, hval]
    linarith

/-! ## 4. The three detector scales at `2`, `3`, `17` -/

/-- The exact depths the v21 finite preparation requires at the three prepared
primes: `4` at `2` (so that every factor is `≡ 1 mod 8`) and `1` at `3` and
`17` (so that every factor is `≡ 1` modulo the prime).  Read off
`sourceDetectorPerturbation_factor_depth_two/three/seventeen`. -/
def sourceDetectorPreparationDepth (p : ℕ) : ℕ := if p = 2 then 4 else 1

theorem sourceDetectorPreparationDepth_two : sourceDetectorPreparationDepth 2 = 4 := rfl

theorem sourceDetectorPreparationDepth_three : sourceDetectorPreparationDepth 3 = 1 := by
  norm_num [sourceDetectorPreparationDepth]

theorem sourceDetectorPreparationDepth_seventeen : sourceDetectorPreparationDepth 17 = 1 := by
  norm_num [sourceDetectorPreparationDepth]

theorem sourceDetectorPreparationDepth_pos (p : ℕ) : 0 < sourceDetectorPreparationDepth p := by
  unfold sourceDetectorPreparationDepth
  split_ifs <;> norm_num

/-- The three depth thresholds of the v21 finite preparation on the normalized
detector perturbation `δ = a · u / (D² w²) - 1` of a single detector scale. -/
def SourceDetectorDepths (D : ℕ) (a u w : ℚ) : Prop :=
  padicValRat 2 (sourceDetectorPerturbation D a u w) ≤ -4 ∧
    padicValRat 3 (sourceDetectorPerturbation D a u w) ≤ -1 ∧
      padicValRat 17 (sourceDetectorPerturbation D a u w) ≤ -1

/-- The local square-unit content of the v21 finite preparation on the
normalized detector weight `R = sourceContactWeight D a u w` of a single
detector scale: a local square at `2, 3, 17`, and a local unit there. -/
def SourceDetectorSquareUnit (D : ℕ) (a u w : ℚ) : Prop :=
  IsSquare (algebraMap ℚ (Padic 2) (sourceContactWeight D a u w)) ∧
    IsSquare (algebraMap ℚ (Padic 3) (sourceContactWeight D a u w)) ∧
      IsSquare (algebraMap ℚ (Padic 17) (sourceContactWeight D a u w)) ∧
        padicValRat 2 (sourceContactWeight D a u w) = 0 ∧
          padicValRat 3 (sourceContactWeight D a u w) = 0 ∧
            padicValRat 17 (sourceContactWeight D a u w) = 0

set_option linter.style.haveILetI false in
/-- **The prepared-scale bundle.**  If `D` carries the margin
`v_p a + m p < 2 v_p D` at every `p ∈ S`, then for every prime `u` outside `S`
and every positive integer `w` the scale `a` satisfies both the v12 valuation
conclusions at every `p ∈ S` and the depth bound `v_p δ ≤ -m p`. -/
theorem sourcePreparedScale_bundle {S : Finset ℕ} (hprime : ∀ p ∈ S, Nat.Prime p)
    {D : ℕ} (hD : D ≠ 0) {a : ℚ} (ha : a ≠ 0)
    (hDv : ∀ p ∈ S,
      padicValRat p a + ((sourceDetectorPreparationDepth p : ℕ) : ℤ) <
        2 * padicValRat p ((D : ℚ)))
    {u w : ℕ} (huprime : u.Prime) (huS : u ∉ S) (hw : 0 < w) :
    (∀ p ∈ S,
        padicValRat p (a * ((u : ℚ) / ((D : ℚ) ^ 2 * (w : ℚ) ^ 2))) < 0 ∧
          padicValRat p (a * ((u : ℚ) / ((D : ℚ) ^ 2 * (w : ℚ) ^ 2)) - 1) =
            padicValRat p (a * ((u : ℚ) / ((D : ℚ) ^ 2 * (w : ℚ) ^ 2)))) ∧
      (∀ p ∈ S,
        padicValRat p (sourceDetectorPerturbation D a (u : ℚ) (w : ℚ)) ≤
          -((sourceDetectorPreparationDepth p : ℕ) : ℤ)) := by
  have huq : (u : ℚ) ≠ 0 := by exact_mod_cast huprime.ne_zero
  have hwq : (w : ℚ) ≠ 0 := by exact_mod_cast hw.ne'
  have hlt : ∀ p ∈ S, -((sourceDetectorPreparationDepth p : ℕ) : ℤ) < 0 := by
    intro p _
    have hpos : (0 : ℤ) < ((sourceDetectorPreparationDepth p : ℕ) : ℤ) := by
      exact_mod_cast sourceDetectorPreparationDepth_pos p
    linarith
  have key : ∀ p ∈ S,
      padicValRat p (a * ((u : ℚ) / ((D : ℚ) ^ 2 * (w : ℚ) ^ 2))) ≤
          -((sourceDetectorPreparationDepth p : ℕ) : ℤ) ∧
        padicValRat p (a * ((u : ℚ) / ((D : ℚ) ^ 2 * (w : ℚ) ^ 2)) - 1) =
          padicValRat p (a * ((u : ℚ) / ((D : ℚ) ^ 2 * (w : ℚ) ^ 2))) := by
    intro p hp
    letI : Fact (Nat.Prime p) := ⟨hprime p hp⟩
    obtain ⟨h1, h2, -⟩ := sourcePrimeDenominator_valuation (p := p) (D := D) (a := a)
      (u := (u : ℚ)) (w := (w : ℚ)) (m := sourceDetectorPreparationDepth p) hD ha huq hwq
      (padicValRat_nat_prime_unit_of_not_mem huprime hp huS)
      (padicValRat_nat_nonneg p w) (hDv p hp)
    exact ⟨h1, h2⟩
  refine ⟨fun p hp => ?_, fun p hp => ?_⟩
  · obtain ⟨h1, h2⟩ := key p hp
    exact ⟨lt_of_le_of_lt h1 (hlt p hp), h2⟩
  · obtain ⟨h1, h2⟩ := key p hp
    have heq : sourceDetectorPerturbation D a (u : ℚ) (w : ℚ) =
        a * ((u : ℚ) / ((D : ℚ) ^ 2 * (w : ℚ) ^ 2)) - 1 := rfl
    rw [heq, h2]
    exact h1

/-- **The v12 conclusions for three detector scales.**  With the prepared
denominator `D`, every prime `u` outside `S`, every positive integer `w` and
every scale `a j` satisfy

`v_p (a_j · u / (D² w²)) < 0` and
`v_p (a_j · u / (D² w²) - 1) = v_p (a_j · u / (D² w²))`

at every `p ∈ S`: the negative contact valuation and the equality of the
valuations of `t` and `δ`. -/
theorem sourceThreeDetectorScale_valuation (S : Finset ℕ) (a : Fin 3 → ℚ)
    (hprime : ∀ p ∈ S, Nat.Prime p) (ha : ∀ j, a j ≠ 0) :
    ∃ D : ℕ, 0 < D ∧ ∀ (u w : ℕ), u.Prime → u ∉ S → 0 < w → ∀ j : Fin 3, ∀ p ∈ S,
      padicValRat p (a j * ((u : ℚ) / ((D : ℚ) ^ 2 * (w : ℚ) ^ 2))) < 0 ∧
        padicValRat p (a j * ((u : ℚ) / ((D : ℚ) ^ 2 * (w : ℚ) ^ 2)) - 1) =
          padicValRat p (a j * ((u : ℚ) / ((D : ℚ) ^ 2 * (w : ℚ) ^ 2))) := by
  classical
  obtain ⟨D, hD, hDv⟩ := sourcePrimeDenominator_exists S (Finset.univ.image a)
    sourceDetectorPreparationDepth hprime
  refine ⟨D, hD, ?_⟩
  intro u w huprime huS hw j p hp
  exact (sourcePreparedScale_bundle hprime (Nat.pos_iff_ne_zero.mp hD) (ha j)
    (fun q hq => hDv q hq (a j) (Finset.mem_image_of_mem a (Finset.mem_univ j)))
    huprime huS hw).1 p hp

/-- **Denominator preparation for three detector scales, with depths.**  For any
finite set `S` of primes containing `2`, `3`, `17` and any three nonzero
rational scales `a 0, a 1, a 2` there is a positive integer `D` such that, for
*every* prime `u` outside `S` and *every* positive integer `w`, all three scales
satisfy the depth thresholds `v₂ δ_j ≤ -4`, `v₃ δ_j ≤ -1`, `v₁₇ δ_j ≤ -1` on the
normalized perturbation `δ_j = a_j · u/(D² w²) - 1`.

The single `D` serves all three scales simultaneously; the depths at `2, 3, 17`
are proved, not assumed. -/
theorem sourceThreeDetectorScale_depths (S : Finset ℕ) (a : Fin 3 → ℚ)
    (hprime : ∀ p ∈ S, Nat.Prime p) (h2 : 2 ∈ S) (h3 : 3 ∈ S) (h17 : 17 ∈ S)
    (ha : ∀ j, a j ≠ 0) :
    ∃ D : ℕ, 0 < D ∧ ∀ (u w : ℕ), u.Prime → u ∉ S → 0 < w →
      ∀ j : Fin 3, SourceDetectorDepths D (a j) (u : ℚ) (w : ℚ) := by
  classical
  obtain ⟨D, hD, hDv⟩ := sourcePrimeDenominator_exists S (Finset.univ.image a)
    sourceDetectorPreparationDepth hprime
  refine ⟨D, hD, ?_⟩
  intro u w huprime huS hw j
  have hdep := (sourcePreparedScale_bundle hprime (Nat.pos_iff_ne_zero.mp hD) (ha j)
    (fun q hq => hDv q hq (a j) (Finset.mem_image_of_mem a (Finset.mem_univ j)))
    huprime huS hw).2
  have h2' := hdep 2 h2
  rw [sourceDetectorPreparationDepth_two] at h2'
  have h3' := hdep 3 h3
  rw [sourceDetectorPreparationDepth_three] at h3'
  have h17' := hdep 17 h17
  rw [sourceDetectorPreparationDepth_seventeen] at h17'
  exact ⟨by simpa using h2', by simpa using h3', by simpa using h17'⟩

/-- **Simultaneous square-unit preparation for three detector scales.**  With
the constructed `D`, the normalized detector weight
`R = sourceContactWeight D (a j) u w` of each of the three scales is at once a
local square and a local unit at `2`, `3` and `17`.  This is the local
square-class and valuation content of the v21 preparation paragraph, with the
three depth thresholds *derived* from the choice of `D`. -/
theorem sourceThreeDetectorScale_preparation (S : Finset ℕ) (a : Fin 3 → ℚ)
    (hprime : ∀ p ∈ S, Nat.Prime p) (h2 : 2 ∈ S) (h3 : 3 ∈ S) (h17 : 17 ∈ S)
    (ha : ∀ j, a j ≠ 0) :
    ∃ D : ℕ, 0 < D ∧ ∀ (u w : ℕ), u.Prime → u ∉ S → 0 < w →
      ∀ j : Fin 3, SourceDetectorSquareUnit D (a j) (u : ℚ) (w : ℚ) := by
  obtain ⟨D, hD, hdepths⟩ := sourceThreeDetectorScale_depths S a hprime h2 h3 h17 ha
  refine ⟨D, hD, ?_⟩
  intro u w huprime huS hw j
  have hwq : (w : ℚ) ≠ 0 := by exact_mod_cast hw.ne'
  have hd := hdepths u w huprime huS hw j
  exact sourceDetectorPreparation_two_three_seventeen (Nat.pos_iff_ne_zero.mp hD)
    (ha j) hwq hd.1 hd.2.1 hd.2.2

/-- **The prepared-scale package at a fixed denominator.**  If `D` carries the
margin `v_p a_j + m p < 2 v_p D` for all three scales, then (for every prime `u`
outside `S` and positive integer `w`) the v12 conclusions hold at every `p ∈ S`,
the depth thresholds hold at `2, 3, 17`, and the normalized detector weights are
local squares and units at `2, 3, 17`. -/
theorem sourceThreeScalePrepared_of_margin (S : Finset ℕ) (a : Fin 3 → ℚ) {D : ℕ}
    (hD : D ≠ 0)
    (hDv : ∀ p ∈ S, ∀ j : Fin 3,
      padicValRat p (a j) + ((sourceDetectorPreparationDepth p : ℕ) : ℤ) <
        2 * padicValRat p ((D : ℚ)))
    (hprime : ∀ p ∈ S, Nat.Prime p) (h2 : 2 ∈ S) (h3 : 3 ∈ S) (h17 : 17 ∈ S)
    (ha : ∀ j, a j ≠ 0) :
    ∀ (u w : ℕ), u.Prime → u ∉ S → 0 < w →
      (∀ j : Fin 3, ∀ p ∈ S,
          padicValRat p (a j * ((u : ℚ) / ((D : ℚ) ^ 2 * (w : ℚ) ^ 2))) < 0 ∧
            padicValRat p (a j * ((u : ℚ) / ((D : ℚ) ^ 2 * (w : ℚ) ^ 2)) - 1) =
              padicValRat p (a j * ((u : ℚ) / ((D : ℚ) ^ 2 * (w : ℚ) ^ 2)))) ∧
      (∀ j : Fin 3, SourceDetectorDepths D (a j) (u : ℚ) (w : ℚ) ∧
        SourceDetectorSquareUnit D (a j) (u : ℚ) (w : ℚ)) := by
  intro u w huprime huS hw
  have hwq : (w : ℚ) ≠ 0 := by exact_mod_cast hw.ne'
  have hbundle : ∀ j : Fin 3,
      (∀ p ∈ S,
          padicValRat p (a j * ((u : ℚ) / ((D : ℚ) ^ 2 * (w : ℚ) ^ 2))) < 0 ∧
            padicValRat p (a j * ((u : ℚ) / ((D : ℚ) ^ 2 * (w : ℚ) ^ 2)) - 1) =
              padicValRat p (a j * ((u : ℚ) / ((D : ℚ) ^ 2 * (w : ℚ) ^ 2)))) ∧
        (∀ p ∈ S,
          padicValRat p (sourceDetectorPerturbation D (a j) (u : ℚ) (w : ℚ)) ≤
            -((sourceDetectorPreparationDepth p : ℕ) : ℤ)) :=
    fun j => sourcePreparedScale_bundle hprime hD (ha j) (fun q hq => hDv q hq j)
      huprime huS hw
  refine ⟨fun j => (hbundle j).1, fun j => ?_⟩
  have hdep := (hbundle j).2
  have h2' := hdep 2 h2
  rw [sourceDetectorPreparationDepth_two] at h2'
  have h3' := hdep 3 h3
  rw [sourceDetectorPreparationDepth_three] at h3'
  have h17' := hdep 17 h17
  rw [sourceDetectorPreparationDepth_seventeen] at h17'
  refine ⟨⟨by simpa using h2', by simpa using h3', by simpa using h17'⟩, ?_⟩
  exact sourceDetectorPreparation_two_three_seventeen hD (ha j) hwq
    (by simpa using h2') (by simpa using h3') (by simpa using h17')

/-- **The prepared denominator: the v21 finite preparation in one statement.**
There is a single positive integer `D` which, for every prime `u` outside `S`
and every positive integer `w`,

* gives the v12 conclusions `v_p t_j < 0`, `v_p δ_j = v_p t_j` for the three
  scales at every `p ∈ S`, and
* gives the depth thresholds and the square-unit property at `2, 3, 17` for the
  three scales.

This is the denominator-preparation output of
`prime_selection_20261109_v12.tex` (Lemma `lem:denominator`) combined with the
finite preparation of `quartic262_20261110_v21.tex`. -/
theorem sourceThreeDetectorScale_prepared (S : Finset ℕ) (a : Fin 3 → ℚ)
    (hprime : ∀ p ∈ S, Nat.Prime p) (h2 : 2 ∈ S) (h3 : 3 ∈ S) (h17 : 17 ∈ S)
    (ha : ∀ j, a j ≠ 0) :
    ∃ D : ℕ, 0 < D ∧ ∀ (u w : ℕ), u.Prime → u ∉ S → 0 < w →
      (∀ j : Fin 3, ∀ p ∈ S,
          padicValRat p (a j * ((u : ℚ) / ((D : ℚ) ^ 2 * (w : ℚ) ^ 2))) < 0 ∧
            padicValRat p (a j * ((u : ℚ) / ((D : ℚ) ^ 2 * (w : ℚ) ^ 2)) - 1) =
              padicValRat p (a j * ((u : ℚ) / ((D : ℚ) ^ 2 * (w : ℚ) ^ 2)))) ∧
      (∀ j : Fin 3, SourceDetectorDepths D (a j) (u : ℚ) (w : ℚ) ∧
        SourceDetectorSquareUnit D (a j) (u : ℚ) (w : ℚ)) := by
  classical
  obtain ⟨D, hD, hDv⟩ := sourcePrimeDenominator_exists S (Finset.univ.image a)
    sourceDetectorPreparationDepth hprime
  exact ⟨D, hD, sourceThreeScalePrepared_of_margin S a (Nat.pos_iff_ne_zero.mp hD)
    (fun p hp j => hDv p hp (a j) (Finset.mem_image_of_mem a (Finset.mem_univ j)))
    hprime h2 h3 h17 ha⟩

/-- **The prepared denominator, with prescribed divisibility.**  The same
package, with `D` additionally divisible by every element of the prescribed
finite set `T` — the “sufficiently divisible at the prime divisors of the
scales” clause of the v21 preparation, the divisibility conditions of
`prime_selection_20261109_v12.tex`, Lemma `lem:denominator`. -/
theorem sourceThreeDetectorScale_prepared_with_factors (S T : Finset ℕ) (a : Fin 3 → ℚ)
    (hprime : ∀ p ∈ S, Nat.Prime p) (hT : ∀ t ∈ T, 0 < t)
    (h2 : 2 ∈ S) (h3 : 3 ∈ S) (h17 : 17 ∈ S) (ha : ∀ j, a j ≠ 0) :
    ∃ D : ℕ, 0 < D ∧ (∀ t ∈ T, t ∣ D) ∧ ∀ (u w : ℕ), u.Prime → u ∉ S → 0 < w →
      (∀ j : Fin 3, ∀ p ∈ S,
          padicValRat p (a j * ((u : ℚ) / ((D : ℚ) ^ 2 * (w : ℚ) ^ 2))) < 0 ∧
            padicValRat p (a j * ((u : ℚ) / ((D : ℚ) ^ 2 * (w : ℚ) ^ 2)) - 1) =
              padicValRat p (a j * ((u : ℚ) / ((D : ℚ) ^ 2 * (w : ℚ) ^ 2)))) ∧
      (∀ j : Fin 3, SourceDetectorDepths D (a j) (u : ℚ) (w : ℚ) ∧
        SourceDetectorSquareUnit D (a j) (u : ℚ) (w : ℚ)) := by
  classical
  obtain ⟨D, hD, hDdiv, hDv⟩ := sourcePrimeDenominator_exists_with_factors S T
    (Finset.univ.image a) sourceDetectorPreparationDepth hprime hT
  exact ⟨D, hD, hDdiv, sourceThreeScalePrepared_of_margin S a (Nat.pos_iff_ne_zero.mp hD)
    (fun p hp j => hDv p hp (a j) (Finset.mem_image_of_mem a (Finset.mem_univ j)))
    hprime h2 h3 h17 ha⟩

/-- **The prepared package is satisfiable.**  For a finite prepared set `S` the
avoidance condition `u ∉ S` on the selection prime is harmless: for every
positive integer `w` there is a prime `u ∉ S` for which the whole prepared
package holds.  This rules out an empty intersection hidden in the “for every
prime `u ∉ S`” quantifier (the analytic sieve supplies a much more restricted
`u`; here only existence is asserted). -/
theorem sourceThreeDetectorScale_nonvacuous (S : Finset ℕ) (a : Fin 3 → ℚ)
    (hprime : ∀ p ∈ S, Nat.Prime p) (h2 : 2 ∈ S) (h3 : 3 ∈ S) (h17 : 17 ∈ S)
    (ha : ∀ j, a j ≠ 0) :
    ∃ D : ℕ, 0 < D ∧ ∀ w : ℕ, 0 < w → ∃ u : ℕ, u.Prime ∧ u ∉ S ∧
      (∀ j : Fin 3, ∀ p ∈ S,
          padicValRat p (a j * ((u : ℚ) / ((D : ℚ) ^ 2 * (w : ℚ) ^ 2))) < 0 ∧
            padicValRat p (a j * ((u : ℚ) / ((D : ℚ) ^ 2 * (w : ℚ) ^ 2)) - 1) =
              padicValRat p (a j * ((u : ℚ) / ((D : ℚ) ^ 2 * (w : ℚ) ^ 2)))) ∧
      (∀ j : Fin 3, SourceDetectorDepths D (a j) (u : ℚ) (w : ℚ) ∧
        SourceDetectorSquareUnit D (a j) (u : ℚ) (w : ℚ)) := by
  obtain ⟨D, hD, hprep⟩ := sourceThreeDetectorScale_prepared S a hprime h2 h3 h17 ha
  refine ⟨D, hD, fun w hw => ?_⟩
  obtain ⟨u, hle, huprime⟩ := Nat.exists_infinite_primes (S.sup id + 1)
  have huS : u ∉ S := by
    intro hmem
    have : u ≤ S.sup id := Finset.le_sup (f := id) hmem
    omega
  exact ⟨u, huprime, huS, hprep u w huprime huS hw⟩

/-! ## 5. The quartic instance: manuscript scales and stored contacts -/

/-- The three positive square detector scales of
`quartic262_20261110_v21.tex` (line 183): `a₀ = 1`, `a₁ = S₀ ^ 2`,
`a₂ = (S₀ + S₁) ^ 2`. -/
def sourceManuscriptScales (S₀ S₁ : ℚ) : Fin 3 → ℚ := ![1, S₀ ^ 2, (S₀ + S₁) ^ 2]

theorem sourceManuscriptScales_zero (S₀ S₁ : ℚ) : sourceManuscriptScales S₀ S₁ 0 = 1 := rfl

theorem sourceManuscriptScales_one (S₀ S₁ : ℚ) :
    sourceManuscriptScales S₀ S₁ 1 = S₀ ^ 2 := rfl

theorem sourceManuscriptScales_two (S₀ S₁ : ℚ) :
    sourceManuscriptScales S₀ S₁ 2 = (S₀ + S₁) ^ 2 := rfl

/-- The manuscript scales are nonzero as soon as `S₀` and `S₀ + S₁` are. -/
theorem sourceManuscriptScales_ne_zero {S₀ S₁ : ℚ} (h₀ : S₀ ≠ 0) (h₁ : S₀ + S₁ ≠ 0)
    (j : Fin 3) : sourceManuscriptScales S₀ S₁ j ≠ 0 := by
  fin_cases j
  · simp [sourceManuscriptScales]
  · simpa [sourceManuscriptScales] using pow_ne_zero 2 h₀
  · simpa [sourceManuscriptScales] using pow_ne_zero 2 h₁

/-- **The prepared denominator for the manuscript scales.**  This is
`sourceThreeDetectorScale_prepared` at the three scales
`a₀ = 1, a₁ = S₀², a₂ = (S₀ + S₁)²` of the quartic completeness section. -/
theorem sourceManuscriptScales_prepared (S : Finset ℕ) {S₀ S₁ : ℚ}
    (hprime : ∀ p ∈ S, Nat.Prime p) (h2 : 2 ∈ S) (h3 : 3 ∈ S) (h17 : 17 ∈ S)
    (h₀ : S₀ ≠ 0) (h₁ : S₀ + S₁ ≠ 0) :
    ∃ D : ℕ, 0 < D ∧ ∀ (u w : ℕ), u.Prime → u ∉ S → 0 < w →
      (∀ j : Fin 3, ∀ p ∈ S,
          padicValRat p (sourceManuscriptScales S₀ S₁ j *
              ((u : ℚ) / ((D : ℚ) ^ 2 * (w : ℚ) ^ 2))) < 0 ∧
            padicValRat p (sourceManuscriptScales S₀ S₁ j *
                ((u : ℚ) / ((D : ℚ) ^ 2 * (w : ℚ) ^ 2)) - 1) =
              padicValRat p (sourceManuscriptScales S₀ S₁ j *
                ((u : ℚ) / ((D : ℚ) ^ 2 * (w : ℚ) ^ 2)))) ∧
      (∀ j : Fin 3,
          SourceDetectorDepths D (sourceManuscriptScales S₀ S₁ j) (u : ℚ) (w : ℚ) ∧
            SourceDetectorSquareUnit D (sourceManuscriptScales S₀ S₁ j) (u : ℚ) (w : ℚ)) :=
  sourceThreeDetectorScale_prepared S (sourceManuscriptScales S₀ S₁) hprime h2 h3 h17
    (sourceManuscriptScales_ne_zero h₀ h₁)

/-- **The stored detector contact arguments are the manuscript scales.**  The
three contact arguments `Detector.contactArgument x = (x 33, x 151, x 216)` of a
solution of the source rows are the manuscript scales `1, S₀², (S₀ + S₁)²` all
multiplied by the common `θ₀ = x 33`.  This is `Detector.contactArgument_scale`
reassembled as a single functional identity. -/
theorem contactArgument_eq_mul_manuscriptScales {c : ℚ} {x : Fin 258 → ℚ}
    (h : OldRows c x) :
    contactArgument x = fun i => contactArgument x 0 *
      sourceManuscriptScales (sourceAggregateS₀ x) (sourceAggregateS₁ x) i := by
  funext i
  obtain ⟨h1, h2⟩ := contactArgument_scale h
  fin_cases i
  · simp [sourceManuscriptScales]
  · simpa [sourceManuscriptScales] using h1
  · simpa [sourceManuscriptScales] using h2

/-! ## 6. Unit rescaling of the scale -/

/-- Multiplying the detector scale by a `p`-adic unit does not change the depth
of the normalized perturbation.  Since `δ = aλ - 1` with `|aλ|_p < 1` has
`v_p δ = v_p (aλ)`, and multiplying `a` by a unit does not change `v_p (aλ)`. -/
theorem sourceDetectorPerturbation_unit_mul {p : ℕ} [Fact p.Prime] {D : ℕ} {a u w c : ℚ}
    (hD : D ≠ 0) (ha : a ≠ 0) (hu : u ≠ 0) (hw : w ≠ 0) (hc : c ≠ 0)
    (hcv : padicValRat p c = 0)
    (h : padicValRat p (sourceDetectorPerturbation D a u w) < 0) :
    padicValRat p (sourceDetectorPerturbation D (c * a) u w) =
      padicValRat p (sourceDetectorPerturbation D a u w) := by
  have hDq : (D : ℚ) ≠ 0 := by exact_mod_cast hD
  have hden : (D : ℚ) ^ 2 * w ^ 2 ≠ 0 :=
    mul_ne_zero (pow_ne_zero 2 hDq) (pow_ne_zero 2 hw)
  set t : ℚ := a * ((u : ℚ) / ((D : ℚ) ^ 2 * w ^ 2)) with ht
  have htne : t ≠ 0 := by
    rw [ht]
    exact mul_ne_zero ha (div_ne_zero hu hden)
  have hδ : sourceDetectorPerturbation D a u w = t - 1 := by
    rw [ht]
    rfl
  have hδc : sourceDetectorPerturbation D (c * a) u w = c * t - 1 := by
    rw [ht]
    show (c * a) * ((u : ℚ) / ((D : ℚ) ^ 2 * w ^ 2)) - 1 =
      c * (a * ((u : ℚ) / ((D : ℚ) ^ 2 * w ^ 2))) - 1
    rw [mul_assoc]
  have hq1 : t - 1 ≠ 0 := by
    intro h0
    rw [hδ, h0] at h
    simp at h
  have htv : padicValRat p t = padicValRat p (sourceDetectorPerturbation D a u w) := by
    have hadd := padic_add_eq_left_of_valuation_lt p hq1 (by norm_num : (1 : ℚ) ≠ 0)
      (by simpa [hδ] using h)
    have hsum : (t - 1) + 1 = t := by ring
    rw [← hsum, hadd, hδ]
  have htneg : padicValRat p t < 0 := by rw [htv]; exact h
  have hctv : padicValRat p (c * t) = padicValRat p t := by
    rw [padicValRat.mul hc htne, hcv, zero_add]
  have hctneg : padicValRat p (c * t) < 0 := by rw [hctv]; exact htneg
  rw [hδc, hδ, padicValRat_sub_one_of_neg p (c * t) hctneg,
    padicValRat_sub_one_of_neg p t htneg, hctv]

/-- The three depth thresholds are invariant under rescaling the detector scale
by a common factor which is a unit at `2`, `3` and `17`. -/
theorem SourceDetectorDepths.of_unit_mul {D : ℕ} {a u w c : ℚ} (hD : D ≠ 0) (ha : a ≠ 0)
    (hu : u ≠ 0) (hw : w ≠ 0) (hc : c ≠ 0)
    (h2 : padicValRat 2 c = 0) (h3 : padicValRat 3 c = 0) (h17 : padicValRat 17 c = 0)
    (h : SourceDetectorDepths D a u w) : SourceDetectorDepths D (c * a) u w := by
  have m2 := sourceDetectorPerturbation_unit_mul (p := 2) hD ha hu hw hc h2
    (by linarith [h.1])
  have m3 := sourceDetectorPerturbation_unit_mul (p := 3) hD ha hu hw hc h3
    (by linarith [h.2.1])
  have m17 := sourceDetectorPerturbation_unit_mul (p := 17) hD ha hu hw hc h17
    (by linarith [h.2.2])
  exact ⟨by rw [m2]; exact h.1, by rw [m3]; exact h.2.1, by rw [m17]; exact h.2.2⟩

/-- **The stored contact arguments satisfy the depth thresholds.**  If `D`
prepares the three manuscript scales `1, S₀², (S₀+S₁)²` and the common factor
`θ₀ = x 33 = contactArgument x 0` is a unit at `2, 3, 17`, then the three stored
detector arguments `θ_i` of the source rows satisfy the same thresholds.  (The
nonvanishing of the scales used in the transfer is *derived*, not assumed: each
scale is `θ_i / θ₀` with `θ_i ≠ 0` by `contactArgument_ne_zero`.) -/
theorem sourceContactArgument_depths {c : ℚ} {x : Fin 258 → ℚ} (hrows : OldRows c x) {D : ℕ}
    (hD : D ≠ 0) {u w : ℚ} (hu : u ≠ 0) (hw : w ≠ 0)
    (hunit2 : padicValRat 2 (contactArgument x 0) = 0)
    (hunit3 : padicValRat 3 (contactArgument x 0) = 0)
    (hunit17 : padicValRat 17 (contactArgument x 0) = 0)
    (h : ∀ j : Fin 3,
      SourceDetectorDepths D
        (sourceManuscriptScales (sourceAggregateS₀ x) (sourceAggregateS₁ x) j) u w) :
    ∀ j : Fin 3, SourceDetectorDepths D (contactArgument x j) u w := by
  have hidfun := contactArgument_eq_mul_manuscriptScales hrows
  have hid : ∀ j : Fin 3, contactArgument x j =
      contactArgument x 0 *
        sourceManuscriptScales (sourceAggregateS₀ x) (sourceAggregateS₁ x) j :=
    fun j => congrFun hidfun j
  have hne0 : contactArgument x 0 ≠ 0 := contactArgument_ne_zero hrows 0
  have hscale : ∀ j : Fin 3,
      sourceManuscriptScales (sourceAggregateS₀ x) (sourceAggregateS₁ x) j ≠ 0 := by
    intro j hz
    exact contactArgument_ne_zero hrows j (by rw [hid j, hz, mul_zero])
  intro j
  rw [hid j]
  exact SourceDetectorDepths.of_unit_mul hD (hscale j) hu hw hne0 hunit2 hunit3 hunit17 (h j)

/-! ## 7. The pole input with the depths derived -/

/-- **The detector pole input is admissible, with the depth thresholds
derived.**  This is `sourceDetectorPoleInput_admissible` of
`Quartic/SourceDetectorPoleInputPreparation.lean` with the three hypotheses
`hδ2, hδ3, hδ17` *removed*: they follow from the constructed denominator `D`
(`sourceThreeDetectorScale_depths`) and the prime-pattern data `u, w`.  The
remaining displayed inputs of that theorem (the reciprocal-trace orders at
`2, 3, 17`, the real-size bounds `0 < R`, `R ≤ 16`, `1 ≤ T`, the row bridge
`hbridge` and the contact positivity `hpos`) are retained. -/
theorem sourceDetectorPoleInput_admissible_of_preparedScales (S : Finset ℕ) (a : Fin 3 → ℚ)
    (hprime : ∀ p ∈ S, Nat.Prime p) (h2 : 2 ∈ S) (h3 : 3 ∈ S) (h17 : 17 ∈ S)
    (ha : ∀ j, a j ≠ 0) :
    ∃ D : ℕ, 0 < D ∧ ∀ (u w : ℕ), u.Prime → u ∉ S → 0 < w → ∀ j : Fin 3, ∀ {T b : ℚ},
      T ≠ 0 → padicValRat 2 T = 1 → padicValRat 3 T = 0 → padicValRat 17 T = 0 →
      b = detectorPoleInput ((408 : ℚ) / 409) (sourceContactWeight D (a j) (u : ℚ) (w : ℚ)) T →
      0 < sourceContactWeight D (a j) (u : ℚ) (w : ℚ) →
      sourceContactWeight D (a j) (u : ℚ) (w : ℚ) ≤ 16 → 1 ≤ T →
      (∀ (p : ℕ) [Fact p.Prime],
        (∃ j' : Fin 5 × Bool,
          padicValRat p (sourceDetectorContactNumerator D (a j) (u : ℚ) (w : ℚ) j') ≠ 0) →
          0 < padicValRat p b) →
      SourcePoleAdmissible b := by
  obtain ⟨D, hD, hdep⟩ := sourceThreeDetectorScale_depths S a hprime h2 h3 h17 ha
  refine ⟨D, hD, ?_⟩
  intro u w huprime huS hw j T b hT0 hT2 hT3 hT17 hbridge hR0 hR16 hT1 hpos
  have hd := hdep u w huprime huS hw j
  exact sourceDetectorPoleInput_admissible (Nat.pos_iff_ne_zero.mp hD) (ha j)
    (by exact_mod_cast hw.ne') hd.1 hd.2.1 hd.2.2 hT0 hT2 hT3 hT17 hbridge hR0 hR16 hT1 hpos

end Quartic
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
