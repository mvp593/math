/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import Quartic.SourcePrimeContactValuation
import Quartic.SourceDetectorPoleInputPreparation
import Quartic.SourcePadic

/-!
# Realizing the detector contact and pole input from the selected prime pattern

The source's simultaneous-completeness step selects a quadratic prime pattern
`p_j = u + c_j w ^ 2` (`prime_selection_20261109_v12.tex`, Theorem
`thm:separation` and Lemma `lem:denominator`) and then reads the detector
numerator `a u - θ D₀ ^ 2 w ^ 2` at those primes.  The modules
`Quartic/SourcePrimeContactValuation.lean` and
`Quartic/SourceDetectorPoleInputPreparation.lean` prove the *detector* side of
that reading conditionally: they take as hypotheses the contact orders
`1, 0, …, 0` at a selected prime and the positivity of the pole order at the
contact primes.

This file supplies those hypotheses from the pattern itself, for the actual
rational contact `t = a u / (D₀ ^ 2 w ^ 2)` and the fixed detector factor: the
near-root input of the cleared bridge is *derived* from the pattern identity
rather than assumed, at each selected prime and in particular at the base prime
`u`.

## Content

* **Unit determinants of the ten contacts.**  `tenContactNumerator_natAbs_le`
  bounds the integer coordinates of the ten contact roots by `5858358`, hence
  `tenContactRoot_padicValRat_zero`: above that bound the contacts `θ_j` are
  `p`-adic units.  These are elementary unit lemmas
  (`padicValRat_eq_zero_of_not_dvd_num_den`,
  `padicValRat_int_zero_of_natAbs_lt`, `padicValRat_nat_prime_unit`).

* **The prime-selection pattern in contact coordinates.**
  `SourceDetectorPrimePattern D a u w` records the output of the prime
  selection: a prime `p j` at every one of the ten contacts `θ_j ∈ Θ₂` with
  `p j = u + c (θ_j) w ^ 2` for the exact contact coefficient
  `c θ = -D₀ ^ 2 θ / a` of `Quartic/SourcePrimeContactOffsets.lean`.  The
  selected primes are prime, positive and pairwise distinct
  (`p_injective`, from injectivity of `c`).

* **The cleared numerator is the pattern value.**  Because
  `a * (u + c θ w ^ 2) = a u - θ D₀ ^ 2 w ^ 2`, the ten cleared numerators are
  exactly `a * p j` (`sourceDetectorContactNumerator_pattern`), so the support
  of the numerators is the selected primes together with the support of the
  scale `a` (`sourceDetectorPattern_numerator_support`).

* **The near-root input is derived, not assumed.**
  `sourceDetectorPattern_near_root` computes the contact distance
  `t - θ_j = a * p j / (D₀ ^ 2 w ^ 2)` from the pattern identity, and
  `sourceDetectorPattern_near_root_valuation` reads off
  `v_p (t - θ_j) = v_p (p j)` at any prime which is a unit for `a`, `D₀`, `w`.
  At `p = p j` this is exactly `1`
  (`sourceDetectorPattern_near_root_order_one`), which is the hypothesis of
  `sourcePrimeContact_bridge`.

* **The contact valuation bundle at a selected prime.**
  `sourceDetectorPattern_contact_valuation` instantiates
  `sourcePrimeContact_bridge` with the derived near root: at a pattern prime
  above the source cutoff `76176` and outside the collision exception
  `2029147`, the ten cleared numerator orders are `1, 0, …, 0`, the base
  numerator `a u - D₀ ^ 2 w ^ 2` is a unit, and `v_p R = 1`, `v_p q = -1`.

* **Positivity of the pole order.**  `sourceDetectorPattern_pole_valuation`
  computes `v_p 𝔟 = 2 v_p γ + v_p R - 2 v_p T = 1` at a selected prime at
  which the reciprocal trace is a unit, so
  `sourceDetectorPattern_pole_valuation_pos` gives the positivity input
  `hpos` of `sourceDetectorPoleInput_admissible` there.

* **The depth input as a divisibility inequality.**
  `sourceDetectorPerturbation_eq_num_div` writes the normalized perturbation as
  `(a u - D₀ ^ 2 w ^ 2) / (D₀ ^ 2 w ^ 2)`, so
  `sourceDetectorPerturbation_valuation_eq` computes
  `v_p δ = v_p (a u - D₀ ^ 2 w ^ 2) - 2 v_p D₀ - 2 v_p w` and
  `sourceDetectorPerturbation_depth` turns each depth hypothesis into the
  divisibility inequality `v_p (a u - D₀ ^ 2 w ^ 2) + m ≤ 2 v_p D₀ + 2 v_p w`
  (`sourceDetectorPerturbation_depth_two/three/seventeen` with `m = 4, 1, 1`).

* **The base prime `u`.**  The zero contact has vanishing coefficient, so
  `p (0, false) = u`: if the base `u` is the integer prime `p`, then
  `sourceDetectorPattern_base_contact_valuation` and
  `sourceDetectorPattern_base_pole_valuation` give the whole bundle at `p = u`
  with no prime-selection input beyond the pattern itself.

## What is not proved here

* **The prime selection itself.**  The analytic weighted-mass input of Sun's
  simultaneous-avoidance argument is not formalized (see
  `Quartic/SourcePrimeSieveBridge.lean`); `SourceDetectorPrimePattern` is its
  output shape and no prime-distribution statement is introduced here.
* **The arithmetic unit hypotheses at the selected primes.**  The statements
  above are parametrized by `v_p a = v_p D₀ = v_p w = 0` at the selected prime
  `p`.  These are the sieve's fixed avoidance conditions on the chosen
  `D₀, a, w`; they are not consequences of the pattern identity.  Likewise the
  cutoff `76176 < p`, the collision-exception exclusion `p ≠ 2029147` and the
  non-vanishing `u + c (1) w ^ 2 ≠ 0` are retained as hypotheses.
* **The pole-order positivity off the selected primes.**  At primes dividing
  the fixed scale `a` but no contact numerator, `hpos` is a finite check on the
  actual `a`, not a consequence of the pattern; only the selected-prime cases
  are proved here.
* **The divisibility inequality producing the depth at `2, 3, 17`, the
  real-size bounds `0 < R`, `R ≤ 16`, `1 ≤ T` and the exact trace orders.**
  The depth is *reduced* here to a divisibility condition on
  `a u - D₀ ^ 2 w ^ 2`, but the choice of `D₀` making it hold, the real
  preparation (`Quartic/SourceDetectorRealPreparation.lean`) and the
  reciprocal-trace normalization are not produced here; consequently
  `sourceDetectorPoleInput_admissible` is *not* assembled in this file.
-/


namespace Quartic

open Quartic.Detector

open scoped BigOperators

/-! ## 1. Elementary valuation helpers -/

/-- A rational whose numerator and denominator are both not divisible by the
prime `p` is a `p`-adic unit. -/
theorem padicValRat_eq_zero_of_not_dvd_num_den {p : ℕ} [Fact p.Prime] {q : ℚ}
    (hnum : ¬ p ∣ q.num.natAbs) (hden : ¬ p ∣ q.den) : padicValRat p q = 0 := by
  rw [padicValRat.multiplicity_sub_multiplicity]
  have h1 : multiplicity (p : ℤ) q.num = 0 := by
    refine multiplicity_eq_zero_of_not_dvd ?_
    intro hd
    exact hnum (by simpa using (Int.natAbs_dvd_natAbs (a := (p : ℤ)) (b := q.num)).mpr hd)
  have h2 : multiplicity p q.den = 0 := multiplicity_eq_zero_of_not_dvd hden
  rw [h1, h2]
  norm_num

/-- A rational whose numerator and denominator have absolute value below the
prime `p` is a `p`-adic unit. -/
theorem padicValRat_eq_zero_of_num_den_lt {p : ℕ} [Fact p.Prime] {q : ℚ}
    (hnum : q.num.natAbs < p) (hden : q.den < p) : padicValRat p q = 0 := by
  rcases eq_or_ne q 0 with rfl | hq
  · simp
  · refine padicValRat_eq_zero_of_not_dvd_num_den (p := p) ?_ ?_
    · intro hd
      have hnum0 : 0 < q.num.natAbs := Int.natAbs_pos.mpr (Rat.num_ne_zero.mpr hq)
      exact absurd (Nat.le_of_dvd hnum0 hd) (not_le.mpr hnum)
    · intro hd
      exact absurd (Nat.le_of_dvd q.den_pos hd) (not_le.mpr hden)

/-- The `p`-adic valuation of an integer of absolute value below the prime `p`
is zero. -/
theorem padicValRat_int_zero_of_natAbs_lt {p : ℕ} [Fact p.Prime] {n : ℤ}
    (hn : n.natAbs < p) : padicValRat p ((n : ℚ)) = 0 := by
  rcases eq_or_ne n 0 with rfl | hn0
  · simp
  · have hnot : ¬ (p : ℤ) ∣ n := by
      intro hd
      have h2 : p ∣ n.natAbs := by
        simpa using (Int.natAbs_dvd_natAbs (a := (p : ℤ)) (b := n)).mpr hd
      exact absurd (Nat.le_of_dvd (Int.natAbs_pos.mpr hn0) h2) (not_le.mpr hn)
    rw [padicValRat.of_int, padicValInt.eq_zero_of_not_dvd hnot]
    norm_num

/-- A prime distinct from `p` is a `p`-adic unit. -/
theorem padicValRat_nat_prime_unit {p q : ℕ} [Fact p.Prime] (hq : q.Prime) (hne : q ≠ p) :
    padicValRat p (q : ℚ) = 0 := by
  refine padicValRat_nat_zero_of_not_dvd p q ?_
  intro hd
  have hpq : q = p := (Nat.Prime.dvd_iff_eq hq (Fact.out : p.Prime).ne_one).mp hd
  exact hne hpq

/-- The prime `p` itself has order one. -/
theorem padicValRat_nat_prime_self {p : ℕ} [Fact p.Prime] (hp : 1 < p) :
    padicValRat p (p : ℚ) = 1 := padicValRat.self hp

/-! ## 2. The bounded contact coefficients are units -/

/-- Explicit bound on the integer coordinates of the ten contact roots: the
largest coordinate is `2 · 1952786 + 1952786 = 5858358` (the reflected
representative of `-1`). -/
def sourceTenContactBound : ℕ := 5858358

theorem tenContactNumerator_natAbs_le (i : Fin 5) (b : Bool) :
    (tenContactNumerator i b).natAbs ≤ 5858358 := by
  fin_cases i <;> cases b <;>
    norm_num [tenContactNumerator, balancedContactNumerator, balancedContactDenominator]

/-- **The ten contact roots are `p`-adic units above the explicit bound.** -/
theorem tenContactRoot_padicValRat_zero {p : ℕ} [Fact p.Prime] (hp : 5858358 < p)
    (i : Fin 5) (b : Bool) : padicValRat p (tenContactRoot i b) = 0 := by
  rcases eq_or_ne (tenContactRoot i b) 0 with hzero | hne
  · simp [hzero]
  · have hden : ¬ p ∣ balancedContactDenominator := by
      intro hd
      have := Nat.le_of_dvd (by norm_num [balancedContactDenominator] : 0 < balancedContactDenominator) hd
      simp only [balancedContactDenominator] at this
      omega
    have hdenval : padicValRat p (balancedContactDenominator : ℚ) = 0 :=
      padicValRat_nat_zero_of_not_dvd p balancedContactDenominator hden
    have hnum0 : tenContactNumerator i b ≠ 0 := by
      intro hz
      exact hne (by rw [tenContactRoot_eq_fraction, hz]; simp)
    have hnumval : padicValRat p ((tenContactNumerator i b : ℤ) : ℚ) = 0 := by
      refine padicValRat_int_zero_of_natAbs_lt ?_
      have := tenContactNumerator_natAbs_le i b
      omega
    rw [tenContactRoot_eq_fraction,
      padicValRat.div (by exact_mod_cast hnum0)
        (by norm_num [balancedContactDenominator] : ((balancedContactDenominator : ℕ) : ℚ) ≠ 0),
      hnumval, hdenval]
    norm_num

/-- The `θ = 0` contact is the first balanced contact. -/
theorem tenContactRoot_zero_false : tenContactRoot (0 : Fin 5) false = 0 := by
  norm_num [tenContactRoot, balancedContact]

/-! ## 3. The prime-selection pattern in contact coordinates -/

/-- **The selected simultaneous prime pattern in contact coordinates.**

`p j` is the selected prime at the contact `θ_j`, `u` the base of the pattern
and `w` the second coordinate.  The only structural content is that each `p j`
is prime and equals the pattern value `u + c (θ_j) w ^ 2` for the exact contact
coefficient `c θ = -D₀ ^ 2 θ / a`. -/
structure SourceDetectorPrimePattern (D : ℕ) (a u w : ℚ) where
  /-- The selected prime at each contact. -/
  p : Fin 5 × Bool → ℕ
  /-- Each pattern value is prime. -/
  prime : ∀ j, Nat.Prime (p j)
  /-- The pattern identity `p j = u + c (θ_j) w ^ 2`. -/
  patternValue : ∀ j, (p j : ℚ) = u + sourceContactOffset D a (tenContactRoot j.1 j.2) * w ^ 2

namespace SourceDetectorPrimePattern

variable {D : ℕ} {a u w : ℚ} (S : SourceDetectorPrimePattern D a u w)

/-- The selected primes are positive. -/
theorem p_pos (j : Fin 5 × Bool) : 0 < S.p j := (S.prime j).pos

/-- The selected primes are nonzero as rationals. -/
theorem p_ne_zero (j : Fin 5 × Bool) : (S.p j : ℚ) ≠ 0 := by
  exact_mod_cast (S.prime j).ne_zero

include S in
/-- The pattern value at each contact is nonzero. -/
theorem contact_ne_zero (j : Fin 5 × Bool) :
    u + sourceContactOffset D a (tenContactRoot j.1 j.2) * w ^ 2 ≠ 0 := by
  rw [← (S.patternValue j)]
  exact S.p_ne_zero j

/-- **The base `u` is the selected prime at the zero contact.** -/
theorem value_zero : (S.p (0, false) : ℚ) = u := by
  rw [S.patternValue (0, false), tenContactRoot_zero_false, sourceContactOffset_zero,
    zero_mul, add_zero]

/-- The selected prime at the zero contact is a prime. -/
theorem prime_zero : Nat.Prime (S.p (0, false)) := S.prime (0, false)

/-- Distinctness of the selected primes, from injectivity of the contact
coefficient and the pattern identity. -/
theorem p_injective {hD : D ≠ 0} {ha : a ≠ 0} {hw : w ≠ 0} {j j' : Fin 5 × Bool}
    (h : S.p j = S.p j') : j = j' := by
  have hval : (S.p j : ℚ) = (S.p j' : ℚ) := by exact_mod_cast h
  rw [S.patternValue j, S.patternValue j'] at hval
  have h2 : sourceContactOffset D a (tenContactRoot j.1 j.2) * w ^ 2 =
      sourceContactOffset D a (tenContactRoot j'.1 j'.2) * w ^ 2 := add_left_cancel hval
  have hoff := mul_right_cancel₀ (pow_ne_zero 2 hw) h2
  exact tenContactRoot_injective (sourceContactOffset_injective hD ha hoff)

end SourceDetectorPrimePattern

/-! ## 4. The cleared numerator is the pattern value -/

/-- **The ten cleared detector numerators are the selected pattern primes.**
`a u - θ D₀ ^ 2 w ^ 2 = a · p(θ)`: the contact numerators of the detector
weight are exactly the scaled values of the quadratic prime pattern. -/
theorem sourceDetectorContactNumerator_pattern {D : ℕ} {a u w : ℚ} (ha : a ≠ 0)
    (S : SourceDetectorPrimePattern D a u w) (j : Fin 5 × Bool) :
    sourceDetectorContactNumerator D a u w j = a * (S.p j : ℚ) := by
  have h := sourceContactOffset_clear (D := D) ha u w (tenContactRoot j.1 j.2)
  rw [← (S.patternValue j)] at h
  rw [sourceDetectorContactNumerator, ← h]

/-- **The support of the contact numerators.**  If the `p`-adic order of a
cleared numerator is nonzero, then either `p` divides the detector scale `a`
or `p` is one of the selected pattern primes.  This is the exact
away-from-fixed-support statement for the detector contact set. -/
theorem sourceDetectorPattern_numerator_support {D : ℕ} {a u w : ℚ} (ha : a ≠ 0)
    (S : SourceDetectorPrimePattern D a u w) {p : ℕ} [Fact p.Prime] (j : Fin 5 × Bool)
    (hv : padicValRat p (sourceDetectorContactNumerator D a u w j) ≠ 0) :
    padicValRat p a ≠ 0 ∨ p = S.p j := by
  rw [sourceDetectorContactNumerator_pattern ha S j] at hv
  have hsum : padicValRat p a + padicValRat p ((S.p j : ℕ) : ℚ) ≠ 0 := by
    rw [← padicValRat.mul ha (by exact_mod_cast (S.prime j).ne_zero)]
    exact hv
  by_cases ha0 : padicValRat p a = 0
  · right
    have hpj : padicValRat p ((S.p j : ℕ) : ℚ) ≠ 0 := by
      intro h0
      exact hsum (by rw [ha0, h0]; norm_num)
    have hdvd : p ∣ S.p j := by
      by_contra hnd
      exact hpj (padicValRat_nat_zero_of_not_dvd p (S.p j) hnd)
    exact ((Nat.Prime.dvd_iff_eq (S.prime j) (Fact.out : p.Prime).ne_one).mp hdvd).symm
  · exact Or.inl ha0

/-! ## 5. The contact valuation at a selected pattern prime

The cleared numerator identity is a restatement of the near-root condition of
the prime pattern: since `p j = (D₀ ^ 2 w ^ 2 / a) * (t - θ_j)`, the contact
distance at the label `j` is `a * p j / (D₀ ^ 2 w ^ 2)`.  Hence at a prime `p`
which is a unit for `a`, `D₀` and `w` the normalized contact is within distance
exactly one of the contact `θ_j` — the *input* of
`Quartic/SourcePrimeContactValuation.lean`, not its conclusion. -/

/-- **The pattern value is the cleared contact distance.**  From
`a * (u + c θ w ^ 2) = D₀ ^ 2 w ^ 2 * (t - θ)` and the pattern identity, the
normalized contact satisfies `t - θ_j = a * p j / (D₀ ^ 2 w ^ 2)`. -/
theorem sourceDetectorPattern_near_root {D : ℕ} (hD : D ≠ 0) {a u w : ℚ} (ha : a ≠ 0)
    (hw : w ≠ 0) (S : SourceDetectorPrimePattern D a u w) (j : Fin 5 × Bool) :
    sourceNormalizedContact D a u w - tenContactRoot j.1 j.2 =
      a * (S.p j : ℚ) / ((D : ℚ) ^ 2 * w ^ 2) := by
  have h := sourceContactOffset_value (u := u) hD ha hw (tenContactRoot j.1 j.2)
  rw [← (S.patternValue j)] at h
  have hD' : (D : ℚ) ≠ 0 := by exact_mod_cast hD
  have hK : ((D : ℚ) ^ 2 * w ^ 2) ≠ 0 :=
    mul_ne_zero (pow_ne_zero 2 hD') (pow_ne_zero 2 hw)
  simp only [sourceNormalizedContact]
  rw [h]
  field_simp

/-- **The contact order is the pattern order.**  At a prime which is a unit for
the scale `a`, the clearing denominator `D₀` and the second coordinate `w`, the
`p`-adic order of the contact distance `t - θ_j` is exactly the order of the
selected prime `p j`. -/
theorem sourceDetectorPattern_near_root_valuation {p : ℕ} [Fact p.Prime] {D : ℕ}
    (hD : D ≠ 0) {a u w : ℚ} (ha : a ≠ 0) (hw : w ≠ 0)
    (S : SourceDetectorPrimePattern D a u w) (j : Fin 5 × Bool)
    (haunit : padicValRat p a = 0) (hDunit : padicValRat p (D : ℚ) = 0)
    (hwunit : padicValRat p w = 0) :
    padicValRat p (sourceNormalizedContact D a u w - tenContactRoot j.1 j.2) =
      padicValRat p ((S.p j : ℕ) : ℚ) := by
  rw [sourceDetectorPattern_near_root hD ha hw S j]
  have hD' : (D : ℚ) ≠ 0 := by exact_mod_cast hD
  have hK : ((D : ℚ) ^ 2 * w ^ 2) ≠ 0 :=
    mul_ne_zero (pow_ne_zero 2 hD') (pow_ne_zero 2 hw)
  have hpj : ((S.p j : ℕ) : ℚ) ≠ 0 := by exact_mod_cast (S.prime j).ne_zero
  rw [padicValRat.div (mul_ne_zero ha hpj) hK, padicValRat.mul ha hpj,
    padicValRat.mul (pow_ne_zero 2 hD') (pow_ne_zero 2 hw), padicValRat.pow,
    padicValRat.pow, haunit, hDunit, hwunit]
  ring

/-- **The contact is within `p`-adic distance one at the selected prime.**
`p` is the pattern prime `p j`; the three unit hypotheses are the only extra
arithmetic inputs. -/
theorem sourceDetectorPattern_near_root_order_one {p : ℕ} [Fact p.Prime] {D : ℕ}
    (hD : D ≠ 0) {a u w : ℚ} (ha : a ≠ 0) (hw : w ≠ 0)
    (S : SourceDetectorPrimePattern D a u w) (j : Fin 5 × Bool) (hp : p = S.p j)
    (haunit : padicValRat p a = 0) (hDunit : padicValRat p (D : ℚ) = 0)
    (hwunit : padicValRat p w = 0) :
    padicValRat p (sourceNormalizedContact D a u w - tenContactRoot j.1 j.2) = 1 := by
  rw [sourceDetectorPattern_near_root_valuation hD ha hw S j haunit hDunit hwunit]
  have hpc : ((S.p j : ℕ) : ℚ) = (p : ℚ) := by rw [hp]
  rw [hpc]
  exact padicValRat_nat_prime_self (Nat.Prime.one_lt Fact.out)

/-- **The contact valuation bundle at a selected prime.**  For a pattern prime
`p = p j` above the source cutoff `76176` and outside the collision exception
`2029147`, the ten cleared numerators have orders `1, 0, …, 0`, the base
numerator is a unit, and `v_p R = 1`, `v_p q = -1`.  This is
`sourcePrimeContact_bridge` with its near-root input *derived* from the
pattern. -/
theorem sourceDetectorPattern_contact_valuation {p : ℕ} [Fact p.Prime] {D : ℕ}
    (hD : D ≠ 0) {a u w : ℚ} (ha : a ≠ 0) (hw : w ≠ 0)
    (S : SourceDetectorPrimePattern D a u w) (j : Fin 5 × Bool) (hp : p = S.p j)
    (hcut : 76176 < p) (hnot : p ≠ 2029147)
    (haunit : padicValRat p a = 0) (hDunit : padicValRat p (D : ℚ) = 0)
    (hwunit : padicValRat p w = 0)
    (h1 : u + sourceContactOffset D a 1 * w ^ 2 ≠ 0) :
    (∀ j' : Fin 5 × Bool,
        padicValRat p (sourceDetectorContactNumerator D a u w j') = if j' = j then 1 else 0) ∧
      padicValRat p (a * u - ((D : ℚ) ^ 2 * w ^ 2)) = 0 ∧
      padicValRat p (sourceContactWeight D a u w) = 1 ∧
      padicValRat p (sourceContactQuotient D a u w) = -1 :=
  sourcePrimeContact_bridge hD ha hw hcut hnot hDunit hwunit
    (fun j' => S.contact_ne_zero j') h1 j.1 j.2
    (sourceDetectorPattern_near_root_order_one hD ha hw S j hp haunit hDunit hwunit)

/-! ## 6. The pole order at a selected prime is positive

The positivity input `hpos` of `sourceDetectorPoleInput_admissible` asks that
the pole input `𝔟 = γ ^ 2 * R / T ^ 2` have positive order at every prime
carrying one of the ten contact numerators.  Off the fixed scale `a` those
primes are exactly the selected pattern primes, and the derived contact
valuation `v_p R = 1` together with the unit nature of `γ` and the trace `T`
there makes the order exactly `1`. -/

/-- **The pole order at a selected prime.**  At a pattern prime above the
cutoff, where the reciprocal trace `T` is a unit, the pole input has order
`2 v_p γ + v_p R - 2 v_p T = 0 + 1 - 0 = 1`. -/
theorem sourceDetectorPattern_pole_valuation {p : ℕ} [Fact p.Prime] {D : ℕ}
    (hD : D ≠ 0) {a u w T : ℚ} (ha : a ≠ 0) (hw : w ≠ 0)
    (S : SourceDetectorPrimePattern D a u w) (j : Fin 5 × Bool) (hp : p = S.p j)
    (hcut : 76176 < p) (hnot : p ≠ 2029147)
    (haunit : padicValRat p a = 0) (hDunit : padicValRat p (D : ℚ) = 0)
    (hwunit : padicValRat p w = 0)
    (h1 : u + sourceContactOffset D a 1 * w ^ 2 ≠ 0) (hT0 : T ≠ 0)
    (hT : padicValRat p T = 0) :
    padicValRat p (detectorPoleInput ((408 : ℚ) / 409) (sourceContactWeight D a u w) T) = 1 := by
  obtain ⟨-, -, hR, -⟩ :=
    sourceDetectorPattern_contact_valuation hD ha hw S j hp hcut hnot haunit hDunit hwunit h1
  have hγ : padicValRat p ((408 : ℚ) / 409) = 0 :=
    sourceGamma_unit_at_contact_prime p (Or.inl hcut)
  have hR0 : sourceContactWeight D a u w ≠ 0 := by
    intro hzero
    rw [hzero, padicValRat.zero] at hR
    omega
  have hT2 : T ^ 2 ≠ 0 := pow_ne_zero 2 hT0
  have hγR : ((408 : ℚ) / 409) ^ 2 * sourceContactWeight D a u w ≠ 0 :=
    mul_ne_zero (pow_ne_zero 2 (by norm_num)) hR0
  rw [detectorPoleInput, padicValRat.div hγR hT2, padicValRat.mul (pow_ne_zero 2 (by norm_num)) hR0,
    padicValRat.pow, padicValRat.pow, hγ, hR, hT]
  ring

/-- **The positivity input `hpos` at a selected prime.** -/
theorem sourceDetectorPattern_pole_valuation_pos {p : ℕ} [Fact p.Prime] {D : ℕ}
    (hD : D ≠ 0) {a u w T : ℚ} (ha : a ≠ 0) (hw : w ≠ 0)
    (S : SourceDetectorPrimePattern D a u w) (j : Fin 5 × Bool) (hp : p = S.p j)
    (hcut : 76176 < p) (hnot : p ≠ 2029147)
    (haunit : padicValRat p a = 0) (hDunit : padicValRat p (D : ℚ) = 0)
    (hwunit : padicValRat p w = 0)
    (h1 : u + sourceContactOffset D a 1 * w ^ 2 ≠ 0) (hT0 : T ≠ 0)
    (hT : padicValRat p T = 0) :
    0 < padicValRat p (detectorPoleInput ((408 : ℚ) / 409) (sourceContactWeight D a u w) T) := by
  rw [sourceDetectorPattern_pole_valuation hD ha hw S j hp hcut hnot haunit hDunit hwunit h1 hT0 hT]
  norm_num

/-! ## 7. The base prime `u`

Because the contact `θ = 0` has vanishing coefficient, the pattern value there
is the base `u` itself, so when `u` *is* a prime the whole contact bundle holds
at `p = u`: the ten cleared numerator orders are `1, 0, …, 0`, the base
numerator is a unit, `v_u R = 1`, `v_u q = -1`, and the pole order at `u` is
`1`.  This discharges the base-unit input of the cleared bridge at the base
prime, with no prime-selection hypothesis beyond the pattern. -/

/-- **The base prime is the zero-contact prime.**  If the base `u` is the
integer prime `p`, then `p` is the selected prime at the zero contact. -/
theorem sourceDetectorPattern_base_prime_eq {D : ℕ} {a u w : ℚ}
    (S : SourceDetectorPrimePattern D a u w) {p : ℕ} (hu : u = (p : ℚ)) :
    p = S.p (0, false) := by
  have hcast : ((S.p (0, false) : ℕ) : ℚ) = (p : ℚ) := by
    rw [S.value_zero, hu]
  exact_mod_cast hcast.symm

/-- **The contact valuation bundle at the base prime `u`.** -/
theorem sourceDetectorPattern_base_contact_valuation {p : ℕ} [Fact p.Prime] {D : ℕ}
    (hD : D ≠ 0) {a u w : ℚ} (ha : a ≠ 0) (hw : w ≠ 0)
    (S : SourceDetectorPrimePattern D a u w) (hu : u = (p : ℚ))
    (hcut : 76176 < p) (hnot : p ≠ 2029147)
    (haunit : padicValRat p a = 0) (hDunit : padicValRat p (D : ℚ) = 0)
    (hwunit : padicValRat p w = 0)
    (h1 : u + sourceContactOffset D a 1 * w ^ 2 ≠ 0) :
    (∀ j' : Fin 5 × Bool,
        padicValRat p (sourceDetectorContactNumerator D a u w j') =
          if j' = (0, false) then 1 else 0) ∧
      padicValRat p (a * u - ((D : ℚ) ^ 2 * w ^ 2)) = 0 ∧
      padicValRat p (sourceContactWeight D a u w) = 1 ∧
      padicValRat p (sourceContactQuotient D a u w) = -1 :=
  sourceDetectorPattern_contact_valuation hD ha hw S (0, false)
    (sourceDetectorPattern_base_prime_eq S hu) hcut hnot haunit hDunit hwunit h1

/-- **The pole order at the base prime `u` is `1`.** -/
theorem sourceDetectorPattern_base_pole_valuation {p : ℕ} [Fact p.Prime] {D : ℕ}
    (hD : D ≠ 0) {a u w T : ℚ} (ha : a ≠ 0) (hw : w ≠ 0)
    (S : SourceDetectorPrimePattern D a u w) (hu : u = (p : ℚ))
    (hcut : 76176 < p) (hnot : p ≠ 2029147)
    (haunit : padicValRat p a = 0) (hDunit : padicValRat p (D : ℚ) = 0)
    (hwunit : padicValRat p w = 0)
    (h1 : u + sourceContactOffset D a 1 * w ^ 2 ≠ 0) (hT0 : T ≠ 0)
    (hT : padicValRat p T = 0) :
    padicValRat p (detectorPoleInput ((408 : ℚ) / 409) (sourceContactWeight D a u w) T) = 1 :=
  sourceDetectorPattern_pole_valuation hD ha hw S (0, false)
    (sourceDetectorPattern_base_prime_eq S hu) hcut hnot haunit hDunit hwunit h1 hT0 hT

/-! ## 8. Reducing the depth input to a divisibility condition

The three depth hypotheses of `sourceDetectorPoleInput_admissible` are
inequalities on `v_p δ` for the normalized perturbation `δ = t - 1`.  Since
`δ = (a u - D₀ ^ 2 w ^ 2) / (D₀ ^ 2 w ^ 2)`, the order of `δ` is the order of
the *integer* base numerator minus the order of the clearing denominator, so
each depth hypothesis becomes a divisibility inequality on
`a u - D₀ ^ 2 w ^ 2`. -/

/-- **The perturbation is the base numerator over the clearing denominator.** -/
theorem sourceDetectorPerturbation_eq_num_div {D : ℕ} (hD : D ≠ 0) {a u w : ℚ}
    (hw : w ≠ 0) :
    sourceDetectorPerturbation D a u w =
      (a * u - ((D : ℚ) ^ 2 * w ^ 2)) / ((D : ℚ) ^ 2 * w ^ 2) := by
  have hD' : (D : ℚ) ≠ 0 := by exact_mod_cast hD
  have hK : ((D : ℚ) ^ 2 * w ^ 2) ≠ 0 :=
    mul_ne_zero (pow_ne_zero 2 hD') (pow_ne_zero 2 hw)
  simp only [sourceDetectorPerturbation]
  field_simp

/-- **The order of the perturbation.**  `v_p δ = v_p (a u - D₀ ^ 2 w ^ 2)
- 2 v_p D₀ - 2 v_p w`. -/
theorem sourceDetectorPerturbation_valuation_eq {p : ℕ} [Fact p.Prime] {D : ℕ} (hD : D ≠ 0)
    {a u w : ℚ} (hw : w ≠ 0) (hnum : a * u - ((D : ℚ) ^ 2 * w ^ 2) ≠ 0) :
    padicValRat p (sourceDetectorPerturbation D a u w) =
      padicValRat p (a * u - ((D : ℚ) ^ 2 * w ^ 2)) -
        (2 * padicValRat p (D : ℚ) + 2 * padicValRat p w) := by
  have hD' : (D : ℚ) ≠ 0 := by exact_mod_cast hD
  have hK : ((D : ℚ) ^ 2 * w ^ 2) ≠ 0 :=
    mul_ne_zero (pow_ne_zero 2 hD') (pow_ne_zero 2 hw)
  rw [sourceDetectorPerturbation_eq_num_div hD hw, padicValRat.div hnum hK,
    padicValRat.mul (pow_ne_zero 2 hD') (pow_ne_zero 2 hw), padicValRat.pow, padicValRat.pow]
  ring

/-- **Depth from a divisibility inequality.**  If the base numerator's order
plus `m` is at most the order of the clearing denominator, the perturbation is
`m` powers deep. -/
theorem sourceDetectorPerturbation_depth {p : ℕ} [Fact p.Prime] {D : ℕ} (hD : D ≠ 0)
    {a u w : ℚ} (hw : w ≠ 0) (hnum : a * u - ((D : ℚ) ^ 2 * w ^ 2) ≠ 0) {m : ℤ}
    (hdepth : padicValRat p (a * u - ((D : ℚ) ^ 2 * w ^ 2)) + m ≤
      2 * padicValRat p (D : ℚ) + 2 * padicValRat p w) :
    padicValRat p (sourceDetectorPerturbation D a u w) ≤ -m := by
  rw [sourceDetectorPerturbation_valuation_eq hD hw hnum]
  omega

/-- **The `2`-adic depth `v₂ δ ≤ -4`** from the corresponding divisibility
inequality. -/
theorem sourceDetectorPerturbation_depth_two {D : ℕ} (hD : D ≠ 0) {a u w : ℚ}
    (hw : w ≠ 0) (hnum : a * u - ((D : ℚ) ^ 2 * w ^ 2) ≠ 0)
    (hdepth : padicValRat 2 (a * u - ((D : ℚ) ^ 2 * w ^ 2)) + 4 ≤
      2 * padicValRat 2 (D : ℚ) + 2 * padicValRat 2 w) :
    padicValRat 2 (sourceDetectorPerturbation D a u w) ≤ -4 :=
  sourceDetectorPerturbation_depth hD hw hnum hdepth

/-- **The `3`-adic depth `v₃ δ ≤ -1`** from the corresponding divisibility
inequality. -/
theorem sourceDetectorPerturbation_depth_three {D : ℕ} (hD : D ≠ 0) {a u w : ℚ}
    (hw : w ≠ 0) (hnum : a * u - ((D : ℚ) ^ 2 * w ^ 2) ≠ 0)
    (hdepth : padicValRat 3 (a * u - ((D : ℚ) ^ 2 * w ^ 2)) + 1 ≤
      2 * padicValRat 3 (D : ℚ) + 2 * padicValRat 3 w) :
    padicValRat 3 (sourceDetectorPerturbation D a u w) ≤ -1 :=
  sourceDetectorPerturbation_depth hD hw hnum hdepth

/-- **The `17`-adic depth `v₁₇ δ ≤ -1`** from the corresponding divisibility
inequality. -/
theorem sourceDetectorPerturbation_depth_seventeen {D : ℕ} (hD : D ≠ 0) {a u w : ℚ}
    (hw : w ≠ 0) (hnum : a * u - ((D : ℚ) ^ 2 * w ^ 2) ≠ 0)
    (hdepth : padicValRat 17 (a * u - ((D : ℚ) ^ 2 * w ^ 2)) + 1 ≤
      2 * padicValRat 17 (D : ℚ) + 2 * padicValRat 17 w) :
    padicValRat 17 (sourceDetectorPerturbation D a u w) ≤ -1 :=
  sourceDetectorPerturbation_depth hD hw hnum hdepth

end Quartic
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
