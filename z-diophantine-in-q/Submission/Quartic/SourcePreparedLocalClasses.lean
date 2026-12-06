/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import Quartic.SourcePadic

/-!
# Zero-preparation local classes: `B (B - b²) = B² (1 - b/17)` at `2, 3, 17`

This file formalizes the local arithmetic paragraph of
`arithmetic_dependencies_20261108_v8`, §“Pole realization with zero
preparation”.  For a rational pole input `b` with `B = 17 b`, the auxiliary
quantity attached to *zero* preparation parameter is

`sourceZeroPrepAux b = B (B - b²) = B² (1 - b/17)`,

whose unit factor is `sourceZeroPrepUnit b = 1 - b/17`.

The paper claims, for an admissible input (`0 < b < 17`, square at `2, 3, 17`,
`v₂(b) ≥ 3`, `v₃(b) ≥ 1`, `v₁₇(b) ≥ 2`), that this quantity is positive and a
square in each of the completions `ℚ₂, ℚ₃, ℚ₁₇`, and that the square classes of
`B` and of the auxiliary quantity are mutually local squares at the primes
dividing the other.

Formalized here:

* `sourceZeroPrepAux_eq_sq_mul_unit`, `sourceZeroPrepAux_eq_factor`: the two
  algebraic forms of the auxiliary quantity.
* `sourceZeroPrepAux_pos`: positivity on `0 < b < 17`.
* `sourceZeroPrepAux_valuation_eq` and the three instances
  `sourceZeroPrepAux_valuation_two/three/seventeen`: the valuation is twice the
  valuation of `B` plus the valuation of the unit factor; at `2, 3, 17` the unit
  factor is a unit, so the auxiliary valuation is even and the local class is
  trivial.
* `sourceZeroPrepUnit_local_square_two/three/seventeen`: the unit factor is a
  local square at `2, 3, 17` by the Hensel thresholds established in
  `Quartic/SourcePadic.lean` (`sourcePadicRat_one_add_square_at_two`,
  `sourcePadicRat_one_add_square_of_pos_valuation`).
* `sourceZeroPrepAux_local_square_two/three/seventeen`: hence the auxiliary
  quantity `B² (1 - b/17)` itself is a square in each of the three completions.
* `sourceZeroPrepAux_local_square_of_odd_pos_valuation`: at every odd prime `p ≠ 17`
  with positive `b`-valuation the unit factor is a *unit* and the auxiliary
  quantity is a local square — the “`p | μ ⟹ p ∤ θ`” half of the mutual local
  square statement.
* `sourceZeroPrepB_local_square_of_unit_ne`: conversely, at an odd prime
  `p ∉ {2, 17}` where `b` is a unit and the unit factor is not a unit,
  `B = 17 b = 17² (1 + z)` with `z` of positive valuation, so `B` is a local
  square — the “`p | θ ⟹ p | μ` is false” half.
* `sourceZeroPrepAux_local_data`: the packaged statement matching the paper's
  admissibility hypothesis set, including parity of the `b`-valuations and
  oddness of `v₁₇(B)`.

* `sourceZeroPrep_support_disjoint`: away from `2` and `17`, for `p`-adically
  integral `b`, the squarefree parts of `B` and of `B (B - b²)` cannot both have
  odd valuation at a prime, i.e. their supports are disjoint there.

What is *not* formalized here (and remains open, see the report): the
squarefree-part congruence conclusions `μ ≡ 17 (mod 24)` and `θ ≡ 1 (mod 24)`
and the literal support-disjointness statement for the squarefree
representatives.  Those need a squarefree-part representative construction for
rationals together with the residue criteria for squares in `ℤ₂`- and `ℤ₃`-units,
which are not available in the pinned Mathlib.  None of the results below
discharges `sourcePolePreparedRealizationPremise`; they verify its local
square-class inputs only.
-/

namespace Quartic

local instance : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

local instance : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩

local instance : Fact (Nat.Prime 17) := ⟨by decide⟩

/-! ### The auxiliary quantity and its unit factor -/

/-- The zero-preparation auxiliary quantity `B (B - b²)` at `B = 17 b`. -/
def sourceZeroPrepAux (b : ℚ) : ℚ := 17 * b * (17 * b - b ^ 2)

/-- The unit factor `1 - b/17` left after removing the square `B²`. -/
def sourceZeroPrepUnit (b : ℚ) : ℚ := 1 - b / 17

theorem sourceZeroPrepAux_eq_sq_mul_unit (b : ℚ) :
    sourceZeroPrepAux b = (17 * b) ^ 2 * sourceZeroPrepUnit b := by
  simp only [sourceZeroPrepAux, sourceZeroPrepUnit]
  ring

theorem sourceZeroPrepAux_eq_factor (b : ℚ) :
    sourceZeroPrepAux b = 17 * b ^ 2 * (17 - b) := by
  simp only [sourceZeroPrepAux]
  ring

theorem sourceZeroPrepUnit_def (b : ℚ) : sourceZeroPrepUnit b = 1 + (-(b / 17)) := by
  simp only [sourceZeroPrepUnit]
  ring

/-- `B (B - b²)` is positive on the source range `0 < b < 17`. -/
theorem sourceZeroPrepAux_pos {b : ℚ} (h0 : 0 < b) (h17 : b < 17) :
    0 < sourceZeroPrepAux b := by
  rw [sourceZeroPrepAux_eq_factor]
  have hb2 : (0 : ℚ) < b ^ 2 := by positivity
  have hsub : (0 : ℚ) < 17 - b := by linarith
  exact mul_pos (by linarith) hsub

theorem sourceZeroPrepUnit_ne_zero_of_ne {b : ℚ} (hb17 : b ≠ 17) :
    sourceZeroPrepUnit b ≠ 0 := by
  intro h
  apply hb17
  have h' : b / 17 = 1 := by
    simp only [sourceZeroPrepUnit] at h
    linarith
  field_simp at h'
  linarith

/-! ### Valuations of the auxiliary quantity -/

/-- A prime `n ≠ p` has vanishing `p`-adic valuation. -/
theorem sourcePadicValRat_prime_eq_zero {p n : ℕ} [Fact p.Prime] (hn : Nat.Prime n)
    (hne : n ≠ p) : padicValRat p (n : ℚ) = 0 := by
  rw [padicValRat.of_nat,
    multiplicity_eq_zero_of_not_dvd (a := p) (b := n) (by
      intro hdvd
      exact hne ((hn.dvd_iff_eq (Fact.out : Nat.Prime p).ne_one).mp hdvd))]
  norm_num

theorem sourcePadicValRat_seventeen_two : padicValRat 2 (17 : ℚ) = 0 :=
  sourcePadicValRat_prime_eq_zero (p := 2) (n := 17) (by decide) (by norm_num)

theorem sourcePadicValRat_seventeen_three : padicValRat 3 (17 : ℚ) = 0 :=
  sourcePadicValRat_prime_eq_zero (p := 3) (n := 17) (by decide) (by norm_num)

theorem sourcePadicValRat_seventeen_seventeen : padicValRat 17 (17 : ℚ) = 1 := by
  change padicValRat 17 ((17 : ℕ) : ℚ) = 1
  rw [padicValRat.of_nat, Nat.Prime.multiplicity_self]
  norm_num

theorem sourcePadicValRat_sixteen_two : padicValRat 2 (16 : ℚ) = 4 := by
  change padicValRat 2 ((16 : ℕ) : ℚ) = 4
  rw [padicValRat.of_nat, show (16 : ℕ) = 2 ^ 4 by norm_num, Nat.multiplicity_pow,
    Nat.Prime.multiplicity_self]
  norm_num

/-- A rational perturbation of one with positive `p`-adic valuation leaves the
unit `1` alone: the difference is a unit. -/
theorem sourceZeroPrepUnit_valuation_zero {p : ℕ} [Fact p.Prime] {b : ℚ}
    (hb : 0 < padicValRat p (b / 17)) : padicValRat p (sourceZeroPrepUnit b) = 0 := by
  have hb0 : b / 17 ≠ 0 := by
    intro h
    rw [h] at hb
    simp at hb
  have hne : (1 : ℚ) + (-(b / 17)) ≠ 0 := by
    intro h
    have hzero : b / 17 = 1 := by linarith
    rw [hzero] at hb
    rw [padicValRat.one] at hb
    exact lt_irrefl _ hb
  have hlt : padicValRat p (1 : ℚ) < padicValRat p (-(b / 17)) := by
    rw [padicValRat.neg, padicValRat.one]
    exact hb
  have := padicValRat.add_eq_of_lt (p := p) (q := (1 : ℚ)) (r := -(b / 17)) hne
    one_ne_zero (neg_ne_zero.mpr hb0) hlt
  rw [sourceZeroPrepUnit_def]
  simpa [padicValRat.one] using this

theorem sourceZeroPrepUnit_valuation_zero_of_valuation_div {p : ℕ} [Fact p.Prime]
    (hp17 : p ≠ 17) {b : ℚ} (hb0 : b ≠ 0) (hb : 0 < padicValRat p b) :
    padicValRat p (sourceZeroPrepUnit b) = 0 := by
  refine sourceZeroPrepUnit_valuation_zero (p := p) ?_
  rw [padicValRat.div hb0 (by norm_num : (17 : ℚ) ≠ 0)]
  have h17 : padicValRat p (17 : ℚ) = 0 :=
    sourcePadicValRat_prime_eq_zero (p := p) (n := 17) (by decide) hp17.symm
  rw [h17]
  omega

/-- The valuation of the zero-preparation auxiliary quantity splits as twice the
valuation of `B` plus the valuation of the unit factor. -/
theorem sourceZeroPrepAux_valuation_eq {p : ℕ} [Fact p.Prime] {b : ℚ} (hb0 : b ≠ 0)
    (hb17 : b ≠ 17) :
    padicValRat p (sourceZeroPrepAux b) =
      2 * padicValRat p (17 * b) + padicValRat p (sourceZeroPrepUnit b) := by
  have h17b : 17 * b ≠ 0 := mul_ne_zero (by norm_num) hb0
  have hunit : sourceZeroPrepUnit b ≠ 0 := sourceZeroPrepUnit_ne_zero_of_ne hb17
  rw [sourceZeroPrepAux_eq_sq_mul_unit, padicValRat.mul (pow_ne_zero 2 h17b) hunit]
  simp only [padicValRat.pow]
  ring

theorem sourceZeroPrepAux_valuation_two {b : ℚ} (hb0 : b ≠ 0)
    (hb : 3 ≤ padicValRat 2 b) :
    padicValRat 2 (sourceZeroPrepAux b) = 2 * padicValRat 2 (17 * b) := by
  have hb17 : b ≠ 17 := by
    intro h
    rw [h] at hb
    rw [sourcePadicValRat_seventeen_two] at hb
    omega
  rw [sourceZeroPrepAux_valuation_eq hb0 hb17,
    sourceZeroPrepUnit_valuation_zero_of_valuation_div (by norm_num) hb0 (by omega),
    add_zero]

theorem sourceZeroPrepAux_valuation_three {b : ℚ} (hb0 : b ≠ 0)
    (hb : 1 ≤ padicValRat 3 b) :
    padicValRat 3 (sourceZeroPrepAux b) = 2 * padicValRat 3 (17 * b) := by
  have hb17 : b ≠ 17 := by
    intro h
    rw [h] at hb
    rw [sourcePadicValRat_seventeen_three] at hb
    omega
  rw [sourceZeroPrepAux_valuation_eq hb0 hb17,
    sourceZeroPrepUnit_valuation_zero_of_valuation_div (by norm_num) hb0 (by omega),
    add_zero]

theorem sourceZeroPrepAux_valuation_seventeen {b : ℚ} (hb0 : b ≠ 0)
    (hb : 2 ≤ padicValRat 17 b) :
    padicValRat 17 (sourceZeroPrepAux b) = 2 * padicValRat 17 (17 * b) := by
  have hb17 : b ≠ 17 := by
    intro h
    rw [h] at hb
    rw [sourcePadicValRat_seventeen_seventeen] at hb
    omega
  have hdiv : 0 < padicValRat 17 (b / 17) := by
    rw [padicValRat.div hb0 (by norm_num : (17 : ℚ) ≠ 0),
      sourcePadicValRat_seventeen_seventeen]
    omega
  rw [sourceZeroPrepAux_valuation_eq hb0 hb17,
    sourceZeroPrepUnit_valuation_zero hdiv, add_zero]

/-! ### The unit factor is a local square at `2`, `3`, and `17` -/

theorem sourceZeroPrepUnit_local_square_two {b : ℚ} (hb : 3 ≤ padicValRat 2 b) :
    IsSquare (algebraMap ℚ (Padic 2) (sourceZeroPrepUnit b)) := by
  have hb0 : b ≠ 0 := by
    intro h
    rw [h] at hb
    simp at hb
  have hq : 3 ≤ padicValRat 2 (-(b / 17)) := by
    rw [padicValRat.neg, padicValRat.div hb0 (by norm_num : (17 : ℚ) ≠ 0),
      sourcePadicValRat_seventeen_two]
    omega
  have h := sourcePadicRat_one_add_square_at_two (-(b / 17)) hq
  rw [sourceZeroPrepUnit_def]
  simpa using h

theorem sourceZeroPrepUnit_local_square_three {b : ℚ} (hb : 1 ≤ padicValRat 3 b) :
    IsSquare (algebraMap ℚ (Padic 3) (sourceZeroPrepUnit b)) := by
  have hb0 : b ≠ 0 := by
    intro h
    rw [h] at hb
    simp at hb
  have hq : 0 < padicValRat 3 (-(b / 17)) := by
    rw [padicValRat.neg, padicValRat.div hb0 (by norm_num : (17 : ℚ) ≠ 0),
      sourcePadicValRat_seventeen_three]
    omega
  have h := sourcePadicRat_one_add_square_of_pos_valuation (p := 3) (by norm_num) _ hq
  rw [sourceZeroPrepUnit_def]
  simpa using h

theorem sourceZeroPrepUnit_local_square_seventeen {b : ℚ} (hb : 2 ≤ padicValRat 17 b) :
    IsSquare (algebraMap ℚ (Padic 17) (sourceZeroPrepUnit b)) := by
  have hb0 : b ≠ 0 := by
    intro h
    rw [h] at hb
    simp at hb
  have hq : 0 < padicValRat 17 (-(b / 17)) := by
    rw [padicValRat.neg, padicValRat.div hb0 (by norm_num : (17 : ℚ) ≠ 0),
      sourcePadicValRat_seventeen_seventeen]
    omega
  have h := sourcePadicRat_one_add_square_of_pos_valuation (p := 17) (by norm_num) _ hq
  rw [sourceZeroPrepUnit_def]
  simpa using h

/-! ### The auxiliary quantity is a local square at `2`, `3`, and `17` -/

theorem sourceZeroPrepAux_local_square_two {b : ℚ} (hb : 3 ≤ padicValRat 2 b) :
    IsSquare (algebraMap ℚ (Padic 2) (sourceZeroPrepAux b)) := by
  obtain ⟨c, hc⟩ := sourceZeroPrepUnit_local_square_two hb
  rw [sourceZeroPrepAux_eq_sq_mul_unit]
  refine ⟨algebraMap ℚ (Padic 2) (17 * b) * c, ?_⟩
  rw [map_mul, map_pow, hc]
  ring

theorem sourceZeroPrepAux_local_square_three {b : ℚ} (hb : 1 ≤ padicValRat 3 b) :
    IsSquare (algebraMap ℚ (Padic 3) (sourceZeroPrepAux b)) := by
  obtain ⟨c, hc⟩ := sourceZeroPrepUnit_local_square_three hb
  rw [sourceZeroPrepAux_eq_sq_mul_unit]
  refine ⟨algebraMap ℚ (Padic 3) (17 * b) * c, ?_⟩
  rw [map_mul, map_pow, hc]
  ring

theorem sourceZeroPrepAux_local_square_seventeen {b : ℚ} (hb : 2 ≤ padicValRat 17 b) :
    IsSquare (algebraMap ℚ (Padic 17) (sourceZeroPrepAux b)) := by
  obtain ⟨c, hc⟩ := sourceZeroPrepUnit_local_square_seventeen hb
  rw [sourceZeroPrepAux_eq_sq_mul_unit]
  refine ⟨algebraMap ℚ (Padic 17) (17 * b) * c, ?_⟩
  rw [map_mul, map_pow, hc]
  ring

/-! ### The local square class of `B = 17 b` at `2` and `17` -/

theorem sourceSeventeen_local_square_two : IsSquare (algebraMap ℚ (Padic 2) (17 : ℚ)) := by
  have h16 : (17 : ℚ) = 1 + 16 := by norm_num
  rw [h16]
  have h := sourcePadicRat_one_add_square_at_two (16 : ℚ) (by
    rw [sourcePadicValRat_sixteen_two]
    norm_num)
  simpa using h

theorem sourceZeroPrepB_local_square_two {b : ℚ}
    (hb : IsSquare (algebraMap ℚ (Padic 2) b)) :
    IsSquare (algebraMap ℚ (Padic 2) (17 * b)) := by
  have h := IsSquare.mul sourceSeventeen_local_square_two hb
  rw [map_mul]
  exact h

/-- `17 b` is never a square at the prime `17` once `v₁₇(b)` is even: the
valuation `1 + v₁₇(b)` is odd.  This is the local reason `17` lies in the
support of the squarefree representative of `B`. -/
theorem sourceZeroPrepB_not_isSquare_seventeen {b : ℚ}
    (hb0 : b ≠ 0) (hbeven : Even (padicValRat 17 b)) :
    ¬ IsSquare (algebraMap ℚ (Padic 17) (17 * b)) := by
  refine sourcePadicRat_not_isSquare_of_odd_valuation (17 * b) ?_
  rw [padicValRat.mul (by norm_num : (17 : ℚ) ≠ 0) hb0, sourcePadicValRat_seventeen_seventeen]
  rcases hbeven with ⟨k, hk⟩
  exact ⟨k, by omega⟩

/-! ### Mutual local squares at odd primes -/

/-- At an odd prime `p ≠ 17` where `b` has positive valuation, the unit factor
`1 - b/17` is a unit and the auxiliary quantity is a local square (its square
class is the trivial class of `B²`).  This is the “primes dividing the
squarefree part of `B` do not divide that of `B (B - b²)`” half of the
manuscript's mutual-local-square statement. -/
theorem sourceZeroPrepAux_local_square_of_odd_pos_valuation {p : ℕ} [Fact p.Prime]
    (hp2 : p ≠ 2) (hp17 : p ≠ 17) {b : ℚ} (hb0 : b ≠ 0) (hb : 0 < padicValRat p b) :
    IsSquare (algebraMap ℚ (Padic p) (sourceZeroPrepAux b)) ∧
      padicValRat p (sourceZeroPrepUnit b) = 0 ∧
        padicValRat p (sourceZeroPrepAux b) = 2 * padicValRat p (17 * b) := by
  have hunit : IsSquare (algebraMap ℚ (Padic p) (sourceZeroPrepUnit b)) := by
    have hq : 0 < padicValRat p (-(b / 17)) := by
      rw [padicValRat.neg, padicValRat.div hb0 (by norm_num : (17 : ℚ) ≠ 0)]
      have h17 : padicValRat p (17 : ℚ) = 0 :=
        sourcePadicValRat_prime_eq_zero (p := p) (n := 17) (by decide) hp17.symm
      rw [h17]
      omega
    have h := sourcePadicRat_one_add_square_of_pos_valuation hp2 _ hq
    rw [sourceZeroPrepUnit_def]
    simpa using h
  obtain ⟨c, hc⟩ := hunit
  have hval : padicValRat p (sourceZeroPrepUnit b) = 0 :=
    sourceZeroPrepUnit_valuation_zero_of_valuation_div hp17 hb0 hb
  have hb17 : b ≠ 17 := by
    intro h
    rw [h] at hb
    have h0 : padicValRat p (17 : ℚ) = 0 :=
      sourcePadicValRat_prime_eq_zero (p := p) (n := 17) (by decide) hp17.symm
    rw [h0] at hb
    exact lt_irrefl _ hb
  have haux : IsSquare (algebraMap ℚ (Padic p) (sourceZeroPrepAux b)) := by
    rw [sourceZeroPrepAux_eq_sq_mul_unit]
    refine ⟨algebraMap ℚ (Padic p) (17 * b) * c, ?_⟩
    rw [map_mul, map_pow, hc]
    ring
  have hauxval : padicValRat p (sourceZeroPrepAux b) = 2 * padicValRat p (17 * b) := by
    rw [sourceZeroPrepAux_valuation_eq hb0 hb17, hval, add_zero]
  exact ⟨haux, hval, hauxval⟩

/-- Conversely, at an odd prime `p ∉ {2, 17}` where `b` is a unit and the unit
factor is not a unit, `B = 17² (1 + z)` with `vₚ(z) ≥ 1`, so `B` is a local
square.  This is the “a prime dividing the squarefree part of `B (B - b²)`
does not divide that of `B`” half of the manuscript's statement. -/
theorem sourceZeroPrepB_local_square_of_unit_ne {p : ℕ} [Fact p.Prime]
    (hp2 : p ≠ 2) (hp17 : p ≠ 17) {b : ℚ} (hb0 : b ≠ 0) (hb17 : b ≠ 17)
    (hbv : padicValRat p b = 0) (hunit : padicValRat p (sourceZeroPrepUnit b) ≠ 0) :
    IsSquare (algebraMap ℚ (Padic p) (17 * b)) := by
  have h17 : padicValRat p (17 : ℚ) = 0 :=
    sourcePadicValRat_prime_eq_zero (p := p) (n := 17) (by decide) hp17.symm
  have hbdiv : padicValRat p (b / 17) = 0 := by
    rw [padicValRat.div hb0 (by norm_num : (17 : ℚ) ≠ 0), hbv, h17, sub_zero]
  have hne : sourceZeroPrepUnit b ≠ 0 := sourceZeroPrepUnit_ne_zero_of_ne hb17
  have hne' : (1 : ℚ) + (-(b / 17)) ≠ 0 := by
    rw [← sourceZeroPrepUnit_def]
    exact hne
  have hge : 0 ≤ padicValRat p (sourceZeroPrepUnit b) := by
    have hmin := padicValRat.min_le_padicValRat_add (p := p) (q := (1 : ℚ))
      (r := -(b / 17)) hne'
    rw [padicValRat.neg, padicValRat.one, hbdiv, min_self] at hmin
    rwa [sourceZeroPrepUnit_def]
  have hpos : 0 < padicValRat p (sourceZeroPrepUnit b) := by omega
  -- `B = 17² * (1 + z)` with `z = -((17 - b)/17)`
  have hvalz : 0 < padicValRat p (-((17 - b) / 17)) := by
    have hid : sourceZeroPrepUnit b = (17 - b) / 17 := by
      simp only [sourceZeroPrepUnit]
      field_simp
    rw [padicValRat.neg]
    rw [hid] at hpos
    exact hpos
  have hsquare : IsSquare (algebraMap ℚ (Padic p) (1 + -((17 - b) / 17))) := by
    have h := sourcePadicRat_one_add_square_of_pos_valuation hp2 (-((17 - b) / 17)) hvalz
    simpa using h
  obtain ⟨c, hc⟩ := hsquare
  have hseventeen : IsSquare (algebraMap ℚ (Padic p) (17 : ℚ) ^ 2) := by
    rw [pow_two]
    exact IsSquare.mul_self _
  obtain ⟨d, hd⟩ := hseventeen
  have hfac : (17 : ℚ) * b = 17 ^ 2 * (1 + -((17 - b) / 17)) := by
    field_simp
    ring
  refine ⟨d * c, ?_⟩
  have hgoal : algebraMap ℚ (Padic p) (17 * b) =
      (algebraMap ℚ (Padic p) (17 : ℚ)) ^ 2 *
        (algebraMap ℚ (Padic p) (1 + -((17 - b) / 17))) := by
    rw [hfac, map_mul, map_pow]
  rw [hgoal, hd, hc]
  ring

/-- **Support disjointness at the valuation level.**  For a `p`-adically integral
input `b` (`0 ≤ vₚ(b)`) and an odd prime `p ≠ 17`, it is impossible for both
`vₚ(B)` and `vₚ(B (B - b²))` to be odd.  If `0 < vₚ(b)` the unit factor
`1 - b/17` is a unit and `vₚ(B (B - b²)) = 2 vₚ(B)` is even; if instead
`vₚ(b) = 0` then `vₚ(B) = vₚ(b) = 0` is even.  Consequently the squarefree parts
of `B` and of `B (B - b²)` have disjoint support away from `2` and `17`. -/
theorem sourceZeroPrep_support_disjoint {p : ℕ} [Fact p.Prime] (hp17 : p ≠ 17)
    {b : ℚ} (hb0 : b ≠ 0) (hb17 : b ≠ 17) (hint : 0 ≤ padicValRat p b) :
    ¬ (Odd (padicValRat p (17 * b)) ∧ Odd (padicValRat p (sourceZeroPrepAux b))) := by
  have h17 : padicValRat p (17 : ℚ) = 0 :=
    sourcePadicValRat_prime_eq_zero (p := p) (n := 17) (by decide) hp17.symm
  have hBval : padicValRat p (17 * b) = padicValRat p b := by
    rw [padicValRat.mul (by norm_num : (17 : ℚ) ≠ 0) hb0, h17, zero_add]
  rintro ⟨hB, haux⟩
  by_cases hvb : 0 < padicValRat p b
  · have hunit := sourceZeroPrepUnit_valuation_zero_of_valuation_div hp17 hb0 hvb
    have hval := sourceZeroPrepAux_valuation_eq (p := p) hb0 hb17
    rw [hunit, add_zero] at hval
    obtain ⟨k, hk⟩ := haux
    omega
  · have hvb0 : padicValRat p b = 0 := le_antisymm (le_of_not_gt hvb) hint
    rw [hBval, hvb0] at hB
    obtain ⟨k, hk⟩ := hB
    omega

/-! ### The packaged local data for an admissible pole input -/

/-- The complete local data verified by the manuscript for a zero-preparation
auxiliary quantity attached to an admissible pole input: positivity, the three
local square classes of both `B (B - b²)` and (at `2`) of `B`, the parity of the
`b`-valuations, the oddness of `v₁₇(17 b)`, and the vanishing of the unit
factor's valuation at `2, 3, 17`. -/
theorem sourceZeroPrepAux_local_data (b : ℚ) (hb0 : 0 < b) (hb17 : b < 17)
    (hsq2 : IsSquare (algebraMap ℚ (Padic 2) b))
    (hsq3 : IsSquare (algebraMap ℚ (Padic 3) b))
    (hsq17 : IsSquare (algebraMap ℚ (Padic 17) b))
    (hv2 : 3 ≤ padicValRat 2 b) (hv3 : 1 ≤ padicValRat 3 b)
    (hv17 : 2 ≤ padicValRat 17 b) :
    0 < sourceZeroPrepAux b ∧
      IsSquare (algebraMap ℚ (Padic 2) (sourceZeroPrepAux b)) ∧
        IsSquare (algebraMap ℚ (Padic 3) (sourceZeroPrepAux b)) ∧
          IsSquare (algebraMap ℚ (Padic 17) (sourceZeroPrepAux b)) ∧
            IsSquare (algebraMap ℚ (Padic 2) (17 * b)) ∧
              Even (padicValRat 2 b) ∧
                Even (padicValRat 3 b) ∧
                  Even (padicValRat 17 b) ∧
                    padicValRat 2 (sourceZeroPrepUnit b) = 0 ∧
                      padicValRat 3 (sourceZeroPrepUnit b) = 0 ∧
                        padicValRat 17 (sourceZeroPrepUnit b) = 0 ∧
                          Odd (padicValRat 17 (17 * b)) := by
  have hbne : b ≠ 0 := ne_of_gt hb0
  have hb17ne : b ≠ 17 := ne_of_lt hb17
  have heven2 : Even (padicValRat 2 b) := sourcePadicValRat_even_of_isSquare b hsq2
  have heven3 : Even (padicValRat 3 b) := sourcePadicValRat_even_of_isSquare b hsq3
  have heven17 : Even (padicValRat 17 b) := sourcePadicValRat_even_of_isSquare b hsq17
  refine ⟨sourceZeroPrepAux_pos hb0 hb17, sourceZeroPrepAux_local_square_two hv2,
    sourceZeroPrepAux_local_square_three hv3, sourceZeroPrepAux_local_square_seventeen hv17,
    sourceZeroPrepB_local_square_two hsq2, heven2, heven3, heven17, ?_, ?_, ?_, ?_⟩
  · exact sourceZeroPrepUnit_valuation_zero_of_valuation_div (by norm_num) hbne (by omega)
  · exact sourceZeroPrepUnit_valuation_zero_of_valuation_div (by norm_num) hbne (by omega)
  · have hdiv : 0 < padicValRat 17 (b / 17) := by
      rw [padicValRat.div hbne (by norm_num : (17 : ℚ) ≠ 0),
        sourcePadicValRat_seventeen_seventeen]
      omega
    exact sourceZeroPrepUnit_valuation_zero hdiv
  · rw [padicValRat.mul (by norm_num : (17 : ℚ) ≠ 0) hbne,
      sourcePadicValRat_seventeen_seventeen]
    rcases heven17 with ⟨k, hk⟩
    exact ⟨k, by omega⟩

end Quartic
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
