/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import Quartic.SourcePrimeContactOffsets
import Quartic.SourcePreparedLocalClasses

/-!
# Finite preparation of the detector pole input

The v21 source's simultaneous-completeness section
(`quartic262_20261110_v21.tex`, §*Simultaneous completeness*, the finite
preparation paragraph and the subsequent prime-pattern paragraph) prepares the
detector pole input `𝔟 = γ ^ 2 * R / Tr(W⁻¹) ^ 2` at the three primes
`2, 3, 17`:

* equation `eq:preparedsquare`,
  `R = ∏_{θ ∈ Θ₂} (1 + (1 - θ) / δ)` with `δ = t_* - 1` the normalized
  detector perturbation;
* the factors are `≡ 1` modulo eight at `2` and modulo `p` at an odd prepared
  prime, hence their product is a local square at `2, 3, 17`;
* the fixed factor has valuations `v₂(γ) = 3`, `v₃(γ) = v₁₇(γ) = 1`, and the
  reciprocal trace is close to `1/2`, so the pole input has valuations
  `4, 2, 2` at these primes, which satisfy all retained preparation
  inequalities.

This file proves exactly these statements, conditionally on the two explicit
depth hypotheses which the source produces by making the perturbation `δ` deep
enough at `2, 3, 17`:

* `padicValRat 2 δ ≤ -4`, `padicValRat 3 δ ≤ -1`, `padicValRat 17 δ ≤ -1`.

These thresholds are not slacked conventions: they are the exact depths needed
for the ten contact shifts `1 - θ` (`θ ∈ Θ₂`), whose valuations are bounded
below by `-1` at `2` and by `0` at `3` and `17`
(`sourceContactShift_valuation_lower_two/three/seventeen`). The bound is proved
uniformly from the common denominator `1952786 = 2 · 11 · 37 · 2399` of the ten
contacts (`tenContactRoot_eq_fraction`) rather than by a ten-fold case check.

## What is proved

* `sourceContactWeight_eq_perturbationProduct`: the exact product form
  `R = ∏_j (1 + (1 - θ_j) / δ)` of equation `eq:preparedsquare`, from the
  detector quotient identity (`sourceContactWeight_eq_contactPolynomial`) and
  the ten-root factorization of the contact polynomial. The single algebraic
  input is `1 - θ = δ · (1 + (1 - θ)/δ)` for `δ ≠ 0`
  (`sourceDetectorPerturbation_contact`).
* `sourceDetectorContactFactor_local_square_two/…_of_pos`: each factor is a
  local square in `ℚ_[p]` as soon as its perturbation `(1 - θ)/δ` is deep
  (`3` at `2`, `1` at an odd prime) — the source's “congruent to one modulo
  eight” condition, via `sourcePadicRat_one_add_square_at_two` and
  `sourcePadicRat_one_add_square_of_pos_valuation`.
* `sourceContactNumerator_integral`, `sourceContactShift_integral`,
  `padicValRat_one_sub_lower`, `sourceContactShift_valuation_lower_two/three/
  seventeen`: the ten contact shifts share the common denominator
  `1952786 = 2 · 11 · 37 · 2399`, so uniformly `v₂(1 - θ) ≥ -1` and
  `v₃(1 - θ) ≥ 0`, `v₁₇(1 - θ) ≥ 0` for every `θ ∈ Θ₂` — proved once from the
  common denominator, not by a ten-fold case check.
* `sourceDetectorPerturbation_factor_depth_two/three/seventeen`: the explicit
  depth thresholds `v₂(δ) ≤ -4`, `v₃(δ) ≤ -1`, `v₁₇(δ) ≤ -1` on the
  normalized perturbation force the required factor congruences
  `3 ≤ v₂`, `1 ≤ v₃`, `1 ≤ v₁₇` of the perturbations `(1 - θ)/δ`.
* `sourceDetectorContactFactor_valuation_eq_zero`,
  `sourceContactWeight_valuation_zero_two/three/seventeen`: each factor, and
  hence the whole weight, is a local *unit* at `2`, `3`, `17` under those
  depth hypotheses.
* `sourceContactWeight_local_square_two/three/seventeen`: the weight itself is
  a local square at `2`, `3`, `17` under the same hypotheses, i.e.
  `R_s(R_s + 9792) = R_s ^ 2 · R` has square reduced local class, matching the
  source's claim that the normalized denominator is a local square at all
  three preparation primes.

The depth hypotheses are exactly what choosing the precision index `h` (and
hence the exponent `c = a - 1` of the point `C_S = [c] P`) deep enough
produces; the statements above are therefore the “finite preparation” part of
the source's argument, isolated from the choice of `h`. The pole-input side
(the scalar factor `R_s (R_s + 9792) W ^ 2`, its local square classes and its
valuations `≥ 3, 1, 2`) is already available as
`sourceScalarR_integer_poleInput_local_squares` and
`sourceScalarR_integer_poleInput_local_valuation_bounds` in
`Quartic/SourcePadic.lean`.

## What is not proved

Nothing here produces a witness: the depth hypotheses are *assumed* (they are
consequences of choosing `D₀` and the index `h` deep enough, `W` integral at the
odd numerator primes, and the prime-pattern selection), the reciprocal trace
`τ` is not used at all, and the local data is not used here to conclude the
existence of the prepared coordinates. In particular the explicit choices of
`D₀`, `h` and `W` are *not* constructed, the away-from-contact (“square reduced
denominator off the ten contact numerators”) valuation statement is not
re-proved here, `OldRows` is not used, and neither `SourceRowsComplete` nor
`SourceRowsSound` is concluded.
-/

namespace Quartic

open Quartic.Detector

/-! ## 1. The normalized detector perturbation and the weight product -/

/-- The source's normalized detector perturbation `δ = t_* - 1`, with
`t_* = a * (u / (D ^ 2 * w ^ 2))` the normalized contact of the prime pattern. -/
def sourceDetectorPerturbation (D : ℕ) (a u w : ℚ) : ℚ :=
  a * (u / ((D : ℚ) ^ 2 * w ^ 2)) - 1

/-- One factor `1 + (1 - θ) / δ` of the prepared weight. -/
def sourceDetectorContactFactor (δ θ : ℚ) : ℚ := 1 + (1 - θ) / δ

theorem sourceDetectorPerturbation_eq {D : ℕ} {a u w : ℚ} :
    sourceDetectorPerturbation D a u w = a * (u / ((D : ℚ) ^ 2 * w ^ 2)) - 1 := rfl

/-- The contact shift `1 - θ` at a single contact, in the prepared factor
form. -/
theorem sourceDetectorPerturbation_contact {D : ℕ} {a u w : ℚ}
    (hδ : sourceDetectorPerturbation D a u w ≠ 0) (θ : ℚ) :
    a * (u / ((D : ℚ) ^ 2 * w ^ 2)) - θ =
      sourceDetectorPerturbation D a u w * sourceDetectorContactFactor
        (sourceDetectorPerturbation D a u w) θ := by
  have h1 : a * (u / ((D : ℚ) ^ 2 * w ^ 2)) - θ =
      sourceDetectorPerturbation D a u w + (1 - θ) := by
    simp only [sourceDetectorPerturbation]
    ring
  have h2 : sourceDetectorPerturbation D a u w *
      (1 + (1 - θ) / sourceDetectorPerturbation D a u w) =
      sourceDetectorPerturbation D a u w + (1 - θ) := by
    rw [mul_add, mul_one, mul_div_cancel₀ _ hδ]
  rw [h1]
  simp only [sourceDetectorContactFactor]
  exact h2.symm

/-- **Equation `eq:preparedsquare` of the source.** The detector weight is the
product of the ten prepared factors `1 + (1 - θ) / δ`, with
`δ = t_* - 1` the normalized detector perturbation. -/
theorem sourceContactWeight_eq_perturbationProduct {D : ℕ} (hD : D ≠ 0) {a : ℚ}
    (ha : a ≠ 0) {u w : ℚ} (hw : w ≠ 0) (hδ : sourceDetectorPerturbation D a u w ≠ 0) :
    sourceContactWeight D a u w =
      ∏ j : Fin 5 × Bool, sourceDetectorContactFactor
        (sourceDetectorPerturbation D a u w) (tenContactRoot j.1 j.2) := by
  have hprod : ∀ j : Fin 5 × Bool,
      a * (u / ((D : ℚ) ^ 2 * w ^ 2)) - tenContactRoot j.1 j.2 =
        sourceDetectorPerturbation D a u w * sourceDetectorContactFactor
          (sourceDetectorPerturbation D a u w) (tenContactRoot j.1 j.2) :=
    fun j => sourceDetectorPerturbation_contact hδ _
  rw [sourceContactWeight_eq_contactPolynomial hD ha hw, contactPolynomial_eq_tenContactRoot,
    Finset.prod_congr rfl (fun j _ => hprod j), Finset.prod_mul_distrib, Finset.prod_const,
    Finset.card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]
  exact mul_div_cancel_left₀ _ (pow_ne_zero 10 hδ)

/-! ## 2. Local square class and unit valuation of a single factor -/

/-- A rational perturbation of `1` by a `p`-adically small quantity is a unit
with residue one. -/
theorem padicValRat_one_add_eq_zero_of_pos {p : ℕ} [Fact p.Prime] {z : ℚ}
    (hz : 0 < padicValRat p z) : padicValRat p (1 + z) = 0 := by
  have hz0 : z ≠ 0 := by
    intro h
    rw [h] at hz
    simp at hz
  have hne : (1 : ℚ) + z ≠ 0 := by
    intro h
    have hz1 : z = -1 := by linarith
    rw [hz1, padicValRat.neg, padicValRat.one] at hz
    omega
  have hlt : padicValRat p (1 : ℚ) < padicValRat p z := by
    rw [padicValRat.one]
    exact hz
  have h := padicValRat.add_eq_of_lt (p := p) (q := (1 : ℚ)) (r := z) hne one_ne_zero hz0 hlt
  simpa [padicValRat.one] using h

/-- Each prepared factor is a `p`-adic unit as soon as its perturbation is
small. -/
theorem sourceDetectorContactFactor_valuation_eq_zero {p : ℕ} [Fact p.Prime] {δ θ : ℚ}
    (h : 0 < padicValRat p ((1 - θ) / δ)) :
    padicValRat p (sourceDetectorContactFactor δ θ) = 0 :=
  padicValRat_one_add_eq_zero_of_pos h

/-- A prepared factor with small perturbation is nonzero. -/
theorem sourceDetectorContactFactor_ne_zero_of_pos {p : ℕ} [Fact p.Prime] {δ θ : ℚ}
    (h : 0 < padicValRat p ((1 - θ) / δ)) : sourceDetectorContactFactor δ θ ≠ 0 := by
  intro hzero
  have hz : (1 - θ) / δ = -1 := by
    have hstep : (1 : ℚ) + (1 - θ) / δ = 0 := hzero
    linarith
  rw [hz, padicValRat.neg, padicValRat.one] at h
  simp at h

/-- At `2`, a factor congruent to one modulo eight is a `2`-adic square. -/
theorem sourceDetectorContactFactor_local_square_two {δ θ : ℚ}
    (h : 3 ≤ padicValRat 2 ((1 - θ) / δ)) :
    IsSquare (algebraMap ℚ (Padic 2) (sourceDetectorContactFactor δ θ)) := by
  have hsq := sourcePadicRat_one_add_square_at_two ((1 - θ) / δ) h
  simpa [sourceDetectorContactFactor, map_add] using hsq

/-- At an odd prime, a factor congruent to one modulo `p` is a `p`-adic
square. -/
theorem sourceDetectorContactFactor_local_square_of_pos {p : ℕ} [Fact p.Prime]
    (hp2 : p ≠ 2) {δ θ : ℚ} (h : 0 < padicValRat p ((1 - θ) / δ)) :
    IsSquare (algebraMap ℚ (Padic p) (sourceDetectorContactFactor δ θ)) := by
  have hsq := sourcePadicRat_one_add_square_of_pos_valuation hp2 ((1 - θ) / δ) h
  simpa [sourceDetectorContactFactor, map_add] using hsq

/-! ## 3. The exact depths at `2`, `3`, `17` -/

/-- The ten contact shifts share the integral common denominator
`1952786 = 2 · 11 · 37 · 2399`: `1952786 * (1 - θ)` is an integer for every
`θ ∈ Θ₂`. This is the finite certificate which makes the depth thresholds at
`2`, `3`, and `17` uniform in the contact label. -/
theorem sourceContactNumerator_integral (j : Fin 5 × Bool) :
    (balancedContactDenominator : ℚ) * tenContactRoot j.1 j.2 =
      (tenContactNumerator j.1 j.2 : ℚ) := by
  rw [tenContactRoot_eq_fraction]
  have hden : (balancedContactDenominator : ℚ) ≠ 0 := by
    norm_num [balancedContactDenominator]
  field_simp

/-- Consequently every contact shift also has an integral common denominator. -/
theorem sourceContactShift_integral (j : Fin 5 × Bool) :
    ∃ z : ℤ, (balancedContactDenominator : ℚ) * (1 - tenContactRoot j.1 j.2) = (z : ℚ) := by
  refine ⟨(balancedContactDenominator : ℤ) - tenContactNumerator j.1 j.2, ?_⟩
  have hnum := sourceContactNumerator_integral j
  push_cast
  linarith

/-- A uniform lower bound for the `p`-adic valuation of a contact shift, from
an integral common denominator: if `M * θ` is an integer then
`v_p (1 - θ) ≥ -v_p M`. -/
theorem padicValRat_one_sub_lower {p : ℕ} [Fact p.Prime] {θ : ℚ} {M : ℤ} {m : ℤ}
    (hM : M ≠ 0) (h : (M : ℚ) * θ = (m : ℚ)) :
    -padicValRat p (M : ℚ) ≤ padicValRat p (1 - θ) := by
  have hMq : (M : ℚ) ≠ 0 := by exact_mod_cast hM
  have hMint : 0 ≤ padicValRat p (M : ℚ) := by
    rw [padicValRat.of_int]
    exact_mod_cast Nat.zero_le _
  rcases eq_or_ne ((1 : ℚ) - θ) 0 with hzero | hne
  · rw [hzero, padicValRat.zero]
    omega
  · have hdiv : (1 : ℚ) - θ = ((M : ℚ) - (m : ℚ)) / (M : ℚ) := by
      field_simp
      linarith [h]
    have hnum : (M : ℚ) - (m : ℚ) ≠ 0 := by
      intro hz
      exact hne (by rw [hdiv, hz]; simp)
    rw [hdiv, padicValRat.div hnum hMq]
    have hint : 0 ≤ padicValRat p ((M : ℚ) - (m : ℚ)) := by
      rw [show (M : ℚ) - (m : ℚ) = ((M - m : ℤ) : ℚ) by push_cast; ring,
        padicValRat.of_int]
      exact_mod_cast Nat.zero_le _
    omega

/-- Casting an integer through `ℤ` does not change the p-adic valuation. -/
theorem sourcePadicValRat_natCast_intCast (p N : ℕ) :
    padicValRat p ((N : ℤ) : ℚ) = padicValRat p (N : ℚ) := by
  push_cast
  rfl

theorem sourcePadicValRat_balancedContactDenominator_two :
    padicValRat 2 (balancedContactDenominator : ℚ) = 1 := by
  letI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  change padicValRat 2 ((1952786 : ℕ) : ℚ) = 1
  rw [padicValRat.of_nat]
  have hfac : 1952786 = 2 * 976393 := by norm_num
  rw [hfac, Nat.multiplicity_mul (by norm_num) (by norm_num),
    Nat.Prime.multiplicity_self,
    multiplicity_eq_zero_of_not_dvd (by norm_num : ¬ (2 : ℕ) ∣ 976393)]
  norm_num

theorem sourcePadicValRat_balancedContactDenominator_three :
    padicValRat 3 (balancedContactDenominator : ℚ) = 0 := by
  letI : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  exact padicValRat_nat_zero_of_not_dvd 3 balancedContactDenominator (by
    norm_num [balancedContactDenominator])

theorem sourcePadicValRat_balancedContactDenominator_seventeen :
    padicValRat 17 (balancedContactDenominator : ℚ) = 0 := by
  letI : Fact (Nat.Prime 17) := ⟨by decide⟩
  exact padicValRat_nat_zero_of_not_dvd 17 balancedContactDenominator (by
    norm_num [balancedContactDenominator])

/-- Every contact shift is at worst `2`-adically one power of two small. -/
theorem sourceContactShift_valuation_lower_two (j : Fin 5 × Bool) :
    -1 ≤ padicValRat 2 (1 - tenContactRoot j.1 j.2) := by
  letI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hM : (balancedContactDenominator : ℤ) ≠ 0 := by
    norm_num [balancedContactDenominator]
  have hl := padicValRat_one_sub_lower (p := 2) (θ := tenContactRoot j.1 j.2) hM
    (sourceContactNumerator_integral j)
  rw [sourcePadicValRat_natCast_intCast,
    sourcePadicValRat_balancedContactDenominator_two] at hl
  omega

/-- Every contact shift is `3`-adically integral. -/
theorem sourceContactShift_valuation_lower_three (j : Fin 5 × Bool) :
    0 ≤ padicValRat 3 (1 - tenContactRoot j.1 j.2) := by
  letI : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have hM : (balancedContactDenominator : ℤ) ≠ 0 := by
    norm_num [balancedContactDenominator]
  have hl := padicValRat_one_sub_lower (p := 3) (θ := tenContactRoot j.1 j.2) hM
    (sourceContactNumerator_integral j)
  rw [sourcePadicValRat_natCast_intCast,
    sourcePadicValRat_balancedContactDenominator_three] at hl
  simpa using hl

/-- Every contact shift is `17`-adically integral. -/
theorem sourceContactShift_valuation_lower_seventeen (j : Fin 5 × Bool) :
    0 ≤ padicValRat 17 (1 - tenContactRoot j.1 j.2) := by
  letI : Fact (Nat.Prime 17) := ⟨by decide⟩
  have hM : (balancedContactDenominator : ℤ) ≠ 0 := by
    norm_num [balancedContactDenominator]
  have hl := padicValRat_one_sub_lower (p := 17) (θ := tenContactRoot j.1 j.2) hM
    (sourceContactNumerator_integral j)
  rw [sourcePadicValRat_natCast_intCast,
    sourcePadicValRat_balancedContactDenominator_seventeen] at hl
  simpa using hl

/-- No contact shift vanishes: `1 ∉ Θ₂`. -/
theorem sourceContactShift_ne_zero (j : Fin 5 × Bool) :
    1 - tenContactRoot j.1 j.2 ≠ 0 := by
  intro h
  exact tenContactRoot_ne_one j.1 j.2 (by linarith)

/-! ## 4. Depth of the perturbation implies the factor congruences -/

/-- **The `2`-adic depth threshold.** If `δ` has `2`-adic valuation at most
`-4` then every prepared factor is congruent to one modulo eight. -/
theorem sourceDetectorPerturbation_factor_depth_two {D : ℕ} {a u w : ℚ}
    (hδ : padicValRat 2 (sourceDetectorPerturbation D a u w) ≤ -4)
    (j : Fin 5 × Bool) :
    3 ≤ padicValRat 2 ((1 - tenContactRoot j.1 j.2) / sourceDetectorPerturbation D a u w) := by
  letI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hδ0 : sourceDetectorPerturbation D a u w ≠ 0 := by
    intro h
    rw [h] at hδ
    simp at hδ
  rw [padicValRat.div (sourceContactShift_ne_zero j) hδ0]
  have hshift := sourceContactShift_valuation_lower_two j
  omega

/-- **The `3`-adic depth threshold.** -/
theorem sourceDetectorPerturbation_factor_depth_three {D : ℕ} {a u w : ℚ}
    (hδ : padicValRat 3 (sourceDetectorPerturbation D a u w) ≤ -1)
    (j : Fin 5 × Bool) :
    1 ≤ padicValRat 3 ((1 - tenContactRoot j.1 j.2) / sourceDetectorPerturbation D a u w) := by
  letI : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have hδ0 : sourceDetectorPerturbation D a u w ≠ 0 := by
    intro h
    rw [h] at hδ
    simp at hδ
  rw [padicValRat.div (sourceContactShift_ne_zero j) hδ0]
  have hshift := sourceContactShift_valuation_lower_three j
  omega

/-- **The `17`-adic depth threshold.** -/
theorem sourceDetectorPerturbation_factor_depth_seventeen {D : ℕ} {a u w : ℚ}
    (hδ : padicValRat 17 (sourceDetectorPerturbation D a u w) ≤ -1)
    (j : Fin 5 × Bool) :
    1 ≤ padicValRat 17 ((1 - tenContactRoot j.1 j.2) / sourceDetectorPerturbation D a u w) := by
  letI : Fact (Nat.Prime 17) := ⟨by decide⟩
  have hδ0 : sourceDetectorPerturbation D a u w ≠ 0 := by
    intro h
    rw [h] at hδ
    simp at hδ
  rw [padicValRat.div (sourceContactShift_ne_zero j) hδ0]
  have hshift := sourceContactShift_valuation_lower_seventeen j
  omega

/-! ## 5. The whole detector weight: local square class and unit valuation -/

/-- A finite product of squares is a square. -/
theorem isSquare_finset_prod {α : Type*} [CommMonoid α] {ι : Type*} (s : Finset ι)
    (f : ι → α) (h : ∀ i ∈ s, IsSquare (f i)) : IsSquare (∏ i ∈ s, f i) := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
      rw [Finset.prod_insert ha]
      exact (h a (Finset.mem_insert_self a s)).mul
        (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

/-- A product of squares over a `Fintype` is a square. -/
theorem isSquare_univ_prod {α : Type*} [CommMonoid α] {ι : Type*} [Fintype ι] (f : ι → α)
    (h : ∀ i, IsSquare (f i)) : IsSquare (∏ i, f i) :=
  isSquare_finset_prod _ _ fun i _ => h i

/-- **The normalized detector weight is a `2`-adic square** once the normalized
perturbation is `2`-adically at least four powers of two deep. -/
theorem sourceContactWeight_local_square_two {D : ℕ} (hD : D ≠ 0) {a u w : ℚ}
    (ha : a ≠ 0) (hw : w ≠ 0)
    (hδ : padicValRat 2 (sourceDetectorPerturbation D a u w) ≤ -4) :
    IsSquare (algebraMap ℚ (Padic 2) (sourceContactWeight D a u w)) := by
  have hδ0 : sourceDetectorPerturbation D a u w ≠ 0 := by
    intro h
    rw [h] at hδ
    simp at hδ
  rw [sourceContactWeight_eq_perturbationProduct hD ha hw hδ0, map_prod]
  exact isSquare_univ_prod _ fun j =>
    sourceDetectorContactFactor_local_square_two
      (sourceDetectorPerturbation_factor_depth_two hδ j)

/-- **The normalized detector weight is a `3`-adic square.** -/
theorem sourceContactWeight_local_square_three {D : ℕ} (hD : D ≠ 0) {a u w : ℚ}
    (ha : a ≠ 0) (hw : w ≠ 0)
    (hδ : padicValRat 3 (sourceDetectorPerturbation D a u w) ≤ -1) :
    IsSquare (algebraMap ℚ (Padic 3) (sourceContactWeight D a u w)) := by
  have hδ0 : sourceDetectorPerturbation D a u w ≠ 0 := by
    intro h
    rw [h] at hδ
    simp at hδ
  rw [sourceContactWeight_eq_perturbationProduct hD ha hw hδ0, map_prod]
  exact isSquare_univ_prod _ fun j =>
    sourceDetectorContactFactor_local_square_of_pos (p := 3) (by norm_num)
      (sourceDetectorPerturbation_factor_depth_three hδ j)

/-- **The normalized detector weight is a `17`-adic square.** -/
theorem sourceContactWeight_local_square_seventeen {D : ℕ} (hD : D ≠ 0) {a u w : ℚ}
    (ha : a ≠ 0) (hw : w ≠ 0)
    (hδ : padicValRat 17 (sourceDetectorPerturbation D a u w) ≤ -1) :
    IsSquare (algebraMap ℚ (Padic 17) (sourceContactWeight D a u w)) := by
  have hδ0 : sourceDetectorPerturbation D a u w ≠ 0 := by
    intro h
    rw [h] at hδ
    simp at hδ
  rw [sourceContactWeight_eq_perturbationProduct hD ha hw hδ0, map_prod]
  exact isSquare_univ_prod _ fun j =>
    sourceDetectorContactFactor_local_square_of_pos (p := 17) (by norm_num)
      (sourceDetectorPerturbation_factor_depth_seventeen hδ j)

/-- **The normalized detector weight is `2`-adically a unit** at the
preparation depth. -/
theorem sourceContactWeight_valuation_zero_two {D : ℕ} (hD : D ≠ 0) {a u w : ℚ}
    (ha : a ≠ 0) (hw : w ≠ 0)
    (hδ : padicValRat 2 (sourceDetectorPerturbation D a u w) ≤ -4) :
    padicValRat 2 (sourceContactWeight D a u w) = 0 := by
  have hδ0 : sourceDetectorPerturbation D a u w ≠ 0 := by
    intro h
    rw [h] at hδ
    simp at hδ
  have hval : ∀ j : Fin 5 × Bool,
      0 < padicValRat 2 ((1 - tenContactRoot j.1 j.2) / sourceDetectorPerturbation D a u w) :=
    fun j => lt_of_lt_of_le (by norm_num) (sourceDetectorPerturbation_factor_depth_two hδ j)
  rw [sourceContactWeight_eq_perturbationProduct hD ha hw hδ0,
    padicValRat_univ_prod 2 _ fun j => sourceDetectorContactFactor_ne_zero_of_pos (hval j)]
  exact Finset.sum_eq_zero fun j _ => sourceDetectorContactFactor_valuation_eq_zero (hval j)

/-- **The normalized detector weight is `3`-adically a unit.** -/
theorem sourceContactWeight_valuation_zero_three {D : ℕ} (hD : D ≠ 0) {a u w : ℚ}
    (ha : a ≠ 0) (hw : w ≠ 0)
    (hδ : padicValRat 3 (sourceDetectorPerturbation D a u w) ≤ -1) :
    padicValRat 3 (sourceContactWeight D a u w) = 0 := by
  have hδ0 : sourceDetectorPerturbation D a u w ≠ 0 := by
    intro h
    rw [h] at hδ
    simp at hδ
  have hval : ∀ j : Fin 5 × Bool,
      0 < padicValRat 3 ((1 - tenContactRoot j.1 j.2) / sourceDetectorPerturbation D a u w) :=
    fun j => lt_of_lt_of_le (by norm_num) (sourceDetectorPerturbation_factor_depth_three hδ j)
  rw [sourceContactWeight_eq_perturbationProduct hD ha hw hδ0,
    padicValRat_univ_prod 3 _ fun j => sourceDetectorContactFactor_ne_zero_of_pos (hval j)]
  exact Finset.sum_eq_zero fun j _ => sourceDetectorContactFactor_valuation_eq_zero (hval j)

/-- **The normalized detector weight is `17`-adically a unit.** -/
theorem sourceContactWeight_valuation_zero_seventeen {D : ℕ} (hD : D ≠ 0) {a u w : ℚ}
    (ha : a ≠ 0) (hw : w ≠ 0)
    (hδ : padicValRat 17 (sourceDetectorPerturbation D a u w) ≤ -1) :
    padicValRat 17 (sourceContactWeight D a u w) = 0 := by
  have hδ0 : sourceDetectorPerturbation D a u w ≠ 0 := by
    intro h
    rw [h] at hδ
    simp at hδ
  have hval : ∀ j : Fin 5 × Bool,
      0 < padicValRat 17 ((1 - tenContactRoot j.1 j.2) / sourceDetectorPerturbation D a u w) :=
    fun j => lt_of_lt_of_le (by norm_num) (sourceDetectorPerturbation_factor_depth_seventeen hδ j)
  rw [sourceContactWeight_eq_perturbationProduct hD ha hw hδ0,
    padicValRat_univ_prod 17 _ fun j => sourceDetectorContactFactor_ne_zero_of_pos (hval j)]
  exact Finset.sum_eq_zero fun j _ => sourceDetectorContactFactor_valuation_eq_zero (hval j)

/-- **Detector finite preparation, packaged.** Under the three explicit depth
thresholds on the normalized perturbation, the normalized detector weight `R`
is simultaneously a local square and a local unit at `2`, `3` and `17`. This is
the finite local part of the source's simultaneous-completeness preparation,
with the depth hypotheses displayed rather than hidden in the choice of `h`. -/
theorem sourceDetectorPreparation_two_three_seventeen {D : ℕ} (hD : D ≠ 0) {a u w : ℚ}
    (ha : a ≠ 0) (hw : w ≠ 0)
    (hδ2 : padicValRat 2 (sourceDetectorPerturbation D a u w) ≤ -4)
    (hδ3 : padicValRat 3 (sourceDetectorPerturbation D a u w) ≤ -1)
    (hδ17 : padicValRat 17 (sourceDetectorPerturbation D a u w) ≤ -1) :
    IsSquare (algebraMap ℚ (Padic 2) (sourceContactWeight D a u w)) ∧
      IsSquare (algebraMap ℚ (Padic 3) (sourceContactWeight D a u w)) ∧
      IsSquare (algebraMap ℚ (Padic 17) (sourceContactWeight D a u w)) ∧
      padicValRat 2 (sourceContactWeight D a u w) = 0 ∧
      padicValRat 3 (sourceContactWeight D a u w) = 0 ∧
      padicValRat 17 (sourceContactWeight D a u w) = 0 :=
  ⟨sourceContactWeight_local_square_two hD ha hw hδ2,
    sourceContactWeight_local_square_three hD ha hw hδ3,
    sourceContactWeight_local_square_seventeen hD ha hw hδ17,
    sourceContactWeight_valuation_zero_two hD ha hw hδ2,
    sourceContactWeight_valuation_zero_three hD ha hw hδ3,
    sourceContactWeight_valuation_zero_seventeen hD ha hw hδ17⟩

end Quartic
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
