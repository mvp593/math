/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import Quartic.SourceDetectorWitnessPreparation
import Quartic.SourcePreparedSquarefreeData

/-!
# Admissibility of the detector pole input

The v21 source's simultaneous-completeness section
(`quartic262_20261110_v21.tex`, lines 850–928) prepares the **detector pole
input**

`𝔟 = γ ^ 2 * R / Tr(W⁻¹) ^ 2`,

where `γ = 408/409` is the fixed detector factor, `R` the normalized detector
weight of equation `eq:preparedsquare` and `Tr(W⁻¹)` the reciprocal-trace
scalar.  Three separate assertions are made there.

1. *Denominator parity.*  The exact prime-pattern identity
   `R = F₂(t_*) / (t_* - 1) ^ 10` with `t_* = a_* u / (D₀² w²)` and
   `F₂(t_*) = ∏_{θ ∈ Θ₂} (t_* - θ)` shows that every factor of `R` away from
   the ten contact numerators is a rational square: `(t_* - 1) ^ {-10}` is a
   tenth power, and the ten numerators `t_* - θ` are the only source of odd
   valuations.  Hence at every prime outside those numerators the valuation of
   `R` is even, and “multiplication by `γ²` and division by the squared trace
   preserve this parity” — so the reduced denominator of `𝔟` carries every
   prime outside `{2, 3, 17}` to an even power.
2. *Local orders.*  The fixed factor has valuations `v₂(γ) = 3`,
   `v₃(γ) = v₁₇(γ) = 1`; the prepared weight is a unit at `2, 3, 17`; the
   reciprocal trace is close to `1/2`, i.e. `v₂(Tr W⁻¹) = 1` and
   `v₃(Tr W⁻¹) = v₁₇(Tr W⁻¹) = 0`.  The pole input therefore has valuations
   `4, 2, 2` at `2, 3, 17`, which satisfy every retained preparation inequality
   (`v₂ ≥ 3`, `v₃ ≥ 1`, `v₁₇ ≥ 2`).
3. *Local square classes.*  The pole input “is also a square at `2, 3, 17`”,
   because `γ²` and `Tr(W⁻¹)^{-2}` are squares and `R` is a local square by the
   finite preparation of `Quartic/SourceDetectorWitnessPreparation.lean`.

The conclusion is exactly the hypothesis bundle consumed by the prepared
realization step, the structure `SourcePoleAdmissible` of
`Quartic/SourcePreparedSquarefreeData.lean`, which additionally records the
manuscript's exclusion of **negative odd** pole orders outside `{2, 3, 17}`.

## What is proved here

* `detectorPoleInput`, the manuscript's `γ ^ 2 * R / Tr(W⁻¹) ^ 2`, and
  `detectorPoleInput_eq_pole_of_row`: the stored detector row
  `(1 + q) 𝔟 = γ² τ²`, together with `(1 + q) R = 1` and `τ * Tr(W⁻¹) = 1`,
  *is* the manuscript pole input.  No hypothesis on `OldRows` is used; the
  three inputs are the two cleared trace rows in normalized form.
* `padicValRat_detectorPoleInput`: the exact valuation formula
  `v_p 𝔟 = 2 v_p γ + v_p R - 2 v_p Tr(W⁻¹)`.
* `sourceContactWeight_mul_numeratorProduct`,
  `sourceContactWeight_valuation_eq_numeratorSum` and
  `sourceContactWeight_valuation_even_off_numerators`: the tenth-power
  numerator factorization of `R` and the resulting parity of `v_p R` at primes
  at which all ten contact numerators `a u - θ D₀² w²` are units.  This is the
  source's denominator-parity argument, at the level of valuations.
* `sourceGamma_valuation_two/three/seventeen` (`3, 1, 1`),
  `sourceDetectorPoleInput_valuation_two/three/seventeen` (`4, 2, 2`),
  `sourceDetectorPoleInput_local_valuation_bounds` and
  `sourceDetectorPoleInput_preparation`: the exact orders together with the
  local square classes at `2, 3, 17`.
* `detectorPoleInput_local_square`: the local square class of the pole input is
  inherited from the prepared weight, since `γ²` and `T^{-2}` are squares.
* `detectorPoleInput_valuation_even`,
  `sourceDetectorPoleInput_val_excl` and
  `sourceDetectorPoleInput_denominator_square`: parity off the contact
  numerators and positive order at the contacts together imply the exclusion of
  negative odd pole orders, for *every* prime.  This is the converse of the
  pole-obstruction direction used by the source: instead of *deriving* the
  exclusion from the prepared coordinates, it is *produced* from the
  denominator factorization (even orders are never odd) and the contact
  positivity.  Consequently the reduced denominator of the pole input is a
  square.
* `sourceDetectorPoleInput_admissible`: the assembly
  `SourcePoleAdmissible 𝔟`, and
  `sourceDetectorPoleInput_squarefreeData`: the resulting squarefree
  representative data of `Quartic/SourcePreparedSquarefreeData.lean`.

## What is not proved here

* Four displayed inputs which the source supplies elsewhere are *hypotheses*
  here, exactly as the depth hypotheses are in
  `SourceDetectorWitnessPreparation`: (i) the real-size bounds `0 < R`,
  `R ≤ 16`, `1 ≤ Tr(W⁻¹)` produced by the real preparation `R → 1`,
  `Tr(W⁻¹) → 2`; (ii) the exact trace orders `v₂(Tr W⁻¹) = 1` and
  `v₃(Tr W⁻¹) = v₁₇(Tr W⁻¹) = 0`; (iii) the positivity of the pole order at
  the contact primes; (iv) the three depth thresholds on the normalized
  perturbation `δ = t_* - 1`.
* `OldRows` is never used, and neither `SourceRowsComplete` nor
  `SourceRowsSound` is concluded.  Nothing here constructs a witness or proves
  the prepared realization premise `sourcePolePreparedRealizationPremise`.
-/

namespace Quartic

open Quartic.Detector

open scoped BigOperators

/-! ## 1. The manuscript pole input `γ ^ 2 * R / Tr(W⁻¹) ^ 2` -/

/-- The v21 detector pole input `𝔟 = γ ^ 2 * R / Tr(W⁻¹) ^ 2`: the fixed
detector factor, the normalized detector weight and the reciprocal-trace
scalar. -/
def detectorPoleInput (γ R T : ℚ) : ℚ := γ ^ 2 * R / T ^ 2

theorem detectorPoleInput_eq (γ R T : ℚ) :
    detectorPoleInput γ R T = γ ^ 2 * R / T ^ 2 := rfl

/-- The fixed detector factor has positive square. -/
theorem sourceGamma_sq_pos : (0 : ℚ) < ((408 : ℚ) / 409) ^ 2 := by norm_num

/-- The fixed detector factor is nonzero. -/
theorem sourceGamma_ne_zero : ((408 : ℚ) / 409) ≠ 0 := by norm_num

/-- The pole input is positive as soon as the weight is real-positive. -/
theorem detectorPoleInput_pos {R T : ℚ} (hR : 0 < R) (hT : T ≠ 0) :
    0 < detectorPoleInput ((408 : ℚ) / 409) R T := by
  have hT2 : (0 : ℚ) < T ^ 2 := by positivity
  rw [detectorPoleInput]
  exact div_pos (mul_pos sourceGamma_sq_pos hR) hT2

/-- **The real-size bound.**  With the source's real preparation `R → 1` and
`Tr(W⁻¹) → 2` sharpened to `R ≤ 16` and `1 ≤ Tr(W⁻¹)`, the pole input stays
below the retained bound `17`. -/
theorem detectorPoleInput_lt_seventeen {R T : ℚ} (hR : R ≤ 16) (hT : 1 ≤ T) :
    detectorPoleInput ((408 : ℚ) / 409) R T < 17 := by
  have hT2 : (1 : ℚ) ≤ T ^ 2 := by nlinarith
  have hT2pos : (0 : ℚ) < T ^ 2 := lt_of_lt_of_le one_pos hT2
  have hRT : R / T ^ 2 ≤ 16 := by
    rw [div_le_iff₀ hT2pos]
    nlinarith
  have hfac : detectorPoleInput ((408 : ℚ) / 409) R T =
      ((408 : ℚ) / 409) ^ 2 * (R / T ^ 2) := by
    rw [detectorPoleInput]
    ring
  rw [hfac]
  have hsq : ((408 : ℚ) / 409) ^ 2 * (R / T ^ 2) ≤ ((408 : ℚ) / 409) ^ 2 * 16 :=
    mul_le_mul_of_nonneg_left hRT (le_of_lt sourceGamma_sq_pos)
  have hnum : ((408 : ℚ) / 409) ^ 2 * 16 < 17 := by norm_num
  linarith

/-- **The stored rows are the manuscript pole input.**  From the normalized
second trace row `(1 + q) 𝔟 = γ² τ²`, the reciprocal of the detector weight
`(1 + q) R = 1` (that is, `q = R⁻¹ - 1`) and the reciprocal-trace relation
`τ * Tr(W⁻¹) = 1`, the stored pole `𝔟` is exactly `γ² R / Tr(W⁻¹)²`. -/
theorem detectorPoleInput_eq_pole_of_row {γ R T q τ b : ℚ}
    (hrow : (1 + q) * b = γ ^ 2 * τ ^ 2) (hR : (1 + q) * R = 1)
    (hτ : τ * T = 1) : b = detectorPoleInput γ R T := by
  have hT : T ≠ 0 := by
    rintro rfl
    rw [mul_zero] at hτ
    exact zero_ne_one hτ
  have hτ' : τ = T⁻¹ := eq_inv_of_mul_eq_one_right (by rw [mul_comm]; exact hτ)
  rw [hτ'] at hrow
  rw [detectorPoleInput]
  calc
    b = ((1 + q) * R) * b := by rw [hR, one_mul]
    _ = R * ((1 + q) * b) := by ring
    _ = R * (γ ^ 2 * T⁻¹ ^ 2) := by rw [hrow]
    _ = γ ^ 2 * R / T ^ 2 := by
      rw [inv_pow]
      field_simp

/-- The exact pole-input valuation in terms of the library's multiplicative
`padicValRat`: `v_p 𝔟 = 2 v_p γ + v_p R - 2 v_p Tr(W⁻¹)`. -/
theorem padicValRat_detectorPoleInput {p : ℕ} [Fact p.Prime] {γ R T : ℚ}
    (hγ : γ ≠ 0) (hR : R ≠ 0) (hT : T ≠ 0) :
    padicValRat p (detectorPoleInput γ R T) =
      2 * padicValRat p γ + padicValRat p R - 2 * padicValRat p T := by
  rw [detectorPoleInput,
    padicValRat.div (mul_ne_zero (pow_ne_zero 2 hγ) hR) (pow_ne_zero 2 hT),
    padicValRat.mul (pow_ne_zero 2 hγ) hR, padicValRat.pow, padicValRat.pow]
  ring

/-! ## 2. The fixed factor `γ = 408/409` at `2`, `3`, `17` -/

set_option linter.style.haveILetI false in
/-- The `p`-adic valuation of `γ`'s numerator and denominator, from an explicit
multiplicative factorization of `408` and the fact that `p ∤ 409`. -/
theorem sourceGamma_valuation_aux {p e m : ℕ} (hp : p.Prime) (hm : ¬ p ∣ m)
    (hfac : 408 = p ^ e * m) (h409 : ¬ p ∣ 409) :
    padicValRat p ((408 : ℚ) / 409) = (e : ℤ) := by
  letI : Fact p.Prime := ⟨hp⟩
  have hnum : padicValRat p (408 : ℚ) = (e : ℤ) := by
    change padicValRat p ((408 : ℕ) : ℚ) = (e : ℤ)
    rw [padicValRat.of_nat, hfac,
      Nat.multiplicity_mul (pow_ne_zero e hp.pos.ne') (by
        rintro rfl
        exact hm (dvd_zero p)),
      Nat.multiplicity_pow, Nat.Prime.multiplicity_self,
      multiplicity_eq_zero_of_not_dvd hm]
    push_cast
    ring
  have hden : padicValRat p (409 : ℚ) = 0 := by
    change padicValRat p ((409 : ℕ) : ℚ) = 0
    rw [padicValRat.of_nat]
    exact_mod_cast multiplicity_eq_zero_of_not_dvd h409
  rw [padicValRat.div (by norm_num) (by norm_num), hnum, hden]
  ring

/-- `v₂(408/409) = 3`: the source's `v₂(γ) = 3`. -/
theorem sourceGamma_valuation_two : padicValRat 2 ((408 : ℚ) / 409) = 3 :=
  sourceGamma_valuation_aux (p := 2) (e := 3) (m := 51) Nat.prime_two
    (by norm_num) (by norm_num) (by norm_num)

/-- `v₃(408/409) = 1`: the source's `v₃(γ) = 1`. -/
theorem sourceGamma_valuation_three : padicValRat 3 ((408 : ℚ) / 409) = 1 :=
  sourceGamma_valuation_aux (p := 3) (e := 1) (m := 136) Nat.prime_three
    (by norm_num) (by norm_num) (by norm_num)

/-- `v₁₇(408/409) = 1`: the source's `v₁₇(γ) = 1`. -/
theorem sourceGamma_valuation_seventeen : padicValRat 17 ((408 : ℚ) / 409) = 1 :=
  sourceGamma_valuation_aux (p := 17) (e := 1) (m := 24) (by norm_num : Nat.Prime 17)
    (by norm_num) (by norm_num) (by norm_num)

/-! ## 3. The tenth-power factorization and denominator parity -/

/-- The ten contact numerators `a u - θ D₀² w²` of the prime pattern, i.e. the
numerators of the scaled contact offsets `u - (θ/a) D₀² w²` after multiplying
through by `a`. -/
def sourceDetectorContactNumerator (D : ℕ) (a u w : ℚ) (j : Fin 5 × Bool) : ℚ :=
  a * u - tenContactRoot j.1 j.2 * ((D : ℚ) ^ 2 * w ^ 2)

/-- A prime outside the support of the ten contact numerators: every numerator
is a `p`-adic unit. -/
def sourceContactNumeratorsUnit (p : ℕ) [Fact p.Prime] (D : ℕ) (a u w : ℚ) : Prop :=
  ∀ j : Fin 5 × Bool,
    sourceDetectorContactNumerator D a u w j ≠ 0 ∧
      padicValRat p (sourceDetectorContactNumerator D a u w j) = 0

/-- **Clearing the ten denominators.**  Multiplying the prepared weight `R` by
the tenth power of `D₀² w² δ` produces exactly the product of the ten contact
numerators.  This is the exact prime-pattern identity of the source, in the form
that exhibits which primes can contribute odd orders. -/
theorem sourceContactWeight_mul_numeratorProduct {D : ℕ} (hD : D ≠ 0) {a u w : ℚ}
    (ha : a ≠ 0) (hw : w ≠ 0)
    (hδ : sourceDetectorPerturbation D a u w ≠ 0) :
    sourceContactWeight D a u w *
        (((D : ℚ) ^ 2 * w ^ 2) ^ 10 * sourceDetectorPerturbation D a u w ^ 10) =
      ∏ j : Fin 5 × Bool, sourceDetectorContactNumerator D a u w j := by
  have hD' : (D : ℚ) ≠ 0 := by exact_mod_cast hD
  have hB0 : ((D : ℚ) ^ 2 * w ^ 2) ≠ 0 :=
    mul_ne_zero (pow_ne_zero 2 hD') (pow_ne_zero 2 hw)
  have hterm : ∀ j : Fin 5 × Bool,
      (a * (u / ((D : ℚ) ^ 2 * w ^ 2)) - tenContactRoot j.1 j.2) *
          ((D : ℚ) ^ 2 * w ^ 2) =
        sourceDetectorContactNumerator D a u w j := by
    intro j
    rw [sourceDetectorContactNumerator]
    field_simp
  have hδ10 : (a * (u / ((D : ℚ) ^ 2 * w ^ 2)) - 1) ^ 10 ≠ 0 := pow_ne_zero 10 hδ
  have hB10 : (((D : ℚ) ^ 2 * w ^ 2) : ℚ) ^ 10 =
      ∏ _j : Fin 5 × Bool, ((D : ℚ) ^ 2 * w ^ 2) := by
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
      Fintype.card_bool]
  have key : (∏ j : Fin 5 × Bool,
        (a * (u / ((D : ℚ) ^ 2 * w ^ 2)) - tenContactRoot j.1 j.2)) /
          (a * (u / ((D : ℚ) ^ 2 * w ^ 2)) - 1) ^ 10 *
          (((D : ℚ) ^ 2 * w ^ 2) ^ 10 *
            (a * (u / ((D : ℚ) ^ 2 * w ^ 2)) - 1) ^ 10) =
      (∏ j : Fin 5 × Bool,
        (a * (u / ((D : ℚ) ^ 2 * w ^ 2)) - tenContactRoot j.1 j.2)) *
        ((D : ℚ) ^ 2 * w ^ 2) ^ 10 := by
    rw [div_mul_eq_mul_div, mul_div_assoc, mul_div_cancel_right₀ _ hδ10]
  rw [show sourceDetectorPerturbation D a u w =
    a * (u / ((D : ℚ) ^ 2 * w ^ 2)) - 1 from rfl]
  rw [sourceContactWeight_eq_contactPolynomial hD ha hw,
    contactPolynomial_eq_tenContactRoot, key, hB10, ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun j _ => hterm j

/-- **The valuation of the detector weight through the numerator
factorization.**  All ten contact numerators are assumed nonzero, so that the
`padicValRat` of their product splits. -/
theorem sourceContactWeight_valuation_eq_numeratorSum {p : ℕ} [Fact p.Prime]
    {D : ℕ} (hD : D ≠ 0) {a u w : ℚ} (ha : a ≠ 0) (hw : w ≠ 0)
    (hδ : sourceDetectorPerturbation D a u w ≠ 0)
    (hnum : ∀ j : Fin 5 × Bool, sourceDetectorContactNumerator D a u w j ≠ 0) :
    padicValRat p (sourceContactWeight D a u w) =
      (∑ j : Fin 5 × Bool, padicValRat p (sourceDetectorContactNumerator D a u w j)) -
        10 * padicValRat p ((D : ℚ) ^ 2 * w ^ 2) -
        10 * padicValRat p (sourceDetectorPerturbation D a u w) := by
  have hD' : (D : ℚ) ≠ 0 := by exact_mod_cast hD
  have hB0 : ((D : ℚ) ^ 2 * w ^ 2) ≠ 0 :=
    mul_ne_zero (pow_ne_zero 2 hD') (pow_ne_zero 2 hw)
  have hprod := sourceContactWeight_mul_numeratorProduct hD ha hw hδ
  have hprod0 : (∏ j : Fin 5 × Bool, sourceDetectorContactNumerator D a u w j) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr (fun j _ => hnum j)
  have hR0 : sourceContactWeight D a u w ≠ 0 := by
    intro hz
    rw [hz, zero_mul] at hprod
    exact hprod0 hprod.symm
  have hX0 : ((D : ℚ) ^ 2 * w ^ 2) ^ 10 *
      sourceDetectorPerturbation D a u w ^ 10 ≠ 0 :=
    mul_ne_zero (pow_ne_zero 10 hB0) (pow_ne_zero 10 hδ)
  have hv : padicValRat p (sourceContactWeight D a u w *
      (((D : ℚ) ^ 2 * w ^ 2) ^ 10 * sourceDetectorPerturbation D a u w ^ 10)) =
      ∑ j : Fin 5 × Bool, padicValRat p (sourceDetectorContactNumerator D a u w j) := by
    rw [hprod, padicValRat_univ_prod p _ hnum]
  rw [padicValRat.mul hR0 hX0, padicValRat.mul (pow_ne_zero 10 hB0)
    (pow_ne_zero 10 hδ), padicValRat.pow, padicValRat.pow] at hv
  omega

/-- **Denominator parity off the contact numerators.**  At a prime at which all
ten contact numerators are units, the detector weight has even valuation: the
numerator factorization contributes a tenth power in the denominator and units
in the numerator.  This is the source's “at every prime outside those numerators
the valuation is even”. -/
theorem sourceContactWeight_valuation_even_off_numerators {p : ℕ} [Fact p.Prime]
    {D : ℕ} (hD : D ≠ 0) {a u w : ℚ} (ha : a ≠ 0) (hw : w ≠ 0)
    (hδ : sourceDetectorPerturbation D a u w ≠ 0)
    (hunit : sourceContactNumeratorsUnit p D a u w) :
    Even (padicValRat p (sourceContactWeight D a u w)) := by
  have hsum : (∑ j : Fin 5 × Bool,
      padicValRat p (sourceDetectorContactNumerator D a u w j)) = 0 := by
    apply Finset.sum_eq_zero
    intro j _
    exact (hunit j).2
  have h := sourceContactWeight_valuation_eq_numeratorSum (p := p) hD ha hw hδ
    (fun j => (hunit j).1)
  rw [h, hsum]
  exact ⟨-(5 * padicValRat p ((D : ℚ) ^ 2 * w ^ 2) +
    5 * padicValRat p (sourceDetectorPerturbation D a u w)), by ring⟩

/-- The prepared weight is nonzero under the `2`-adic depth threshold. -/
theorem sourceContactWeight_ne_zero_of_depth_two {D : ℕ} (hD : D ≠ 0) {a u w : ℚ}
    (ha : a ≠ 0) (hw : w ≠ 0)
    (hδ : padicValRat 2 (sourceDetectorPerturbation D a u w) ≤ -4) :
    sourceContactWeight D a u w ≠ 0 := by
  have hδ0 : sourceDetectorPerturbation D a u w ≠ 0 := by
    intro h
    rw [h] at hδ
    simp at hδ
  rw [sourceContactWeight_eq_perturbationProduct hD ha hw hδ0, Finset.prod_ne_zero_iff]
  intro j _
  exact sourceDetectorContactFactor_ne_zero_of_pos
    (lt_of_lt_of_le (by norm_num) (sourceDetectorPerturbation_factor_depth_two hδ j))

/-- **Pole-input parity.**  Multiplication by `γ²` and division by the squared
reciprocal trace preserve the parity of the weight's valuation. -/
theorem detectorPoleInput_valuation_even {p : ℕ} [Fact p.Prime] {γ R T : ℚ}
    (hγ : γ ≠ 0) (hR : R ≠ 0) (hT : T ≠ 0) (hpar : Even (padicValRat p R)) :
    Even (padicValRat p (detectorPoleInput γ R T)) := by
  obtain ⟨k, hk⟩ := hpar
  rw [padicValRat_detectorPoleInput hγ hR hT, hk]
  exact ⟨padicValRat p γ + k - padicValRat p T, by ring⟩

/-! ## 4. The exact orders `4, 2, 2` at `2, 3, 17` -/

/-- At `2` the pole input has order exactly four:
`2 · v₂(γ) + v₂(R) - 2 · v₂(Tr W⁻¹) = 6 + 0 - 2`. -/
theorem sourceDetectorPoleInput_valuation_two {D : ℕ} (hD : D ≠ 0) {a u w : ℚ}
    (ha : a ≠ 0) (hw : w ≠ 0)
    (hδ : padicValRat 2 (sourceDetectorPerturbation D a u w) ≤ -4) {T : ℚ}
    (hT0 : T ≠ 0) (hT : padicValRat 2 T = 1) :
    padicValRat 2 (detectorPoleInput ((408 : ℚ) / 409)
      (sourceContactWeight D a u w) T) = 4 := by
  have hR0 : sourceContactWeight D a u w ≠ 0 :=
    sourceContactWeight_ne_zero_of_depth_two hD ha hw hδ
  have hR := sourceContactWeight_valuation_zero_two hD ha hw hδ
  rw [padicValRat_detectorPoleInput sourceGamma_ne_zero hR0 hT0,
    sourceGamma_valuation_two, hR, hT]
  norm_num

/-- At `3` the pole input has order exactly two. -/
theorem sourceDetectorPoleInput_valuation_three {D : ℕ} (hD : D ≠ 0) {a u w : ℚ}
    (ha : a ≠ 0) (hw : w ≠ 0)
    (hδ : padicValRat 3 (sourceDetectorPerturbation D a u w) ≤ -1) {T : ℚ}
    (hT0 : T ≠ 0) (hT : padicValRat 3 T = 0) :
    padicValRat 3 (detectorPoleInput ((408 : ℚ) / 409)
      (sourceContactWeight D a u w) T) = 2 := by
  have hδ0 : sourceDetectorPerturbation D a u w ≠ 0 := by
    intro h
    rw [h] at hδ
    simp at hδ
  have hR0 : sourceContactWeight D a u w ≠ 0 := by
    rw [sourceContactWeight_eq_perturbationProduct hD ha hw hδ0, Finset.prod_ne_zero_iff]
    intro j _
    exact sourceDetectorContactFactor_ne_zero_of_pos
      (sourceDetectorPerturbation_factor_depth_three hδ j)
  have hR := sourceContactWeight_valuation_zero_three hD ha hw hδ
  rw [padicValRat_detectorPoleInput sourceGamma_ne_zero hR0 hT0,
    sourceGamma_valuation_three, hR, hT]
  norm_num

/-- At `17` the pole input has order exactly two. -/
theorem sourceDetectorPoleInput_valuation_seventeen {D : ℕ} (hD : D ≠ 0) {a u w : ℚ}
    (ha : a ≠ 0) (hw : w ≠ 0)
    (hδ : padicValRat 17 (sourceDetectorPerturbation D a u w) ≤ -1) {T : ℚ}
    (hT0 : T ≠ 0) (hT : padicValRat 17 T = 0) :
    padicValRat 17 (detectorPoleInput ((408 : ℚ) / 409)
      (sourceContactWeight D a u w) T) = 2 := by
  have hδ0 : sourceDetectorPerturbation D a u w ≠ 0 := by
    intro h
    rw [h] at hδ
    simp at hδ
  have hR0 : sourceContactWeight D a u w ≠ 0 := by
    rw [sourceContactWeight_eq_perturbationProduct hD ha hw hδ0, Finset.prod_ne_zero_iff]
    intro j _
    exact sourceDetectorContactFactor_ne_zero_of_pos
      (sourceDetectorPerturbation_factor_depth_seventeen hδ j)
  have hR := sourceContactWeight_valuation_zero_seventeen hD ha hw hδ
  rw [padicValRat_detectorPoleInput sourceGamma_ne_zero hR0 hT0,
    sourceGamma_valuation_seventeen, hR, hT]
  norm_num

/-- The orders `4, 2, 2` satisfy the retained preparation inequalities
`v₂ ≥ 3`, `v₃ ≥ 1`, `v₁₇ ≥ 2`. -/
theorem sourceDetectorPoleInput_local_valuation_bounds {D : ℕ} (hD : D ≠ 0)
    {a u w : ℚ} (ha : a ≠ 0) (hw : w ≠ 0)
    (hδ2 : padicValRat 2 (sourceDetectorPerturbation D a u w) ≤ -4)
    (hδ3 : padicValRat 3 (sourceDetectorPerturbation D a u w) ≤ -1)
    (hδ17 : padicValRat 17 (sourceDetectorPerturbation D a u w) ≤ -1) {T : ℚ}
    (hT0 : T ≠ 0) (hT2 : padicValRat 2 T = 1) (hT3 : padicValRat 3 T = 0)
    (hT17 : padicValRat 17 T = 0) :
    3 ≤ padicValRat 2 (detectorPoleInput ((408 : ℚ) / 409)
        (sourceContactWeight D a u w) T) ∧
      1 ≤ padicValRat 3 (detectorPoleInput ((408 : ℚ) / 409)
        (sourceContactWeight D a u w) T) ∧
      2 ≤ padicValRat 17 (detectorPoleInput ((408 : ℚ) / 409)
        (sourceContactWeight D a u w) T) := by
  have h2 := sourceDetectorPoleInput_valuation_two hD ha hw hδ2 hT0 hT2
  have h3 := sourceDetectorPoleInput_valuation_three hD ha hw hδ3 hT0 hT3
  have h17 := sourceDetectorPoleInput_valuation_seventeen hD ha hw hδ17 hT0 hT17
  exact ⟨by omega, by omega, by omega⟩

/-! ## 5. Local square classes at `2, 3, 17` -/

/-- The pole input inherits the local square class of the prepared weight: the
fixed factor and the squared reciprocal trace are squares. -/
theorem detectorPoleInput_local_square {p : ℕ} [Fact p.Prime] {R T : ℚ}
    (hR : IsSquare (algebraMap ℚ (Padic p) R)) :
    IsSquare (algebraMap ℚ (Padic p)
      (detectorPoleInput ((408 : ℚ) / 409) R T)) := by
  have hfac : detectorPoleInput ((408 : ℚ) / 409) R T =
      (((408 : ℚ) / 409) / T) ^ 2 * R := by
    rw [detectorPoleInput]
    ring
  rw [hfac, map_mul, map_pow]
  refine IsSquare.mul ?_ hR
  rw [pow_two]
  exact IsSquare.mul_self _

/-- **The finite preparation of the detector pole input.**  Under the three
explicit depth thresholds on the normalized perturbation, and with the exact
orders of the reciprocal trace at `2, 3, 17`, the pole input is simultaneously
a local square at `2, 3, 17` and has orders exactly `4, 2, 2`. -/
theorem sourceDetectorPoleInput_preparation {D : ℕ} (hD : D ≠ 0) {a u w : ℚ}
    (ha : a ≠ 0) (hw : w ≠ 0)
    (hδ2 : padicValRat 2 (sourceDetectorPerturbation D a u w) ≤ -4)
    (hδ3 : padicValRat 3 (sourceDetectorPerturbation D a u w) ≤ -1)
    (hδ17 : padicValRat 17 (sourceDetectorPerturbation D a u w) ≤ -1) {T : ℚ}
    (hT0 : T ≠ 0) (hT2 : padicValRat 2 T = 1) (hT3 : padicValRat 3 T = 0)
    (hT17 : padicValRat 17 T = 0) :
    IsSquare (algebraMap ℚ (Padic 2) (detectorPoleInput ((408 : ℚ) / 409)
        (sourceContactWeight D a u w) T)) ∧
      IsSquare (algebraMap ℚ (Padic 3) (detectorPoleInput ((408 : ℚ) / 409)
        (sourceContactWeight D a u w) T)) ∧
      IsSquare (algebraMap ℚ (Padic 17) (detectorPoleInput ((408 : ℚ) / 409)
        (sourceContactWeight D a u w) T)) ∧
      padicValRat 2 (detectorPoleInput ((408 : ℚ) / 409)
        (sourceContactWeight D a u w) T) = 4 ∧
      padicValRat 3 (detectorPoleInput ((408 : ℚ) / 409)
        (sourceContactWeight D a u w) T) = 2 ∧
      padicValRat 17 (detectorPoleInput ((408 : ℚ) / 409)
        (sourceContactWeight D a u w) T) = 2 :=
  ⟨detectorPoleInput_local_square (sourceContactWeight_local_square_two hD ha hw hδ2),
    detectorPoleInput_local_square (sourceContactWeight_local_square_three hD ha hw hδ3),
    detectorPoleInput_local_square (sourceContactWeight_local_square_seventeen hD ha hw hδ17),
    sourceDetectorPoleInput_valuation_two hD ha hw hδ2 hT0 hT2,
    sourceDetectorPoleInput_valuation_three hD ha hw hδ3 hT0 hT3,
    sourceDetectorPoleInput_valuation_seventeen hD ha hw hδ17 hT0 hT17⟩

/-! ## 6. Excluding negative odd pole orders -/

/-- An even order is never negative and odd; a positive order is not
negative.  This is the elementary form of the source's “a solution excludes
negative odd valuations” step, now applied in the converse direction. -/
theorem not_negativeOdd_of_even_or_pos {b : ℤ}
    (h : Even b ∨ 0 < b) : ¬ (b < 0 ∧ Odd b) := by
  rintro ⟨hneg, hodd⟩
  obtain ⟨k, hk⟩ := hodd
  rcases h with heven | hpos
  · obtain ⟨m, hm⟩ := heven
    omega
  · omega

/-- **The exclusion of negative odd pole orders, from the denominator
factorization.**  At a prime at which no contact numerator carries nonzero
order the pole order is even (denominator parity); at the remaining contact
primes it is positive by hypothesis.  Both alternatives exclude a negative
*odd* order, so the source's exclusion holds without invoking the prepared
coordinates. -/
theorem sourceDetectorPoleInput_val_excl {D : ℕ} (hD : D ≠ 0) {a u w : ℚ}
    (ha : a ≠ 0) (hw : w ≠ 0)
    (hδ : sourceDetectorPerturbation D a u w ≠ 0) {T b : ℚ} (hT0 : T ≠ 0)
    (hbridge : b = detectorPoleInput ((408 : ℚ) / 409)
      (sourceContactWeight D a u w) T)
    (hpos : ∀ (p : ℕ) [Fact p.Prime],
      (∃ j : Fin 5 × Bool,
        padicValRat p (sourceDetectorContactNumerator D a u w j) ≠ 0) →
        0 < padicValRat p b) :
    ∀ (p : ℕ) [Fact p.Prime], p ≠ 2 → p ≠ 3 → p ≠ 17 →
      ¬ (padicValRat p b < 0 ∧ Odd (padicValRat p b)) := by
  intro p _ _ _ _
  by_cases hunit : sourceContactNumeratorsUnit p D a u w
  · have hprod := sourceContactWeight_mul_numeratorProduct hD ha hw hδ
    have hprod0 : (∏ j : Fin 5 × Bool,
        sourceDetectorContactNumerator D a u w j) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr (fun j _ => (hunit j).1)
    have hR0 : sourceContactWeight D a u w ≠ 0 := by
      intro hz
      rw [hz, zero_mul] at hprod
      exact hprod0 hprod.symm
    have hpar := sourceContactWeight_valuation_even_off_numerators hD ha hw hδ hunit
    rw [hbridge]
    exact not_negativeOdd_of_even_or_pos
      (Or.inl (detectorPoleInput_valuation_even sourceGamma_ne_zero hR0 hT0 hpar))
  · simp only [sourceContactNumeratorsUnit, not_forall, not_and_or, not_ne_iff] at hunit
    obtain ⟨j, hz | hv⟩ := hunit
    · -- a vanishing contact numerator forces a vanishing pole input
      have hprod := sourceContactWeight_mul_numeratorProduct hD ha hw hδ
      have hzero : (∏ k : Fin 5 × Bool,
          sourceDetectorContactNumerator D a u w k) = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ j) hz
      rw [hzero] at hprod
      have hD' : (D : ℚ) ≠ 0 := by exact_mod_cast hD
      have hB0 : ((D : ℚ) ^ 2 * w ^ 2) ≠ 0 :=
        mul_ne_zero (pow_ne_zero 2 hD') (pow_ne_zero 2 hw)
      have hX0 : ((D : ℚ) ^ 2 * w ^ 2) ^ 10 *
          sourceDetectorPerturbation D a u w ^ 10 ≠ 0 :=
        mul_ne_zero (pow_ne_zero 10 hB0) (pow_ne_zero 10 hδ)
      have hRz : sourceContactWeight D a u w = 0 :=
        (mul_eq_zero.mp hprod).resolve_right hX0
      have hbz : b = 0 := by
        rw [hbridge, hRz]
        simp [detectorPoleInput]
      rw [hbz, padicValRat.zero]
      exact fun h => absurd h.1 (lt_irrefl _)
    · exact not_negativeOdd_of_even_or_pos (Or.inr (hpos p ⟨j, hv⟩))

set_option linter.style.haveILetI false in
/-- **The reduced denominator of the pole input is a square.**  Combining the
parity argument off the contact numerators with the exact orders `4, 2, 2` at
`2, 3, 17`, no prime occurs in the denominator of `𝔟` to an odd power. -/
theorem sourceDetectorPoleInput_denominator_square {D : ℕ} (hD : D ≠ 0) {a u w : ℚ}
    (ha : a ≠ 0) (hw : w ≠ 0)
    (hδ : sourceDetectorPerturbation D a u w ≠ 0) {T b : ℚ} (hT0 : T ≠ 0)
    (hbridge : b = detectorPoleInput ((408 : ℚ) / 409)
      (sourceContactWeight D a u w) T)
    (hpos : ∀ (p : ℕ) [Fact p.Prime],
      (∃ j : Fin 5 × Bool,
        padicValRat p (sourceDetectorContactNumerator D a u w j) ≠ 0) →
        0 < padicValRat p b)
    (hδ2 : padicValRat 2 (sourceDetectorPerturbation D a u w) ≤ -4)
    (hδ3 : padicValRat 3 (sourceDetectorPerturbation D a u w) ≤ -1)
    (hδ17 : padicValRat 17 (sourceDetectorPerturbation D a u w) ≤ -1)
    (hT2 : padicValRat 2 T = 1) (hT3 : padicValRat 3 T = 0)
    (hT17 : padicValRat 17 T = 0) :
    ∀ (p : ℕ) [Fact p.Prime], ¬ (padicValRat p b < 0 ∧ Odd (padicValRat p b)) := by
  intro p _
  rcases eq_or_ne p 2 with rfl | hp2
  · have hb := sourceDetectorPoleInput_valuation_two hD ha hw hδ2 hT0 hT2
    rw [← hbridge] at hb
    rw [hb]
    exact fun h => absurd h.1 (by norm_num)
  rcases eq_or_ne p 3 with rfl | hp3
  · have hb := sourceDetectorPoleInput_valuation_three hD ha hw hδ3 hT0 hT3
    rw [← hbridge] at hb
    rw [hb]
    exact fun h => absurd h.1 (by norm_num)
  rcases eq_or_ne p 17 with rfl | hp17
  · have hb := sourceDetectorPoleInput_valuation_seventeen hD ha hw hδ17 hT0 hT17
    rw [← hbridge] at hb
    rw [hb]
    exact fun h => absurd h.1 (by norm_num)
  exact sourceDetectorPoleInput_val_excl hD ha hw hδ hT0 hbridge hpos p hp2 hp3 hp17

/-! ## 7. Assembly: the pole input is admissible -/

/-- **The detector pole input is admissible.**  This is the exact hypothesis
bundle consumed by the prepared realization step: real size `0 < 𝔟 < 17`, local
square classes at `2, 3, 17`, the orders `4, 2, 2`, and the exclusion of
negative odd orders. -/
theorem sourceDetectorPoleInput_admissible {D : ℕ} (hD : D ≠ 0) {a u w : ℚ}
    (ha : a ≠ 0) (hw : w ≠ 0)
    (hδ2 : padicValRat 2 (sourceDetectorPerturbation D a u w) ≤ -4)
    (hδ3 : padicValRat 3 (sourceDetectorPerturbation D a u w) ≤ -1)
    (hδ17 : padicValRat 17 (sourceDetectorPerturbation D a u w) ≤ -1) {T b : ℚ}
    (hT0 : T ≠ 0) (hT2 : padicValRat 2 T = 1) (hT3 : padicValRat 3 T = 0)
    (hT17 : padicValRat 17 T = 0)
    (hbridge : b = detectorPoleInput ((408 : ℚ) / 409)
      (sourceContactWeight D a u w) T)
    (hR0 : 0 < sourceContactWeight D a u w)
    (hR16 : sourceContactWeight D a u w ≤ 16) (hT1 : 1 ≤ T)
    (hpos : ∀ (p : ℕ) [Fact p.Prime],
      (∃ j : Fin 5 × Bool,
        padicValRat p (sourceDetectorContactNumerator D a u w j) ≠ 0) →
        0 < padicValRat p b) :
    SourcePoleAdmissible b := by
  have hδ : sourceDetectorPerturbation D a u w ≠ 0 := by
    intro h
    rw [h] at hδ2
    simp at hδ2
  obtain ⟨hsq2, hsq3, hsq17, hv2, hv3, hv17⟩ :=
    sourceDetectorPoleInput_preparation hD ha hw hδ2 hδ3 hδ17 hT0 hT2 hT3 hT17
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hbridge]
    exact detectorPoleInput_pos hR0 hT0
  · rw [hbridge]
    exact detectorPoleInput_lt_seventeen hR16 hT1
  · rw [hbridge]
    exact hsq2
  · rw [hbridge]
    exact hsq3
  · rw [hbridge]
    exact hsq17
  · calc (3 : ℤ) ≤ 4 := by norm_num
      _ = padicValRat 2 b := by rw [hbridge, hv2]
  · calc (1 : ℤ) ≤ 2 := by norm_num
      _ = padicValRat 3 b := by rw [hbridge, hv3]
  · calc (2 : ℤ) ≤ 2 := le_rfl
      _ = padicValRat 17 b := by rw [hbridge, hv17]
  · exact fun p _ _ _ _ => sourceDetectorPoleInput_denominator_square hD ha hw hδ
      hT0 hbridge hpos hδ2 hδ3 hδ17 hT2 hT3 hT17 p

/-- **Squarefree representative data for the detector pole input.**  An
admissible pole input has a positive squarefree representative, so the prepared
squarefree data exists for it. -/
theorem sourceDetectorPoleInput_squarefreeData {D : ℕ} (hD : D ≠ 0) {a u w : ℚ}
    (ha : a ≠ 0) (hw : w ≠ 0)
    (hδ2 : padicValRat 2 (sourceDetectorPerturbation D a u w) ≤ -4)
    (hδ3 : padicValRat 3 (sourceDetectorPerturbation D a u w) ≤ -1)
    (hδ17 : padicValRat 17 (sourceDetectorPerturbation D a u w) ≤ -1) {T b : ℚ}
    (hT0 : T ≠ 0) (hT2 : padicValRat 2 T = 1) (hT3 : padicValRat 3 T = 0)
    (hT17 : padicValRat 17 T = 0)
    (hbridge : b = detectorPoleInput ((408 : ℚ) / 409)
      (sourceContactWeight D a u w) T)
    (hR0 : 0 < sourceContactWeight D a u w)
    (hR16 : sourceContactWeight D a u w ≤ 16) (hT1 : 1 ≤ T)
    (hpos : ∀ (p : ℕ) [Fact p.Prime],
      (∃ j : Fin 5 × Bool,
        padicValRat p (sourceDetectorContactNumerator D a u w j) ≠ 0) →
        0 < padicValRat p b) :
    ∃ E : SourceSquarefreePoleData, E.b = b ∧ SourcePoleAdmissible E.b := by
  have hadm := sourceDetectorPoleInput_admissible hD ha hw hδ2 hδ3 hδ17 hT0 hT2 hT3
    hT17 hbridge hR0 hR16 hT1 hpos
  obtain ⟨E, hE⟩ := sourceSquarefreePoleData_exists hadm.b_pos hadm.b_lt
  exact ⟨E, hE, hE ▸ hadm⟩

/-! ## 8. The reduced denominator is a square -/

/-- **Converse to the negative-odd-order exclusion.**  If a nonzero rational has
no negative odd prime order, then every prime occurs evenly in its reduced
denominator.  This is the denominator-factorization converse of the source's
exclusion step: a prime dividing the denominator to an odd power is coprime to
the numerator (the fraction is reduced), so it occurs in the value to order
`-m`, which is negative and odd. -/
theorem even_multiplicity_den_of_no_negativeOdd {q : ℚ} {p : ℕ} [hp : Fact p.Prime]
    (h : ¬ (padicValRat p q < 0 ∧ Odd (padicValRat p q))) :
    Even (multiplicity p q.den) := by
  have hp' : p.Prime := hp.out
  by_cases hm : multiplicity p q.den = 0
  · rw [hm]
    exact ⟨0, rfl⟩
  · by_contra hEven
    have hOddm : Odd (multiplicity p q.den) := Nat.not_even_iff_odd.mp hEven
    have hden0 : q.den ≠ 0 := q.den_pos.ne'
    have hpdvd : p ∣ q.den := (dvd_iff_multiplicity_ne_zero hden0).mpr hm
    have hcop : Nat.gcd q.num.natAbs q.den = 1 := Rat.reduced q
    have hnot : ¬ p ∣ q.num.natAbs := by
      intro hpd
      have h1 : p ∣ Nat.gcd q.num.natAbs q.den := Nat.dvd_gcd hpd hpdvd
      rw [hcop] at h1
      exact hp'.not_dvd_one h1
    have hnotZ : ¬ (p : ℤ) ∣ q.num := by
      intro hd
      refine hnot ?_
      have h2 := (Int.natAbs_dvd_natAbs (a := (p : ℤ)) (b := q.num)).mpr hd
      simpa using h2
    have hzero : multiplicity (p : ℤ) q.num = 0 := multiplicity_eq_zero_of_not_dvd hnotZ
    have hv := padicValRat.multiplicity_sub_multiplicity (p := p) (q := q)
    rw [hzero, Nat.cast_zero, zero_sub] at hv
    have hmpos : 0 < (multiplicity p q.den : ℤ) := by
      have hpos : 0 < multiplicity p q.den := Nat.pos_of_ne_zero hm
      exact_mod_cast hpos
    have hneg : padicValRat p q < 0 := by
      rw [hv]
      omega
    have hoddZ : Odd ((multiplicity p q.den : ℕ) : ℤ) := by
      obtain ⟨k, hk⟩ := hOddm
      exact ⟨(k : ℤ), by push_cast [hk]; ring⟩
    exact h ⟨hneg, by rw [hv]; exact odd_neg.mpr hoddZ⟩

set_option linter.style.haveILetI false in
/-- **The reduced denominator of the pole input is a square.**  This is the
literal square-denominator form of the preparation: every prime occurs evenly in
the denominator of `𝔟`, hence `𝔟` is a rational square up to a unit. -/
theorem sourceDetectorPoleInput_den_isSquare {D : ℕ} (hD : D ≠ 0) {a u w : ℚ}
    (ha : a ≠ 0) (hw : w ≠ 0)
    (hδ2 : padicValRat 2 (sourceDetectorPerturbation D a u w) ≤ -4)
    (hδ3 : padicValRat 3 (sourceDetectorPerturbation D a u w) ≤ -1)
    (hδ17 : padicValRat 17 (sourceDetectorPerturbation D a u w) ≤ -1) {T b : ℚ}
    (hT0 : T ≠ 0) (hT2 : padicValRat 2 T = 1) (hT3 : padicValRat 3 T = 0)
    (hT17 : padicValRat 17 T = 0)
    (hbridge : b = detectorPoleInput ((408 : ℚ) / 409)
      (sourceContactWeight D a u w) T)
    (hpos : ∀ (p : ℕ) [Fact p.Prime],
      (∃ j : Fin 5 × Bool,
        padicValRat p (sourceDetectorContactNumerator D a u w j) ≠ 0) →
        0 < padicValRat p b) :
    IsSquare b.den := by
  have hδ : sourceDetectorPerturbation D a u w ≠ 0 := by
    intro h
    rw [h] at hδ2
    simp at hδ2
  rw [Nat.isSquare_iff_even_factorization]
  intro p hp
  haveI : Fact p.Prime := ⟨hp⟩
  rw [← Nat.multiplicity_eq_factorization hp]
  exact even_multiplicity_den_of_no_negativeOdd
    (sourceDetectorPoleInput_denominator_square hD ha hw hδ hT0 hbridge hpos
      hδ2 hδ3 hδ17 hT2 hT3 hT17 p)

end Quartic
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
