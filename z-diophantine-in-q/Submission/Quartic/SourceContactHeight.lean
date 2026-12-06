/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import Mathlib

namespace Quartic

/-- The five primitive integer representatives of the contact factors
`∞, 0, 1, 2401, -343/32` for a rational in reduced numerator/denominator
coordinates. For `q = r/s`, these are `s`, `r`, `r-s`, `r-2401s`, and
`32r+343s`. -/
def sourceContactIntegerFactors (q : ℚ) : Fin 5 → ℕ :=
  ![q.den, q.num.natAbs, (q.num - (q.den : ℤ)).natAbs,
    (q.num - 2401 * (q.den : ℤ)).natAbs,
    (32 * q.num + 343 * (q.den : ℤ)).natAbs]

/-- The combined positive-integer contact factor. -/
def sourceContactIntegerProduct (q : ℚ) : ℕ :=
  ∏ i : Fin 5, sourceContactIntegerFactors q i

/-- The finite set of primes retained in the source's odd contact radical. -/
noncomputable def sourceContactOddPrimeSet (q : ℚ) : Finset ℕ := by
  classical
  exact (sourceContactIntegerProduct q).factorization.support.filter fun p =>
    76176 < p ∧ ∃ i : Fin 5, Odd ((sourceContactIntegerFactors q i).factorization p)

/-- The odd contact radical outside the source's finite cutoff. A prime is
included once if it occurs to an odd positive order in at least one of the
five displayed contact factors. -/
noncomputable def sourceContactOddRadical (q : ℚ) : ℕ :=
  ∏ p ∈ sourceContactOddPrimeSet q, p

theorem sourceContactOddRadical_pos (q : ℚ) : 0 < sourceContactOddRadical q := by
  classical
  unfold sourceContactOddRadical
  apply Finset.prod_pos
  intro p hp
  have hcut : 76176 < p := (Finset.mem_filter.mp hp).2.1
  omega

theorem sourceContactOddPrimeSet_subset_contactPrimeFactors (q : ℚ) :
    sourceContactOddPrimeSet q ⊆ (sourceContactIntegerProduct q).primeFactors := by
  intro p hp
  simp only [sourceContactOddPrimeSet, Finset.mem_filter] at hp
  simpa [sourceContactIntegerProduct] using hp.1

theorem sourceContactOddRadical_dvd_contactProduct (q : ℚ) :
    sourceContactOddRadical q ∣ sourceContactIntegerProduct q := by
  calc
    sourceContactOddRadical q ∣
        ∏ p ∈ (sourceContactIntegerProduct q).primeFactors, p := by
      change (∏ p ∈ sourceContactOddPrimeSet q, p) ∣ _
      exact Finset.prod_dvd_prod_of_subset _ _ _
        (sourceContactOddPrimeSet_subset_contactPrimeFactors q)
    _ ∣ sourceContactIntegerProduct q := Nat.prod_primeFactors_dvd _

theorem sourceContactOddRadical_squarefree (q : ℚ) :
    Squarefree (sourceContactOddRadical q) := by
  have hdvd : sourceContactOddRadical q ∣
      ∏ p ∈ (sourceContactIntegerProduct q).primeFactors, p := by
    change (∏ p ∈ sourceContactOddPrimeSet q, p) ∣ _
    exact Finset.prod_dvd_prod_of_subset _ _ _
      (sourceContactOddPrimeSet_subset_contactPrimeFactors q)
  exact (Nat.squarefree_prod_primeFactors _).squarefree_of_dvd hdvd

theorem sourceContactOddRadical_primeFactors (q : ℚ) :
    (sourceContactOddRadical q).primeFactors = sourceContactOddPrimeSet q := by
  classical
  rw [sourceContactOddRadical]
  apply Nat.primeFactors_prod
  intro p hp
  have hp' : p ∈ (sourceContactIntegerProduct q).primeFactors := by
    simp only [sourceContactOddPrimeSet, Finset.mem_filter] at hp
    simpa [sourceContactIntegerProduct] using hp.1
  exact Nat.prime_of_mem_primeFactors hp'

/-- An odd valuation of any retained contact factor produces a prime in the
odd contact radical. This is the elementary support direction needed when
extracting a contact prime from the source's five factors. -/
theorem sourceContact_factor_odd_prime_mem_radical
    (q : ℚ) {p : ℕ} (hp : Nat.Prime p) (hcut : 76176 < p)
    (hproduct : sourceContactIntegerProduct q ≠ 0) (i : Fin 5)
    (hodd : Odd ((sourceContactIntegerFactors q i).factorization p)) :
    p ∈ (sourceContactOddRadical q).primeFactors := by
  have hfactor_pos : 0 < (sourceContactIntegerFactors q i).factorization p :=
    hodd.pos
  have hfactor_ne : sourceContactIntegerFactors q i ≠ 0 := by
    intro hzero
    simp [hzero] at hfactor_pos
  have hp_dvd_factor : p ∣ sourceContactIntegerFactors q i :=
    (hp.dvd_iff_one_le_factorization hfactor_ne).2 (by omega)
  have hp_dvd_product : p ∣ sourceContactIntegerProduct q := by
    unfold sourceContactIntegerProduct
    exact dvd_trans hp_dvd_factor (Finset.dvd_prod_of_mem
      (fun j : Fin 5 => sourceContactIntegerFactors q j) (Finset.mem_univ i))
  have hp_product_factor : p ∈ (sourceContactIntegerProduct q).primeFactors :=
    Nat.mem_primeFactors.mpr ⟨hp, hp_dvd_product, hproduct⟩
  have hp_oddSet : p ∈ sourceContactOddPrimeSet q := by
    simp only [sourceContactOddPrimeSet, Finset.mem_filter]
    exact ⟨by simpa using hp_product_factor, hcut, ⟨i, hodd⟩⟩
  rw [sourceContactOddRadical_primeFactors]
  exact hp_oddSet

theorem sourceContactOddRadical_prime_has_odd_contact (q : ℚ) {p : ℕ}
    (hp : p ∈ (sourceContactOddRadical q).primeFactors) :
    76176 < p ∧ ∃ i : Fin 5,
      Odd ((sourceContactIntegerFactors q i).factorization p) := by
  rw [sourceContactOddRadical_primeFactors] at hp
  simp only [sourceContactOddPrimeSet, Finset.mem_filter] at hp
  exact ⟨hp.2.1, hp.2.2⟩

theorem sourceContactOddRadical_prime_gt_cutoff (q : ℚ) {p : ℕ}
    (hp : p ∈ (sourceContactOddRadical q).primeFactors) : 76176 < p := by
  rw [sourceContactOddRadical_primeFactors] at hp
  exact (Finset.mem_filter.mp hp).2.1

/-- The standard absolute logarithmic height of a rational, expressed from
its reduced numerator and positive denominator. -/
noncomputable def sourceRationalLogHeight (q : ℚ) : ℝ :=
  Real.log (max q.num.natAbs q.den : ℝ)

theorem sourceRationalLogHeight_eq_mathlib (q : ℚ) :
    sourceRationalLogHeight q = Height.logHeight₁ q := by
  simpa [sourceRationalLogHeight] using (Rat.logHeight₁_eq_log_max q).symm

theorem sourceRationalLogHeight_nonneg (q : ℚ) :
    0 ≤ sourceRationalLogHeight q := by
  have hden : (1 : ℝ) ≤ (q.den : ℝ) := by
    exact_mod_cast q.den_pos
  have hmax : (1 : ℝ) ≤ max (q.num.natAbs : ℝ) (q.den : ℝ) :=
    le_trans hden (le_max_right _ _)
  exact Real.log_nonneg hmax

theorem sourceContactIntegerFactors_ne_zero (q : ℚ)
    (hq0 : q ≠ 0) (hq1 : q ≠ 1) (hq2401 : q ≠ 2401)
    (hqminus : q ≠ -(343 : ℚ) / 32) (i : Fin 5) :
    sourceContactIntegerFactors q i ≠ 0 := by
  fin_cases i
  · change q.den ≠ 0
    exact q.den_ne_zero
  · change q.num.natAbs ≠ 0
    exact Int.natAbs_ne_zero.mpr (Rat.num_ne_zero.mpr hq0)
  · change (q.num - (q.den : ℤ)).natAbs ≠ 0
    apply Int.natAbs_ne_zero.mpr
    intro h
    apply hq1
    have hn : (q.num : ℚ) = q.den := by exact_mod_cast sub_eq_zero.mp h
    have hd : (q.den : ℚ) ≠ 0 := by exact_mod_cast q.den_ne_zero
    calc
      q = (q.num : ℚ) / q.den := (Rat.num_div_den q).symm
      _ = 1 := (div_eq_one_iff_eq hd).2 hn
  · change (q.num - 2401 * (q.den : ℤ)).natAbs ≠ 0
    apply Int.natAbs_ne_zero.mpr
    intro h
    apply hq2401
    have hn : (q.num : ℚ) = 2401 * q.den := by exact_mod_cast sub_eq_zero.mp h
    have hd : (q.den : ℚ) ≠ 0 := by exact_mod_cast q.den_ne_zero
    have hdiv : (q.num : ℚ) / q.den = 2401 := (div_eq_iff hd).2 hn
    calc
      q = (q.num : ℚ) / q.den := (Rat.num_div_den q).symm
      _ = 2401 := hdiv
  · change (32 * q.num + 343 * (q.den : ℤ)).natAbs ≠ 0
    apply Int.natAbs_ne_zero.mpr
    intro h
    apply hqminus
    have hn : (32 : ℚ) * q.num + 343 * q.den = 0 := by exact_mod_cast h
    have hd : (q.den : ℚ) ≠ 0 := by exact_mod_cast q.den_ne_zero
    have hdiv : (q.num : ℚ) / q.den = -(343 : ℚ) / 32 := by
      field_simp
      nlinarith
    calc
      q = (q.num : ℚ) / q.den := (Rat.num_div_den q).symm
      _ = -(343 : ℚ) / 32 := hdiv

theorem sourceRationalLogHeight_le_log_contactProduct (q : ℚ)
    (hq0 : q ≠ 0) (hq1 : q ≠ 1) (hq2401 : q ≠ 2401)
    (hqminus : q ≠ -(343 : ℚ) / 32) :
    sourceRationalLogHeight q ≤ Real.log (sourceContactIntegerProduct q : ℝ) := by
  have hfactor : ∀ i : Fin 5, 1 ≤ sourceContactIntegerFactors q i := by
    intro i
    have hnz := sourceContactIntegerFactors_ne_zero q hq0 hq1 hq2401 hqminus i
    exact Nat.one_le_iff_ne_zero.mpr hnz
  have hnum : q.num.natAbs ≤ sourceContactIntegerProduct q := by
    have h := Finset.single_le_prod (s := Finset.univ)
      (f := sourceContactIntegerFactors q) (fun i _ => hfactor i)
      (a := (1 : Fin 5)) (by simp)
    simpa [sourceContactIntegerProduct, sourceContactIntegerFactors] using h
  have hden : q.den ≤ sourceContactIntegerProduct q := by
    have h := Finset.single_le_prod (s := Finset.univ)
      (f := sourceContactIntegerFactors q) (fun i _ => hfactor i)
      (a := (0 : Fin 5)) (by simp)
    simpa [sourceContactIntegerProduct, sourceContactIntegerFactors] using h
  have hmax : max q.num.natAbs q.den ≤ sourceContactIntegerProduct q := max_le hnum hden
  have hmaxpos : (0 : ℝ) < max (q.num.natAbs : ℝ) (q.den : ℝ) := by
    have hdenpos : (0 : ℝ) < (q.den : ℝ) := by exact_mod_cast q.den_pos
    exact lt_of_lt_of_le hdenpos (le_max_right _ _)
  rw [sourceRationalLogHeight]
  apply Real.log_le_log hmaxpos
  exact_mod_cast hmax

theorem sourceContactFactorProduct_ne_zero (q : ℚ)
    (hq0 : q ≠ 0) (hq1 : q ≠ 1) (hq2401 : q ≠ 2401)
    (hqminus : q ≠ -(343 : ℚ) / 32) :
    (∏ i : Fin 5, sourceContactIntegerFactors q i) ≠ 0 := by
  apply Finset.prod_ne_zero_iff.mpr
  intro i hi
  exact sourceContactIntegerFactors_ne_zero q hq0 hq1 hq2401 hqminus i

theorem sourceContactOddRadical_le_contactProduct (q : ℚ)
    (hq0 : q ≠ 0) (hq1 : q ≠ 1) (hq2401 : q ≠ 2401)
    (hqminus : q ≠ -(343 : ℚ) / 32) :
    sourceContactOddRadical q ≤ sourceContactIntegerProduct q := by
  apply Nat.le_of_dvd
  · exact Nat.pos_of_ne_zero (sourceContactFactorProduct_ne_zero q hq0 hq1 hq2401 hqminus)
  · exact sourceContactOddRadical_dvd_contactProduct q

/-- The odd-prime extraction lemma with the noncontact hypotheses used in
source height estimates; these hypotheses discharge the product's
nonvanishing side condition. -/
theorem sourceContact_factor_odd_prime_mem_radical_of_noncontact
    (q : ℚ) {p : ℕ} (hp : Nat.Prime p) (hcut : 76176 < p)
    (hq0 : q ≠ 0) (hq1 : q ≠ 1) (hq2401 : q ≠ 2401)
    (hqminus : q ≠ -(343 : ℚ) / 32) (i : Fin 5)
    (hodd : Odd ((sourceContactIntegerFactors q i).factorization p)) :
    p ∈ (sourceContactOddRadical q).primeFactors := by
  apply sourceContact_factor_odd_prime_mem_radical q hp hcut
    (by simpa [sourceContactIntegerProduct] using
      sourceContactFactorProduct_ne_zero q hq0 hq1 hq2401 hqminus) i hodd

/-- Keep the large dyadic constants symbolic during elaboration. -/
@[irreducible] def sourceContactDyadic (n : ℕ) : ℝ := (2 : ℝ) ^ n

theorem sourceContactDyadic_eq (n : ℕ) : sourceContactDyadic n = (2 : ℝ) ^ n := by
  unfold sourceContactDyadic
  rfl

/-- The two quantitative contact-height inequalities retained in the
arithmetic source: the base exponent-`7/3` bound and its sharper
quadratic-logarithmic form. This is an explicit conditional premise; it does
not include or prove the separate modular-realization hypothesis. -/
def sourceContactHeightPremise : Prop := by
  classical
  exact ∃ C : ℝ, C < sourceContactDyadic 221231 ∧
    ∀ q : ℚ, q ≠ 0 → q ≠ 1 → q ≠ 2401 → q ≠ -(343 : ℚ) / 32 →
      Height.logHeight₁ q ≤ sourceContactDyadic 221234 *
        (sourceContactOddRadical q : ℝ) ^ (7 / 3 : ℝ) ∧
      Height.logHeight₁ q ≤ C * (sourceContactOddRadical q : ℝ) ^ 2 *
        (1 + Real.log (sourceContactOddRadical q : ℝ)) ^ 2

end Quartic
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
