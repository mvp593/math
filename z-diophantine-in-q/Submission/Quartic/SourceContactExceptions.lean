/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import Quartic.SourceDetectorContactValuation

namespace Quartic.Detector

/-- Common denominator for the five rational contact representatives. -/
def balancedContactDenominator : ℕ := 1952786

def balancedContactNumerator (i : Fin 5) : ℤ :=
  ![0, -976393, -1952786, 814, -153536] i

def tenContactNumerator (i : Fin 5) (reflected : Bool) : ℤ :=
  if reflected then 2 * (balancedContactDenominator : ℤ) - balancedContactNumerator i
  else balancedContactNumerator i

def tenContactRoot (i : Fin 5) (reflected : Bool) : ℚ :=
  if reflected then 2 - balancedContact i else balancedContact i

def contactDifferenceFactors : List ℕ :=
  [2^6, 3^2, 5^3, 7^4, 11^2, 13, 37, 41, 47, 67, 109, 179, 257, 439, 2099, 2399, 2029147]

def contactDifferenceCertificate : ℕ := contactDifferenceFactors.prod

private theorem prime_dvd_list_prod {p : ℕ} (hp : p.Prime) (l : List ℕ)
    (h : p ∣ l.prod) : ∃ n ∈ l, p ∣ n := by
  induction l with
  | nil =>
      have hp1 : p = 1 := Nat.dvd_one.mp h
      exact (hp.ne_one hp1).elim
  | cons a l ih =>
      simp only [List.prod_cons] at h
      rcases hp.dvd_mul.mp h with ha | ht
      · exact ⟨a, by simp, ha⟩
      · obtain ⟨n, hn, hpn⟩ := ih ht
        exact ⟨n, List.mem_cons_of_mem a hn, hpn⟩

/-- The integer certificate coordinates represent the exact rational contacts. -/
theorem tenContactRoot_eq_fraction (i : Fin 5) (reflected : Bool) :
    tenContactRoot i reflected =
      (tenContactNumerator i reflected : ℚ) / balancedContactDenominator := by
  fin_cases i <;> cases reflected <;>
    norm_num [tenContactRoot, tenContactNumerator, balancedContact,
      balancedContactNumerator, balancedContactDenominator]

/-- Distinct labels in the ten-contact chart give distinct rational roots. -/
theorem tenContactNumerator_ne (i j : Fin 5) (a b : Bool)
    (hne : (i,a) ≠ (j,b)) : tenContactNumerator i a ≠ tenContactNumerator j b := by
  fin_cases i <;> fin_cases j <;> cases a <;> cases b <;>
    norm_num [tenContactNumerator, balancedContactNumerator,
      balancedContactDenominator] at *

/-- Distinct contact labels give distinct rational contact values. -/
theorem tenContactRoot_ne (i j : Fin 5) (a b : Bool)
    (hne : (i,a) ≠ (j,b)) : tenContactRoot i a ≠ tenContactRoot j b := by
  intro he
  rw [tenContactRoot_eq_fraction, tenContactRoot_eq_fraction] at he
  field_simp [balancedContactDenominator] at he
  exact tenContactNumerator_ne i j a b hne (by exact_mod_cast he)

/-- Exact integer certificate: every difference between two of the ten
contact numerators divides the product of the small exceptional primes and
2029147. -/
theorem tenContactNumerator_difference_dvd (i j : Fin 5) (a b : Bool)
    (hne : (i,a) ≠ (j,b)) :
    (tenContactNumerator i a - tenContactNumerator j b).natAbs ∣
      contactDifferenceCertificate := by
  fin_cases i <;> fin_cases j <;> cases a <;> cases b <;>
    norm_num [tenContactNumerator, balancedContactNumerator,
      balancedContactDenominator, contactDifferenceCertificate, contactDifferenceFactors] at *

/-- The exceptional large prime in the ten-contact difference certificate. -/
theorem contactDifferenceCertificate_prime_exception {p : ℕ}
    (hp : p.Prime) (hcut : 76176 < p)
    (hdvd : p ∣ contactDifferenceCertificate) : p = 2029147 := by
  obtain ⟨n, hn, hpn⟩ := prime_dvd_list_prod hp contactDifferenceFactors hdvd
  simp [contactDifferenceFactors] at hn
  rcases hn with hn | hn | hn | hn | hn | hn | hn | hn | hn | hn | hn | hn | hn | hn | hn | hn | hn
  all_goals
    first
    | (have hpos : 0 < n := by norm_num [hn]
       have hle := Nat.le_of_dvd hpos hpn
       rw [hn] at hle
       omega)
    | (have hpr : Nat.Prime 2029147 := by norm_num [Nat.Prime]
       have hpEq := (Nat.dvd_prime hpr).mp (by simpa [hn] using hpn)
       omega)

/-- Outside the finite exceptional set, distinct affine contacts have
unit difference at the prime. -/
theorem tenContact_difference_not_dvd {p : ℕ} (hp : p.Prime)
    (hcut : 76176 < p) (hnot : p ≠ 2029147)
    (i j : Fin 5) (a b : Bool) (hne : (i,a) ≠ (j,b)) :
    ¬ p ∣ (tenContactNumerator i a - tenContactNumerator j b).natAbs := by
  intro hd
  have hcert := tenContactNumerator_difference_dvd i j a b hne
  have hpc : p ∣ contactDifferenceCertificate := Nat.dvd_trans hd hcert
  exact hnot (contactDifferenceCertificate_prime_exception hp hcut hpc)

/-- The common denominator has no prime divisor above the generic cutoff. -/
theorem balancedContactDenominator_unit {p : ℕ} [Fact p.Prime]
    (hcut : 76176 < p) : padicValRat p (balancedContactDenominator : ℚ) = 0 := by
  have hnd : ¬ p ∣ balancedContactDenominator := by
    intro hd
    have hfactor : balancedContactDenominator = 2 * (11 * (37 * 2399)) := by
      norm_num [balancedContactDenominator]
    rw [hfactor] at hd
    have hp : p.Prime := Fact.out
    rcases hp.dvd_mul.mp hd with h | h
    · have hle := Nat.le_of_dvd (by norm_num : 0 < 2) h
      omega
    · rcases hp.dvd_mul.mp h with h | h
      · have hle := Nat.le_of_dvd (by norm_num : 0 < 11) h
        omega
      · rcases hp.dvd_mul.mp h with h | h
        · have hle := Nat.le_of_dvd (by norm_num : 0 < 37) h
          omega
        · have hle := Nat.le_of_dvd (by norm_num : 0 < 2399) h
          omega
  exact padicValRat_nat_zero_of_not_dvd p balancedContactDenominator hnd

/-- The exact rational contact difference is a p-adic unit once the cleared
integer numerator and common denominator are both p-units. -/
theorem tenContact_difference_unit {p : ℕ} [Fact p.Prime]
    (hcut : 76176 < p) (hnot : p ≠ 2029147)
    (i j : Fin 5) (a b : Bool) (hne : (i,a) ≠ (j,b)) :
    padicValRat p (tenContactRoot i a - tenContactRoot j b) = 0 := by
  have hden := balancedContactDenominator_unit hcut
  have hnum_ne : tenContactNumerator i a - tenContactNumerator j b ≠ 0 := by
    exact sub_ne_zero.mpr (tenContactNumerator_ne i j a b hne)
  have hnum_dvd : ¬ p ∣ (tenContactNumerator i a - tenContactNumerator j b).natAbs :=
    tenContact_difference_not_dvd Fact.out hcut hnot i j a b hne
  have hnd_int : ¬ (p : ℤ) ∣ tenContactNumerator i a - tenContactNumerator j b := by
    intro hd
    apply hnum_dvd
    exact Int.natCast_dvd_natCast.mp (Int.dvd_natAbs.mpr hd)
  have hnum : padicValRat p
      ((tenContactNumerator i a - tenContactNumerator j b : ℤ) : ℚ) = 0 := by
    rw [padicValRat.of_int, padicValInt.eq_zero_of_not_dvd hnd_int]
    norm_num
  have heq : tenContactRoot i a - tenContactRoot j b =
      ((tenContactNumerator i a - tenContactNumerator j b : ℤ) : ℚ) /
        (balancedContactDenominator : ℚ) := by
    rw [tenContactRoot_eq_fraction, tenContactRoot_eq_fraction]
    push_cast
    field_simp
  have hnumrat : ((tenContactNumerator i a - tenContactNumerator j b : ℤ) : ℚ) ≠ 0 := by
    exact_mod_cast hnum_ne
  have hdenne : (balancedContactDenominator : ℚ) ≠ 0 := by
    norm_num [balancedContactDenominator]
  rw [heq, padicValRat.div hnumrat hdenne, hnum, hden]
  norm_num

/-- A p-adic neighborhood of a rational contact inherits unit valuation at
all other contacts, because their differences are units outside the finite
exceptional set. -/
theorem tenContact_other_factor_unit {p : ℕ} [Fact p.Prime]
    (hcut : 76176 < p) (hnot : p ≠ 2029147)
    (t : ℚ) (k j : Fin 5) (a b : Bool) (hne : (k,a) ≠ (j,b))
    (hbase0 : tenContactRoot k a - tenContactRoot j b ≠ 0)
    (hnear : 0 < padicValRat p (t - tenContactRoot k a)) :
    padicValRat p (t - tenContactRoot j b) = 0 := by
  have hbase := tenContact_difference_unit hcut hnot k j a b hne
  have hnear0 : t - tenContactRoot k a ≠ 0 := by
    intro hz
    rw [hz, padicValRat.zero] at hnear
    omega
  have hsum : t - tenContactRoot j b =
      (tenContactRoot k a - tenContactRoot j b) +
        (t - tenContactRoot k a) := by ring
  rw [hsum]
  rw [padic_add_eq_left_of_valuation_lt p hbase0 hnear0 (by rw [hbase]; exact hnear), hbase]

/-- At a prime where one contact has positive order, distinct contacts have
unit order; hence the ten-contact valuation sum is exactly that order. -/
theorem tenContact_order_sum_of_near_root {p : ℕ} [Fact p.Prime]
    (hcut : 76176 < p) (hnot : p ≠ 2029147)
    (t : ℚ) (k : Fin 5) (a : Bool) (ν : ℤ) (hν : 0 < ν)
    (hcontact : padicValRat p (t - tenContactRoot k a) = ν) :
    ∀ i : Fin 5,
      padicValRat p (t - balancedContact i) +
        padicValRat p (t - (2 - balancedContact i)) = if i = k then ν else 0 := by
  intro i
  change padicValRat p (t - tenContactRoot i false) +
    padicValRat p (t - tenContactRoot i true) = if i = k then ν else 0
  by_cases hi : i = k
  · subst i
    cases a
    · have hother := tenContact_other_factor_unit hcut hnot t k k false true
        (by simp) (sub_ne_zero.mpr (tenContactRoot_ne k k false true (by simp)))
        (by rw [hcontact]; exact hν)
      rw [hcontact, hother]
      simp
    · have hother := tenContact_other_factor_unit hcut hnot t k k true false
        (by simp) (sub_ne_zero.mpr (tenContactRoot_ne k k true false (by simp)))
        (by rw [hcontact]; exact hν)
      rw [hother, hcontact]
      simp
  · have hfirst := tenContact_other_factor_unit hcut hnot t k i a false
      (by
        intro he
        exact hi (congrArg Prod.fst he).symm)
      (sub_ne_zero.mpr (tenContactRoot_ne k i a false (by
        intro he
        exact hi (congrArg Prod.fst he).symm))) (by rw [hcontact]; exact hν)
    have hsecond := tenContact_other_factor_unit hcut hnot t k i a true
      (by
        intro he
        exact hi (congrArg Prod.fst he).symm)
      (sub_ne_zero.mpr (tenContactRoot_ne k i a true (by
        intro he
        exact hi (congrArg Prod.fst he).symm))) (by rw [hcontact]; exact hν)
    rw [hfirst, hsecond]
    simp [hi]

end Quartic.Detector
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
