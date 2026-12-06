/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import Quartic.SourceContactBridge
import Quartic.SourceDetectorContacts

namespace Quartic

/-- The contact-circuit identity forces a negative detector valuation
whenever its contact polynomial has positive valuation and the argument is a
unit. This is the elementary valuation mechanism behind the detector-prime
realization step; matching such a contact to every prime of `sourceBeta` is a
separate arithmetic obligation. -/
theorem sourceDetector_valuation_of_contactPolynomial {p : ℕ} [Fact p.Prime]
    {q r : ℚ} (hF : Detector.contactPolynomial r ≠ 0) (hr : r ≠ 0)
    (hval : 0 < padicValRat p (Detector.contactPolynomial r))
    (hunit : padicValRat p r = 0)
    (hcircuit : (1 + q) * Detector.contactPolynomial r = r ^ 5) :
    padicValRat p q = -padicValRat p (Detector.contactPolynomial r) := by
  have hq : q = -1 + r ^ 5 / Detector.contactPolynomial r := by
    have hdiv : 1 + q = r ^ 5 / Detector.contactPolynomial r :=
      (eq_div_iff hF).2 hcircuit
    linarith
  have hT : r ^ 5 / Detector.contactPolynomial r ≠ 0 := div_ne_zero (pow_ne_zero 5 hr) hF
  have hTval : padicValRat p (r ^ 5 / Detector.contactPolynomial r) =
      -padicValRat p (Detector.contactPolynomial r) := by
    rw [padicValRat.div (pow_ne_zero 5 hr) hF, padicValRat.pow, hunit]
    norm_num
  have hlt : padicValRat p (r ^ 5 / Detector.contactPolynomial r) < padicValRat p (-1) := by
    rw [hTval]
    simp
    exact hval
  have hsum := sourceRat_sum_eq_right_of_valuation_lt
    (u := (-1 : ℚ)) (d := r ^ 5 / Detector.contactPolynomial r) (c := 1)
    (by norm_num) hT (by norm_num) (by norm_num) hlt
  rw [hq]
  rw [hTval] at hsum
  simpa only [one_mul] using hsum

/-- A negative detector valuation determines the contact-polynomial order
through the circuit identity. This is the converse valuation formula to the
positive-contact implication above; it does not assert positivity or oddness
of the contact order. -/
theorem sourceDetector_contactPolynomial_valuation_of_q_negative
    (p : ℕ) [Fact p.Prime] {q r : ℚ}
    (hq : padicValRat p q < 0)
    (hF : Detector.contactPolynomial r ≠ 0)
    (hcircuit : (1 + q) * Detector.contactPolynomial r = r ^ 5) :
    padicValRat p (Detector.contactPolynomial r) =
      5 * padicValRat p r - padicValRat p q := by
  have hq0 : q ≠ 0 := by
    intro hz
    simp [hz] at hq
  have hplus0 : 1 + q ≠ 0 := by
    intro hz
    have hqeq : q = -1 := by linarith
    have hv := congrArg (padicValRat p) hqeq
    rw [padicValRat.neg, padicValRat.one] at hv
    omega
  have hplusVal : padicValRat p (1 + q) = padicValRat p q := by
    have hval := sourceRat_sum_eq_right_of_valuation_lt
      (u := (1 : ℚ)) (d := q) (c := (1 : ℚ))
      (by norm_num) hq0 (by norm_num) (by norm_num)
      (by simpa using hq)
    simpa [add_comm] using hval
  have hFval := congrArg (padicValRat p) hcircuit
  rw [padicValRat.mul hplus0 hF, padicValRat.pow] at hFval
  rw [hplusVal] at hFval
  omega

/-- At a local-unit detector parameter, a negative odd detector order gives
exactly a positive odd contact-polynomial order. This is the local valuation
conversion used to feed the exceptional-prime-safe extraction bridge. -/
theorem sourceDetector_contactPolynomial_positive_odd_of_q_negative
    (p : ℕ) [Fact p.Prime] {q r : ℚ} (ν : ℤ)
    (hν : Odd ν) (hνpos : 0 < ν) (hq : padicValRat p q = -ν)
    (hunit : padicValRat p r = 0)
    (hF : Detector.contactPolynomial r ≠ 0)
    (hcircuit : (1 + q) * Detector.contactPolynomial r = r ^ 5) :
    0 < padicValRat p (Detector.contactPolynomial r) ∧
      Odd (padicValRat p (Detector.contactPolynomial r)) := by
  have hqneg : padicValRat p q < 0 := by rw [hq]; omega
  have hval := sourceDetector_contactPolynomial_valuation_of_q_negative
    p hqneg hF hcircuit
  rw [hunit, hq] at hval
  have hvalue : padicValRat p (Detector.contactPolynomial r) = ν := by omega
  rw [hvalue]
  exact ⟨hνpos, hν⟩

/-- Specialize the negative-detector-order conversion to an old-row witness.
The only extra local hypothesis is that the squared detector parameter is a
p-adic unit. -/
theorem sourceDetector_contactPolynomial_positive_odd_of_oldRows_q_negative
    {c : ℚ} {x : Fin 258 → ℚ} (h : OldRows c x) (i : Fin 3)
    (p : ℕ) [Fact p.Prime] (ν : ℤ) (hν : Odd ν) (hνpos : 0 < ν)
    (hq : padicValRat p (Detector.q x i) = -ν)
    (hunit : padicValRat p ((Detector.contactArgument x i - 1)^2) = 0) :
    0 < padicValRat p
      (Detector.contactPolynomial ((Detector.contactArgument x i - 1)^2)) ∧
    Odd (padicValRat p
      (Detector.contactPolynomial ((Detector.contactArgument x i - 1)^2))) := by
  have hcircuit := Detector.contactCircuit_of_oldRows h i
  dsimp only at hcircuit
  change Detector.contactPolynomial ((Detector.contactArgument x i - 1)^2) ≠ 0 ∧
    (1 + Detector.q x i) * Detector.contactPolynomial
      ((Detector.contactArgument x i - 1)^2) =
        ((Detector.contactArgument x i - 1)^2)^5 at hcircuit
  rcases hcircuit with ⟨hF, heq⟩
  exact sourceDetector_contactPolynomial_positive_odd_of_q_negative
    p ν hν hνpos hq hunit hF heq

/-- Apply the local valuation argument directly to one of the three detector
circuits encoded by the old rows. The hard prime-matching issue is only to
produce the stated positive contact-polynomial valuation for a prime from the
input radical. -/
theorem sourceDetector_q_valuation_of_oldRows_contact_positive
    {c : ℚ} {x : Fin 258 → ℚ} (h : OldRows c x) (i : Fin 3)
    {p : ℕ} [Fact p.Prime]
    (harg : Detector.contactArgument x i - 1 ≠ 0)
    (hunit : padicValRat p ((Detector.contactArgument x i - 1)^2) = 0)
    (hpositive : 0 < padicValRat p
      (Detector.contactPolynomial ((Detector.contactArgument x i - 1)^2))) :
    padicValRat p (Detector.q x i) = -padicValRat p
      (Detector.contactPolynomial ((Detector.contactArgument x i - 1)^2)) := by
  have hcircuit := Detector.contactCircuit_of_oldRows h i
  dsimp only at hcircuit
  change Detector.contactPolynomial ((Detector.contactArgument x i - 1)^2) ≠ 0 ∧
    (1 + Detector.q x i) * Detector.contactPolynomial
      ((Detector.contactArgument x i - 1)^2) =
        ((Detector.contactArgument x i - 1)^2) ^ 5 at hcircuit
  rcases hcircuit with ⟨hF, heq⟩
  exact sourceDetector_valuation_of_contactPolynomial hF (pow_ne_zero 2 harg)
    hpositive hunit heq

/-- An odd positive contact order at one of the actual old-row detector
polynomials yields precisely the detector valuation datum consumed by
sourceContactPrime_dvd_of_oldRows. -/
theorem sourceDetector_odd_contact_realizes_oldRows_prime
    {c : ℚ} {x : Fin 258 → ℚ} (h : OldRows c x) (i : Fin 3)
    {p : ℕ} [Fact p.Prime]
    (harg : Detector.contactArgument x i - 1 ≠ 0)
    (hunit : padicValRat p ((Detector.contactArgument x i - 1)^2) = 0)
    (hpositive : 0 < padicValRat p
      (Detector.contactPolynomial ((Detector.contactArgument x i - 1)^2)))
    (hodd : Odd (padicValRat p
      (Detector.contactPolynomial ((Detector.contactArgument x i - 1)^2)))) :
    ∃ ν : ℤ, Odd ν ∧ 0 < ν ∧ padicValRat p (Detector.q x i) = -ν := by
  let ν := padicValRat p
    (Detector.contactPolynomial ((Detector.contactArgument x i - 1)^2))
  have hval := sourceDetector_q_valuation_of_oldRows_contact_positive
    h i harg hunit hpositive
  exact ⟨ν, hodd, hpositive, by simpa [ν] using hval⟩

/-- Close the local bridge: a positive odd contact-polynomial valuation at a
unit detector argument supplies the per-prime input divisibilities for the
old-row soundness argument. -/
theorem sourceContactPrime_divisibilities_of_detector_contact
    {c : ℚ} {x : Fin 258 → ℚ} (h : OldRows c x) (i : Fin 3)
    (p : ℕ) [Fact p.Prime]
    (hrad : p ∈ (sourceContactOddRadical (sourceBeta (x 0))).primeFactors)
    (harg : Detector.contactArgument x i - 1 ≠ 0)
    (hunit : padicValRat p ((Detector.contactArgument x i - 1)^2) = 0)
    (hpositive : 0 < padicValRat p
      (Detector.contactPolynomial ((Detector.contactArgument x i - 1)^2)))
    (hodd : Odd (padicValRat p
      (Detector.contactPolynomial ((Detector.contactArgument x i - 1)^2)))) :
    (p : ℤ) ∣ ((sourceGapIndex h 0 : ℚ) - (51*x 0^2+2504)).num ∧
      (p : ℤ)^3 ∣ sourceLucasDelta
        (sourceGapIndex h 1) (sourceGapIndex h 2) (sourceGapIndex h 3) := by
  obtain ⟨ν, hν, hν₀, hq⟩ :=
    sourceDetector_odd_contact_realizes_oldRows_prime h i harg hunit hpositive hodd
  have hsize : 76176 < p ∨ p = 149 := Or.inl
    (sourceContactOddRadical_prime_gt_cutoff (sourceBeta (x 0)) hrad)
  exact sourceContactPrime_dvd_of_oldRows h i p ν hsize hν hν₀ hq


end Quartic
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
