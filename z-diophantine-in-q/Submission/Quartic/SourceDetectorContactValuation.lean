/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import Quartic.SourceDetectorContacts
import Quartic.SourcePadic

namespace Quartic.Detector

/-- The five representatives of the symmetric ten-contact set. -/
def balancedContact (i : Fin 5) : ℚ := ![0, -(1:ℚ)/2, -1, (1:ℚ)/2399, -(32:ℚ)/407] i

/-- Exact factorization of the balanced contact polynomial into its ten
linear contacts in the original affine coordinate. -/
theorem contactPolynomial_factorization (t : ℚ) :
    contactPolynomial ((t-1)^2) = ∏ i : Fin 5,
      ((t-balancedContact i) * (t-(2-balancedContact i))) := by
  norm_num [Fin.prod_univ_succ, contactPolynomial, balancedContact] <;> ring

/-- Valuation of a finite product of nonzero rational factors. -/
theorem padicValRat_fin_prod {n : ℕ} (p : ℕ) [Fact p.Prime]
    (f : Fin n → ℚ) (hnz : ∀ i, f i ≠ 0) :
    padicValRat p (∏ i, f i) = ∑ i, padicValRat p (f i) := by
  induction n with
  | zero => simp
  | succ n ih =>
      rw [Fin.prod_univ_succ, Fin.sum_univ_succ,
        padicValRat.mul (hnz 0) (Finset.prod_ne_zero_iff.mpr (by
          intro i hi
          exact hnz i.succ))]
      congr 1
      apply ih
      intro i
      exact hnz i.succ

/-- The contact polynomial valuation is the sum of the ten affine-contact
orders, whenever none of the ten factors vanishes. -/
theorem contactPolynomial_valuation_factorization (p : ℕ) [Fact p.Prime]
    (t : ℚ) (hleft : ∀ i, t - balancedContact i ≠ 0)
    (hright : ∀ i, t - (2 - balancedContact i) ≠ 0) :
    padicValRat p (contactPolynomial ((t-1)^2)) =
      ∑ i : Fin 5, (padicValRat p (t-balancedContact i) +
        padicValRat p (t-(2-balancedContact i))) := by
  rw [contactPolynomial_factorization]
  rw [padicValRat_fin_prod p _ (fun i => mul_ne_zero (hleft i) (hright i))]
  apply Finset.sum_congr rfl
  intro i hi
  rw [padicValRat.mul (hleft i) (hright i)]

/-- If exactly one of the ten affine contacts contributes valuation `ν`,
and all other contact orders vanish, then the contact polynomial has valuation
`ν`. This packages the factorization for use with the selected odd contact
prime. -/
theorem contactPolynomial_valuation_of_single_contact (p : ℕ) [Fact p.Prime]
    (t : ℚ) (k : Fin 5) (ν : ℤ)
    (hleft : ∀ i, t - balancedContact i ≠ 0)
    (hright : ∀ i, t - (2 - balancedContact i) ≠ 0)
    (horders : ∀ i : Fin 5,
      padicValRat p (t-balancedContact i) +
        padicValRat p (t-(2-balancedContact i)) = if i = k then ν else 0) :
    padicValRat p (contactPolynomial ((t-1)^2)) = ν := by
  rw [contactPolynomial_valuation_factorization p t hleft hright]
  calc
    (∑ i : Fin 5, (padicValRat p (t-balancedContact i) +
        padicValRat p (t-(2-balancedContact i)))) =
      ∑ i : Fin 5, (if i = k then ν else 0) := by
        apply Finset.sum_congr rfl
        intro i hi
        exact horders i
    _ = ν := by simp

/-- A positive odd valuation at one of the five balanced contact factors
forces the detector input to have the corresponding negative odd valuation,
provided the square contact coordinate is a local unit. -/
theorem input_valuation_of_contact_polynomial (p : ℕ) [Fact p.Prime]
    (r q : ℚ) (ν : ℤ) (hr0 : r ≠ 0) (hr : padicValRat p r = 0)
    (hν : 0 < ν)
    (hP : padicValRat p (contactPolynomial r) = ν)
    (hrel : (1 + q) * contactPolynomial r = r ^ 5) :
    padicValRat p q = -ν := by
  have hP0 : contactPolynomial r ≠ 0 := by
    intro hz
    rw [hz, padicValRat.zero] at hP
    omega
  have hq1 : 1 + q ≠ 0 := by
    intro hz
    have : r ^ 5 = 0 := by rw [← hrel, hz, zero_mul]
    exact (pow_ne_zero 5 hr0) this
  have hv := congrArg (padicValRat p) hrel
  rw [padicValRat.mul hq1 hP0, padicValRat.pow, hr] at hv
  have hsum : padicValRat p (1 + q) = -ν := by omega
  have hq0 : q ≠ 0 := by
    intro hz
    rw [hz, add_zero, padicValRat.one] at hsum
    omega
  have hminus : padicValRat p (-1 : ℚ) = 0 := by norm_num
  have hneq : padicValRat p (1+q) ≠ padicValRat p (-1 : ℚ) := by
    rw [hsum, hminus]
    omega
  have hadd := padicValRat_add_eq_min_of_valuation_ne p (1+q) (-1 : ℚ)
    hq1 (by norm_num) hneq
  have hrewrite : (1+q) + (-1 : ℚ) = q := by ring
  rw [← hrewrite, hadd, hsum, hminus]
  rw [min_eq_left (by omega)]

/-- The isolated-contact valuation and the exact detector circuit together
force the detector input to have valuation `-ν`. -/
theorem input_valuation_of_single_contact (p : ℕ) [Fact p.Prime]
    (t q : ℚ) (k : Fin 5) (ν : ℤ) (hν : 0 < ν)
    (hr0 : (t-1)^2 ≠ 0)
    (hr : padicValRat p ((t-1)^2) = 0)
    (hleft : ∀ i, t - balancedContact i ≠ 0)
    (hright : ∀ i, t - (2 - balancedContact i) ≠ 0)
    (horders : ∀ i : Fin 5,
      padicValRat p (t-balancedContact i) +
        padicValRat p (t-(2-balancedContact i)) = if i = k then ν else 0)
    (hrel : (1 + q) * contactPolynomial ((t-1)^2) = ((t-1)^2)^5) :
    padicValRat p q = -ν := by
  have hP : padicValRat p (contactPolynomial ((t-1)^2)) = ν :=
    contactPolynomial_valuation_of_single_contact p t k ν hleft hright horders
  exact input_valuation_of_contact_polynomial p ((t-1)^2) q ν hr0 hr hν hP hrel

end Quartic.Detector
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
