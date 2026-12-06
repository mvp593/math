/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import Quartic.SourceDetectorContactValuation
import Quartic.SourceContactExceptions
import Quartic.SourceDetectorContactBridge
import Quartic.SourceSoundnessArithmetic

namespace Quartic.Detector

private theorem small_rational_unit {p : ℕ} [Fact p.Prime] (q : ℚ)
    (hq : q ≠ 0) (hnum : q.num.natAbs < p) (hden : q.den < p) :
    padicValRat p q = 0 := by
  have hpPrime : p.Prime := Fact.out
  have hp : 0 < p := hpPrime.pos
  have hnum0 : q.num.natAbs ≠ 0 := by
    exact (Int.natAbs_ne_zero.mpr (Rat.num_ne_zero.mpr hq))
  have hnum_ndvd : ¬ p ∣ q.num.natAbs := by
    intro hd
    have hle := Nat.le_of_dvd (Nat.pos_of_ne_zero hnum0) hd
    omega
  have hden_ndvd : ¬ p ∣ q.den := by
    intro hd
    have hle := Nat.le_of_dvd q.den_pos hd
    omega
  have hnum_int : ¬ (p : ℤ) ∣ q.num := by
    intro hd
    apply hnum_ndvd
    have hd' : (p : ℤ) ∣ (q.num.natAbs : ℤ) := Int.dvd_natAbs.mpr hd
    exact Int.natCast_dvd_natCast.mp hd'
  have hnum_val : padicValRat p (q.num : ℚ) = 0 := by
    rw [padicValRat.of_int]
    exact_mod_cast padicValInt.eq_zero_of_not_dvd hnum_int
  have hden_val : padicValRat p (q.den : ℚ) = 0 :=
    padicValRat_nat_zero_of_not_dvd p q.den hden_ndvd
  rw [← Rat.num_div_den q, padicValRat.div (by exact_mod_cast Rat.num_ne_zero.mpr hq)
      (by exact_mod_cast q.den_ne_zero), hnum_val, hden_val]
  norm_num

/-- Every listed ten-contact root is a p-adic unit above the generic cutoff. -/
theorem tenContactRoot_unit {p : ℕ} [Fact p.Prime]
    (hcut : 76176 < p) (k : Fin 5) (a : Bool) :
    padicValRat p (tenContactRoot k a) = 0 := by
  by_cases hzero : tenContactRoot k a = 0
  · simp [hzero]
  · apply small_rational_unit
    · exact hzero
    · fin_cases k <;> cases a <;>
        norm_num [tenContactRoot, balancedContact] <;> omega
    · fin_cases k <;> cases a <;>
        norm_num [tenContactRoot, balancedContact] <;> omega

private theorem contact_sub_unit_eq_of_t_negative {p : ℕ} [Fact p.Prime]
    {t s : ℚ} (hs : padicValRat p s = 0) (hs0 : s ≠ 0)
    (ht : padicValRat p t < 0) :
    padicValRat p (t - s) = padicValRat p t := by
  have ht0 : t ≠ 0 := by
    intro hz
    simp [hz] at ht
  have hns : padicValRat p t ≠ padicValRat p (-s) := by
    rw [padicValRat.neg, hs]
    exact (ne_of_lt ht)
  have hsum := Quartic.padic_add_ne_zero_of_valuation_ne p hns
  have hval := padicValRat.add_eq_of_lt hsum ht0 (neg_ne_zero.mpr hs0) (by
    rw [padicValRat.neg, hs]
    exact ht)
  have heq : t + (-s) = t - s := by ring
  rw [← heq]
  exact hval

private theorem contact_sub_nonneg_of_t_nonneg {p : ℕ} [Fact p.Prime]
    {t s : ℚ} (hs : padicValRat p s = 0)
    (ht : 0 ≤ padicValRat p t) :
    0 ≤ padicValRat p (t - s) := by
  by_cases hzero : t - s = 0
  · simp [hzero]
  · have hsum := padicValRat.min_le_padicValRat_add (p := p)
      (show t + (-s) ≠ 0 by intro hz; apply hzero; linear_combination hz)
    have hs' : padicValRat p (-s) = 0 := by rw [padicValRat.neg, hs]
    have hmin : 0 ≤ min (padicValRat p t) (padicValRat p (-s)) :=
      le_min ht (by rw [hs'])
    have heq : t + (-s) = t - s := by ring
    rw [heq] at hsum
    exact hmin.trans hsum

/-- Every listed ten-contact root differs from one by a p-adic unit
outside the finite cutoff. -/
theorem tenContactRoot_sub_one_unit {p : ℕ} [Fact p.Prime]
    (hcut : 76176 < p) (k : Fin 5) (a : Bool) :
    padicValRat p (tenContactRoot k a - 1) = 0 := by
  apply small_rational_unit
  · fin_cases k <;> cases a <;>
      norm_num [tenContactRoot, balancedContact]
  · fin_cases k <;> cases a <;>
      norm_num [tenContactRoot, balancedContact] <;> omega
  · fin_cases k <;> cases a <;>
      norm_num [tenContactRoot, balancedContact] <;> omega

/-- The five roots of the normalized contact polynomial are the squares of
the five balanced affine roots shifted by one. -/
private theorem contactPolynomial_balanced_roots (r : ℚ) :
    contactPolynomial r = ∏ k : Fin 5,
      (r - (tenContactRoot k false - 1)^2) := by
  norm_num [contactPolynomial, tenContactRoot, balancedContact,
    Fin.prod_univ_succ] <;> ring

/-- Positive valuation of the contact polynomial forces its argument to be
a local unit at every prime above the generic cutoff. Indeed, a negative
argument valuation makes all five factors have that negative valuation,
while a positive one makes all factors units. -/
theorem contactPolynomial_positive_forces_argument_unit
    {p : ℕ} [Fact p.Prime] (hcut : 76176 < p) (r : ℚ)
    (hpositive : 0 < padicValRat p (contactPolynomial r)) :
    padicValRat p r = 0 := by
  have hroots : ∀ k : Fin 5,
      padicValRat p ((tenContactRoot k false - 1)^2) = 0 := by
    intro k
    rw [padicValRat.pow, tenContactRoot_sub_one_unit hcut k false]
    norm_num
  have hroot0 : ∀ k : Fin 5, (tenContactRoot k false - 1)^2 ≠ 0 := by
    intro k
    fin_cases k <;> norm_num [tenContactRoot, balancedContact]
  have hprod0 : ∀ k : Fin 5, (0 : ℚ) - (tenContactRoot k false - 1)^2 ≠ 0 := by
    intro k hz
    exact hroot0 k (by simpa using hz)
  have hF0 : contactPolynomial r ≠ 0 := by
    intro hz
    rw [hz, padicValRat.zero] at hpositive
    omega
  have hprod : ∀ k : Fin 5, r - (tenContactRoot k false - 1)^2 ≠ 0 := by
    intro k hk
    apply hF0
    rw [contactPolynomial_balanced_roots]
    exact (Finset.prod_eq_zero_iff).2 ⟨k, Finset.mem_univ k, hk⟩
  rw [contactPolynomial_balanced_roots] at hpositive
  have hsum := padicValRat_fin_prod p
    (fun k : Fin 5 => r - (tenContactRoot k false - 1)^2) hprod
  by_contra hr
  rcases lt_or_gt_of_ne hr with hrneg | hrpos
  · have hterms : ∀ k : Fin 5,
        padicValRat p (r - (tenContactRoot k false - 1)^2) = padicValRat p r := by
      intro k
      have hs := hroots k
      exact contact_sub_unit_eq_of_t_negative hs (hroot0 k) hrneg
    rw [hsum] at hpositive
    simp only [hterms] at hpositive
    simp at hpositive
    omega
  · have hterms : ∀ k : Fin 5,
        padicValRat p (r - (tenContactRoot k false - 1)^2) = 0 := by
      intro k
      have hs := hroots k
      have ht0 : r ≠ 0 := by
        intro hz
        simp [hz] at hrpos
      have hneq : padicValRat p (-((tenContactRoot k false - 1)^2)) ≠
          padicValRat p r := by
        rw [padicValRat.neg, hs]
        exact (ne_of_gt hrpos).symm
      have hadd := Quartic.padic_add_ne_zero_of_valuation_ne p hneq
      have hval := padicValRat.add_eq_of_lt hadd
        (neg_ne_zero.mpr (hroot0 k)) ht0 (by
          rw [padicValRat.neg, hs]
          exact hrpos)
      have heq : -((tenContactRoot k false - 1)^2) + r =
          r - (tenContactRoot k false - 1)^2 := by ring
      rw [heq, padicValRat.neg, hs] at hval
      exact hval
    rw [hsum] at hpositive
    simp only [hterms] at hpositive
    simp at hpositive

/-- Above the finite cutoff, positive contact-polynomial valuation also
rules out the zero argument: the constant value at zero is a product of
local units. -/
theorem contactPolynomial_positive_forces_argument_ne_zero
    {p : ℕ} [Fact p.Prime] (hcut : 76176 < p) (r : ℚ)
    (hpositive : 0 < padicValRat p (contactPolynomial r)) : r ≠ 0 := by
  intro hr
  subst r
  have hroots : ∀ k : Fin 5,
      padicValRat p ((tenContactRoot k false - 1)^2) = 0 := by
    intro k
    rw [padicValRat.pow, tenContactRoot_sub_one_unit hcut k false]
    norm_num
  have hroot0 : ∀ k : Fin 5, (tenContactRoot k false - 1)^2 ≠ 0 := by
    intro k
    fin_cases k <;> norm_num [tenContactRoot, balancedContact]
  have hprod : ∀ k : Fin 5,
      (0 : ℚ) - (tenContactRoot k false - 1)^2 ≠ 0 := by
    intro k hk
    exact hroot0 k (by simpa using hk)
  have hsum := padicValRat_fin_prod p
    (fun k : Fin 5 => (0 : ℚ) - (tenContactRoot k false - 1)^2) hprod
  have hterms : ∀ k : Fin 5,
      padicValRat p ((0 : ℚ) - (tenContactRoot k false - 1)^2) = 0 := by
    intro k
    have heq : (0 : ℚ) - (tenContactRoot k false - 1)^2 =
        -((tenContactRoot k false - 1)^2) := by ring
    rw [heq, padicValRat.neg, hroots k]
  rw [contactPolynomial_balanced_roots, hsum] at hpositive
  simp only [hterms] at hpositive
  simp at hpositive

/-- Positive contact-polynomial valuation makes the squared detector
argument a local unit. The constant value at zero is excluded above the
cutoff, so the circuit valuation bridge needs no additional local guards. -/
theorem oldRows_contactPolynomial_positive_forces_q_valuation
    {c : ℚ} {x : Fin 258 → ℚ} (h : OldRows c x) (i : Fin 3)
    (p : ℕ) [Fact p.Prime] (hcut : 76176 < p)
    (hpositive : 0 < padicValRat p
      (contactPolynomial ((contactArgument x i - 1)^2))) :
    padicValRat p (q x i) = -padicValRat p
      (contactPolynomial ((contactArgument x i - 1)^2)) := by
  have harg : contactArgument x i - 1 ≠ 0 := by
    intro hz
    apply contactPolynomial_positive_forces_argument_ne_zero hcut _ hpositive
    simp [hz]
  have hunit := contactPolynomial_positive_forces_argument_unit hcut
    ((contactArgument x i - 1)^2) hpositive
  exact Quartic.sourceDetector_q_valuation_of_oldRows_contact_positive
    h i harg hunit hpositive

/-- A positive valuation of the balanced contact polynomial must come from
one of its ten affine contact factors. This local extraction uses only the
factorization, not the source-specific arithmetic that matches beta-primes to
detector arguments. -/
theorem exists_positive_affine_contact_of_contactPolynomial_positive
    (p : ℕ) [Fact p.Prime] (hcut : 76176 < p)
    (hnot : p ≠ 2029147) (t : ℚ)
    (hleft : ∀ i, t - balancedContact i ≠ 0)
    (hright : ∀ i, t - (2 - balancedContact i) ≠ 0)
    (hpositive : 0 < padicValRat p (contactPolynomial ((t-1)^2)))
    (hodd : Odd (padicValRat p (contactPolynomial ((t-1)^2)))) :
    ∃ k : Fin 5, ∃ a : Bool,
      0 < padicValRat p (t - tenContactRoot k a) ∧
      Odd (padicValRat p (t - tenContactRoot k a)) := by
  have hsum := contactPolynomial_valuation_factorization p t hleft hright
  have hpair : ∃ k : Fin 5,
      0 < padicValRat p (t-balancedContact k) +
        padicValRat p (t-(2-balancedContact k)) := by
    by_contra hnone
    have hnonpos : ∀ k : Fin 5,
        padicValRat p (t-balancedContact k) +
          padicValRat p (t-(2-balancedContact k)) ≤ 0 := by
      intro k
      by_contra hn
      apply hnone
      exact ⟨k, by omega⟩
    have hle : (∑ k : Fin 5,
        (padicValRat p (t-balancedContact k) +
          padicValRat p (t-(2-balancedContact k)))) ≤ 0 := by
      calc
        _ ≤ ∑ _k : Fin 5, (0 : ℤ) := Finset.sum_le_sum (by
          intro k hk
          exact hnonpos k)
        _ = 0 := by simp
    rw [← hsum] at hle
    omega
  obtain ⟨k, hk⟩ := hpair
  have hleftPos : 0 < padicValRat p (t-balancedContact k) ∨
      0 < padicValRat p (t-(2-balancedContact k)) := by omega
  rcases hleftPos with hval | hval
  · let ν := padicValRat p (t-balancedContact k)
    have hroot : padicValRat p (t - tenContactRoot k false) = ν := by
      simp [tenContactRoot, ν]
    have horders := tenContact_order_sum_of_near_root hcut hnot t k false ν
      (by omega) hroot
    have hpoly : padicValRat p (contactPolynomial ((t-1)^2)) = ν := by
      rw [contactPolynomial_valuation_factorization p t hleft hright]
      calc
        (∑ i : Fin 5,
          (padicValRat p (t-balancedContact i) +
            padicValRat p (t-(2-balancedContact i)))) =
            ∑ i : Fin 5, (if i = k then ν else 0) := by
              apply Finset.sum_congr rfl
              intro i hi
              simpa [ν] using horders i
        _ = ν := by simp
    refine ⟨k, false, ?_, ?_⟩
    · rw [hroot]
      exact hval
    · rw [hroot, ← hpoly]
      exact hodd
  · let ν := padicValRat p (t-(2-balancedContact k))
    have hroot : padicValRat p (t - tenContactRoot k true) = ν := by
      simp [tenContactRoot, ν]
    have horders := tenContact_order_sum_of_near_root hcut hnot t k true ν
      (by omega) hroot
    have hpoly : padicValRat p (contactPolynomial ((t-1)^2)) = ν := by
      rw [contactPolynomial_valuation_factorization p t hleft hright]
      calc
        (∑ i : Fin 5,
          (padicValRat p (t-balancedContact i) +
            padicValRat p (t-(2-balancedContact i)))) =
            ∑ i : Fin 5, (if i = k then ν else 0) := by
              apply Finset.sum_congr rfl
              intro i hi
              simpa [ν] using horders i
        _ = ν := by simp
    refine ⟨k, true, ?_, ?_⟩
    · rw [hroot]
      exact hval
    · rw [hroot, ← hpoly]
      exact hodd

/-- Positive odd valuation of the contact product gives a positive odd
valuation at one affine root even at the exceptional prime where roots can
collide. The proof uses integrality of all ten roots instead of root
separation. -/
theorem exists_positive_affine_contact_without_separation
    (p : ℕ) [Fact p.Prime] (hcut : 76176 < p) (t : ℚ)
    (hleft : ∀ i, t - balancedContact i ≠ 0)
    (hright : ∀ i, t - (2 - balancedContact i) ≠ 0)
    (hpositive : 0 < padicValRat p (contactPolynomial ((t-1)^2)))
    (hodd : Odd (padicValRat p (contactPolynomial ((t-1)^2)))) :
    ∃ k : Fin 5, ∃ a : Bool,
      0 < padicValRat p (t - tenContactRoot k a) ∧
      Odd (padicValRat p (t - tenContactRoot k a)) := by
  have hsum := contactPolynomial_valuation_factorization p t hleft hright
  have ht_nonneg : 0 ≤ padicValRat p t := by
    by_contra hn
    have htneg : padicValRat p t < 0 := by omega
    have hleftEq : ∀ i : Fin 5,
        padicValRat p (t - balancedContact i) = padicValRat p t := by
      intro i
      by_cases hz : tenContactRoot i false = 0
      · have hb : balancedContact i = 0 := by simpa [tenContactRoot] using hz
        simpa [hb]
      · simpa [tenContactRoot] using contact_sub_unit_eq_of_t_negative
          (tenContactRoot_unit hcut i false) hz htneg
    have hrightEq : ∀ i : Fin 5,
        padicValRat p (t - (2 - balancedContact i)) = padicValRat p t := by
      intro i
      have hz : tenContactRoot i true ≠ 0 := by
        fin_cases i <;> norm_num [tenContactRoot, balancedContact]
      simpa [tenContactRoot] using contact_sub_unit_eq_of_t_negative
        (tenContactRoot_unit hcut i true) hz htneg
    rw [hsum] at hpositive
    simp only [hleftEq, hrightEq] at hpositive
    simp at hpositive
    omega
  have hleftNonneg : ∀ i : Fin 5,
      0 ≤ padicValRat p (t - balancedContact i) := by
    intro i
    have h := contact_sub_nonneg_of_t_nonneg (tenContactRoot_unit hcut i false) ht_nonneg
    simpa [tenContactRoot] using h
  have hrightNonneg : ∀ i : Fin 5,
      0 ≤ padicValRat p (t - (2 - balancedContact i)) := by
    intro i
    have h := contact_sub_nonneg_of_t_nonneg (tenContactRoot_unit hcut i true) ht_nonneg
    simpa [tenContactRoot] using h
  by_contra hnone
  have hleftEven : ∀ i : Fin 5, Even (padicValRat p (t - balancedContact i)) := by
    intro i
    rcases (Int.even_or_odd (padicValRat p (t - balancedContact i))) with he | ho
    · exact he
    · have hp : 0 < padicValRat p (t - balancedContact i) := by
        have hnonneg := hleftNonneg i
        rcases ho with ⟨n, hn⟩
        omega
      exact False.elim (hnone ⟨i, false, hp, by simpa [tenContactRoot] using ho⟩)
  have hrightEven : ∀ i : Fin 5, Even (padicValRat p (t - (2 - balancedContact i))) := by
    intro i
    rcases (Int.even_or_odd (padicValRat p (t - (2 - balancedContact i)))) with he | ho
    · exact he
    · have hp : 0 < padicValRat p (t - (2 - balancedContact i)) := by
        have hnonneg := hrightNonneg i
        rcases ho with ⟨n, hn⟩
        omega
      exact False.elim (hnone ⟨i, true, hp, by simpa [tenContactRoot] using ho⟩)
  have hsumEven : Even (∑ i : Fin 5,
      (padicValRat p (t - balancedContact i) +
        padicValRat p (t - (2 - balancedContact i)))) := by
    apply Finset.even_sum
    intro i hi
    exact Even.add (hleftEven i) (hrightEven i)
  rw [hsum] at hodd
  rcases hodd with ⟨n, hn⟩
  rcases hsumEven with ⟨m, hm⟩
  omega

/-- Old rows automatically exclude all ten affine contact roots, since
 their exact detector circuit has a nonzero contact polynomial. Thus the
 preceding extraction applies directly to a detector argument of a witness. -/
theorem exists_positive_affine_contact_of_oldRows
    {c : ℚ} {x : Fin 258 → ℚ} (h : OldRows c x) (i : Fin 3)
    (p : ℕ) [Fact p.Prime] (hcut : 76176 < p)
    (hpositive : 0 < padicValRat p
      (contactPolynomial ((contactArgument x i - 1)^2)))
    (hodd : Odd (padicValRat p
      (contactPolynomial ((contactArgument x i - 1)^2)))) :
    ∃ k : Fin 5, ∃ a : Bool,
      0 < padicValRat p (contactArgument x i - tenContactRoot k a) ∧
      Odd (padicValRat p (contactArgument x i - tenContactRoot k a)) := by
  let t := contactArgument x i
  have hF : contactPolynomial ((t-1)^2) ≠ 0 := by
    simpa [t] using (contactCircuit_of_oldRows h i).1
  have hprod : ∏ k : Fin 5,
      ((t-balancedContact k) * (t-(2-balancedContact k))) ≠ 0 := by
    rw [← contactPolynomial_factorization t]
    exact hF
  have hfactor := (Finset.prod_ne_zero_iff).mp hprod
  have hleft : ∀ k : Fin 5, t-balancedContact k ≠ 0 := by
    intro k
    have hm := hfactor k (Finset.mem_univ k)
    exact (mul_ne_zero_iff.mp hm).1
  have hright : ∀ k : Fin 5, t-(2-balancedContact k) ≠ 0 := by
    intro k
    have hm := hfactor k (Finset.mem_univ k)
    exact (mul_ne_zero_iff.mp hm).2
  have hextract := exists_positive_affine_contact_without_separation
    p hcut t hleft hright (by simpa [t] using hpositive)
    (by simpa [t] using hodd)
  simpa [t] using hextract

/-- A positive affine contact at a listed root forces the detector argument
away from one and makes its square parameter a local unit. -/
theorem affine_contact_supplies_local_guards {p : ℕ} [Fact p.Prime]
    (hcut : 76176 < p) (t : ℚ)
    (k : Fin 5) (a : Bool)
    (hcontact : 0 < padicValRat p (t - tenContactRoot k a)) :
    t - 1 ≠ 0 ∧ padicValRat p ((t - 1)^2) = 0 := by
  have hroot := tenContactRoot_sub_one_unit hcut k a
  have hcontact0 : t - tenContactRoot k a ≠ 0 := by
    intro hz
    simp [hz] at hcontact
  have hroot0 : tenContactRoot k a - 1 ≠ 0 := by
    fin_cases k <;> cases a <;>
      norm_num [tenContactRoot, balancedContact]
  have hneVal : padicValRat p (t - tenContactRoot k a) ≠
      padicValRat p (tenContactRoot k a - 1) := by
    rw [hroot]
    exact (ne_of_gt hcontact)
  have hsumNe : t - 1 ≠ 0 := by
    have hne := Quartic.padic_add_ne_zero_of_valuation_ne p hneVal
    intro hz
    apply hne
    have heq : t - tenContactRoot k a + (tenContactRoot k a - 1) = t - 1 := by ring
    rw [heq, hz]
  have hrootContactNe : (tenContactRoot k a - 1) +
      (t - tenContactRoot k a) ≠ 0 := by
    intro hz
    apply hsumNe
    calc
      t - 1 = (t - tenContactRoot k a) + (tenContactRoot k a - 1) := by ring
      _ = 0 := by linarith [hz]
  have hsumval : padicValRat p ((tenContactRoot k a - 1) +
      (t - tenContactRoot k a)) = 0 := by
    have hval := padicValRat.add_eq_of_lt hrootContactNe hroot0 hcontact0 (by
      rw [hroot]
      exact hcontact)
    rw [hroot] at hval
    exact hval
  have hsq : padicValRat p ((t - 1)^2) =
      2 * padicValRat p (t - 1) := by simp [padicValRat.pow]
  refine ⟨hsumNe, ?_⟩
  rw [hsq]
  have hvalT : padicValRat p (t - 1) = 0 := by
    have heq : (tenContactRoot k a - 1) +
        (t - tenContactRoot k a) = t - 1 := by ring
    rw [← heq]
    exact hsumval
  rw [hvalT]
  norm_num

/-- If `vₚ(t)>0` while `s` is a local unit, then `t-s` is a local unit. -/
private theorem contact_sub_unit_zero_of_t_positive {p : ℕ} [Fact p.Prime]
    {t s : ℚ} (hs : padicValRat p s = 0) (hs0 : s ≠ 0)
    (ht : 0 < padicValRat p t) :
    t - s ≠ 0 ∧ padicValRat p (t - s) = 0 := by
  have ht0 : t ≠ 0 := by
    intro hz
    simp [hz] at ht
  have hneq : padicValRat p (-s) ≠ padicValRat p t := by
    rw [padicValRat.neg, hs]
    exact (ne_of_gt ht).symm
  have hsum := Quartic.padic_add_ne_zero_of_valuation_ne p hneq
  have hval := padicValRat.add_eq_of_lt hsum (neg_ne_zero.mpr hs0) ht0 (by
    rw [padicValRat.neg, hs]
    exact ht)
  rw [padicValRat.neg, hs] at hval
  have heq : (-s) + t = t - s := by ring
  refine ⟨?_, ?_⟩
  · intro hz
    apply hsum
    rw [heq, hz]
  · rw [← heq]
    exact hval

/-- Negative odd valuation of a detector coordinate forces its squared
parameter to be a local unit. Consequently the circuit yields a positive odd
contact-polynomial valuation without assuming a local-unit guard separately. -/
theorem oldRows_q_negative_odd_forces_contactPolynomial_positive_odd
    {c : ℚ} {x : Fin 258 → ℚ} (h : OldRows c x) (i : Fin 3)
    (p : ℕ) [Fact p.Prime] (hcut : 76176 < p)
    (ν : ℤ) (hν : Odd ν) (hνpos : 0 < ν)
    (hq : padicValRat p (q x i) = -ν) :
    padicValRat p ((contactArgument x i - 1)^2) = 0 ∧
    0 < padicValRat p
      (contactPolynomial ((contactArgument x i - 1)^2)) ∧
    Odd (padicValRat p
      (contactPolynomial ((contactArgument x i - 1)^2))) := by
  let t := contactArgument x i
  let d := t - 1
  let r := d^2
  have hcircuit := contactCircuit_of_oldRows h i
  change contactPolynomial r ≠ 0 ∧ (1 + q x i) * contactPolynomial r = r^5 at hcircuit
  rcases hcircuit with ⟨hF, heq⟩
  have hqneg : padicValRat p (q x i) < 0 := by rw [hq]; omega
  have hvalF := Quartic.sourceDetector_contactPolynomial_valuation_of_q_negative
    p hqneg hF heq
  have hformula : padicValRat p (contactPolynomial r) =
      10 * padicValRat p d + ν := by
    have hpow : padicValRat p (d^2) = 2 * padicValRat p d := by
      simp [padicValRat.pow]
    rw [hpow, hq] at hvalF
    omega
  have hprod := contactPolynomial_factorization t
  have hprodNe : (∏ j : Fin 5,
      ((t-balancedContact j) * (t-(2-balancedContact j)))) ≠ 0 := by
    rw [← hprod]
    simpa [r, d] using hF
  have hfactor := (Finset.prod_ne_zero_iff).mp hprodNe
  have hleft : ∀ j : Fin 5, t - balancedContact j ≠ 0 := by
    intro j
    have hm := hfactor j (Finset.mem_univ j)
    exact (mul_ne_zero_iff.mp hm).1
  have hright : ∀ j : Fin 5, t - (2-balancedContact j) ≠ 0 := by
    intro j
    have hm := hfactor j (Finset.mem_univ j)
    exact (mul_ne_zero_iff.mp hm).2
  have hfac := contactPolynomial_valuation_factorization p t hleft hright
  have hdval : padicValRat p d = 0 := by
    by_contra hdne
    rcases lt_or_gt_of_ne hdne with hdneg | hdpos
    · have htval : padicValRat p t = padicValRat p d := by
        have hunit : padicValRat p (-1 : ℚ) = 0 := by norm_num
        have htmp := contact_sub_unit_eq_of_t_negative hunit (by norm_num : (-1:ℚ) ≠ 0) hdneg
        simpa [d, t] using htmp
      have hterms : ∀ j : Fin 5,
          padicValRat p (t-balancedContact j) = padicValRat p d ∧
          padicValRat p (t-(2-balancedContact j)) = padicValRat p d := by
        intro j
        constructor
        · by_cases hj : j = 0
          · subst j
            simpa [balancedContact] using htval
          · have htmp := contact_sub_unit_eq_of_t_negative (t := t)
              (tenContactRoot_unit hcut j false)
              (by
                fin_cases j
                · norm_num at hj
                · norm_num [tenContactRoot, balancedContact]
                · norm_num [tenContactRoot, balancedContact]
                · norm_num [tenContactRoot, balancedContact]
                · norm_num [tenContactRoot, balancedContact])
              (by rw [htval]; exact hdneg)
            simpa [tenContactRoot, htval] using htmp
        · have htmp := contact_sub_unit_eq_of_t_negative (t := t)
            (tenContactRoot_unit hcut j true)
            (by
              fin_cases j <;> norm_num [tenContactRoot, balancedContact])
            (by rw [htval]; exact hdneg)
          simpa [tenContactRoot, htval] using htmp
      rw [hfac] at hformula
      have hsum : (∑ j : Fin 5,
          (padicValRat p (t-balancedContact j) +
            padicValRat p (t-(2-balancedContact j)))) =
          10 * padicValRat p d := by
        simp only [fun j => (hterms j).1, fun j => (hterms j).2]
        simp
        ring
      rw [hsum] at hformula
      omega
    · have hterms : ∀ j : Fin 5,
          padicValRat p (t-balancedContact j) = 0 ∧
          padicValRat p (t-(2-balancedContact j)) = 0 := by
        intro j
        have hleftVal := contact_sub_unit_zero_of_t_positive
          (tenContactRoot_sub_one_unit hcut j false)
          (by fin_cases j <;> norm_num [tenContactRoot, balancedContact]) hdpos
        have hrightVal := contact_sub_unit_zero_of_t_positive
          (tenContactRoot_sub_one_unit hcut j true)
          (by fin_cases j <;> norm_num [tenContactRoot, balancedContact]) hdpos
        constructor
        · simpa [d, tenContactRoot] using hleftVal.2
        · simpa [d, tenContactRoot] using hrightVal.2
      rw [hfac] at hformula
      have hsum : (∑ j : Fin 5,
          (padicValRat p (t-balancedContact j) +
            padicValRat p (t-(2-balancedContact j)))) = 0 := by
        simp [fun j => (hterms j).1, fun j => (hterms j).2]
      rw [hsum] at hformula
      omega
  have hunit : padicValRat p r = 0 := by
    dsimp [r]
    simp [padicValRat.pow, hdval]
  refine ⟨?_, ?_, ?_⟩
  · simpa [r, d, t] using hunit
  · rw [hformula, hdval]
    omega
  · rw [hformula, hdval]
    simpa using hν

/-- Feed the exceptional-prime-safe polynomial extraction directly into the
source divisibility bridge. Unlike the single-contact route, this composition
retains the full odd valuation of the contact polynomial and does not assume
p ≠ 2029147. -/
theorem sourceContactPrime_divisibilities_of_oldRows_contactPolynomial
    {c : ℚ} {x : Fin 258 → ℚ} (h : OldRows c x) (i : Fin 3)
    (p : ℕ) [Fact p.Prime]
    (hrad : p ∈ (sourceContactOddRadical (sourceBeta (x 0))).primeFactors)
    (hcut : 76176 < p)
    (hpositive : 0 < padicValRat p
      (contactPolynomial ((contactArgument x i - 1)^2)))
    (hodd : Odd (padicValRat p
      (contactPolynomial ((contactArgument x i - 1)^2)))) :
    (p : ℤ) ∣ ((sourceGapIndex h 0 : ℚ) - (51*x 0^2+2504)).num ∧
      (p : ℤ)^3 ∣ sourceLucasDelta
        (sourceGapIndex h 1) (sourceGapIndex h 2) (sourceGapIndex h 3) := by
  obtain ⟨k, a, hcontact, hcontactOdd⟩ :=
    exists_positive_affine_contact_of_oldRows h i p hcut hpositive hodd
  obtain ⟨harg, hunit⟩ := affine_contact_supplies_local_guards hcut
    (contactArgument x i) k a hcontact
  exact Quartic.sourceContactPrime_divisibilities_of_detector_contact h i p
    hrad harg hunit hpositive hodd

theorem sourceContactPrime_divisibilities_of_oldRows_q_negative_odd
    {c : ℚ} {x : Fin 258 → ℚ} (h : OldRows c x) (i : Fin 3)
    (p : ℕ) [Fact p.Prime]
    (hrad : p ∈ (sourceContactOddRadical (sourceBeta (x 0))).primeFactors)
    (hcut : 76176 < p) (ν : ℤ) (hν : Odd ν) (hνpos : 0 < ν)
    (hq : padicValRat p (q x i) = -ν) :
    (p : ℤ) ∣ ((sourceGapIndex h 0 : ℚ) - (51*x 0^2+2504)).num ∧
      (p : ℤ)^3 ∣ sourceLucasDelta
        (sourceGapIndex h 1) (sourceGapIndex h 2) (sourceGapIndex h 3) := by
  obtain ⟨_hunit, hpositive, hodd⟩ :=
    oldRows_q_negative_odd_forces_contactPolynomial_positive_odd
      h i p hcut ν hν hνpos hq
  exact sourceContactPrime_divisibilities_of_oldRows_contactPolynomial
    h i p hrad hcut hpositive hodd

theorem oldRows_contactPolynomial_valuation_of_affine_contact
    {c : ℚ} {x : Fin 258 → ℚ} (h : OldRows c x) (i : Fin 3)
    (p : ℕ) [Fact p.Prime] (hcut : 76176 < p) (hnot : p ≠ 2029147)
    (k : Fin 5) (a : Bool)
    (hcontact : 0 < padicValRat p (contactArgument x i - tenContactRoot k a)) :
    padicValRat p (contactPolynomial ((contactArgument x i - 1)^2)) =
      padicValRat p (contactArgument x i - tenContactRoot k a) := by
  let t := contactArgument x i
  let ν := padicValRat p (t - tenContactRoot k a)
  have hroot : padicValRat p (t - tenContactRoot k a) = ν := rfl
  have horders := tenContact_order_sum_of_near_root hcut hnot t k a ν
    hcontact hroot
  have hF : contactPolynomial ((t-1)^2) ≠ 0 := by
    simpa [t] using (contactCircuit_of_oldRows h i).1
  have hprod : ∏ j : Fin 5,
      ((t-balancedContact j) * (t-(2-balancedContact j))) ≠ 0 := by
    rw [← contactPolynomial_factorization t]
    exact hF
  have hfactors := (Finset.prod_ne_zero_iff).mp hprod
  have hleft : ∀ j : Fin 5, t-balancedContact j ≠ 0 := by
    intro j
    exact (mul_ne_zero_iff.mp (hfactors j (Finset.mem_univ j))).1
  have hright : ∀ j : Fin 5, t-(2-balancedContact j) ≠ 0 := by
    intro j
    exact (mul_ne_zero_iff.mp (hfactors j (Finset.mem_univ j))).2
  have hpoly : padicValRat p (contactPolynomial ((t-1)^2)) = ν := by
    rw [contactPolynomial_valuation_factorization p t hleft hright]
    calc
      (∑ j : Fin 5,
          (padicValRat p (t-balancedContact j) +
            padicValRat p (t-(2-balancedContact j)))) =
          ∑ j : Fin 5, (if j = k then ν else 0) := by
            apply Finset.sum_congr rfl
            intro j hj
            exact horders j
      _ = ν := by simp
  exact hpoly

/-- A detector contact gives both congruences without any membership
assumption on the separate scalar radical at `sourceBeta`. -/
theorem oldRows_divisibilities_of_affine_detector_contact
    {c : ℚ} {x : Fin 258 → ℚ} (h : OldRows c x) (i : Fin 3)
    (p : ℕ) [Fact p.Prime] (hcut : 76176 < p) (hnot : p ≠ 2029147)
    (k : Fin 5) (a : Bool)
    (hcontact : 0 < padicValRat p (contactArgument x i - tenContactRoot k a))
    (hodd : Odd (padicValRat p (contactArgument x i - tenContactRoot k a))) :
    (p : ℤ) ∣ ((sourceGapIndex h 0 : ℚ) - (51*x 0^2+2504)).num ∧
      (p : ℤ)^3 ∣ sourceLucasDelta
        (sourceGapIndex h 1) (sourceGapIndex h 2) (sourceGapIndex h 3) := by
  have hv := oldRows_contactPolynomial_valuation_of_affine_contact h i p hcut hnot k a hcontact
  have hpos : 0 < padicValRat p (contactPolynomial ((contactArgument x i - 1)^2)) := by
    rwa [hv]
  have hq := oldRows_contactPolynomial_positive_forces_q_valuation h i p hcut hpos
  rw [hv] at hq
  exact sourceContactPrime_dvd_of_oldRows h i p _ (Or.inl hcut) hodd hcontact hq

theorem sourceContactPrime_divisibilities_of_affine_detector_contact
    {c : ℚ} {x : Fin 258 → ℚ} (h : OldRows c x) (i : Fin 3)
    (p : ℕ) [Fact p.Prime]
    (_hrad : p ∈ (sourceContactOddRadical (sourceBeta (x 0))).primeFactors)
    (hcut : 76176 < p) (hnot : p ≠ 2029147) (k : Fin 5) (a : Bool)
    (hcontact : 0 < padicValRat p (contactArgument x i - tenContactRoot k a))
    (hodd : Odd (padicValRat p (contactArgument x i - tenContactRoot k a)))
    (_harg : contactArgument x i - 1 ≠ 0)
    (_hunit : padicValRat p ((contactArgument x i - 1)^2) = 0) :
    (p : ℤ) ∣ ((sourceGapIndex h 0 : ℚ) - (51*x 0^2+2504)).num ∧
      (p : ℤ)^3 ∣ sourceLucasDelta
        (sourceGapIndex h 1) (sourceGapIndex h 2) (sourceGapIndex h 3) :=
  oldRows_divisibilities_of_affine_detector_contact h i p hcut hnot k a hcontact hodd

/-- The affine-contact divisibility bridge with its local-unit and
nonzero-argument guards discharged internally. -/
theorem sourceContactPrime_divisibilities_of_affine_detector_contact_autoGuards
    {c : ℚ} {x : Fin 258 → ℚ} (h : OldRows c x) (i : Fin 3)
    (p : ℕ) [Fact p.Prime]
    (hrad : p ∈ (sourceContactOddRadical (sourceBeta (x 0))).primeFactors)
    (hcut : 76176 < p) (hnot : p ≠ 2029147)
    (k : Fin 5) (a : Bool)
    (hcontact : 0 < padicValRat p
      (contactArgument x i - tenContactRoot k a))
    (hodd : Odd (padicValRat p
      (contactArgument x i - tenContactRoot k a))) :
    (p : ℤ) ∣ ((sourceGapIndex h 0 : ℚ) - (51*x 0^2+2504)).num ∧
      (p : ℤ)^3 ∣ sourceLucasDelta
        (sourceGapIndex h 1) (sourceGapIndex h 2) (sourceGapIndex h 3) := by
  obtain ⟨harg, hunit⟩ := affine_contact_supplies_local_guards hcut
    (contactArgument x i) k a hcontact
  exact sourceContactPrime_divisibilities_of_affine_detector_contact h i p
    hrad hcut hnot k a hcontact hodd harg hunit

/-- Assemble the source radical divisibilities from direct affine-contact
matching data, discharging the detector local-unit guards along the way. -/
theorem sourceContactOddRadical_oldRows_divisibilities_of_affine_contacts
    {c : ℚ} {x : Fin 258 → ℚ} (h : OldRows c x)
    (hcontact : ∀ p ∈ (sourceContactOddRadical (sourceBeta (x 0))).primeFactors,
      p ≠ 2029147 ∧ ∃ i : Fin 3, ∃ k : Fin 5, ∃ a : Bool,
        0 < padicValRat p
          (contactArgument x i - tenContactRoot k a) ∧
        Odd (padicValRat p (contactArgument x i - tenContactRoot k a))) :
    (sourceContactOddRadical (sourceBeta (x 0)) : ℤ) ∣
        ((sourceGapIndex h 0 : ℚ) - sourceBeta (x 0)).num ∧
      (sourceContactOddRadical (sourceBeta (x 0)) : ℤ)^3 ∣
        sourceLucasDelta (sourceGapIndex h 1) (sourceGapIndex h 2) (sourceGapIndex h 3) := by
  let β := sourceBeta (x 0)
  let R := sourceContactOddRadical β
  have hnum : ∀ p ∈ R.primeFactors,
      (p : ℤ) ∣ ((sourceGapIndex h 0 : ℚ) - β).num := by
    intro p hp
    obtain ⟨hnot, i, k, a, hpositive, hodd⟩ := hcontact p (by simpa [R, β] using hp)
    letI : Fact p.Prime := ⟨Nat.prime_of_mem_primeFactors hp⟩
    have hcut : 76176 < p := sourceContactOddRadical_prime_gt_cutoff β (by simpa [R] using hp)
    exact (sourceContactPrime_divisibilities_of_affine_detector_contact_autoGuards
      h i p (by simpa [R, β] using hp) hcut hnot k a hpositive hodd).1
  have hdelta : ∀ p ∈ R.primeFactors,
      (p : ℤ)^3 ∣ sourceLucasDelta
        (sourceGapIndex h 1) (sourceGapIndex h 2) (sourceGapIndex h 3) := by
    intro p hp
    obtain ⟨hnot, i, k, a, hpositive, hodd⟩ := hcontact p (by simpa [R, β] using hp)
    letI : Fact p.Prime := ⟨Nat.prime_of_mem_primeFactors hp⟩
    have hcut : 76176 < p := sourceContactOddRadical_prime_gt_cutoff β (by simpa [R] using hp)
    exact (sourceContactPrime_divisibilities_of_affine_detector_contact_autoGuards
      h i p (by simpa [R, β] using hp) hcut hnot k a hpositive hodd).2
  constructor
  · have hnum1 : ∀ p ∈ R.primeFactors,
        (p : ℤ)^1 ∣ ((sourceGapIndex h 0 : ℚ) - β).num := by
      intro p hp
      simpa only [pow_one] using hnum p hp
    have hd := sourceContactOddRadical_pow_dvd β 1
      (((sourceGapIndex h 0 : ℚ) - β).num) hnum1
    simpa [R, pow_one] using hd
  · simpa [R] using sourceContactOddRadical_pow_dvd β 3
      (sourceLucasDelta (sourceGapIndex h 1) (sourceGapIndex h 2) (sourceGapIndex h 3)) hdelta

end Quartic.Detector
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
