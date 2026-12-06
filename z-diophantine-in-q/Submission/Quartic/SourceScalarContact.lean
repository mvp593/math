/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import Quartic.SourceSoundnessArithmetic
import Quartic.Prime149

namespace Quartic

/-- A lower bound of three on the normalized p-adic valuation of a positive
natural scalar yields the prime-cube divisibility used by the fixed-data
soundness argument. -/
theorem sourcePrime_cube_dvd_of_padicVal_ge {p c : ℕ} (hp : p.Prime)
    (hc : 0 < c) (hval : 3 ≤ padicValRat p (c : ℚ)) : p^3 ∣ c := by
  letI : Fact p.Prime := ⟨hp⟩
  rw [padicValRat.of_nat] at hval
  have hval' : 3 ≤ multiplicity p c := by omega
  exact (multiplicity_dvd_iff_le (by omega)).mpr hval'

/-- Dividing by a nonzero integer cannot increase the p-adic valuation
of a rational numerator: this is the final valuation step in the source
scalar estimate, where the logarithm ratio is `(a - 1) / h`. -/
theorem sourcePAdicVal_ge_of_div_int {p : ℕ} (hp : p.Prime) (h : ℤ)
    (hh : h ≠ 0) (a : ℚ) (m : ℤ)
    (hval : m ≤ padicValRat p ((a - 1) / (h : ℚ))) :
    m ≤ padicValRat p (a - 1) := by
  letI : Fact p.Prime := ⟨hp⟩
  by_cases ha : a - 1 = 0
  · simpa [ha] using hval
  have hq : (h : ℚ) ≠ 0 := by exact_mod_cast hh
  have hden : 0 ≤ padicValRat p (h : ℚ) := by
    rw [padicValRat.of_int_multiplicity, ← Int.multiplicity_natAbs]
    exact_mod_cast (Nat.zero_le (multiplicity p h.natAbs))
  have hratio : m ≤ padicValRat p (a - 1) - padicValRat p (h : ℚ) := by
    rw [padicValRat.div ha hq] at hval
    exact hval
  omega

/-- The shifted quadratic coordinate lies strictly above every finite
contact exceptional value used by the contact-height estimate. -/
theorem sourceBeta_gt_2401 (X : ℚ) : (2401 : ℚ) < sourceBeta X := by
  unfold sourceBeta
  have hx := sq_nonneg X
  nlinarith

theorem sourceBeta_ne_contact_exceptions (X : ℚ) :
    sourceBeta X ≠ 0 ∧ sourceBeta X ≠ 1 ∧ sourceBeta X ≠ 2401 ∧
      sourceBeta X ≠ -(343 : ℚ) / 32 := by
  have h := sourceBeta_gt_2401 X
  constructor
  · linarith
  constructor
  · linarith
  constructor
  · linarith
  · linarith

/-- The exponent of a rational integer prime factor is exactly its normalized
rational p-adic valuation. -/
theorem source_integer_factorization_eq_padicVal {p : ℕ} (hp : p.Prime)
    (z : ℤ) :
    padicValRat p (z : ℚ) = (z.natAbs.factorization p : ℤ) := by
  letI : Fact p.Prime := ⟨hp⟩
  rw [padicValRat.of_int_multiplicity, ← Int.multiplicity_natAbs,
    ← Nat.factorization_def z.natAbs hp]

/-- The valuation form of the manuscript's scalar estimate also yields
integer divisibility when the scalar is represented with a sign. -/
theorem sourcePrime_cube_dvd_int_of_padicVal_ge {p : ℕ} (hp : p.Prime)
    (z : ℤ) (hz : z ≠ 0)
    (hval : 3 ≤ padicValRat p (z : ℚ)) : (p : ℤ)^3 ∣ z := by
  have hvalAbs : 3 ≤ padicValRat p (z.natAbs : ℚ) := by
    have hzval := source_integer_factorization_eq_padicVal hp z
    have hAbsVal : padicValRat p (z.natAbs : ℚ) =
        (z.natAbs.factorization p : ℤ) := by
      letI : Fact p.Prime := ⟨hp⟩
      rw [padicValRat.of_nat, Nat.factorization_def z.natAbs hp]
    rw [hzval] at hval
    rw [hAbsVal]
    exact hval
  have hc : 0 < z.natAbs := Int.natAbs_pos.mpr hz
  have hd := sourcePrime_cube_dvd_of_padicVal_ge hp hc hvalAbs
  have hd' : ((p : ℤ)^3) ∣ (z.natAbs : ℤ) := by exact_mod_cast hd
  exact Int.dvd_natAbs.mp hd'

private lemma padicVal_nat_eq_zero_of_lt {p n : ℕ} (hn : 0 < n) (hlt : n < p) :
    padicValRat p (n : ℚ) = 0 := by
  rw [padicValRat.of_nat, multiplicity_eq_zero_of_not_dvd
    (fun hd => (not_le_of_gt hlt) (Nat.le_of_dvd hn hd))]
  rfl

/-- The rational values represented by the four finite integer contact
numerators. -/
def sourceContactRationalValue (q : ℚ) : Fin 5 → ℚ :=
  ![0, q, q - 1, q - 2401, 32 * q + 343]

/-- The exact p-adic valuation of each finite rational contact is its integer
numerator exponent minus the denominator exponent. -/
theorem sourceContact_factor_padicVal_eq {q : ℚ} {p : ℕ} [Fact p.Prime]
    (i : Fin 5) (hi : i ≠ 0)
    (hfactor : sourceContactIntegerFactors q i ≠ 0) :
    padicValRat p (sourceContactRationalValue q i) =
      (sourceContactIntegerFactors q i).factorization p -
        padicValRat p (q.den : ℚ) := by
  fin_cases i
  · exact (hi rfl).elim
  · change padicValRat p q = _
    have hn : q.num ≠ 0 := by
      intro hz
      apply hfactor
      simp [sourceContactIntegerFactors, hz]
    have hq : q = (q.num : ℚ) / q.den := (Rat.num_div_den q).symm
    conv_lhs => rw [hq]
    rw [padicValRat.div (by exact_mod_cast hn) (by exact_mod_cast q.den_ne_zero)]
    rw [source_integer_factorization_eq_padicVal Fact.out q.num]
    norm_num [sourceContactIntegerFactors, padicValRat.of_nat]
  · change padicValRat p (q - 1) = _
    have hn : q.num - (q.den : ℤ) ≠ 0 := by
      intro hz
      apply hfactor
      simp [sourceContactIntegerFactors, hz]
    have hq : q - 1 =
        ((q.num - (q.den : ℤ) : ℤ) : ℚ) / q.den := by
      conv_lhs => rw [← Rat.num_div_den q]
      push_cast
      field_simp
    conv_lhs => rw [hq]
    rw [padicValRat.div (by exact_mod_cast hn) (by exact_mod_cast q.den_ne_zero)]
    rw [source_integer_factorization_eq_padicVal Fact.out
      (q.num - (q.den : ℤ))]
    norm_num [sourceContactIntegerFactors, padicValRat.of_nat]
  · change padicValRat p (q - 2401) = _
    have hn : q.num - 2401 * (q.den : ℤ) ≠ 0 := by
      intro hz
      apply hfactor
      simp [sourceContactIntegerFactors, hz]
    have hq : q - 2401 =
        ((q.num - 2401 * (q.den : ℤ) : ℤ) : ℚ) / q.den := by
      conv_lhs => rw [← Rat.num_div_den q]
      push_cast
      field_simp
    conv_lhs => rw [hq]
    rw [padicValRat.div (by exact_mod_cast hn) (by exact_mod_cast q.den_ne_zero)]
    rw [source_integer_factorization_eq_padicVal Fact.out
      (q.num - 2401 * (q.den : ℤ))]
    norm_num [sourceContactIntegerFactors, padicValRat.of_nat]
  · change padicValRat p (32 * q + 343) = _
    have hn : 32 * q.num + 343 * (q.den : ℤ) ≠ 0 := by
      intro hz
      apply hfactor
      simp [sourceContactIntegerFactors, hz]
    have hq : 32 * q + 343 =
        ((32 * q.num + 343 * (q.den : ℤ) : ℤ) : ℚ) / q.den := by
      conv_lhs => rw [← Rat.num_div_den q]
      push_cast
      field_simp
    conv_lhs => rw [hq]
    rw [padicValRat.div (by exact_mod_cast hn) (by exact_mod_cast q.den_ne_zero)]
    rw [source_integer_factorization_eq_padicVal Fact.out
      (32 * q.num + 343 * (q.den : ℤ))]
    norm_num [sourceContactIntegerFactors, padicValRat.of_nat]

/-- The zero-contact numerator is coprime to the reduced denominator, so
an odd prime dividing it cannot also divide that denominator. -/
theorem sourceContact_zero_den_unit_of_odd {q : ℚ} {p : ℕ}
    [Fact p.Prime]
    (hodd : Odd ((sourceContactIntegerFactors q 1).factorization p)) :
    padicValRat p (q.den : ℚ) = 0 := by
  have hp : Nat.Prime p := Fact.out
  change Odd (q.num.natAbs.factorization p) at hodd
  have hfactor : q.num.natAbs ≠ 0 := by
    intro hz
    have hzero : q.num.natAbs.factorization p = 0 := by
      rw [hz]
      exact Nat.factorization_eq_zero_of_lt hp.pos
    rw [hzero] at hodd
    norm_num at hodd
  have hpos := hodd.pos
  have hdiv : p ∣ q.num.natAbs :=
    (hp.dvd_iff_one_le_factorization hfactor).2 (by omega)
  have hnot : ¬ p ∣ q.den := by
    intro hd
    have hg : p ∣ Nat.gcd q.den q.num.natAbs := Nat.dvd_gcd hd hdiv
    rw [show Nat.gcd q.den q.num.natAbs = 1 from q.reduced.symm.gcd_eq_one] at hg
    exact hp.not_dvd_one hg
  exact padicValRat_nat_zero_of_not_dvd p q.den hnot

/-- The same denominator-unit fact for the contact `q - 1`: a prime
simultaneously dividing the denominator and contact numerator would divide
both reduced numerator and denominator. -/
theorem sourceContact_one_den_unit_of_odd {q : ℚ} {p : ℕ}
    [Fact p.Prime]
    (hodd : Odd ((sourceContactIntegerFactors q 2).factorization p)) :
    padicValRat p (q.den : ℚ) = 0 := by
  have hp : Nat.Prime p := Fact.out
  change Odd ((q.num - (q.den : ℤ)).natAbs.factorization p) at hodd
  have hfactor : (q.num - (q.den : ℤ)).natAbs ≠ 0 := by
    intro hz
    have hzero : (q.num - (q.den : ℤ)).natAbs.factorization p = 0 := by
      rw [hz]
      exact Nat.factorization_eq_zero_of_lt hp.pos
    rw [hzero] at hodd
    norm_num at hodd
  have hpos := hodd.pos
  have hcontact : p ∣ (q.num - (q.den : ℤ)).natAbs :=
    (hp.dvd_iff_one_le_factorization hfactor).2 (by omega)
  have hcontactInt : (p : ℤ) ∣ q.num - (q.den : ℤ) := Int.natCast_dvd.2 hcontact
  have hcop : Nat.Coprime q.den q.num.natAbs := q.reduced.symm
  have hnot : ¬ p ∣ q.den := by
    intro hd
    have hdenInt : (p : ℤ) ∣ (q.den : ℤ) := by exact_mod_cast hd
    have hnumInt : (p : ℤ) ∣ q.num := by
      simpa using dvd_add hcontactInt hdenInt
    have hnum : p ∣ q.num.natAbs := Int.natCast_dvd.1 hnumInt
    have hg : p ∣ Nat.gcd q.den q.num.natAbs := Nat.dvd_gcd hd hnum
    rw [show Nat.gcd q.den q.num.natAbs = 1 from hcop.gcd_eq_one] at hg
    exact hp.not_dvd_one hg
  exact padicValRat_nat_zero_of_not_dvd p q.den hnot

/-- The same coprimality argument applies to `q - 2401`. -/
theorem sourceContact_2401_den_unit_of_odd {q : ℚ} {p : ℕ}
    [Fact p.Prime]
    (hodd : Odd ((sourceContactIntegerFactors q 3).factorization p)) :
    padicValRat p (q.den : ℚ) = 0 := by
  have hp : Nat.Prime p := Fact.out
  change Odd ((q.num - 2401 * (q.den : ℤ)).natAbs.factorization p) at hodd
  have hfactor : (q.num - 2401 * (q.den : ℤ)).natAbs ≠ 0 := by
    intro hz
    have hzero : (q.num - 2401 * (q.den : ℤ)).natAbs.factorization p = 0 := by
      rw [hz]
      exact Nat.factorization_eq_zero_of_lt hp.pos
    rw [hzero] at hodd
    norm_num at hodd
  have hpos := hodd.pos
  have hcontact : p ∣ (q.num - 2401 * (q.den : ℤ)).natAbs :=
    (hp.dvd_iff_one_le_factorization hfactor).2 (by omega)
  have hcontactInt : (p : ℤ) ∣ q.num - 2401 * (q.den : ℤ) :=
    Int.natCast_dvd.2 hcontact
  have hcop : Nat.Coprime q.den q.num.natAbs := q.reduced.symm
  have hnot : ¬ p ∣ q.den := by
    intro hd
    have hdenInt : (p : ℤ) ∣ (q.den : ℤ) := by exact_mod_cast hd
    have hscaled : (p : ℤ) ∣ 2401 * (q.den : ℤ) := dvd_mul_of_dvd_right hdenInt _
    have hnumInt : (p : ℤ) ∣ q.num := by
      simpa using dvd_add hcontactInt hscaled
    have hnum : p ∣ q.num.natAbs := Int.natCast_dvd.1 hnumInt
    have hg : p ∣ Nat.gcd q.den q.num.natAbs := Nat.dvd_gcd hd hnum
    rw [show Nat.gcd q.den q.num.natAbs = 1 from hcop.gcd_eq_one] at hg
    exact hp.not_dvd_one hg
  exact padicValRat_nat_zero_of_not_dvd p q.den hnot

/-- At primes above the source cutoff, the coefficient `32` is a unit, so
an odd exponent on `32q+343` also forces the denominator to be a unit. -/
theorem sourceContact_minus343_den_unit_of_odd {q : ℚ} {p : ℕ}
    [Fact p.Prime] (hcut : 76176 < p)
    (hodd : Odd ((sourceContactIntegerFactors q 4).factorization p)) :
    padicValRat p (q.den : ℚ) = 0 := by
  have hp : Nat.Prime p := Fact.out
  change Odd ((32 * q.num + 343 * (q.den : ℤ)).natAbs.factorization p) at hodd
  have hfactor : (32 * q.num + 343 * (q.den : ℤ)).natAbs ≠ 0 := by
    intro hz
    have hzero : (32 * q.num + 343 * (q.den : ℤ)).natAbs.factorization p = 0 := by
      rw [hz]
      exact Nat.factorization_eq_zero_of_lt hp.pos
    rw [hzero] at hodd
    norm_num at hodd
  have hpos := hodd.pos
  have hcontact : p ∣ (32 * q.num + 343 * (q.den : ℤ)).natAbs :=
    (hp.dvd_iff_one_le_factorization hfactor).2 (by omega)
  have hcontactInt : (p : ℤ) ∣ 32 * q.num + 343 * (q.den : ℤ) :=
    Int.natCast_dvd.2 hcontact
  have hcop : Nat.Coprime q.den q.num.natAbs := q.reduced.symm
  have hnot : ¬ p ∣ q.den := by
    intro hd
    have hdenInt : (p : ℤ) ∣ (q.den : ℤ) := by exact_mod_cast hd
    have hscaled : (p : ℤ) ∣ 343 * (q.den : ℤ) := dvd_mul_of_dvd_right hdenInt _
    have hmul : (p : ℤ) ∣ 32 * q.num := by
      have := dvd_sub hcontactInt hscaled
      convert this using 1 <;> ring
    have h32 : ¬ p ∣ 32 := by
      intro h
      have hpbound : p ≤ 32 := Nat.le_of_dvd (by norm_num) h
      omega
    have hmulNat : p ∣ (32 * q.num).natAbs := Int.natCast_dvd.1 hmul
    have hnumInt : (p : ℤ) ∣ q.num := by
      have hprod : p ∣ 32 * q.num.natAbs := by
        simpa [Int.natAbs_mul] using hmulNat
      rcases hp.dvd_mul.mp hprod with h | h
      · exact (h32 h).elim
      · exact Int.natCast_dvd.2 h
    have hnum : p ∣ q.num.natAbs := Int.natCast_dvd.1 hnumInt
    have hg : p ∣ Nat.gcd q.den q.num.natAbs := Nat.dvd_gcd hd hnum
    rw [show Nat.gcd q.den q.num.natAbs = 1 from hcop.gcd_eq_one] at hg
    exact hp.not_dvd_one hg
  exact padicValRat_nat_zero_of_not_dvd p q.den hnot

/-- A finite contact with odd numerator exponent has positive odd rational
valuation whenever the reduced denominator is a p-adic unit. -/
theorem sourceContact_factor_positive_odd_of_den_unit {q : ℚ} {p : ℕ}
    [Fact p.Prime] (i : Fin 5) (hi : i ≠ 0)
    (hfactor : sourceContactIntegerFactors q i ≠ 0)
    (hodd : Odd ((sourceContactIntegerFactors q i).factorization p))
    (hden : padicValRat p (q.den : ℚ) = 0) :
    0 < padicValRat p (sourceContactRationalValue q i) ∧
      Odd (padicValRat p (sourceContactRationalValue q i)) := by
  rw [sourceContact_factor_padicVal_eq i hi hfactor, hden]
  simp
  constructor
  · have : 0 < (sourceContactIntegerFactors q i).factorization p := hodd.pos
    exact_mod_cast this
  · exact_mod_cast hodd

/-- Above the source cutoff the input has no odd contact with infinity:
when the input has a denominator at `p`, the square term dominates. -/
theorem sourceBeta_den_factorization_even (X : ℚ) {p : ℕ} (hp : p.Prime)
    (hcut : 76176 < p) : Even ((sourceBeta X).den.factorization p) := by
  letI : Fact p.Prime := ⟨hp⟩
  have hu : padicValRat p (51 : ℚ) = 0 := padicVal_nat_eq_zero_of_lt (n := 51) (by decide) (by omega)
  have hv : padicValRat p (2504 : ℚ) = 0 :=
    padicVal_nat_eq_zero_of_lt (n := 2504) (by decide) (by omega)
  have hterm : padicValRat p (51*X^2) = 2 * padicValRat p X := by
    by_cases hx : X = 0
    · simp [hx]
    · rw [padicValRat.mul (by norm_num) (pow_ne_zero 2 hx), padicValRat.pow, hu]
      ring
  rw [← Nat.multiplicity_eq_factorization hp]
  by_cases hx : padicValRat p X < 0
  · have hx₀ : X ≠ 0 := by
      intro hz
      simp [hz] at hx
    have hβ : padicValRat p (sourceBeta X) = 2 * padicValRat p X := by
      unfold sourceBeta
      rw [padic_add_eq_left_of_valuation_lt p (mul_ne_zero (by norm_num) (pow_ne_zero 2 hx₀))
        (by norm_num) (by rw [hterm, hv]; omega), hterm]
    have he : Even (padicValRat p (sourceBeta X)) := ⟨padicValRat p X, by rw [hβ]; ring⟩
    exact (Rat.num_den_even_padicVal_of_even_padicVal hp he).2
  · have hβ : 0 ≤ padicValRat p (sourceBeta X) :=
      padic_add_nonneg_of_nonneg (by rw [hterm]; omega) (by rw [hv])
    rcases Rat.num_or_den_zero_padicVal (sourceBeta X) hp with hz | hz
    · rw [padicValRat_def, hz] at hβ
      have hd : multiplicity p (sourceBeta X).den = 0 := by omega
      simp [hd]
    · simp [hz]

/-- Every odd radical prime gives an odd valuation at one of the finite
rational source contacts: the denominator contributes only an even exponent. -/
theorem sourceBeta_oddRadical_finite_contact_valuation_odd (X : ℚ) {p : ℕ}
    (hp : p ∈ (sourceContactOddRadical (sourceBeta X)).primeFactors) :
    ∃ i : Fin 5, i ≠ 0 ∧
      0 < padicValRat p (sourceContactRationalValue (sourceBeta X) i) ∧
      Odd (padicValRat p (sourceContactRationalValue (sourceBeta X) i)) := by
  letI : Fact p.Prime := ⟨Nat.prime_of_mem_primeFactors hp⟩
  obtain ⟨hcut, i, hodd⟩ := sourceContactOddRadical_prime_has_odd_contact _ hp
  have hi : i ≠ 0 := by
    intro hz
    subst i
    have he := sourceBeta_den_factorization_even X (Fact.out) hcut
    exact (Nat.not_even_iff_odd.mpr hodd) he
  have hn : sourceContactIntegerFactors (sourceBeta X) i ≠ 0 := by
    intro hz
    have hpow := hodd.pos
    simp [hz] at hpow
  have hval := sourceContact_factor_padicVal_eq (p := p) i hi hn
  have hden : padicValRat p ((sourceBeta X).den : ℚ) = 0 := by
    fin_cases i
    · exact (hi rfl).elim
    · exact sourceContact_zero_den_unit_of_odd hodd
    · exact sourceContact_one_den_unit_of_odd hodd
    · exact sourceContact_2401_den_unit_of_odd hodd
    · exact sourceContact_minus343_den_unit_of_odd hcut hodd
  have hlocal := sourceContact_factor_positive_odd_of_den_unit
    (p := p) i hi hn hodd hden
  exact ⟨i, hi, hlocal⟩

/-- In the four explicit affine contact coordinates, an odd-radical prime
has positive odd valuation at at least one contact. This disjunction is the
concrete interface for later source/detector contact matching. -/
theorem sourceBeta_oddRadical_finite_contact_cases (X : ℚ) {p : ℕ}
    (hp : p ∈ (sourceContactOddRadical (sourceBeta X)).primeFactors) :
    (0 < padicValRat p (sourceBeta X) ∧ Odd (padicValRat p (sourceBeta X))) ∨
    (0 < padicValRat p (sourceBeta X - 1) ∧ Odd (padicValRat p (sourceBeta X - 1))) ∨
    (0 < padicValRat p (sourceBeta X - 2401) ∧ Odd (padicValRat p (sourceBeta X - 2401))) ∨
    (0 < padicValRat p (32 * sourceBeta X + 343) ∧
      Odd (padicValRat p (32 * sourceBeta X + 343))) := by
  obtain ⟨i, hi, hpos, hodd⟩ := sourceBeta_oddRadical_finite_contact_valuation_odd X hp
  fin_cases i
  · exact (hi rfl).elim
  · exact Or.inl (by simpa [sourceContactRationalValue] using ⟨hpos, hodd⟩)
  · exact Or.inr (Or.inl (by simpa [sourceContactRationalValue] using ⟨hpos, hodd⟩))
  · exact Or.inr (Or.inr (Or.inl (by simpa [sourceContactRationalValue] using ⟨hpos, hodd⟩)))
  · exact Or.inr (Or.inr (Or.inr (by simpa [sourceContactRationalValue] using ⟨hpos, hodd⟩)))

/-- Every prime of the input radical comes from a finite contact. -/
theorem sourceBeta_oddRadical_finite_contact (X : ℚ) {p : ℕ}
    (hp : p ∈ (sourceContactOddRadical (sourceBeta X)).primeFactors) :
    ∃ i : Fin 5, i ≠ 0 ∧ Odd ((sourceContactIntegerFactors (sourceBeta X) i).factorization p) := by
  obtain ⟨hcut, i, hi⟩ := sourceContactOddRadical_prime_has_odd_contact _ hp
  refine ⟨i, ?_, hi⟩
  intro hz
  subst i
  have he := sourceBeta_den_factorization_even X (Nat.prime_of_mem_primeFactors hp) hcut
  exact (Nat.not_even_iff_odd.mpr hi) he

/-- Accumulate the scalar divisibilities, separating the forced prime
from the primes of the radical by the latter's defining cutoff. -/
theorem sourceScalar_fixed_divisor (X : ℚ) (c : ℕ)
    (h149 : (149 : ℕ)^45988 ∣ c)
    (h : ∀ p ∈ (sourceContactOddRadical (sourceBeta X)).primeFactors, p^3 ∣ c) :
    (149 : ℕ)^45988 * (sourceContactOddRadical (sourceBeta X))^3 ∣ c := by
  let M := sourceContactOddRadical (sourceBeta X)
  have hM : M^3 ∣ c := by
    have hd := sourceContactOddRadical_pow_dvd (sourceBeta X) 3 (c : ℤ)
      (fun p hp => by exact_mod_cast h p hp)
    exact_mod_cast hd
  have hc : Nat.Coprime 149 M := sourcePrime149.coprime_iff_not_dvd.mpr (by
    intro hd
    have hp : 149 ∈ M.primeFactors := Nat.mem_primeFactors.mpr
      ⟨sourcePrime149, hd, (sourceContactOddRadical_pos _).ne'⟩
    have hcut := sourceContactOddRadical_prime_gt_cutoff (sourceBeta X) hp
    omega)
  exact ((hc.pow_left 45988).pow_right 3).mul_dvd_of_dvd_of_dvd h149 hM

/-- Valuation-level interface for the fixed scalar divisor: local estimates
at all retained contact primes suffice, once the exceptional 149-power is
known. -/
theorem sourceScalar_fixed_divisor_of_padicVal_ge (X : ℚ) (c : ℕ)
    (hc : 0 < c) (h149 : (149 : ℕ)^45988 ∣ c)
    (h : ∀ p ∈ (sourceContactOddRadical (sourceBeta X)).primeFactors,
      3 ≤ padicValRat p (c : ℚ)) :
    (149 : ℕ)^45988 * (sourceContactOddRadical (sourceBeta X))^3 ∣ c := by
  apply sourceScalar_fixed_divisor X c h149
  intro p hp
  exact sourcePrime_cube_dvd_of_padicVal_ge (Nat.prime_of_mem_primeFactors hp)
    hc (h p hp)

end Quartic
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
