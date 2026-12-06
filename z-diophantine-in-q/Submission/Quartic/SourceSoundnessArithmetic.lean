/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import Quartic.SourceContactHeight
import Quartic.SourceGapDivisibility
import Quartic.SourceLucas

namespace Quartic

/-- Divisibility by the prime powers at a single contact parameter gives
    divisibility by the corresponding radical power. No disjointness
    between the three detector prime sets is needed. -/
theorem sourceContactOddRadical_pow_dvd (r : ℚ) (k : ℕ) (J : ℤ)
    (h : ∀ p ∈ (sourceContactOddRadical r).primeFactors, (p : ℤ)^k ∣ J) :
    (sourceContactOddRadical r : ℤ)^k ∣ J := by
  classical
  rw [sourceContactOddRadical_primeFactors] at h
  rw [sourceContactOddRadical, Nat.cast_prod, ← Finset.prod_pow]
  apply Finset.prod_dvd_of_coprime _ h
  intro p hp q hq hpq
  have hp' := Nat.prime_of_mem_primeFactors (sourceContactOddPrimeSet_subset_contactPrimeFactors r hp)
  have hq' := Nat.prime_of_mem_primeFactors (sourceContactOddPrimeSet_subset_contactPrimeFactors r hq)
  have hco : IsCoprime (p : ℤ) (q : ℤ) := by
    apply Int.isCoprime_iff_nat_coprime.mpr
    simpa using (Nat.coprime_primes hp' hq').mpr hpq
  exact hco.pow

/-- Once every prime of the retained contact radical is realized as an
odd detector valuation, the source contact-prime theorem assembles the
individual numerator and Lucas-divisibility conclusions into radical-level
statements for the exact old rows. The detector realization remains an
explicit premise for the later prime-selection argument. -/
theorem sourceContactOddRadical_oldRows_divisibilities
    {c : ℚ} {x : Fin 258 → ℚ} (h : OldRows c x)
    (hdet : ∀ p ∈ (sourceContactOddRadical (sourceBeta (x 0))).primeFactors,
      ∃ i : Fin 3, ∃ ν : ℤ,
        Odd ν ∧ 0 < ν ∧
        padicValRat p (Detector.q x i) = -ν) :
    (sourceContactOddRadical (sourceBeta (x 0)) : ℤ) ∣
        ((sourceGapIndex h 0 : ℚ) - sourceBeta (x 0)).num ∧
      (sourceContactOddRadical (sourceBeta (x 0)) : ℤ)^3 ∣
        sourceLucasDelta (sourceGapIndex h 1) (sourceGapIndex h 2) (sourceGapIndex h 3) := by
  let β := sourceBeta (x 0)
  let R := sourceContactOddRadical β
  have hnum : ∀ p ∈ R.primeFactors,
      (p : ℤ) ∣ ((sourceGapIndex h 0 : ℚ) - β).num := by
    intro p hp
    obtain ⟨i, ν, hodd, hpos, hq⟩ := hdet p (by simpa [R, β] using hp)
    letI : Fact p.Prime := ⟨Nat.prime_of_mem_primeFactors hp⟩
    have hsize : 76176 < p ∨ p = 149 :=
      Or.inl (sourceContactOddRadical_prime_gt_cutoff β hp)
    exact (sourceContactPrime_dvd_of_oldRows h i p ν hsize hodd hpos hq).1
  have hdelta : ∀ p ∈ R.primeFactors,
      (p : ℤ)^3 ∣ sourceLucasDelta
        (sourceGapIndex h 1) (sourceGapIndex h 2) (sourceGapIndex h 3) := by
    intro p hp
    obtain ⟨i, ν, hodd, hpos, hq⟩ := hdet p (by simpa [R, β] using hp)
    letI : Fact p.Prime := ⟨Nat.prime_of_mem_primeFactors hp⟩
    have hsize : 76176 < p ∨ p = 149 :=
      Or.inl (sourceContactOddRadical_prime_gt_cutoff β hp)
    exact (sourceContactPrime_dvd_of_oldRows h i p ν hsize hodd hpos hq).2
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

/-- The last arithmetic step of soundness: `51 X²+2504` can be integral
    only when `X` is integral. This uses coprimality of the reduced
    numerator and denominator and squarefreeness of `51`. -/
theorem sourceInput_den_one_of_beta_int (X : ℚ) (n : ℤ)
    (h : (n : ℚ) = 51 * X ^ 2 + 2504) : X.den = 1 := by
  have hd : (X.den : ℚ) ≠ 0 := by exact_mod_cast X.den_ne_zero
  rw [← Rat.num_div_den X, div_pow] at h
  have he : ((n - 2504 : ℤ) : ℚ) * (X.den : ℚ)^2 = 51 * (X.num : ℚ)^2 := by
    push_cast
    have hh : (n : ℚ) - 2504 = (51 * (X.num : ℚ)^2) / (X.den : ℚ)^2 := by
      rw [h, mul_div_assoc, add_sub_cancel_right]
    exact (eq_div_iff (pow_ne_zero 2 hd)).mp hh
  have hei : (n - 2504) * (X.den : ℤ)^2 = 51 * X.num^2 := by exact_mod_cast he
  have hdiv : (X.den : ℤ)^2 ∣ 51 * X.num^2 := ⟨n - 2504, by rw [← hei, mul_comm]⟩
  have hcop : IsCoprime (X.den : ℤ) X.num :=
    Int.isCoprime_iff_nat_coprime.mpr (by simpa using X.reduced.symm)
  have hi : (X.den : ℤ)^2 ∣ (51 : ℤ) := (hcop.pow (m := 2) (n := 2)).dvd_of_dvd_mul_right hdiv
  have hn : X.den^2 ∣ (51 : ℕ) := by exact_mod_cast hi
  have hb := Nat.le_of_dvd (by decide : 0 < (51 : ℕ)) hn
  have hbd : X.den ≤ 7 := by nlinarith only [hb]
  have hpos := X.den_pos
  interval_cases hX : X.den <;> (first | rfl | norm_num at hn)

/-- The Lucas growth bound gives the logarithmic lower bound required by
    explicit-parameter soundness, already in its weaker `c/2` form. -/
theorem sourceLucas_log_lower {a t b : ℤ} {B c : ℝ} (hc : 10 ≤ c)
    (ha : c - 1 ≤ (|a| : ℤ)) (hB : (|t| : ℤ) ≤ B) (hb : b ≠ 0)
    (he : sourceLucasDelta a t b = 0) : c / 2 ≤ Real.log B := by
  have hA : 5 ≤ |a| := by
    by_contra! hsmall
    have hua : |a| ≤ 4 := by omega
    have : ((|a| : ℤ) : ℝ) ≤ 4 := by exact_mod_cast hua
    linarith only [hc, ha, this]
  have hdelta : t^2 - a*(a-2)*t*b + (a-2)^2*b^2 = 1 := by
    unfold sourceLucasDelta at he
    omega
  have hp := sourceLucas_signed_growth hA hb hdelta
  let A : ℝ := (|a| : ℤ)
  let k := (|a|-4).toNat
  have hk : (k : ℝ) = A - 4 := by
    dsimp only [k, A]
    exact_mod_cast Int.toNat_of_nonneg (show 0 ≤ |a|-4 by omega)
  have hAr : 5 ≤ A := by dsimp only [A]; exact_mod_cast hA
  have hexp : (A-1)^k ≤ B :=
    (show (A-1)^k ≤ ((|t| : ℤ) : ℝ) by dsimp only [A, k]; exact_mod_cast hp).trans hB
  have hlog := Real.log_le_log (pow_pos (show 0 < A-1 by linarith only [hAr]) k) hexp
  rw [Real.log_pow, hk] at hlog
  have hlogA : 1 ≤ Real.log (A-1) := (Real.le_log_iff_exp_le (by linarith only [hAr])).mpr
    (Real.exp_one_lt_three.le.trans (by linarith only [hAr]))
  have hg : (A-4)*1 ≤ (A-4)*Real.log (A-1) := mul_le_mul_of_nonneg_left hlogA (by linarith only [hAr])
  change c - 1 ≤ A at ha
  linarith only [hc, ha, hg, hlog]

/-- The reduced numerator of an integer minus a rational is bounded by
    twice the gap bound times the exponential of the rational's height. -/
theorem sourceInput_num_bound (n : ℤ) (β : ℚ) {B : ℝ} (hB : 1 ≤ B)
    (hn : (|n| : ℤ) ≤ B) : (((n : ℚ)-β).num.natAbs : ℝ) ≤
      2 * B * Real.exp (Height.logHeight₁ β) := by
  have h := Rat.sub_num_den' (n : ℚ) β
  rw [Rat.intCast_sub_den] at h
  simp only [Rat.num_intCast, Rat.den_intCast, Nat.cast_one, mul_one] at h
  have he : ((n : ℚ)-β).num = n * (β.den : ℤ) - β.num :=
    mul_right_cancel₀ (by exact_mod_cast β.den_ne_zero) h
  rw [he, ← sourceRationalLogHeight_eq_mathlib, sourceRationalLogHeight,
    Real.exp_log (lt_of_lt_of_le (show (0 : ℝ) < β.den by exact_mod_cast β.den_pos) (le_max_right _ _))]
  have hnum : (β.num.natAbs : ℝ) ≤ max (β.num.natAbs : ℝ) (β.den : ℝ) := le_max_left _ _
  have hden : (β.den : ℝ) ≤ max (β.num.natAbs : ℝ) (β.den : ℝ) := le_max_right _ _
  have hnorm : ((((n * (β.den : ℤ) - β.num).natAbs : ℕ) : ℝ)) =
      |(n : ℝ) * (β.den : ℝ) - β.num| := by
    rw [← Int.cast_natCast, Int.natCast_natAbs, Int.cast_abs]
    push_cast
    rfl
  rw [hnorm]
  calc
    _ ≤ |(n : ℝ) * β.den| + |(β.num : ℝ)| := abs_sub _ _
    _ = ((|n| : ℤ) : ℝ) * (β.den : ℝ) + (β.num.natAbs : ℝ) := by
      rw [abs_mul, abs_of_nonneg (show 0 ≤ (β.den : ℝ) by positivity), ← Int.cast_abs,
        ← Int.cast_abs, ← Int.natCast_natAbs β.num, Int.cast_natCast]
    _ ≤ B * max (β.num.natAbs : ℝ) (β.den : ℝ) + B * max (β.num.natAbs : ℝ) (β.den : ℝ) := by
      apply add_le_add
      · exact mul_le_mul hn hden (by positivity) (by linarith)
      · exact hnum.trans (le_mul_of_one_le_left (by positivity) hB)
    _ = _ := by ring

end Quartic
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
