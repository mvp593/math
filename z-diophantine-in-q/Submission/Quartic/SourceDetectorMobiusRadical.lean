/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import Quartic.SourceDetectorHeight

/-!
# The Möbius chart map `t ↦ 2 + 1/t` and the detector block radical

The modular contact-height input `sourceDetectorBlockHeightInput` is stated in
terms of the base block radical `detectorBlockRadical t false`, while the
manuscript's comparison estimate is stated for the five contact factors
`∞, 0, 1, 2401, -343/32` of the point `φ_j(t) = 2 + 1/(t - 3j)`. This file
supplies the elementary dictionary between the two:

* `sourceMobius t = 2 + t⁻¹` is the Möbius chart (determinant `-1`); with
  `u = t - 3j` the manuscript map is `φ_j(t) = sourceMobius u`
  (`sourceContactChartMap_eq_sourceMobius`);
* the five integer contact factors of `sourceMobius t` are exactly the five
  affine contact forms of the *base* detector block at `t`
  (`sourceContactIntegerFactors_sourceMobius`), index by index; equivalently,
  the four finite source contacts `0, 1, 2401, -343/32` pull back to the
  detector base contacts `-1/2, -1, 1/2399, -32/407` (`balancedContact 1..4`)
  and the source contact at `∞` pulls back to the detector contact `0`;
* consequently, for a prime `p > 76176` different from the certificate
  exception `2029147`, odd positive contact order at the base detector block
  is equivalent to membership in the source's odd contact radical
  (`mem_detectorBlockPrimeSet_false_iff`), and the two radicals differ only by
  the single exceptional prime `2029147`
  (`sourceContactOddRadical_le_2029147_mul_detectorBlockRadical`).

The only loss in passing from the source radical to the detector block radical
is therefore the finite exceptional factor `2029147` (the primes `≤ 76176` are
excluded on both sides by construction, and the primes dividing the
denominators `2, 11, 37, 2399, 407` are part of that cutoff). Nothing here
formalizes the analytic contact-height estimate itself.
-/

namespace Quartic

open Quartic.Detector

namespace Detector

/-- The base block of the ten-contact detector set is the five balanced
contacts. -/
@[simp] theorem tenContactRoot_false (i : Fin 5) : tenContactRoot i false = balancedContact i :=
  rfl

end Detector

/-! ## The Möbius chart map -/

/-- The determinant `-1` Möbius chart `t ↦ 2 + 1/t`. -/
def sourceMobius (t : ℚ) : ℚ := 2 + t⁻¹

theorem sourceMobius_inv_eq_div (t : ℚ) :
    t⁻¹ = ((↑t.den : ℚ) / (↑t.num : ℚ)) := by
  rw [Rat.inv_def, Rat.divInt_eq_div]
  push_cast
  rfl

theorem sourceMobius_eq_div (t : ℚ) (ht : t ≠ 0) :
    sourceMobius t = ((↑(2 * t.num + t.den) : ℚ) / (↑t.num : ℚ)) := by
  have hnum : (t.num : ℚ) ≠ 0 := by exact_mod_cast Rat.num_ne_zero.mpr ht
  have hden : (t.den : ℚ) ≠ 0 := by exact_mod_cast t.den_nz
  unfold sourceMobius
  rw [sourceMobius_inv_eq_div]
  field_simp
  push_cast
  ring

theorem sourceMobius_coprime (t : ℚ) (_ht : t ≠ 0) :
    Nat.Coprime (2 * t.num + t.den).natAbs t.num.natAbs := by
  rw [← Int.isCoprime_iff_nat_coprime]
  have hred : IsCoprime t.num (t.den : ℤ) := Int.isCoprime_iff_nat_coprime.mpr t.reduced
  have h1 : IsCoprime t.num (t.den + t.num * 2) := hred.add_mul_left_right 2
  have h2 : IsCoprime t.num (2 * t.num + t.den) := by
    rw [show 2 * t.num + t.den = t.den + t.num * 2 from by ring]; exact h1
  exact h2.symm

theorem sourceMobius_num_eq (t : ℚ) (ht : t ≠ 0) :
    (sourceMobius t).num = (2 * t.num + t.den) * t.num.sign := by
  have hm : t.num ≠ 0 := Rat.num_ne_zero.mpr ht
  have hcop := sourceMobius_coprime t ht
  have hq := sourceMobius_eq_div t ht
  rcases lt_or_gt_of_ne hm with hneg | hpos
  · have hb0 : (0 : ℤ) < -t.num := by omega
    have hcop' : Nat.Coprime (-(2 * t.num + t.den)).natAbs (-t.num).natAbs := by
      rw [Int.natAbs_neg, Int.natAbs_neg]; exact hcop
    have heq : sourceMobius t = ((↑(-(2 * t.num + t.den)) : ℚ) / (↑(-t.num) : ℚ)) := by
      rw [hq]; push_cast; ring
    rw [heq, Rat.num_div_eq_of_coprime hb0 hcop', Int.sign_eq_neg_one_of_neg hneg]
    ring
  · have hb0 : (0 : ℤ) < t.num := hpos
    rw [hq, Rat.num_div_eq_of_coprime hb0 hcop, Int.sign_eq_one_of_pos hpos]
    ring

theorem sourceMobius_den_eq (t : ℚ) (ht : t ≠ 0) :
    (sourceMobius t).den = t.num.natAbs := by
  have hm : t.num ≠ 0 := Rat.num_ne_zero.mpr ht
  have hcop := sourceMobius_coprime t ht
  have hq := sourceMobius_eq_div t ht
  rcases lt_or_gt_of_ne hm with hneg | hpos
  · have hb0 : (0 : ℤ) < -t.num := by omega
    have hcop' : Nat.Coprime (-(2 * t.num + t.den)).natAbs (-t.num).natAbs := by
      rw [Int.natAbs_neg, Int.natAbs_neg]; exact hcop
    have heq : sourceMobius t = ((↑(-(2 * t.num + t.den)) : ℚ) / (↑(-t.num) : ℚ)) := by
      rw [hq]; push_cast; ring
    have hd := Rat.den_div_eq_of_coprime (a := -(2 * t.num + t.den)) (b := -t.num) hb0 hcop'
    rw [← heq] at hd
    have hd2 : ((sourceMobius t).den : ℤ) = (t.num.natAbs : ℤ) := by
      have hna : ((-t.num : ℤ)).natAbs = t.num.natAbs := Int.natAbs_neg t.num
      rw [hd, ← hna]
      exact (Int.natAbs_of_nonneg (le_of_lt hb0)).symm
    exact_mod_cast hd2
  · have hb0 : (0 : ℤ) < t.num := hpos
    have hd := Rat.den_div_eq_of_coprime (a := 2 * t.num + t.den) (b := t.num) hb0 hcop
    rw [← hq] at hd
    have hd2 : ((sourceMobius t).den : ℤ) = (t.num.natAbs : ℤ) := by
      rw [hd]
      exact (Int.natAbs_of_nonneg (le_of_lt hpos)).symm
    exact_mod_cast hd2

theorem sourceMobius_sign_abs (t : ℚ) (ht : t ≠ 0) : t.num.sign.natAbs = 1 := by
  have hm : t.num ≠ 0 := Rat.num_ne_zero.mpr ht
  rcases lt_or_gt_of_ne hm with h | h
  · rw [Int.sign_eq_neg_one_of_neg h]; rfl
  · rw [Int.sign_eq_one_of_pos h]; rfl

/-- The chart map is injective off `2`: `2 + 1/t = c` forces `t = (c - 2)⁻¹`. -/
theorem sourceMobius_eq_iff (t c : ℚ) (hc : c ≠ 2) :
    sourceMobius t = c ↔ t = (c - 2)⁻¹ := by
  have hne : c - 2 ≠ 0 := sub_ne_zero.mpr hc
  unfold sourceMobius
  constructor
  · intro h
    have h1 : t⁻¹ = c - 2 := by linarith
    rw [← inv_inv t, h1]
  · intro h
    rw [h, inv_inv]
    ring

/-- The manuscript's chart map `φ_j(t) = 2 + 1/(t - 3j)`. -/
def sourceContactChartMap (j : Fin 3) (t : ℚ) : ℚ := 2 + (t - 3 * ((j : ℕ) : ℚ))⁻¹

/-- The manuscript chart `φ_j` is the Möbius chart `sourceMobius` evaluated at
the shifted argument `t - 3j`. -/
theorem sourceContactChartMap_eq_sourceMobius (j : Fin 3) (t : ℚ) :
    sourceContactChartMap j t = sourceMobius (t - 3 * ((j : ℕ) : ℚ)) := rfl

/-! ## The five contact forms of the base detector block -/

/-- The five integer contact forms of the base detector block, cleared of the
positive scale factors `1, 2, 1, 2399, 407`. -/
def sourceDetectorContactForm (t : ℚ) : Fin 5 → ℤ :=
  ![t.num, 2 * t.num + t.den, t.num + t.den, 2399 * t.num - t.den, 407 * t.num + 32 * t.den]

/-- The clearing denominators of the five affine contact differences. -/
def sourceDetectorContactScale (i : Fin 5) : ℕ := ![1, 2, 1, 2399, 407] i

theorem sourceDetectorContactScale_pos (i : Fin 5) : 0 < sourceDetectorContactScale i := by
  fin_cases i <;> decide

theorem detectorContact_sub_form (t : ℚ) (i : Fin 5) :
    t - balancedContact i =
      ((sourceDetectorContactForm t i : ℤ) : ℚ) /
        ((sourceDetectorContactScale i * t.den : ℕ) : ℚ) := by
  have hd : (t.den : ℚ) ≠ 0 := by exact_mod_cast t.den_nz
  fin_cases i <;>
    simp [sourceDetectorContactForm, sourceDetectorContactScale, balancedContact] <;>
    nth_rewrite 1 [← Rat.num_div_den t] <;> push_cast <;> field_simp <;> ring

/-- **The contact dictionary.** The five integer contact factors of the
chart point `2 + 1/t` are the five affine contact forms of the base detector
block at `t`. -/
theorem sourceContactIntegerFactors_sourceMobius (t : ℚ) (ht : t ≠ 0) (i : Fin 5) :
    sourceContactIntegerFactors (sourceMobius t) i = (sourceDetectorContactForm t i).natAbs := by
  have hm : t.num ≠ 0 := Rat.num_ne_zero.mpr ht
  have hnum := sourceMobius_num_eq t ht
  have hden := sourceMobius_den_eq t ht
  have hdenZ : ((t.num.natAbs : ℕ) : ℤ) = t.num.sign * t.num := by
    rcases lt_or_gt_of_ne hm with h | h
    · rw [Int.sign_eq_neg_one_of_neg h, Int.ofNat_natAbs_of_nonpos (le_of_lt h)]; ring
    · rw [Int.sign_eq_one_of_pos h, Int.natAbs_of_nonneg h.le]; ring
  have hsignAbs : t.num.sign.natAbs = 1 := sourceMobius_sign_abs t ht
  have harg2 : (sourceMobius t).num - ((sourceMobius t).den : ℤ) =
      (t.num + t.den) * t.num.sign := by
    rw [hnum, hden, hdenZ]; ring
  have harg3 : (sourceMobius t).num - 2401 * ((sourceMobius t).den : ℤ) =
      -(t.num.sign * (2399 * t.num - t.den)) := by
    rw [hnum, hden, hdenZ]; ring
  have harg4 : 32 * (sourceMobius t).num + 343 * ((sourceMobius t).den : ℤ) =
      t.num.sign * (407 * t.num + 32 * t.den) := by
    rw [hnum, hden, hdenZ]; ring
  fin_cases i
  · simpa [sourceContactIntegerFactors, sourceDetectorContactForm] using hden
  · simp [sourceContactIntegerFactors, sourceDetectorContactForm]
    rw [hnum, Int.natAbs_mul, hsignAbs]
    simp
  · simp [sourceContactIntegerFactors, sourceDetectorContactForm]
    rw [harg2, Int.natAbs_mul, hsignAbs]
    simp
  · simp [sourceContactIntegerFactors, sourceDetectorContactForm]
    rw [harg3, Int.natAbs_neg, Int.natAbs_mul, hsignAbs]
    simp
  · simp [sourceContactIntegerFactors, sourceDetectorContactForm]
    rw [harg4, Int.natAbs_mul, hsignAbs]
    simp

/-! ## The chart values avoiding the four finite contacts -/

/-- The source contact `0` pulls back to the detector base contact `-1/2`. -/
theorem sourceMobius_eq_zero_iff (t : ℚ) : sourceMobius t = 0 ↔ t = balancedContact 1 := by
  have hbc : ((0 : ℚ) - 2)⁻¹ = balancedContact 1 := by norm_num [balancedContact]
  rw [sourceMobius_eq_iff t 0 (by norm_num), hbc]

/-- The source contact `1` pulls back to the detector base contact `-1`. -/
theorem sourceMobius_eq_one_iff (t : ℚ) : sourceMobius t = 1 ↔ t = balancedContact 2 := by
  have hbc : ((1 : ℚ) - 2)⁻¹ = balancedContact 2 := by norm_num [balancedContact]
  rw [sourceMobius_eq_iff t 1 (by norm_num), hbc]

/-- The source contact `2401` pulls back to the detector base contact `1/2399`. -/
theorem sourceMobius_eq_2401_iff (t : ℚ) : sourceMobius t = 2401 ↔ t = balancedContact 3 := by
  have hbc : ((2401 : ℚ) - 2)⁻¹ = balancedContact 3 := by norm_num [balancedContact]
  rw [sourceMobius_eq_iff t 2401 (by norm_num), hbc]

/-- The source contact `-343/32` pulls back to the detector base contact
`-32/407`. -/
theorem sourceMobius_eq_neg_343_iff (t : ℚ) :
    sourceMobius t = -(343 : ℚ) / 32 ↔ t = balancedContact 4 := by
  have hbc : ((-(343 : ℚ) / 32) - 2)⁻¹ = balancedContact 4 := by
    norm_num [balancedContact]
  rw [sourceMobius_eq_iff t (-(343 : ℚ) / 32) (by norm_num), hbc]

theorem sourceMobius_ne_of_ne_inv (t c : ℚ) (hc : c ≠ 2) (h : t ≠ (c - 2)⁻¹) :
    sourceMobius t ≠ c := fun hh => h ((sourceMobius_eq_iff t c hc).mp hh)

/-- `2 + 1/t = 0` forces the detector contact `-1/2`. -/
theorem sourceMobius_ne_zero (t : ℚ) (h : t ≠ balancedContact 1) : sourceMobius t ≠ 0 := by
  refine sourceMobius_ne_of_ne_inv t 0 (by norm_num) ?_
  have hbc : ((0 : ℚ) - 2)⁻¹ = balancedContact 1 := by norm_num [balancedContact]
  rw [hbc]; exact h

/-- `2 + 1/t = 1` forces the detector contact `-1`. -/
theorem sourceMobius_ne_one (t : ℚ) (h : t ≠ balancedContact 2) : sourceMobius t ≠ 1 := by
  refine sourceMobius_ne_of_ne_inv t 1 (by norm_num) ?_
  have hbc : ((1 : ℚ) - 2)⁻¹ = balancedContact 2 := by norm_num [balancedContact]
  rw [hbc]; exact h

/-- `2 + 1/t = 2401` forces the detector contact `1/2399`. -/
theorem sourceMobius_ne_2401 (t : ℚ) (h : t ≠ balancedContact 3) : sourceMobius t ≠ 2401 := by
  refine sourceMobius_ne_of_ne_inv t 2401 (by norm_num) ?_
  have hbc : ((2401 : ℚ) - 2)⁻¹ = balancedContact 3 := by norm_num [balancedContact]
  rw [hbc]; exact h

/-- `2 + 1/t = -343/32` forces the detector contact `-32/407`. -/
theorem sourceMobius_ne_neg_343 (t : ℚ) (h : t ≠ balancedContact 4) :
    sourceMobius t ≠ -(343 : ℚ) / 32 := by
  refine sourceMobius_ne_of_ne_inv t (-(343 : ℚ) / 32) (by norm_num) ?_
  have hbc : ((-(343 : ℚ) / 32) - 2)⁻¹ = balancedContact 4 := by
    norm_num [balancedContact]
  rw [hbc]; exact h

theorem sourceContactIntegerProduct_sourceMobius_ne_zero (t : ℚ)
    (hcont : ∀ i : Fin 5, t ≠ balancedContact i) :
    sourceContactIntegerProduct (sourceMobius t) ≠ 0 :=
  sourceContactFactorProduct_ne_zero _
    (sourceMobius_ne_zero t (hcont 1)) (sourceMobius_ne_one t (hcont 2))
    (sourceMobius_ne_2401 t (hcont 3)) (sourceMobius_ne_neg_343 t (hcont 4))

/-! ## Valuation bookkeeping for the affine contact forms -/

theorem not_dvd_sourceDetectorContactScale {p : ℕ} (hp : p.Prime) (hcut : 76176 < p)
    (i : Fin 5) : ¬ p ∣ sourceDetectorContactScale i := by
  intro h
  have hle := Nat.le_of_dvd (sourceDetectorContactScale_pos i) h
  fin_cases i <;> simp [sourceDetectorContactScale] at hle <;> omega

theorem factorization_scale_mul_den (t : ℚ) {p : ℕ} (hp : p.Prime) (hcut : 76176 < p)
    (i : Fin 5) :
    (sourceDetectorContactScale i * t.den).factorization p = t.den.factorization p := by
  rw [Nat.factorization_mul (sourceDetectorContactScale_pos i).ne' t.den_nz, Finsupp.add_apply,
    Nat.factorization_eq_zero_of_not_dvd (not_dvd_sourceDetectorContactScale hp hcut i), zero_add]

/-- The integer shift multiplying the denominator in the `i`-th affine contact
form. -/
def sourceDetectorContactShift (i : Fin 5) : ℤ := ![0, 1, 1, -1, 32] i

theorem sourceDetectorContactForm_eq_scale_shift (t : ℚ) (i : Fin 5) :
    sourceDetectorContactForm t i =
      (sourceDetectorContactScale i : ℤ) * t.num +
        sourceDetectorContactShift i * (t.den : ℤ) := by
  fin_cases i <;>
    simp [sourceDetectorContactForm, sourceDetectorContactScale, sourceDetectorContactShift] <;>
    ring

/-- If the prime divides the denominator of `t`, it cannot divide any of the
five affine contact forms: otherwise it would divide both `t.num` and `t.den`,
contradicting reducedness. -/
theorem not_dvd_sourceDetectorContactForm_of_dvd_den (t : ℚ) {p : ℕ} (hp : p.Prime)
    (hcut : 76176 < p) (i : Fin 5) (hdvd : p ∣ t.den) :
    ¬ (p : ℤ) ∣ sourceDetectorContactForm t i := by
  have hprime : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  have hpn : (p : ℤ) ∣ (t.den : ℤ) := by exact_mod_cast hdvd
  have hscale : ¬ (p : ℤ) ∣ (sourceDetectorContactScale i : ℤ) := by
    intro h
    exact not_dvd_sourceDetectorContactScale hp hcut i (Int.natCast_dvd_natCast.mp h)
  intro hdiv
  have hshift : (p : ℤ) ∣ sourceDetectorContactShift i * (t.den : ℤ) :=
    dvd_mul_of_dvd_right hpn _
  have h1 : (p : ℤ) ∣ sourceDetectorContactForm t i -
      sourceDetectorContactShift i * (t.den : ℤ) := dvd_sub hdiv hshift
  have h2 : sourceDetectorContactForm t i - sourceDetectorContactShift i * (t.den : ℤ) =
      (sourceDetectorContactScale i : ℤ) * t.num := by
    rw [sourceDetectorContactForm_eq_scale_shift t i]; ring
  rw [h2] at h1
  have hpm : (p : ℤ) ∣ t.num := by
    rcases (Prime.dvd_mul hprime).mp h1 with h' | h'
    · exact absurd h' hscale
    · exact h'
  have hp_nat : p ∣ t.num.natAbs := by
    have h := (Int.dvd_natAbs).mpr hpm
    exact Int.natCast_dvd_natCast.mp h
  have hg := Nat.dvd_gcd hp_nat hdvd
  rw [t.reduced.gcd_eq_one] at hg
  have hp1 : p = 1 := Nat.dvd_one.mp hg
  have := hp.two_le
  omega

/-- The `p`-adic valuation of the `i`-th affine contact difference is the
valuation of the integer contact form minus the exponent of `p` in the
denominator of `t`. -/
theorem padicValRat_detectorContact_eq (t : ℚ) {p : ℕ} (hp : p.Prime) (hcut : 76176 < p)
    (i : Fin 5) (hne : t ≠ balancedContact i) :
    padicValRat p (t - balancedContact i) =
      (padicValInt p (sourceDetectorContactForm t i) : ℤ) - (t.den.factorization p : ℤ) := by
  haveI : Fact p.Prime := ⟨hp⟩
  have hsc0 : sourceDetectorContactScale i ≠ 0 := (sourceDetectorContactScale_pos i).ne'
  have hnumne : ((sourceDetectorContactForm t i : ℤ) : ℚ) ≠ 0 := by
    intro h0
    have hz : t - balancedContact i = 0 := by
      rw [detectorContact_sub_form t i, h0]
      simp
    exact hne (sub_eq_zero.mp hz)
  have hdenne : ((sourceDetectorContactScale i * t.den : ℕ) : ℚ) ≠ 0 := by
    simp [hsc0, t.den_nz]
  have hD : padicValRat p ((sourceDetectorContactScale i * t.den : ℕ) : ℚ) =
      ((t.den.factorization p : ℕ) : ℤ) := by
    rw [padicValRat.of_nat, ← Nat.factorization_def _ hp, factorization_scale_mul_den t hp hcut i]
  rw [detectorContact_sub_form t i, padicValRat.div hnumne hdenne, padicValRat.of_int, hD]

theorem factorization_sourceContactIntegerFactors_sourceMobius (t : ℚ) (ht : t ≠ 0) (i : Fin 5)
    {p : ℕ} (hp : p.Prime) :
    (sourceContactIntegerFactors (sourceMobius t) i).factorization p
      = padicValInt p (sourceDetectorContactForm t i) := by
  rw [sourceContactIntegerFactors_sourceMobius t ht i, Nat.factorization_def _ hp]
  rfl

/-! ## The pointwise contact-prime correspondence -/

/-- **Pointwise correspondence.** At a prime above the cutoff and away from the
five base contacts, the `i`-th integer contact factor of the chart point
`2 + 1/t` occurs to odd order exactly when `t` has positive odd order at the
`i`-th base detector contact. -/
theorem detectorContact_odd_iff (t : ℚ) (hcont : ∀ i : Fin 5, t ≠ balancedContact i)
    {p : ℕ} (hp : p.Prime) (hcut : 76176 < p) (i : Fin 5) :
    Odd ((sourceContactIntegerFactors (sourceMobius t) i).factorization p) ↔
      0 < padicValRat p (t - balancedContact i) ∧
        Odd (padicValRat p (t - balancedContact i)) := by
  haveI : Fact p.Prime := ⟨hp⟩
  have ht0 : t ≠ 0 := by
    have h0 := hcont 0
    simpa [balancedContact] using h0
  have hfac := factorization_sourceContactIntegerFactors_sourceMobius t ht0 i hp
  have hval := padicValRat_detectorContact_eq t hp hcut i (hcont i)
  rw [hfac]
  by_cases hd : p ∣ t.den
  · have hD : 0 < t.den.factorization p := (hp.dvd_iff_one_le_factorization t.den_nz).mp hd
    have h0 : padicValInt p (sourceDetectorContactForm t i) = 0 :=
      padicValInt.eq_zero_of_not_dvd
        (not_dvd_sourceDetectorContactForm_of_dvd_den t hp hcut i hd)
    have hv : padicValRat p (t - balancedContact i) =
        -((t.den.factorization p : ℕ) : ℤ) := by
      rw [h0] at hval
      omega
    have hDpos : (0 : ℤ) < ((t.den.factorization p : ℕ) : ℤ) := by exact_mod_cast hD
    constructor
    · intro hodd
      rw [h0] at hodd
      exact absurd hodd Nat.not_odd_zero
    · rintro ⟨hpos, -⟩
      rw [hv] at hpos
      omega
  · have hDz : t.den.factorization p = 0 := Nat.factorization_eq_zero_of_not_dvd hd
    have hveq : (padicValInt p (sourceDetectorContactForm t i) : ℤ) =
        padicValRat p (t - balancedContact i) := by
      rw [hDz] at hval
      omega
    constructor
    · intro hodd
      have hpos : 0 < padicValInt p (sourceDetectorContactForm t i) := hodd.pos
      refine ⟨?_, ?_⟩
      · rw [← hveq]; exact_mod_cast hpos
      · rw [← hveq]; exact (Int.odd_natCast _).mpr hodd
    · rintro ⟨-, hodd⟩
      rw [← hveq] at hodd
      exact (Int.odd_natCast _).mp hodd

/-! ## The set-level correspondence -/

/-- **Contact-prime mapping.** For a prime above the cutoff, a prime of the base
detector block at `t` is, except for the single certificate prime `2029147`,
exactly a prime of the source's odd contact radical at the chart point
`2 + 1/t`. -/
theorem mem_detectorBlockPrimeSet_false_iff (t : ℚ)
    (hcont : ∀ i : Fin 5, t ≠ balancedContact i) {p : ℕ} (hp : p.Prime) (hcut : 76176 < p) :
    p ∈ detectorBlockPrimeSet t false ↔
      p ≠ 2029147 ∧ p ∈ sourceContactOddPrimeSet (sourceMobius t) := by
  have hprod := sourceContactIntegerProduct_sourceMobius_ne_zero t hcont
  constructor
  · intro hmem
    rw [mem_detectorBlockPrimeSet] at hmem
    obtain ⟨-, -, hne, i, hpos, hodd⟩ := hmem
    refine ⟨hne, ?_⟩
    have hbase : t ≠ balancedContact i := hcont i
    have hodd' : Odd ((sourceContactIntegerFactors (sourceMobius t) i).factorization p) := by
      rw [detectorContact_odd_iff t hcont hp hcut i]
      exact ⟨by simpa using hpos, by simpa using hodd⟩
    have := sourceContact_factor_odd_prime_mem_radical (sourceMobius t) hp hcut hprod i hodd'
    rwa [sourceContactOddRadical_primeFactors] at this
  · rintro ⟨hne, hmem⟩
    have hmem' : p ∈ (sourceContactOddRadical (sourceMobius t)).primeFactors := by
      rw [sourceContactOddRadical_primeFactors]
      exact hmem
    obtain ⟨hcut', i, hodd⟩ := sourceContactOddRadical_prime_has_odd_contact (sourceMobius t) hmem'
    have hbase : t ≠ balancedContact i := hcont i
    obtain ⟨hpos, hodd'⟩ := (detectorContact_odd_iff t hcont hp hcut i).mp hodd
    rw [mem_detectorBlockPrimeSet]
    exact ⟨hp, hcut, hne, i, by simpa using hpos, by simpa using hodd'⟩

/-- The base detector block's prime set is contained in the source's odd
contact prime set at the chart point. -/
theorem detectorBlockPrimeSet_subset_sourceContactOddPrimeSet (t : ℚ)
    (hcont : ∀ i : Fin 5, t ≠ balancedContact i) :
    detectorBlockPrimeSet t false ⊆ sourceContactOddPrimeSet (sourceMobius t) := by
  intro p hp
  have hmem := (mem_detectorBlockPrimeSet).mp hp
  obtain ⟨hprime, hcut, -, -⟩ := hmem
  exact ((mem_detectorBlockPrimeSet_false_iff t hcont hprime hcut).mp hp).2

/-- The source's odd contact prime set at the chart point is contained in the
base detector block's prime set together with the single exception `2029147`. -/
theorem sourceContactOddPrimeSet_subset_insert (t : ℚ)
    (hcont : ∀ i : Fin 5, t ≠ balancedContact i) :
    sourceContactOddPrimeSet (sourceMobius t) ⊆
      insert 2029147 (detectorBlockPrimeSet t false) := by
  intro p hp
  have hp' : p ∈ (sourceContactOddRadical (sourceMobius t)).primeFactors := by
    rwa [sourceContactOddRadical_primeFactors]
  have hprime : p.Prime := Nat.prime_of_mem_primeFactors hp'
  obtain ⟨hcut, -⟩ := sourceContactOddRadical_prime_has_odd_contact (sourceMobius t) hp'
  rw [Finset.mem_insert]
  by_cases he : p = 2029147
  · exact Or.inl he
  · refine Or.inr ((mem_detectorBlockPrimeSet_false_iff t hcont hprime hcut).mpr ⟨he, ?_⟩)
    rwa [sourceContactOddRadical_primeFactors] at hp'

/-! ## The finite exceptional-prime loss -/

theorem detectorBlockPrimeSet_one_le (t : ℚ) {p : ℕ} (hp : p ∈ detectorBlockPrimeSet t false) :
    1 ≤ p :=
  (mem_detectorBlockPrimeSet.mp hp).1.one_le

theorem sourceContactOddPrimeSet_one_le (q : ℚ) {p : ℕ} (hp : p ∈ sourceContactOddPrimeSet q) :
    1 ≤ p := by
  have hp' : p ∈ (sourceContactOddRadical q).primeFactors := by
    rwa [sourceContactOddRadical_primeFactors]
  exact (Nat.prime_of_mem_primeFactors hp').one_le

/-- The base detector block radical divides the source's odd contact radical at
the chart point: no contact prime is lost in the dictionary. -/
theorem detectorBlockRadical_le_sourceContactOddRadical (t : ℚ)
    (hcont : ∀ i : Fin 5, t ≠ balancedContact i) :
    detectorBlockRadical t false ≤ sourceContactOddRadical (sourceMobius t) := by
  have hsub := detectorBlockPrimeSet_subset_sourceContactOddPrimeSet t hcont
  calc detectorBlockRadical t false
      = ∏ p ∈ detectorBlockPrimeSet t false, p := rfl
    _ ≤ ∏ p ∈ sourceContactOddPrimeSet (sourceMobius t), p :=
        Finset.prod_le_prod_of_subset_of_one_le hsub
          (fun p hp _ => sourceContactOddPrimeSet_one_le (sourceMobius t) hp)

/-- **The finite exceptional-prime loss.** The source's odd contact radical at
the chart point exceeds the base detector block radical at most by the single
exceptional prime `2029147`. All other primes of the source radical are
detector block primes. -/
theorem sourceContactOddRadical_le_2029147_mul_detectorBlockRadical (t : ℚ)
    (hcont : ∀ i : Fin 5, t ≠ balancedContact i) :
    sourceContactOddRadical (sourceMobius t) ≤ 2029147 * detectorBlockRadical t false := by
  have hsub := sourceContactOddPrimeSet_subset_insert t hcont
  have hnotmem : 2029147 ∉ detectorBlockPrimeSet t false := by
    intro h
    exact (mem_detectorBlockPrimeSet.mp h).2.2.1 rfl
  calc sourceContactOddRadical (sourceMobius t)
      = ∏ p ∈ sourceContactOddPrimeSet (sourceMobius t), p := rfl
    _ ≤ ∏ p ∈ insert 2029147 (detectorBlockPrimeSet t false), p :=
        Finset.prod_le_prod_of_subset_of_one_le hsub (fun p hp _ => by
          rcases Finset.mem_insert.mp hp with rfl | hmem
          · norm_num
          · exact detectorBlockPrimeSet_one_le t hmem)
    _ = 2029147 * ∏ p ∈ detectorBlockPrimeSet t false, p := Finset.prod_insert hnotmem
    _ = 2029147 * detectorBlockRadical t false := rfl

/-- The two radical comparisons, packaged: the base detector block radical and
the source odd contact radical at the chart point agree up to the single
exceptional factor `2029147`. -/
theorem detectorBlockRadical_le_sourceContactOddRadical_le (t : ℚ)
    (hcont : ∀ i : Fin 5, t ≠ balancedContact i) :
    detectorBlockRadical t false ≤ sourceContactOddRadical (sourceMobius t) ∧
      sourceContactOddRadical (sourceMobius t) ≤ 2029147 * detectorBlockRadical t false :=
  ⟨detectorBlockRadical_le_sourceContactOddRadical t hcont,
    sourceContactOddRadical_le_2029147_mul_detectorBlockRadical t hcont⟩

/-- The chart-map form of the radical comparison, with the manuscript's shift
`φ_j(t) = 2 + 1/(t - 3j)`: the comparison is made at the shifted block variable
`t - 3j`. -/
theorem sourceContactChartMap_radical_comparison (j : Fin 3) (t : ℚ)
    (hcont : ∀ i : Fin 5, t - 3 * ((j : ℕ) : ℚ) ≠ balancedContact i) :
    detectorBlockRadical (t - 3 * ((j : ℕ) : ℚ)) false ≤
        sourceContactOddRadical (sourceContactChartMap j t) ∧
      sourceContactOddRadical (sourceContactChartMap j t) ≤
        2029147 * detectorBlockRadical (t - 3 * ((j : ℕ) : ℚ)) false := by
  rw [sourceContactChartMap_eq_sourceMobius]
  exact detectorBlockRadical_le_sourceContactOddRadical_le _ hcont

/-! ## The explicit logarithmic loss of the exceptional prime -/

/-- The explicit constant of the finite exceptional-prime loss: the radical
comparison `R ≤ 2029147 · M` costs the multiplicative factor `2029147`, and the
additive logarithm `log 2029147 ≤ 21` costs the factor `(65/44)²` in the squared
logarithmic factor `(22 + log M / 2)²`. -/
noncomputable def sourceDetectorLossConstant : ℝ := 2029147 * (4225 / 1936)

theorem sourceDetectorLossConstant_nonneg : 0 ≤ sourceDetectorLossConstant := by
  unfold sourceDetectorLossConstant; norm_num

theorem sourceDetectorLossConstant_eq : sourceDetectorLossConstant =
    2029147 * (65 / 44 : ℝ) ^ 2 := by
  unfold sourceDetectorLossConstant; norm_num

/-- The exceptional prime is smaller than `2 ^ 21`. -/
theorem sourceDetectorException_lt_two_pow : (2029147 : ℝ) < 2 ^ 21 := by
  norm_num

/-- The logarithm of the exceptional prime is at most `21`. -/
theorem log_sourceDetectorException_le : Real.log (2029147 : ℝ) ≤ 21 := by
  have h2 : Real.log (2 : ℝ) ≤ 1 := by
    have h := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
    linarith
  have hlt : Real.log (2029147 : ℝ) < Real.log ((2 : ℝ) ^ 21) := by
    apply Real.log_lt_log (by norm_num)
    norm_num
  rw [Real.log_pow] at hlt
  push_cast at hlt
  nlinarith

/-- **The finite exceptional-prime loss in the sharp logarithmic shape.** A
source-side contact radical `R` that exceeds the detector block radical `M` by
at most the exceptional prime `2029147` can replace `M` in the sharp bound at
the cost of the explicit constant `2029147 · (65/44)²`. -/
theorem sourceContactOddRadical_log_sq_le_detectorBlockRadical (t : ℚ)
    (hcont : ∀ i : Fin 5, t ≠ balancedContact i) :
    (sourceContactOddRadical (sourceMobius t) : ℝ) *
        (22 + Real.log (sourceContactOddRadical (sourceMobius t) : ℝ) / 2) ^ 2 ≤
      sourceDetectorLossConstant * (detectorBlockRadical t false : ℝ) *
        (22 + Real.log (detectorBlockRadical t false : ℝ) / 2) ^ 2 := by
  set M : ℝ := (detectorBlockRadical t false : ℝ) with hM
  set R : ℝ := (sourceContactOddRadical (sourceMobius t) : ℝ) with hR
  have hM1 : 1 ≤ M := by
    rw [hM]; exact_mod_cast detectorBlockRadical_one_le t false
  have hR0 : 0 < R := by
    rw [hR]; exact_mod_cast sourceContactOddRadical_pos (sourceMobius t)
  have hMR : M ≤ R := by
    rw [hM, hR]; exact_mod_cast detectorBlockRadical_le_sourceContactOddRadical t hcont
  have hRle : R ≤ 2029147 * M := by
    rw [hM, hR]
    exact_mod_cast sourceContactOddRadical_le_2029147_mul_detectorBlockRadical t hcont
  have hlogM : 0 ≤ Real.log M := Real.log_nonneg hM1
  -- the additive logarithmic loss
  have hlogR : Real.log R ≤ 21 + Real.log M := by
    have h1 : Real.log R ≤ Real.log (2029147 * M) := Real.log_le_log hR0 hRle
    rw [Real.log_mul (by norm_num) (by positivity)] at h1
    linarith [log_sourceDetectorException_le]
  -- the squared logarithmic factor
  have hsq : (22 + Real.log R / 2) ^ 2 ≤ (4225 / 1936 : ℝ) * (22 + Real.log M / 2) ^ 2 := by
    have hstep : 22 + Real.log R / 2 ≤ (65 / 44 : ℝ) * (22 + Real.log M / 2) := by
      nlinarith
    have hnonneg : (0 : ℝ) ≤ 22 + Real.log R / 2 := by
      have hlogR0 : 0 ≤ Real.log R := Real.log_nonneg (le_trans hM1 hMR)
      linarith
    have := pow_le_pow_left₀ hnonneg hstep 2
    calc (22 + Real.log R / 2) ^ 2 ≤ ((65 / 44 : ℝ) * (22 + Real.log M / 2)) ^ 2 := this
      _ = (4225 / 1936 : ℝ) * (22 + Real.log M / 2) ^ 2 := by norm_num; ring
  have hsq0 : (0 : ℝ) ≤ (22 + Real.log M / 2) ^ 2 := by positivity
  calc R * (22 + Real.log R / 2) ^ 2
      ≤ R * ((4225 / 1936 : ℝ) * (22 + Real.log M / 2) ^ 2) := by
        apply mul_le_mul_of_nonneg_left hsq hR0.le
    _ ≤ (2029147 * M) * ((4225 / 1936 : ℝ) * (22 + Real.log M / 2) ^ 2) := by
        have hc : (0 : ℝ) ≤ (4225 / 1936 : ℝ) * (22 + Real.log M / 2) ^ 2 := by positivity
        exact mul_le_mul_of_nonneg_right hRle hc
    _ = sourceDetectorLossConstant * M * (22 + Real.log M / 2) ^ 2 := by
        unfold sourceDetectorLossConstant; ring

/-- **Transport of the sharp contact-height bound.** A sharp bound carrying the
source's odd contact radical at the chart point `2 + 1/t` implies the same
sharp bound with the base detector block radical at `t`, at the cost of the
explicit finite constant `sourceDetectorLossConstant`. -/
theorem sourceDetectorBlockHeight_of_sourceContactHeight (t : ℚ)
    (hcont : ∀ i : Fin 5, t ≠ balancedContact i) {K : ℝ} (hK : 0 ≤ K)
    (hbound : Height.logHeight₁ t ≤ K * (sourceContactOddRadical (sourceMobius t) : ℝ) *
      (22 + Real.log (sourceContactOddRadical (sourceMobius t) : ℝ) / 2) ^ 2) :
    Height.logHeight₁ t ≤ (sourceDetectorLossConstant * K) *
      (detectorBlockRadical t false : ℝ) *
      (22 + Real.log (detectorBlockRadical t false : ℝ) / 2) ^ 2 := by
  have hloss := sourceContactOddRadical_log_sq_le_detectorBlockRadical t hcont
  have hKR : (0 : ℝ) ≤ K * (sourceContactOddRadical (sourceMobius t) : ℝ) := by
    have h0 : (0 : ℝ) ≤ (sourceContactOddRadical (sourceMobius t) : ℝ) := by
      have := sourceContactOddRadical_pos (sourceMobius t)
      exact_mod_cast this.le
    exact mul_nonneg hK h0
  calc Height.logHeight₁ t
      ≤ K * (sourceContactOddRadical (sourceMobius t) : ℝ) *
          (22 + Real.log (sourceContactOddRadical (sourceMobius t) : ℝ) / 2) ^ 2 := hbound
    _ = K * ((sourceContactOddRadical (sourceMobius t) : ℝ) *
          (22 + Real.log (sourceContactOddRadical (sourceMobius t) : ℝ) / 2) ^ 2) := by ring
    _ ≤ K * (sourceDetectorLossConstant * (detectorBlockRadical t false : ℝ) *
          (22 + Real.log (detectorBlockRadical t false : ℝ) / 2) ^ 2) :=
        mul_le_mul_of_nonneg_left hloss hK
    _ = (sourceDetectorLossConstant * K) * (detectorBlockRadical t false : ℝ) *
          (22 + Real.log (detectorBlockRadical t false : ℝ) / 2) ^ 2 := by ring

/-- **The sharp-constant form of the finite loss.** A sharp bound at the
comparison constant `sourceComparisonK₂ / sourceDetectorLossConstant` for the
source's odd contact radical at the chart point yields the sharp bound at the
manuscript's comparison constant `sourceComparisonK₂` for the base detector
block radical at `t`. -/
theorem sourceDetectorBlockBound_of_sourceContactBound_sharp (t : ℚ)
    (hcont : ∀ i : Fin 5, t ≠ balancedContact i)
    (hbound : Height.logHeight₁ t ≤
      (sourceComparisonK₂ / sourceDetectorLossConstant) *
        (sourceContactOddRadical (sourceMobius t) : ℝ) *
        (22 + Real.log (sourceContactOddRadical (sourceMobius t) : ℝ) / 2) ^ 2) :
    Height.logHeight₁ t ≤ sourceComparisonK₂ * (detectorBlockRadical t false : ℝ) *
      (22 + Real.log (detectorBlockRadical t false : ℝ) / 2) ^ 2 := by
  have hpos : 0 < sourceDetectorLossConstant := by
    unfold sourceDetectorLossConstant; norm_num
  have hK₂ : (0 : ℝ) ≤ sourceComparisonK₂ := by
    rw [sourceComparisonK₂, sourceContactDyadic_eq]; positivity
  have hK : 0 ≤ sourceComparisonK₂ / sourceDetectorLossConstant := div_nonneg hK₂ hpos.le
  have hmain := sourceDetectorBlockHeight_of_sourceContactHeight t hcont hK hbound
  have heq : sourceDetectorLossConstant * (sourceComparisonK₂ / sourceDetectorLossConstant) =
      sourceComparisonK₂ := by
    rw [mul_comm]
    exact div_mul_cancel₀ _ hpos.ne'
  rwa [heq] at hmain

end Quartic
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
