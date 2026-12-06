/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import IntegerFactoring.DyadicLogs
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic

namespace IntegerFactoring

private noncomputable def fractionValue (q : ℕ × ℕ) : ℝ := (q.1 : ℝ) / q.2

private theorem log2_le_of_mul_pow_le {a b bits : Nat} (ha : 0 < a) (h : a ≤ b * 2 ^ bits) :
    a.log2 ≤ b.log2 + bits := by
  have ht : a < 2 ^ (b.log2 + 1 + bits) := by
    rw [Nat.pow_add]
    exact h.trans_lt (Nat.mul_lt_mul_of_pos_right (Nat.lt_log2_self (n := b)) (Nat.two_pow_pos _))
  have hlt := (Nat.log2_lt ha.ne').mpr ht
  omega

/-- A bound on the dyadic ratio controls the log-series prefactor
independently of the numerator and denominator bit widths. -/
theorem logRatio_prefactor_le_of_dyadic_envelope {num den lower upper : Nat}
    (hn : 0 < num) (hd : 0 < den)
    (hlo : 1 / (2 : ℝ) ^ lower ≤ (num : ℝ) / den)
    (hhi : (num : ℝ) / den ≤ (2 : ℝ) ^ upper) :
    |(num.log2 : ℝ) - den.log2| + 2 ≤ ((max lower upper : Nat) : ℝ) + 2 := by
  have hdR : (0 : ℝ) < den := by exact_mod_cast hd
  have hp : (0 : ℝ) < (2 : ℝ) ^ lower := by positivity
  have hD : den ≤ num * 2 ^ lower := by
    have ht := (le_div_iff₀ hdR).mp hlo
    rw [one_div_mul_eq_div] at ht
    exact_mod_cast (div_le_iff₀ hp).mp ht
  have hN : num ≤ den * 2 ^ upper := by
    have ht := (div_le_iff₀ hdR).mp hhi
    rw [mul_comm] at ht
    exact_mod_cast ht
  have hdown : (den.log2 : ℝ) ≤ (num.log2 : ℝ) + (max lower upper : Nat) := by
    exact_mod_cast (log2_le_of_mul_pow_le hd hD).trans (Nat.add_le_add_left (Nat.le_max_left _ _) _)
  have hup : (num.log2 : ℝ) ≤ (den.log2 : ℝ) + (max lower upper : Nat) := by
    exact_mod_cast (log2_le_of_mul_pow_le hn hN).trans (Nat.add_le_add_left (Nat.le_max_right _ _) _)
  exact add_le_add (abs_le.mpr ⟨by linarith only [hdown], by linarith only [hup]⟩) (le_refl _)

/-- Dyadic lower and upper distance bounds also bound the exact real log. -/
theorem abs_log_le_of_dyadic_envelope {x : ℝ} {lower upper : Nat}
    (hlo : 1 / (2 : ℝ) ^ lower ≤ x) (hhi : x ≤ (2 : ℝ) ^ upper) :
    |Real.log x| ≤ (max lower upper : Nat) := by
  have hp : 0 < 1 / (2 : ℝ) ^ lower := by positivity
  have hlog₁ : Real.log 2 ≤ 1 := by
    have h := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
    norm_num at h
    exact h
  have hlogLo := Real.log_le_log hp hlo
  rw [one_div, Real.log_inv, Real.log_pow] at hlogLo
  have hlogHi := Real.log_le_log (hp.trans_le hlo) hhi
  rw [Real.log_pow] at hlogHi
  have ha : (lower : ℝ) ≤ (max lower upper : Nat) := by exact_mod_cast Nat.le_max_left lower upper
  have hb : (upper : ℝ) ≤ (max lower upper : Nat) := by exact_mod_cast Nat.le_max_right lower upper
  have hl : (lower : ℝ) * Real.log 2 ≤ (lower : ℝ) :=
    mul_le_of_le_one_right (Nat.cast_nonneg _) hlog₁
  have hu : (upper : ℝ) * Real.log 2 ≤ (upper : ℝ) :=
    mul_le_of_le_one_right (Nat.cast_nonneg _) hlog₁
  exact abs_le.mpr ⟨by linarith only [hlogLo, ha, hl], hlogHi.trans (hu.trans hb)⟩

private theorem oddLogStep_value (a b j : ℕ) (q : ℕ × ℕ) (hb : 0 < b) (hq : 0 < q.2) :
    fractionValue (oddLogStep a b j q) =
      1 / (2 * (j : ℝ) + 1) + ((a : ℝ) / b) ^ 2 * fractionValue q := by
  unfold oddLogStep fractionValue
  push_cast
  have hb' : (b : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hb)
  have hq' : (q.2 : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hq)
  have hj : 2 * (j : ℝ) + 1 ≠ 0 := by positivity
  field_simp
  <;> ring

private theorem oddLogHorner_value (a b n j : ℕ) (hb : 0 < b) :
    fractionValue (oddLogHorner a b n j) =
      ∑ i ∈ Finset.range n, ((a : ℝ) / b) ^ (2 * i) / (2 * (j : ℝ) + 2 * (i : ℝ) + 1) := by
  induction n generalizing j with
  | zero => simp [oddLogHorner, fractionValue]
  | succ n ih =>
    change fractionValue (oddLogStep a b j (oddLogHorner a b n (j + 1))) = _
    rw [oddLogStep_value _ _ _ _ hb (oddLogHorner_den_pos _ _ _ _ hb), ih,
      Finset.mul_sum, Finset.sum_range_succ']
    simp only [Nat.cast_zero, Nat.cast_succ, mul_zero, pow_zero, add_zero]
    rw [add_comm]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    rw [show 2 * (i + 1) = 2 * i + 2 by omega, pow_add]
    ring

/-- The integer pair decodes to the truncation of the odd logarithm series. -/
theorem logMantissa_value (num den terms : ℕ) (hd : 0 < den) (hle : den ≤ num) :
    let q := logMantissa num den terms
    let x : ℝ := ((num : ℝ) - den) / ((num : ℝ) + den)
    (q.1 : ℝ) / q.2 = 2 * ∑ i ∈ Finset.range terms, x ^ (2 * i + 1) / (2 * (i : ℝ) + 1) := by
  let q := oddLogHorner (num - den) (num + den) terms 0
  let x : ℝ := ((num : ℝ) - den) / ((num : ℝ) + den)
  have hpos : 0 < num + den := by omega
  have h := oddLogHorner_value (num - den) (num + den) terms 0 hpos
  simp only [Nat.cast_zero, mul_zero, zero_add, Nat.cast_sub hle, Nat.cast_add] at h
  change fractionValue q = ∑ i ∈ Finset.range terms, x ^ (2 * i) / (2 * (i : ℝ) + 1) at h
  change (↑(2 * (num - den) * q.1) : ℝ) / ↑((num + den) * q.2) = _
  push_cast [Nat.cast_sub hle]
  rw [show (2 * ((num : ℝ) - den) * (q.1 : ℝ)) / (((num : ℝ) + den) * (q.2 : ℝ)) =
    2 * (x * fractionValue q) by simp [x, fractionValue, div_mul_div_comm, mul_div_assoc, mul_assoc]]
  rw [h, Finset.mul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  rw [pow_succ, ← mul_div_assoc, mul_comm x]

/-- The dyadic mantissa approximation has at least one bit of absolute
accuracy per retained term throughout `[1, 2]`. -/
theorem logMantissa_error (num den terms : ℕ) (hd : 0 < den) (hle : den ≤ num) (hup : num ≤ 2 * den) :
    let q := logMantissa num den terms
    |Real.log ((num : ℝ) / den) - (q.1 : ℝ) / q.2| ≤ (1 / 2 : ℝ) ^ terms := by
  let x : ℝ := ((num : ℝ) - den) / ((num : ℝ) + den)
  have hd' : (0 : ℝ) < den := by exact_mod_cast hd
  have hn' : (0 : ℝ) < num := by exact_mod_cast (lt_of_lt_of_le hd hle)
  have hle' : (den : ℝ) ≤ num := by exact_mod_cast hle
  have hup' : (num : ℝ) ≤ 2 * (den : ℝ) := by exact_mod_cast hup
  have hx0 : 0 ≤ x := div_nonneg (sub_nonneg.mpr hle') (by positivity)
  have hx1 : x ≤ 1 / 3 := (div_le_iff₀ (by positivity)).mpr (by linarith)
  have hsmall : |x| < 1 := by rw [abs_of_nonneg hx0]; linarith
  have hr : (1 + x) / (1 - x) = (num : ℝ) / den := by
    have hz : 1 - x ≠ 0 := by linarith
    have hsum : (num : ℝ) + den ≠ 0 := by positivity
    apply (div_eq_div_iff hz hd'.ne').mpr
    dsimp [x]
    field_simp
    <;> ring
  have hsq : x ^ 2 ≤ 1 / 9 := by nlinarith
  have hden : 0 < 1 - x ^ 2 := by linarith
  have htwo : 2 * x / (1 - x ^ 2) ≤ 1 := (div_le_iff₀ hden).mpr (by nlinarith)
  have hseries := logMantissa_value num den terms hd hle
  dsimp only at hseries ⊢
  rw [hseries, ← hr]
  let L := Real.log ((1 + x) / (1 - x))
  let S := ∑ i ∈ Finset.range terms, x ^ (2 * i + 1) / (2 * (i : ℝ) + 1)
  change |L - 2 * S| ≤ _
  have ht := Real.sum_range_sub_log_div_le hsmall terms
  rw [abs_of_nonneg hx0] at ht
  calc
    |L - 2 * S| = 2 * |1 / 2 * L - S| := by
      rw [← abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2), ← abs_mul]
      congr 1
      ring
    _ ≤ 2 * (x ^ (2 * terms + 1) / (1 - x ^ 2)) := mul_le_mul_of_nonneg_left ht (by norm_num)
    _ = (2 * x / (1 - x ^ 2)) * (x ^ 2) ^ terms := by rw [pow_succ, pow_mul]; ring
    _ ≤ 1 * (1 / 2 : ℝ) ^ terms := by
      exact mul_le_mul htwo (pow_le_pow_left₀ (by positivity) (by linarith) _) (by positivity) (by norm_num)
    _ = _ := one_mul _

private theorem logRatio_value (num den terms : ℕ) :
    let n := logMantissa num (2 ^ num.log2) terms
    let d := logMantissa den (2 ^ den.log2) terms
    let two := logMantissa 2 1 terms
    let q := logRatio num den terms
    (q.1 : ℝ) / q.2 = ((num.log2 : ℝ) - den.log2) * fractionValue two + fractionValue n - fractionValue d := by
  let n := logMantissa num (2 ^ num.log2) terms
  let d := logMantissa den (2 ^ den.log2) terms
  let two := logMantissa 2 1 terms
  have hn : (n.2 : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.ne_of_gt (logMantissa_den_pos num _ terms (Nat.two_pow_pos _)))
  have hd : (d.2 : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.ne_of_gt (logMantissa_den_pos den _ terms (Nat.two_pow_pos _)))
  have ht : (two.2 : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.ne_of_gt (logMantissa_den_pos 2 1 terms (by decide)))
  change (↑((Int.ofNat num.log2 - Int.ofNat den.log2) * Int.ofNat (two.1 * n.2 * d.2) +
    Int.ofNat (n.1 * two.2 * d.2) - Int.ofNat (d.1 * two.2 * n.2)) : ℝ) / ↑(two.2 * n.2 * d.2) =
      ((num.log2 : ℝ) - den.log2) * fractionValue two + fractionValue n - fractionValue d
  simp only [fractionValue, Int.cast_add, Int.cast_sub, Int.cast_mul, Int.ofNat_eq_natCast,
    Int.cast_natCast, Nat.cast_mul]
  field_simp [hn, hd, ht]
  <;> ring

private theorem logNat_split (n : ℕ) (hn : n ≠ 0) :
    Real.log (n : ℝ) = (n.log2 : ℝ) * Real.log 2 + Real.log ((n : ℝ) / (2 : ℝ) ^ n.log2) := by
  rw [Real.log_div (by exact_mod_cast hn) (by positivity), Real.log_pow]
  ring

/-- Absolute error for positive rational input before the final dyadic rounding. -/
theorem logRatio_error (num den terms : ℕ) (hn : num ≠ 0) (hd : den ≠ 0) :
    let q := logRatio num den terms
    |Real.log ((num : ℝ) / den) - (q.1 : ℝ) / q.2| ≤
      (|(num.log2 : ℝ) - den.log2| + 2) * (1 / 2 : ℝ) ^ terms := by
  let n := logMantissa num (2 ^ num.log2) terms
  let d := logMantissa den (2 ^ den.log2) terms
  let two := logMantissa 2 1 terms
  let k : ℝ := (num.log2 : ℝ) - den.log2
  let e : ℝ := (1 / 2) ^ terms
  obtain ⟨hnumlo, hnumhi⟩ := log2_mantissa_range hn
  obtain ⟨hdenlo, hdenhi⟩ := log2_mantissa_range hd
  have hnum := logMantissa_error num _ terms (Nat.two_pow_pos _) hnumlo hnumhi.le
  have hden := logMantissa_error den _ terms (Nat.two_pow_pos _) hdenlo hdenhi.le
  have htwo := logMantissa_error 2 1 terms (by decide) (by decide) (by decide)
  simp only [Nat.cast_one, div_one] at htwo
  let en := Real.log ((num : ℝ) / (2 : ℝ) ^ num.log2) - fractionValue n
  let ed := Real.log ((den : ℝ) / (2 : ℝ) ^ den.log2) - fractionValue d
  let et := Real.log 2 - fractionValue two
  have hn' : |en| ≤ e := by
    simpa only [en, n, e, fractionValue, Nat.cast_pow, Nat.cast_ofNat] using hnum
  have hd' : |ed| ≤ e := by
    simpa only [ed, d, e, fractionValue, Nat.cast_pow, Nat.cast_ofNat] using hden
  have ht' : |et| ≤ e := htwo
  have hval := logRatio_value num den terms
  dsimp only at hval ⊢
  rw [hval, Real.log_div (by exact_mod_cast hn) (by exact_mod_cast hd), logNat_split num hn, logNat_split den hd]
  change |(num.log2 : ℝ) * Real.log 2 + Real.log ((num : ℝ) / (2 : ℝ) ^ num.log2) -
    ((den.log2 : ℝ) * Real.log 2 + Real.log ((den : ℝ) / (2 : ℝ) ^ den.log2)) -
    (k * fractionValue two + fractionValue n - fractionValue d)| ≤ (|k| + 2) * e
  calc
    _ = |k * et + en + -ed| := by congr 1; dsimp [k, en, ed, et]; ring
    _ ≤ |k * et + en| + |-ed| := abs_add_le _ _
    _ ≤ (|k| * |et| + |en|) + |ed| := by
      rw [abs_neg, ← abs_mul]
      exact add_le_add (abs_add_le (k * et) en) (le_refl |ed|)
    _ ≤ |k| * e + e + e := add_le_add (add_le_add (mul_le_mul_of_nonneg_left ht' (abs_nonneg _)) hn') hd'
    _ = _ := by ring

/-- Nearest-integer rounding adds at most half a unit at the output scale. -/
theorem roundDyadic_error (num : ℤ) (den bits : ℕ) (hd : 0 < den) :
    |(num : ℝ) / den - (roundDyadic num den bits : ℝ) / (2 : ℝ) ^ bits| ≤
      1 / (2 * (2 : ℝ) ^ bits) := by
  let r := roundDyadic num den bits
  let w : ℝ := (2 : ℝ) ^ bits
  have hw : 0 < w := by positivity
  have hd' : (0 : ℝ) < den := by exact_mod_cast hd
  obtain ⟨hl, hu⟩ := roundDyadic_spec num den bits hd
  change -(den : ℤ) ≤ 2 * num * (2 : ℤ) ^ bits - 2 * (den : ℤ) * r at hl
  change 2 * num * (2 : ℤ) ^ bits - 2 * (den : ℤ) * r < (den : ℤ) at hu
  have hlow : -(den : ℝ) ≤ 2 * (num : ℝ) * w - 2 * (den : ℝ) * (r : ℝ) := by
    dsimp [w]; exact_mod_cast hl
  have hupp : 2 * (num : ℝ) * w - 2 * (den : ℝ) * (r : ℝ) < (den : ℝ) := by
    dsimp [w]; exact_mod_cast hu
  have hoff := abs_le.mpr ⟨hlow, hupp.le⟩
  have heq : (num : ℝ) / den - (r : ℝ) / w =
      (2 * (num : ℝ) * w - 2 * (den : ℝ) * (r : ℝ)) / (2 * (den : ℝ) * w) := by
    field_simp
    <;> ring
  change |(num : ℝ) / den - (r : ℝ) / w| ≤ 1 / (2 * w)
  rw [heq, abs_div, abs_of_pos (by positivity : 0 < 2 * (den : ℝ) * w)]
  apply (div_le_iff₀ (by positivity)).mpr
  have hc : (1 / (2 * w)) * (2 * (den : ℝ) * w) = (den : ℝ) := by
    field_simp
    <;> ring
  rwa [hc]

theorem dyadicLogObservation_error (num den terms bits : ℕ) (hn : num ≠ 0) (hd : den ≠ 0) :
    |Real.log ((num : ℝ) / den) - (dyadicLogObservation num den terms bits : ℝ) / (2 : ℝ) ^ bits| ≤
      (|(num.log2 : ℝ) - den.log2| + 2) * (1 / 2 : ℝ) ^ terms + 1 / (2 * (2 : ℝ) ^ bits) := by
  unfold dyadicLogObservation
  let q := logRatio num den terms
  let approx : ℝ := (q.1 : ℝ) / q.2
  let rounded : ℝ := (roundDyadic q.1 q.2 bits : ℝ) / (2 : ℝ) ^ bits
  let target := Real.log ((num : ℝ) / den)
  calc
    |target - rounded| = |(target - approx) + (approx - rounded)| := by congr 1; ring
    _ ≤ |target - approx| + |approx - rounded| := abs_add_le _ _
    _ ≤ _ := add_le_add (logRatio_error num den terms hn hd)
      (roundDyadic_error q.1 q.2 bits (logRatio_den_pos num den terms))

end IntegerFactoring
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
