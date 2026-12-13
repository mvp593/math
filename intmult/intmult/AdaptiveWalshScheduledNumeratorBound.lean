/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveWalshScheduledRepairedCore

namespace OAI.LinearAlgebra.FiniteFourier

open Polynomial

private theorem shiftedPochhammer_coeff_abs (start : ℤ) (n j : ℕ) :
    |((descPochhammer ℤ n).comp (X - C start)).coeff j| ≤
      (1 + |start| + (n : ℤ)) ^ n := by
  induction n generalizing j with
  | zero =>
    simp only [descPochhammer_zero, one_comp, pow_zero, coeff_one]
    split <;> norm_num
  | succ n ih =>
    have e : (descPochhammer ℤ (n+1)).comp (X - C start) =
        (descPochhammer ℤ n).comp (X - C start) * (X - C (start + n)) := by
      rw [descPochhammer_succ_right, mul_comp, sub_comp, X_comp, ← C_eq_natCast, C_comp, map_add]
      ring
    let p := (descPochhammer ℤ n).comp (X - C start)
    have hbase : 1 + |start| + (n : ℤ) ≤ 1 + |start| + (↑(n+1) : ℤ) := by push_cast; omega
    have hP (l : ℕ) : |p.coeff l| ≤ (1 + |start| + (↑(n+1) : ℤ)) ^ n :=
      (ih l).trans (pow_le_pow_left₀ (by positivity) hbase _)
    have hroot : |start + (n : ℤ)| ≤ |start| + n := (abs_add_le ..).trans_eq (by simp)
    have hmul (l : ℕ) : |p.coeff l * (start + n)| ≤
        (|start| + (n : ℤ)) * (1 + |start| + (↑(n+1) : ℤ)) ^ n := by
      rw [abs_mul, mul_comm]
      exact mul_le_mul hroot (hP l) (abs_nonneg _) (by positivity)
    rw [e, mul_sub, coeff_sub, coeff_mul_C]
    change |(p * X).coeff j - p.coeff j * (start + n)| ≤ _
    have hX : |(p * X).coeff j| ≤ (1 + |start| + (↑(n+1) : ℤ)) ^ n := by
      cases j with
      | zero => simp; positivity
      | succ j => rw [coeff_mul_X]; exact hP j
    calc
      _ ≤ _ := abs_sub _ _
      _ ≤ _ := add_le_add hX (hmul j)
      _ ≤ _ := by
        rw [pow_succ, mul_comm (_ ^ n), add_comm (_ ^ n), ← add_one_mul]
        exact mul_le_mul_of_nonneg_right (by push_cast; omega) (by positivity)

/-- Uniform coefficient envelope for the integer numerator actually used by
saved-source Horner, before the final factorial division. -/
theorem binaryPredictorNumerator_coeff_abs_le (start : ℤ) (d j : ℕ) :
    |(binaryPredictorNumerator start d).coeff j| ≤
      ((d+1 : ℕ) : ℤ) * (2 : ℤ)^d * (d.factorial : ℤ) * (1 + |start| + (d : ℤ))^d := by
  classical
  let B : ℤ := 2^d * (d.factorial : ℤ) * (1 + |start| + (d : ℤ))^d
  unfold binaryPredictorNumerator
  rw [finsetSum_coeff]
  calc
    _ ≤ ∑ i ∈ Finset.range (d+1), |(C ((-2 : ℤ)^i * (d.factorial / i.factorial : ℕ)) *
        (descPochhammer ℤ i).comp (X - C start)).coeff j| := Finset.abs_sum_le_sum_abs ..
    _ ≤ ∑ _i ∈ Finset.range (d+1), B := by
      apply Finset.sum_le_sum
      intro i hi
      have hid : i ≤ d := by simpa using hi
      rw [coeff_C_mul, abs_mul, abs_mul, abs_pow, show |(-2 : ℤ)| = 2 by decide,
        abs_of_nonneg (Int.natCast_nonneg _)]
      dsimp only [B]
      have hcast : (i : ℤ) ≤ d := by exact_mod_cast hid
      have hpow : (2 : ℤ)^i ≤ 2^d := pow_le_pow_right₀ (by norm_num) hid
      have hdiv : (↑(d.factorial / i.factorial) : ℤ) ≤ d.factorial := by
        exact_mod_cast Nat.div_le_self d.factorial i.factorial
      have hb : 1 + |start| + (i : ℤ) ≤ 1 + |start| + (d : ℤ) := by omega
      have hcoeff : |((descPochhammer ℤ i).comp (X - C start)).coeff j| ≤
          (1 + |start| + (d : ℤ)) ^ d :=
        (shiftedPochhammer_coeff_abs start i j).trans <|
          (pow_le_pow_left₀ (by positivity) hb i).trans <|
            pow_le_pow_right₀ (by have := abs_nonneg start; omega) hid
      exact mul_le_mul (mul_le_mul hpow hdiv (by positivity) (by positivity)) hcoeff
        (abs_nonneg _) (by positivity)
    _ = _ := by simp [B]; ring

#print axioms binaryPredictorNumerator_coeff_abs_le

end OAI.LinearAlgebra.FiniteFourier

namespace AdaptiveTape.SharedExecution

open OAI.Computability.NearSquareRoot FixedPoint
open OAI.Computability.IntegerMultiplication
open OAI.LinearAlgebra.FiniteFourier WalshGeneratedPhysical
open private numeratorCoeff from AdaptiveWalshScheduledDescriptorFilm
open private numerator from AdaptiveWalshSharedPencil

/-- Coefficient bound for the actual Horner injections (including the seed). -/
theorem scheduledNumeratorCoeff_abs_le (k j : ℕ) :
    let d := walshWindowDegree k
    let s := walshWindowStart k
    |numeratorCoeff k j| ≤ ((d+1 : ℕ) : ℚ) * (2 : ℚ)^d * (d.factorial : ℚ) *
      (1 + |(s : ℚ)| + (d : ℚ))^d := by
  dsimp only [numeratorCoeff, numerator]
  exact_mod_cast binaryPredictorNumerator_coeff_abs_le (walshWindowStart k) (walshWindowDegree k) j

/-- The exact rational readback is the corresponding component of the
represented value, not a separately quantized sample. -/
theorem scheduledComponent_value {k : ℕ} (imag : Bool) (x : Record k) :
    ((component imag x : ℚ) : ℝ) = if imag then (value k x).im else (value k x).re := by
  have powCast : (2 : ℂ) ^ fractionBits k = ((2 : ℝ) ^ fractionBits k : ℝ) := by push_cast; rfl
  unfold value Grid.meaning
  rw [powCast]
  cases imag
  · change ((component false x : ℚ) : ℝ) = (Grid.toC (Grid.aspect x) / ((2 : ℝ)^fractionBits k : ℝ)).re
    rw [Complex.div_ofReal_re]
    simp [component, Grid.toC, Complex.mul_re]
  · change ((component true x : ℚ) : ℝ) = (Grid.toC (Grid.aspect x) / ((2 : ℝ)^fractionBits k : ℝ)).im
    rw [Complex.div_ofReal_im]
    simp [component, Grid.toC, Complex.mul_im]

#print axioms scheduledNumeratorCoeff_abs_le
#print axioms scheduledComponent_value

end AdaptiveTape.SharedExecution
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
