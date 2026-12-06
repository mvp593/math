/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import Quartic.SourceDetectorContactEstimate
import Mathlib.Analysis.Complex.ExponentialBounds
namespace Quartic

theorem sourceCutoffProduct_sq_mul_eulerFactor :
    (sourceCutoffProduct : ℝ) ^ 2 * sourceEulerFactor sourceCutoffProduct =
      ((∏ p ∈ sourceCutoffPrimes, p * (p + 1) : ℕ) : ℝ) := by
  have hs : ∀ p ∈ sourceCutoffPrimes, (p : ℝ) ^ 2 * (1 + (p : ℝ)⁻¹) = (p : ℝ) * (p + 1) := by
    intro p hp
    have hp2 : 2 ≤ p := (Finset.mem_filter.mp hp).2.two_le
    have hp0 : (p : ℝ) ≠ 0 := by
      have : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (by omega : 0 < p)
      exact ne_of_gt this
    field_simp
  calc (sourceCutoffProduct : ℝ) ^ 2 * sourceEulerFactor sourceCutoffProduct
      = (∏ p ∈ sourceCutoffPrimes, (p : ℝ)) ^ 2 *
          ∏ p ∈ sourceCutoffPrimes, (1 + (p : ℝ)⁻¹) := by
        rw [sourceEulerFactor, sourceCutoffProduct_primeFactors, sourceCutoffProduct]
        simp only [Nat.cast_prod]
    _ = ∏ p ∈ sourceCutoffPrimes, ((p : ℝ) ^ 2 * (1 + (p : ℝ)⁻¹)) := by
        rw [← Finset.prod_pow, ← Finset.prod_mul_distrib]
    _ = ∏ p ∈ sourceCutoffPrimes, ((p : ℝ) * (p + 1)) := Finset.prod_congr rfl hs
    _ = ((∏ p ∈ sourceCutoffPrimes, p * (p + 1) : ℕ) : ℝ) := by simp only [Nat.cast_prod, Nat.cast_mul, Nat.cast_add, Nat.cast_one]

theorem one_le_sourceEulerFactor_sourceCutoffProduct :
    (1 : ℝ) ≤ sourceEulerFactor sourceCutoffProduct := by
  rw [sourceEulerFactor, sourceCutoffProduct_primeFactors]
  refine Finset.one_le_prod₀ fun p hp => ?_
  have hp2 : 2 ≤ p := (Finset.mem_filter.mp hp).2.two_le
  have hp0 : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (by omega : 0 < p)
  have : (0 : ℝ) < (p : ℝ)⁻¹ := inv_pos.mpr hp0
  linarith

private theorem contactConstant_aux (B E Q a : ℝ) (n : ℕ) (hn : (n : ℝ) ≤ 221230)
    (heq : B ^ 2 * E = Q) (ha : 1 ≤ a) (hB : 0 < B) (hE : 1 ≤ E) (hQ : 0 ≤ Q)
    (hN : a * 76176 * Q < sourceContactDyadic n) :
    a * B ^ 2 * E * Real.log B < sourceContactDyadic (n + 1) := by
  rw [sourceContactDyadic_eq] at hN ⊢
  have hab : 1 ≤ a * 76176 :=
    one_le_mul_of_one_le_of_one_le ha (by norm_num)
  have hB2 : B ^ 2 ≤ Q := by
    rw [← heq]
    exact le_mul_of_one_le_right (sq_nonneg _) hE
  have hQl : Q < (2 : ℝ) ^ n :=
    (le_mul_of_one_le_left hQ hab).trans_lt hN
  have hlog := Real.log_le_log (pow_pos hB 2) (hB2.trans hQl.le)
  rw [Real.log_pow, Real.log_pow] at hlog
  have hlogB : Real.log B ≤ 152352 := by
    have hn0 : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg _
    have hb : (n : ℝ) * Real.log 2 ≤ 221230 * (0.694 : ℝ) :=
      mul_le_mul hn (by linarith only [Real.log_two_lt_d9]) (Real.log_nonneg (by norm_num)) (by norm_num)
    norm_num only [Nat.cast_ofNat] at hlog
    linarith only [hlog, hb]
  calc a * B ^ 2 * E * Real.log B = a * Q * Real.log B := by rw [mul_assoc a, heq]
    _ ≤ a * Q * 152352 := mul_le_mul_of_nonneg_left hlogB (mul_nonneg (by linarith only [ha]) hQ)
    _ = 2 * (a * 76176 * Q) := by ring
    _ < 2 * (2 : ℝ) ^ n := mul_lt_mul_of_pos_left hN (by norm_num)
    _ = (2 : ℝ) ^ (n + 1) := (pow_succ' _ _).symm

private theorem contactCast_aux {A B n : ℕ} (h : A * B < 2 ^ n) :
    (A : ℝ) * (B : ℝ) < sourceContactDyadic n := by
  rw [sourceContactDyadic_eq]
  simpa only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] using
    (Nat.cast_lt (α := ℝ)).mpr h

set_option maxRecDepth 8192 in
/-- The asserted contact-height constant follows from an integer product bound. -/
theorem sourceContactConstant_lt_of_product_certificate
    (hcert : 67 * 210 ^ 300 * 76176 * (∏ p ∈ sourceCutoffPrimes, p * (p + 1)) < 2 ^ 221230) :
    sourceContactQuadraticConstant ((210 : ℝ) ^ 300) < sourceContactDyadic 221231 := by
  rw [sourceContactQuadraticConstant, show (221231 : ℕ) = 221230 + 1 by decide]
  refine contactConstant_aux (sourceCutoffProduct : ℝ) (sourceEulerFactor sourceCutoffProduct)
    ((∏ p ∈ sourceCutoffPrimes, p * (p + 1) : ℕ) : ℝ) (67 * (210 : ℝ) ^ 300)
    221230 (by simp only [Nat.cast_ofNat, le_refl]) sourceCutoffProduct_sq_mul_eulerFactor ?_
    ((Nat.cast_pos (α := ℝ)).mpr sourceCutoffProduct_pos)
    one_le_sourceEulerFactor_sourceCutoffProduct (Nat.cast_nonneg _) ?_
  · exact one_le_mul_of_one_le_of_one_le (by norm_num) (one_le_pow₀ (by norm_num))
  · simpa only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] using contactCast_aux hcert

end Quartic
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
