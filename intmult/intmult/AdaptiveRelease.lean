/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import SharpSpec
import OAI.Computability.NearSquareRoot.UniformMultiplicationRelease

/-! Preserve the explicit adaptive time bound through the pinned tape compiler. -/

namespace OAI.Computability.NearSquareRoot

open Filter IntegerMultiplication

theorem sharpTime_affine {T : ℕ → ℕ} {C : ℝ} (K : ℕ) (hC : 0 < C)
    (htime : ∀ᶠ n in atTop, (T n : ℝ) ≤ sharpTime C n) :
    ∃ D : ℝ, 0 < D ∧ ∀ᶠ n in atTop,
      ((K * (T n + n + 1) : ℕ) : ℝ) ≤ sharpTime D n := by
  let D : ℝ := (K : ℝ) * (C + 2) + C
  have hKC : 0 ≤ (K : ℝ) * (C + 2) := by positivity
  have hCD : C ≤ D := le_add_of_nonneg_left hKC
  have hD : 0 < D := hC.trans_le hCD
  refine ⟨D, hD, ?_⟩
  filter_upwards [htime, eventually_ge_atTop (1 : ℕ),
    sharpLogWidth_tendsto.eventually (eventually_ge_atTop (1 : ℝ))] with n ht hn hx
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hlog : 1 ≤ 1 + Real.log n := by
    linarith [Real.log_nonneg hn']
  have hpen : 0 ≤ sharpPenalty (sharpLogWidth n) := by
    unfold sharpPenalty
    exact mul_nonneg (Real.rpow_nonneg (zero_le_one.trans hx) _)
      (Real.rpow_nonneg (Real.log_nonneg hx) _)
  let scale : ℝ := (n : ℝ) * (1 + Real.log n) ^ (1 / 2 : ℝ)
  have hscale : (n : ℝ) ≤ scale := by
    exact le_mul_of_one_le_right (by positivity) (Real.one_le_rpow hlog (by norm_num))
  let envelope : ℝ := scale * Real.exp (C * sharpPenalty (sharpLogWidth n))
  have hne : (n : ℝ) ≤ envelope := hscale.trans <|
    le_mul_of_one_le_right (by positivity)
      (Real.one_le_exp (mul_nonneg hC.le hpen))
  have he : 0 ≤ envelope := (zero_le_one.trans hn').trans hne
  have ht' : (T n : ℝ) ≤ C * envelope := by
    simpa only [sharpTime, envelope, scale, mul_assoc] using ht
  have hsum : (T n : ℝ) + n + 1 ≤ (C + 2) * envelope := by
    linarith [hn'.trans hne]
  have hgain : Real.exp (C * sharpPenalty (sharpLogWidth n)) ≤
      Real.exp (D * sharpPenalty (sharpLogWidth n)) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hCD hpen)
  rw [Nat.cast_mul, Nat.cast_add, Nat.cast_add, Nat.cast_one]
  calc
    _ ≤ (K : ℝ) * ((C + 2) * envelope) :=
      mul_le_mul_of_nonneg_left hsum (Nat.cast_nonneg K)
    _ ≤ D * envelope := by
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hC.le) he
    _ ≤ sharpTime D n := by
      simp only [sharpTime, envelope, scale, mul_assoc]
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hgain (by positivity))
          (Nat.cast_nonneg n)) hD.le

/-- One encoded multiplication program with the explicit bound suffices for
the sharp fixed-tape theorem. The pinned compiler supplies the physical
traces and visited-cell bounds. -/
theorem sharpWorstCase_of_multiplicationTask {T : ℕ → ℕ} {S : ℕ}
    {z : MultiplicationInput → List Bool} (task : MultiplicationTask T S z)
    (hz : ∀ i, (z i).length = 2 * i.width ∧
      bitValue (z i) = bitValue i.operands.1 * bitValue i.operands.2)
    {C : ℝ} (hC : 0 < C)
    (htime : ∀ᶠ n in atTop, (T n : ℝ) ≤ sharpTime C n) :
    SharpWorstCaseSpec := by
  obtain ⟨K, D, A, Q, I, hA, hQ, hI, bit, sep, blank, inp, out, start, m,
    inj, distinct, sep_ne, run⟩ := physicalMultiplication_of_boundedTask task hz
  obtain ⟨C', hC', bound⟩ := sharpTime_affine K hC htime
  exact @sharpWorstCase_of_boundedRuns A Q I hA hQ hI bit sep blank inp out start m
    _ D C' inj distinct sep_ne hC' bound run

end OAI.Computability.NearSquareRoot

#print axioms OAI.Computability.NearSquareRoot.sharpWorstCase_of_multiplicationTask
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
