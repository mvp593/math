import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-- A spare logarithmic power absorbs both the reciprocal-totient harmonic
factor and the fixed endpoint constant in the uniform Li recentering bound. -/
theorem li_recenter_harmonic_absorption
    (T Q A : ℝ) (hL : 1 ≤ Real.log T)
    (hQ : Real.log Q ≤ Real.log T)
    (hpower : (Real.log T) ^ (A + 1) ≤ T) :
    4 * (1 + Real.log Q) *
      (2 ^ (A + 1) * T / (Real.log T) ^ (A + 1) + 1 / Real.log 2) ≤
      (8 * 2 ^ (A + 1) + 8 / Real.log 2) * (T / (Real.log T) ^ A) := by
  have hLpos : 0 < Real.log T := by linarith
  have hden : 0 < (Real.log T) ^ A := Real.rpow_pos_of_pos hLpos A
  have hTpos : 0 < T := by
    have hleft : 0 < (Real.log T) ^ (A + 1) := Real.rpow_pos_of_pos hLpos _
    linarith [hpower]
  have hpow : (Real.log T) ^ (A + 1) = (Real.log T) ^ A * Real.log T := by
    rw [Real.rpow_add hLpos]
    simp
  have hscaled : Real.log T ≤ T / (Real.log T) ^ A := by
    apply (le_div_iff₀ hden).2
    calc
      Real.log T * (Real.log T) ^ A = (Real.log T) ^ (A + 1) := by
        rw [hpow]
        ring
      _ ≤ T := hpower
  have hfactor : 4 * (1 + Real.log Q) ≤ 8 * Real.log T := by
    nlinarith [hL, hQ]
  have hbase : 0 ≤ 2 ^ (A + 1) * T / (Real.log T) ^ (A + 1) := by
    positivity
  have hconst : 0 ≤ 1 / Real.log 2 := by positivity
  have hterm1 :
      8 * Real.log T * (2 ^ (A + 1) * T / (Real.log T) ^ (A + 1)) =
        8 * 2 ^ (A + 1) * (T / (Real.log T) ^ A) := by
    rw [hpow]
    field_simp
    <;> ring
  calc
    _ ≤ 8 * Real.log T *
        (2 ^ (A + 1) * T / (Real.log T) ^ (A + 1) + 1 / Real.log 2) :=
          mul_le_mul_of_nonneg_right hfactor (add_nonneg hbase hconst)
    _ = 8 * 2 ^ (A + 1) * (T / (Real.log T) ^ A) +
        (8 / Real.log 2) * Real.log T := by
          rw [mul_add, hterm1]
          ring
    _ ≤ 8 * 2 ^ (A + 1) * (T / (Real.log T) ^ A) +
        (8 / Real.log 2) * (T / (Real.log T) ^ A) := by
          gcongr
    _ = (8 * 2 ^ (A + 1) + 8 / Real.log 2) *
        (T / (Real.log T) ^ A) := by ring

#print axioms li_recenter_harmonic_absorption
