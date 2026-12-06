/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import IntegerFactoring.PreliminaryCoefficients
import Mathlib.Data.Rat.Floor
import Mathlib.Tactic

namespace IntegerFactoring

/-- The executable rounding equals the rational floor formula, including
the choice at a tie. -/
theorem nearestResidue_eq_floor {step den : Nat} (hs : 0 < step) (hd : 0 < den)
    (residue : Nat) (num : Int) :
    nearestResidue step residue num den =
      (residue : Int) + (step : Int) * ⌊((num : ℚ) / den - residue) / step + 1 / 2⌋ := by
  have hs' : (0 : ℚ) < step := by exact_mod_cast hs
  have hd' : (0 : ℚ) < den := by exact_mod_cast hd
  have hy : ((2 * (num - Int.ofNat residue * Int.ofNat den) + Int.ofNat (step * den) : Int) : ℚ) /
      ((2 * step * den : Nat) : ℚ) = ((num : ℚ) / den - residue) / step + 1 / 2 := by
    simp only [Int.ofNat_eq_natCast, Int.cast_add, Int.cast_sub, Int.cast_mul, Int.cast_natCast,
      Int.cast_ofNat, Nat.cast_mul, Nat.cast_ofNat]
    field_simp [hs'.ne', hd'.ne']
  rw [nearestResidue, floorDivNat_spec]
  simp only [Int.ofNat_eq_natCast] at hy ⊢
  rw [← Rat.floor_intCast_div_natCast, hy]

/-- Rounding to the arithmetic progression incurs at most half a step of error. -/
theorem nearestResidue_error {step den : Nat} (hs : 0 < step) (hd : 0 < den)
    (residue : Nat) (num : Int) :
    |(nearestResidue step residue num den : ℚ) - (num : ℚ) / den| ≤ (step : ℚ) / 2 := by
  let x := (num : ℚ) / den
  let y := (x - residue) / step + 1 / 2
  have hs' : (0 : ℚ) < step := by exact_mod_cast hs
  have hscale : y * (step : ℚ) = x - residue + (step : ℚ) / 2 := by
    dsimp [y]
    rw [add_mul, div_mul_cancel₀ _ hs'.ne']
    ring
  have lo := mul_le_mul_of_nonneg_right (Int.floor_le y) hs'.le
  have hi := mul_lt_mul_of_pos_right (Int.lt_floor_add_one y) hs'
  rw [hscale] at lo hi
  rw [nearestResidue_eq_floor hs hd]
  change |(((residue : Int) + (step : Int) * ⌊y⌋ : Int) : ℚ) - x| ≤ _
  push_cast
  exact abs_le.mpr ⟨by linarith, by linarith⟩

end IntegerFactoring
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
