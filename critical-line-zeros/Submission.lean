/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import Submission.CriticalLineZerosStatement
import Submission.GRH.Main
import Submission.Improved.PublicWire

namespace Race

/-- Unconditional cumulative lower bound for simple critical-line zeros at 19/27. -/
theorem bound : BigOSpeedrun.CriticalLineZeros.Bound ((19 : ℚ) / 27) := by
  unfold BigOSpeedrun.CriticalLineZeros.Bound
  intro ε hε
  obtain ⟨T₀, hT₀⟩ := simple_zeta_zeros_improved_cumulative ε hε
  refine ⟨T₀, fun T hT => le_trans ?_ (hT₀ T hT)⟩
  apply mul_le_mul_of_nonneg_right _ (Nat.cast_nonneg _)
  norm_num

end Race
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
