/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import Submission.CriticalLineZerosStatement
import Submission.GRH.Main
import Submission.Improved.PublicWire

namespace Race

/-- Unconditional cumulative lower bound for simple critical-line zeros at
`357507304417251/500000000000000 = 0.715014608834502`. Extending Kristian Muri Knausgård's
Titan20 certificate (with NovaraX re-rounded Gram factors) through degree 16
gives the distinct-zero proportion `857507304417251/1000000000000000`.
Part68 converts this to a simple-zero bound, and
PublicWire uses the formal GRH proof to place the zeros on the critical line. -/
theorem bound : BigOSpeedrun.CriticalLineZeros.Bound ((357507304417251 : ℚ) / 500000000000000) := by
  unfold BigOSpeedrun.CriticalLineZeros.Bound
  intro ε hε
  obtain ⟨T₀, hT₀⟩ := simple_zeta_zeros_improved_cumulative ε hε
  refine ⟨T₀, fun T hT => ?_⟩
  convert hT₀ T hT using 1 <;> norm_num

/-- The weaker Bui–Heath-Brown `19/27` cumulative bound, as a corollary of the
improved `357507304417251/500000000000000` bound above (monotonicity in the constant). -/
theorem bound_19_27 : BigOSpeedrun.CriticalLineZeros.Bound ((19 : ℚ) / 27) := by
  unfold BigOSpeedrun.CriticalLineZeros.Bound
  intro ε hε
  obtain ⟨T₀, hT₀⟩ := simple_zeta_zeros_improved_cumulative ε hε
  refine ⟨T₀, fun T hT => ?_⟩
  have h19 : (19 : ℝ) / 27 ≤ 357507304417251 / 500000000000000 := by norm_num
  have h := hT₀ T hT
  have hN : (0 : ℝ) ≤ (Ncount 0 T : ℝ) := by positivity
  linarith [mul_le_mul_of_nonneg_right h19 hN]

end Race

#print axioms Race.bound
#print axioms Race.bound_19_27
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
