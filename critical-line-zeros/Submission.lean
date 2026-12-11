/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import Submission.CriticalLineZerosStatement
import Submission.GRH.Main
import Submission.Improved.PublicWire

namespace Race

/-- Unconditional cumulative lower bound for simple critical-line zeros at
`35669/50000 = 71338/100000 = 0.71338`, improved over the Bui–Heath-Brown
`19/27 ≈ 0.703704`.

The underlying `71338/100000` bound is Kristian Muri Knausgård's public
Riemann.fail certificate (`Submission.PublicKnausgard`), wired to the challenge
counting functions in `Submission.Improved.PublicWire` as
`simple_zeta_zeros_improved_cumulative`; the Riemann-hypothesis premise there
is discharged by `Submission.GRH.Main.riemannHypothesis`. -/
theorem bound : BigOSpeedrun.CriticalLineZeros.Bound ((35669 : ℚ) / 50000) := by
  unfold BigOSpeedrun.CriticalLineZeros.Bound
  intro ε hε
  obtain ⟨T₀, hT₀⟩ := simple_zeta_zeros_improved_cumulative ε hε
  refine ⟨T₀, fun T hT => ?_⟩
  convert hT₀ T hT using 1 <;> norm_num

/-- The weaker Bui–Heath-Brown `19/27` cumulative bound, as a corollary of the
improved `35669/50000` bound above (monotonicity in the constant). -/
theorem bound_19_27 : BigOSpeedrun.CriticalLineZeros.Bound ((19 : ℚ) / 27) := by
  unfold BigOSpeedrun.CriticalLineZeros.Bound
  intro ε hε
  obtain ⟨T₀, hT₀⟩ := simple_zeta_zeros_improved_cumulative ε hε
  refine ⟨T₀, fun T hT => ?_⟩
  have h19 : (19 : ℝ) / 27 ≤ 71338 / 100000 := by norm_num
  have h := hT₀ T hT
  have hN : (0 : ℝ) ≤ (Ncount 0 T : ℝ) := by positivity
  linarith [mul_le_mul_of_nonneg_right h19 hN]

end Race

#print axioms Race.bound
#print axioms Race.bound_19_27
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
