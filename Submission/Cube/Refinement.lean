/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import Submission.Cube.Final

/-! A strict numerical specialization of Bebel's existing cube theorem. Both integers
have 41 decimal digits. The decimal limit for each integer on the board is 40. Numerical inequalities follow the interval proof in Cube.Numerics. -/

namespace Cube.Refinement
open Cube.Numerics Multiscale OAI.PowerSaving Filter Asymptotics
noncomputable section

def coef : ℝ := (38866139370731116040657864345041490035460 : ℝ) / 17605669937400451576319099152870000633309

private lemma two_sub_sqrt_two_local : 2 * (1 - 1 / Real.sqrt 2) = 2 - Real.sqrt 2 := by
  have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have h0 : Real.sqrt 2 ≠ 0 := by positivity
  field_simp
  linear_combination h2

open AdaptiveDFT.OptimalCoefficientNumerics (logUpper) in
theorem threshold_lt : cubeC < coef := by
  have hF := Multiscale.Numerics.Finf_gt
  have hF0 := Multiscale.Policy.Finf_pos
  have h2 := sqrt_two_lt
  let q := coef
  have hFL0 : (0 : ℝ) < 1 / logUpper - Multiscale.Numerics.logRatioUpper / (2 * Multiscale.Numerics.logThreeLower ^ 2) := by
    norm_num [logUpper, Multiscale.Numerics.logRatioUpper, Multiscale.Numerics.logThreeLower]
  have hnum : 1 < q ^ 2 * (6 - 4 * sqrtTwoUpper) *
      (1 / logUpper - Multiscale.Numerics.logRatioUpper / (2 * Multiscale.Numerics.logThreeLower ^ 2)) := by
    dsimp [q, coef]
    norm_num [sqrtTwoUpper, logUpper, Multiscale.Numerics.logRatioUpper, Multiscale.Numerics.logThreeLower]
  have hq0 : (0 : ℝ) < q := by norm_num [q, coef]
  have hs6 : (0 : ℝ) < 6 - 4 * sqrtTwoUpper := by norm_num [sqrtTwoUpper]
  have hs2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have ht0 : 0 < 2 - Real.sqrt 2 := by nlinarith [Real.sqrt_nonneg 2]
  have hsF0 : 0 < Real.sqrt Multiscale.Policy.Finf := Real.sqrt_pos.2 hF0
  have hsF : Real.sqrt Multiscale.Policy.Finf ^ 2 = Multiscale.Policy.Finf := Real.sq_sqrt hF0.le
  have hsq : (q * ((2 - Real.sqrt 2) * Real.sqrt Multiscale.Policy.Finf)) ^ 2 =
      q ^ 2 * (6 - 4 * Real.sqrt 2) * Multiscale.Policy.Finf := by
    have h62 : (2 - Real.sqrt 2) ^ 2 = 6 - 4 * Real.sqrt 2 := by nlinarith
    rw [mul_pow, mul_pow, hsF, h62]; ring
  have hA : q ^ 2 * (6 - 4 * sqrtTwoUpper) ≤ q ^ 2 * (6 - 4 * Real.sqrt 2) :=
    mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have hB : q ^ 2 * (6 - 4 * sqrtTwoUpper) *
      (1 / logUpper - Multiscale.Numerics.logRatioUpper / (2 * Multiscale.Numerics.logThreeLower ^ 2)) ≤
      q ^ 2 * (6 - 4 * Real.sqrt 2) * Multiscale.Policy.Finf :=
    mul_le_mul hA hF.le hFL0.le (by nlinarith)
  have hkey : (1 : ℝ) ^ 2 < (q * ((2 - Real.sqrt 2) * Real.sqrt Multiscale.Policy.Finf)) ^ 2 := by
    rw [hsq]; linarith
  have hlt : 1 < q * ((2 - Real.sqrt 2) * Real.sqrt Multiscale.Policy.Finf) :=
    lt_of_pow_lt_pow_left₀ 2 (by positivity) hkey
  unfold cubeC
  rw [two_sub_sqrt_two_local, div_lt_iff₀ (by positivity)]
  exact hlt


theorem improves_fraction : coef < (cubeUpper : ℝ) := by
  norm_num [coef, cubeUpper]

theorem exact_dft :
    ∃ order solve W, DFTProgram order solve W ∧
      (fun n : ℕ => (W n : ℝ)) =O[atTop]
        (fun n : ℕ => (n : ℝ) * Real.sqrt (Real.log (n : ℝ)) *
          Real.exp (coef * Real.sqrt (Real.log (Real.log (n : ℝ))))) := by
  obtain ⟨c, hc, hc'⟩ := exists_between threshold_lt
  let I := Cube.Final.toInputs (Cube.Final.stages_of Cube.PlanAssemble.stage_assemble')
    Cube.Final.bankFields
  obtain ⟨planner, solve, W, hprog, hwork, _⟩ :=
    AdaptiveEnvelope.dft_of_root_free_walsh_margins (TopLevel.pos_of_gt hc).le
      (TopLevel.rootFreeKernel_cube c hc I)
  exact ⟨planner, solve, W, hprog, hwork _ hc'⟩

/-- The worst-case work divided by the envelope submitted in issue 241 tends to zero. -/
theorem little_o_submitted :
    ∃ order solve W, DFTProgram order solve W ∧
      (fun n : ℕ => (W n : ℝ)) =o[atTop]
        (fun n : ℕ => (n : ℝ) * Real.sqrt (Real.log (n : ℝ)) *
          Real.exp ((cubeUpper : ℝ) * Real.sqrt (Real.log (Real.log (n : ℝ))))) := by
  obtain ⟨planner, solve, W, hprog, hwork⟩ := exact_dft
  let t (n : ℕ) := Real.sqrt (Real.log (Real.log (n : ℝ)))
  have ht : Tendsto t atTop atTop :=
    Real.tendsto_sqrt_atTop.comp
      (Real.tendsto_log_atTop.comp (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop))
  have hgap : Tendsto (fun n => ((cubeUpper : ℝ) - coef) * t n) atTop atTop :=
    (tendsto_const_mul_atTop_of_pos (sub_pos.mpr improves_fraction)).2 ht
  have he : (fun n => Real.exp (coef * t n)) =o[atTop]
      (fun n => Real.exp ((cubeUpper : ℝ) * t n)) :=
    Real.isLittleO_exp_comp_exp_comp.mpr (by simpa only [sub_mul] using hgap)
  exact ⟨planner, solve, W, hprog, hwork.trans_isLittleO
    ((isBigO_refl (fun n : ℕ => (n : ℝ) * Real.sqrt (Real.log (n : ℝ))) atTop).mul_isLittleO he)⟩

end
end Cube.Refinement

#print axioms Cube.Refinement.exact_dft
#print axioms Cube.Refinement.little_o_submitted
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
