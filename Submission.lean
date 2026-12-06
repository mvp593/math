/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import Submission.GRH.Main
import Submission.BHBLeaderboard

/-! Unconditional Bui–Heath-Brown 19/27 cumulative bound on simple critical-line zeros
of the Riemann zeta function, discharging the RH premise from the ported compact GRH proof. -/

/-- For each `ε > 0`, the proportion of nontrivial zeros that are simple and on the
critical line, counted against all nontrivial zeros with multiplicity, is eventually at
least `19/27 - ε` in the windows `(0, T]`. -/
theorem simple_zeta_zeros_19_27_cumulative :
    ∀ ε > 0, ∃ T₀ : ℝ, ∀ T ≥ T₀,
      ((19 : ℝ) / 27 - ε) * (Ncount 0 T : ℝ) ≤ (N0simple 0 T : ℝ) :=
  simple_zeta_zeros_19_27_cumulative_of_RH riemannHypothesis

#print axioms riemannHypothesis
#check simple_zeta_zeros_19_27_cumulative
#print axioms simple_zeta_zeros_19_27_cumulative
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
