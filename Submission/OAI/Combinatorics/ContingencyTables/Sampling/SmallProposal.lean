-- Repacked for the Big O Speedrun verifier (Submission layout, issue #321); see README.md.
import Submission.OAI.Combinatorics.ContingencyTables.Sampling.SmallChainBudget
import Mathlib.Data.Nat.Log
import Submission.ContingencyTablesStatement

namespace OAI

/-! # The manuscript's exact dyadic small-chain proposal -/

namespace ContingencyTables




lemma smallProposal_poincare_budget (d : ℕ) (hd : 14 ≤ d) :
    2*(770*(d:ℝ)^4*((d^20:ℕ):ℝ)^6)/smallProposal d ≤ (d:ℝ)^160 := by
  have hp := smallProposal_bounds d (by omega)
  have hd0 : (0:ℝ) < d := by exact_mod_cast (show 0 < d by omega)
  have hrecip : 1/smallProposal d ≤ 64*(d:ℝ)^2 := by
    apply (div_le_iff₀ hp.1).mpr
    have hh := (div_le_iff₀ (show (0:ℝ) < 64*(d:ℝ)^2 by positivity)).mp hp.2.1
    nlinarith
  calc
    _ = (2*(770*(d:ℝ)^4*((d^20:ℕ):ℝ)^6))*(1/smallProposal d) := by ring
    _ ≤ (2*(770*(d:ℝ)^4*((d^20:ℕ):ℝ)^6))*(64*(d:ℝ)^2) :=
      mul_le_mul_of_nonneg_left hrecip (by positivity)
    _ = 128*(d:ℝ)^2*(770*(d:ℝ)^4*((d^20:ℕ):ℝ)^6) := by ring
    _ ≤ _ := small_chain_poincare_constant d hd

end ContingencyTables

end OAI
