/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import Main
import UpstreamDriver
import IntegerFactoring.PaddedDivisorSearch

namespace IntegerFactoring

open Groundwork

/-- Instantiate the executable correctness theorem with the critical-line
proof at the pinned GRH revision. -/
theorem scheduledFactoringMinimum_exists_correct :
    ∃ threshold k : Nat, ∀ n : Nat, scheduledFactoringMinimum threshold k n = n.minFac :=
  scheduledFactoringMinimum_of_critical_line LFunction_eq_zero_re

/-- The machine assembly uses the actual fuel-bounded candidate evaluator
and its deterministic agreement with the factored cofactor schedule. -/
theorem factoring_twoThirds : TwoThirdsBound := by
  obtain ⟨threshold, k, hdivisor⟩ := scheduledFactoringDivisor_of_critical_line LFunction_eq_zero_re
  refine twoThirds_of_paddedCandidates 480000 threshold k le_rfl
    evaluateFactoringCandidateWithFuel recoverFactoringOrder evaluateFactoringCandidateWithFuel_polyT ?_ hdivisor
  intro n m hm hmn a ha p _
  exact evaluateFactoringCandidateWithFuel_eq_on_cofactors le_rfl hm hmn ha p

end IntegerFactoring

#print axioms IntegerFactoring.scheduledFactoringMinimum_exists_correct
#print axioms IntegerFactoring.factoring_twoThirds
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
