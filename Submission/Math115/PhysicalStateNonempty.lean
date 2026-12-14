/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
-- Repacked for the Big O Speedrun verifier (Submission layout, issue #321); see README.md.
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
/-
SPDX-License-Identifier: Apache-2.0
Ordinary equal-total margins supply a positive physical state at free scales.
-/
import Submission.Math115.ReducedAllSmallChain
import Submission.ContingencyTablesStatement

namespace Math115.PhysicalStateNonempty

open OAI.ContingencyTables OAI.CommonBasesFPRAS
open scoped BigOperators Classical
open ReducedSmallChain ReducedAllSmallChain
open PhysicalCompletionFibres FirstPaperProfiles FirstPaperPhysicalMarginal
open PaddedCompletions CompletionCounts SmallContextCoordinates SmallContextFibres
open SmallContextEnumeration RowMajorEnumeration SmallGraphProfiles

universe u
variable {I J : Type u} [Fintype I] [Fintype J] [LinearOrder I] [LinearOrder J]





/-- The actual automatically selected ideal chain from equal total margins. -/
noncomputable def feasibleReducedChain (r : I → ℕ) (c : J → ℕ)
    (htotal : ∑ i, r i = ∑ j, c j) : FiniteChain (ReducedStates r c) := by
  letI := states_nonempty r c (reducedU (I := I) (J := J))
    (reducedL (I := I) (J := J)) htotal
  exact reducedSelectedChain r c

/-- The feasible chain keeps the actual completion-weight stationary law. -/
theorem feasibleReducedChain_pi (r : I → ℕ) (c : J → ℕ)
    (htotal : ∑ i, r i = ∑ j, c j) (z : ReducedStates r c) :
    (feasibleReducedChain r c htotal).π z =
      weight r c (reducedU (I := I) (J := J)) (reducedL (I := I) (J := J)) z /
        (∑ y, weight r c (reducedU (I := I) (J := J)) (reducedL (I := I) (J := J)) y) := by
  letI := states_nonempty r c (reducedU (I := I) (J := J))
    (reducedL (I := I) (J := J)) htotal
  exact selectedChain_pi r c _ _ z

/-- No reference or nonempty-state assumption remains for ordinary margins. -/
theorem feasibleReducedChain_poincare_d25 (r : I → ℕ) (c : J → ℕ)
    (htotal : ∑ i, r i = ∑ j, c j) (H : ReducedStates r c → ℝ) :
    (feasibleReducedChain r c htotal).variance H ≤
      ((1024 * 47^4 : ℝ) * (dimensionAllowance (I := I) (J := J) : ℝ)^25) *
        (feasibleReducedChain r c htotal).energy H := by
  letI := states_nonempty r c (reducedU (I := I) (J := J))
    (reducedL (I := I) (J := J)) htotal
  exact reducedSelectedChain_poincare_d25 r c H

end Math115.PhysicalStateNonempty
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
