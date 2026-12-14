-- Repacked for the Big O Speedrun verifier (Submission layout, issue #321); see README.md.
import Submission.OAI.Combinatorics.ContingencyTables.Sampling.PhysicalResidualMargins
import Submission.OAI.Combinatorics.ContingencyTables.Transport.TableReindex
import Mathlib.Logic.Equiv.Option
import Submission.ContingencyTablesStatement

namespace OAI

/-! # Fixed reference row and column for the physical completion blocks -/

namespace ContingencyTables.SmallGraphProfiles

open scoped BigOperators Classical
open PhysicalCompletionFibres FirstPaperPhysicalMarginal CompletionCounts

universe u
variable {I J : Type u} [Fintype I] [Fintype J] [LinearOrder I] [LinearOrder J]





/-- A single pair of reference indices, fixed independently of the state,
reindexes every actual completion block and retains its exact count. -/
theorem physical_weight_reference_block (r : I → ℕ) (c : J → ℕ) (U L : ℕ) (B : I → J → ℕ)
    (i₀ : LargeRows r U) (j₀ : LargeColumns c U)
    (z : PhysicalStates (firstPaperSmall r c U) B r c L)
    (hcap : ∀ i j,firstPaperSmall r c U i j=false →
      (∑ k,residualRows (firstPaperSmall r c U) B r c L z k) ≤ B i j) :
    hardMarginal (firstPaperSmall r c U) B r c L (physicalProfile _ B r c L z)=
      (Fintype.card (Table (referenceRows r c U L B i₀ z) (referenceColumns r c U L B j₀ z)):ℝ) := by
  rw [physical_weight_rectangle r c U L B z hcap]
  convert congrArg (fun n : ℕ => (n:ℝ)) (Fintype.card_congr
    (tableReindex (Equiv.optionSubtypeNe i₀) (Equiv.optionSubtypeNe j₀)
      (fun i : LargeRows r U => residualRows (firstPaperSmall r c U) B r c L z i.val)
      (fun j : LargeColumns c U => residualColumns (firstPaperSmall r c U) B r c L z j.val))) using 1
  all_goals congr 3

end ContingencyTables.SmallGraphProfiles

end OAI
