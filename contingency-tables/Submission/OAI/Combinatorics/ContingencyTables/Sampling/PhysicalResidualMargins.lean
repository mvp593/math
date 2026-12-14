-- Repacked for the Big O Speedrun verifier (Submission layout, issue #321); see README.md.
import Submission.OAI.Combinatorics.ContingencyTables.Sampling.FirstPaperPhysicalVariance
import Submission.OAI.Combinatorics.ContingencyTables.Transport.RectangleCompletions
import Submission.ContingencyTablesStatement

namespace OAI

/-! # Literal padded residual completions of each positive physical state -/

namespace ContingencyTables.SmallGraphProfiles

open scoped BigOperators Classical
open SmallContextCoordinates SmallContextFibres PhysicalCompletionFibres FirstPaperProfiles
open FirstPaperPhysicalMarginal CompletionCounts PaddedCompletions

universe u
variable {I J : Type u} [Fintype I] [Fintype J] [LinearOrder I] [LinearOrder J]








/-- Thus the marginal used by the variance proof is exactly the number
of ordinary tables on the large rectangle, including empty rectangles. -/
theorem physical_weight_rectangle (r : I → ℕ) (c : J → ℕ) (U L : ℕ) (B : I → J → ℕ)
    (z : PhysicalStates (firstPaperSmall r c U) B r c L)
    (hcap : ∀ i j,firstPaperSmall r c U i j=false →
      (∑ k,residualRows (firstPaperSmall r c U) B r c L z k) ≤ B i j) :
    hardMarginal (firstPaperSmall r c U) B r c L (physicalProfile _ B r c L z)=
      (Fintype.card (Table
        (fun i : {i // U ≤ r i} => residualRows (firstPaperSmall r c U) B r c L z i.val)
        (fun j : {j // U ≤ c j} => residualColumns (firstPaperSmall r c U) B r c L z j.val)):ℝ) := by
  rw [physical_weight_completions _ B r c L z hcap]
  convert congrArg (fun n : ℕ => (n:ℝ)) (Fintype.card_congr (rectangleCompletionEquiv (firstPaperSmall r c U)
    (fun i => U ≤ r i) (fun j => U ≤ c j) (firstPaperSmall_false_iff r c U)
    (residualRows _ B r c L z) (residualColumns _ B r c L z)
    (physical_residual_row_zero r c U L B z hcap)
    (physical_residual_column_zero r c U L B z hcap))) using 1
  all_goals
    congr 3
    all_goals exact Subsingleton.elim _ _

end ContingencyTables.SmallGraphProfiles

end OAI
