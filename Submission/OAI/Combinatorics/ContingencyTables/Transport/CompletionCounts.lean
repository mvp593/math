-- Repacked for the Big O Speedrun verifier (Submission layout, issue #321); see README.md.
import Submission.OAI.Combinatorics.ContingencyTables.Sampling.PaddedCompletions
import Submission.ContingencyTablesStatement

namespace OAI

/-!
# The literal zero-penalty sum counts residual completions

Finite balanced large-cell assignments are represented by bounded natural
matrices supported on the large cells. The zero-penalty predicate is
equivalent to the actual padded residual table equations. An explicit
entry bound proves when the formal capacities exclude no completion.
-/

namespace ContingencyTables.CompletionCounts

open scoped BigOperators Classical
open RowColumnPenalties PaddedCompletions NestedPenaltyApplication

variable {I J : Type*} [Fintype I] [Fintype J]






















/-- The first manuscript's actual supported padded-completion weight,
with its dimension allowance, padding, threshold and formal capacity. -/
noncomputable def firstPaperWeight (r : I → ℕ) (c : J → ℕ) (X Y : I → J → ℕ) : ℝ :=
  let d := dimensionAllowance (I := I) (J := J)
  let L := d^12
  let U := d^20
  let small := firstPaperSmall r c U
  let B := paperCapacity small r d L U
  if OriginalResidualsNonnegative small B X Y r c then
    (Fintype.card (LargeCompletion small (fun i => r i-smallRow small X i+rowLargeCount small i*L)
      (fun j => c j-smallColumn small B Y j+columnLargeCount small j*L)):ℝ) else 0

noncomputable def firstPaperHardSum (r : I → ℕ) (c : J → ℕ) (X Y : I → J → ℕ) : ℝ :=
  let d := dimensionAllowance (I := I) (J := J)
  let L := d^12
  let U := d^20
  let small := firstPaperSmall r c U
  let B := paperCapacity small r d L U
  ∑ a : Assignment small B, if fullPenalty small B X Y (assignmentMatrix a) r c L=0 then 1 else 0

/-- This identifies the actual finite zero-penalty large-assignment sum
with the original supported completion count, on every small profile. -/
theorem firstPaperHardSum_eq_weight (r : I → ℕ) (c : J → ℕ) (X Y : I → J → ℕ)
    (hX : ∀ i j, firstPaperSmall r c (dimensionAllowance (I := I) (J := J)^20) i j=true →
      X i j ≤ dimensionAllowance (I := I) (J := J)^20)
    (hY : ∀ i j, firstPaperSmall r c (dimensionAllowance (I := I) (J := J)^20) i j=true →
      Y i j ≤ dimensionAllowance (I := I) (J := J)^20) :
    firstPaperHardSum r c X Y=firstPaperWeight r c X Y := by
  apply hard_count_eq
  · intro i j hij
    simpa only [paperCapacity,hij,ite_true] using hX i j hij
  · intro i j hij
    simpa only [paperCapacity,hij,ite_true] using hY i j hij
  · exact paper_capacity_excludes_none _ X r _ _ _ dimension_le_allowance

end ContingencyTables.CompletionCounts

end OAI
