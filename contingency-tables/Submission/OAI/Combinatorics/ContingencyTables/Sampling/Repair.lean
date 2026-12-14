-- Repacked for the Big O Speedrun verifier (Submission layout, issue #321); see README.md.
import Submission.OAI.Combinatorics.ContingencyTables.Sampling.SmallEntries
import Submission.ContingencyTablesStatement

namespace OAI

/-!
# Repair of a defect with its large completion

The two full matrices give the row and column views, agreeing at all
large cells. Moving one unit from the positive cell to the crossing cell
and resetting the column view preserves the enlarged margins. This is the
joint-object injection underlying the repair in paper 200-01.
-/

namespace ContingencyTables

open Finset

variable {I J : Type*} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]










omit [Fintype I] [Fintype J] in
/-- Fixed defect labels make the repair injective on joint row/column
views, hence also on the state together with its large completion. -/
theorem repairMatrix_injective {x q y p : I → J → ℕ} {s t : I × J}
    (hx : IsDefect x q s t) (hy : IsDefect y p s t)
    (heq : repairMatrix x s t = repairMatrix y s t) : x = y ∧ q = p := by
  have hxy : x = y := by
    funext i j
    have h := congrArg (fun X : I → J → ℕ => (X i j : ℤ)) heq
    rw [repairMatrix_cast hx, repairMatrix_cast hy] at h
    simp only [transferInt] at h
    exact Int.natCast_inj.mp (by omega)
  refine ⟨hxy, ?_⟩
  funext i j
  apply Int.natCast_inj.mp
  rw [hx.2, hy.2, hxy]

end ContingencyTables

end OAI
