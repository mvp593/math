-- Repacked for the Big O Speedrun verifier (Submission layout, issue #321); see README.md.
import Submission.OAI.Combinatorics.ContingencyTables.Sampling.FirstPaperPhysicalMarginal
import Submission.OAI.Combinatorics.ContingencyTables.Sampling.RepairFibres
import Submission.ContingencyTablesStatement

namespace OAI

/-! # Completion-retaining fibres of the literal hard marginal

Each physical large-cell assignment with zero penalty is exactly one pair
of full row and column views. The retained small profile is prescribed,
while large entries agree. No completion multiplicity is discarded.
-/

namespace ContingencyTables.PhysicalCompletionFibres

open scoped BigOperators Classical
open LargePairEnumeration PhysicalLargeProfiles RowColumnPenalties
open FirstPaperPhysicalMarginal PaddedCompletions NestedPenaltyApplication

variable {I J : Type*} [Fintype I] [Fintype J]









/-- Forgetting the retained profile loses no information on a bounded
injective family of profiles. In particular all later fibre sums count
full state/completion pairs exactly once. -/
theorem fibre_projection_injective {S : Type*}
    (small : I → J → Bool) (B : I → J → ℕ)
    (r rbar : I → ℕ) (c cbar : J → ℕ) (p : S → SmallProfile small)
    (hp : Function.Injective p) (hbox : ∀ s u, p s u ≤ B u.1.val.1 u.1.val.2) :
    Function.Injective (fun a : (s : S) × CompletionFibre small B r rbar c cbar (p s) =>
      a.2.val) := by
  rintro ⟨s,X⟩ ⟨t,Y⟩ he
  have hst : s=t := by
    apply hp
    funext u
    rcases u with ⟨⟨⟨i,j⟩,hs⟩,b⟩
    cases b
    · have hx := congrArg (fun Z : RowColumnPair rbar cbar => Z.val.1 i j) he
      rw [(X.property.2.2.1 i j hs).1,(Y.property.2.2.1 i j hs).1] at hx
      exact hx
    · have hq := congrArg (fun Z : RowColumnPair rbar cbar => Z.val.2 i j) he
      rw [(X.property.2.2.1 i j hs).2,(Y.property.2.2.1 i j hs).2] at hq
      have hx := hbox s (⟨(i,j),hs⟩,true)
      have hy := hbox t (⟨(i,j),hs⟩,true)
      dsimp only at hx hy
      omega
  subst t
  congr 1
  exact Subtype.ext he

end ContingencyTables.PhysicalCompletionFibres

end OAI
