-- Repacked for the Big O Speedrun verifier (Submission layout, issue #321); see README.md.
import Submission.OAI.Combinatorics.ContingencyTables.Sampling.PhysicalGraphVertices
import Submission.OAI.Combinatorics.ContingencyTables.Sampling.RepairResiduals
import Submission.ContingencyTablesStatement

namespace OAI

/-! # Literal small-profile repair and its typewise inverse -/

namespace ContingencyTables.SmallGraphProfiles

open scoped Classical
open SmallContextCoordinates SmallContextFibres PhysicalCompletionFibres FirstPaperProfiles

universe u

variable {I J : Type u} [LinearOrder I] [LinearOrder J]



lemma repairedProfile_bounded (small : I → J → Bool) (B : I → J → ℕ)
    (z : SmallProfile small) (s t : I×J)
    (hcap : ∀ a : Cells small,repairMatrix (smallView small z false) s t a.val.1 a.val.2 ≤ B a.val.1 a.val.2) :
    ∀ a,repairedProfile small B z s t a ≤ B a.1.val.1 a.1.val.2 := by
  rintro ⟨a,b⟩
  cases b
  · exact hcap a
  · exact Nat.sub_le _ _

lemma repairedProfile_balanced (small : I → J → Bool) (B : I → J → ℕ)
    (z : SmallProfile small) (s t : I×J)
    (hcap : ∀ a : Cells small,repairMatrix (smallView small z false) s t a.val.1 a.val.2 ≤ B a.val.1 a.val.2) :
    Balanced small B (repairedProfile small B z s t) := by
  intro i j
  cases hij : small i j
  · simp only [smallView,smallQ,hij,Bool.false_eq_true,↓reduceDIte]
  · simp only [smallView,smallQ,hij,dite_eq_left,repairedProfile,Bool.false_eq_true,↓reduceIte]
    exact (Nat.sub_sub_self (hcap ⟨(i,j),hij⟩)).symm


end ContingencyTables.SmallGraphProfiles

end OAI
