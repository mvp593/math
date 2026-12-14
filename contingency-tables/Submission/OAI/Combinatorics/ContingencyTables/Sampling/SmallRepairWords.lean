-- Repacked for the Big O Speedrun verifier (Submission layout, issue #321); see README.md.
import Submission.OAI.Combinatorics.ContingencyTables.Sampling.PhysicalRepairMass
import Submission.OAI.Combinatorics.ContingencyTables.Transport.WordContextVariance
import Submission.ContingencyTablesStatement

namespace OAI

/-! # Actual positive defects repair to the physical transversal words -/

namespace ContingencyTables.SmallGraphProfiles

open scoped Classical
open SmallContextCoordinates SmallContextFibres PhysicalCompletionFibres FirstPaperProfiles
open FirstPaperPhysicalMarginal PaddedCompletions CompletionCounts
open SmallContextEnumeration RowMajorEnumeration

universe u

variable {I J : Type u} [Fintype I] [Fintype J] [LinearOrder I] [LinearOrder J]








theorem repairWord_weight (r : I → ℕ) (c : J → ℕ) (U L : ℕ) (B : I → J → ℕ)
    (hB : ∀ i j,firstPaperSmall r c U i j=true → B i j=U)
    (hcap : ∀ T : ResidualTables (firstPaperSmall r c U) r c
      (fun i => r i+rowLargeCount (firstPaperSmall r c U) i*L)
      (fun j => c j+columnLargeCount (firstPaperSmall r c U) j*L),∀ i j,T.val.val i j ≤ B i j)
    (z : PositiveDefects (firstPaperSmall r c U) B r c L) :
    hardMarginal (firstPaperSmall r c U) B r c L (naturalProfile z.val) ≤
      wordWeight (firstPaperSmall r c U) B r c L U (repairWord r c U L B hB z) := by
  unfold wordWeight
  rw [repairWord_profile]
  exact physical_repair_weight_le r c U L B hB (naturalProfile z.val) (naturalProfile_bounded z.val)
    _ _ (defectLabels _ B r c L z).1.property (defectLabels _ B r c L z).2.property
    (defectLabels_spec _ B r c L z) hcap z.property.2


end ContingencyTables.SmallGraphProfiles

end OAI
