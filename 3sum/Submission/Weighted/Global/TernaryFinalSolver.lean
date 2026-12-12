/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
/-
Adapted from proof-factory/3sum-bound, commit
8af82141280754b0c46d3dacb926426265da6f99. Apache-2.0.
Global caller migration for weighted caches and the new rational type.
This source is a proof obligation until it has passed Lean checking.
-/
import Submission.Weighted.GlobalBank
import Submission.Weighted.Global.TernaryProfileFastExecution

noncomputable section
namespace ThreeSum
open Light WeightedGlobalConcreteProfile

/-- The concrete hybrid executable solves the original distinct-position
task at every input size and supplied magnitude bound. -/
theorem weighted_ternary_hybrid_solves {κ : ℕ} (P : Profile κ) :
    Solves s3Task P.hybridProgram P.hybridMain P.hybridTime P.hybridNeed :=
  TernarySolverEndBridge.hybrid_solves P.fastExecution

/-- The original deterministic word-RAM benchmark, for every fixed
polynomial magnitude exponent, at the exact rational exponent 19202794081847423/10000000000000000. -/
theorem weighted_solved_in_target_time :
    EndStatement.ThreeSum.SolvedInTime (19202794081847423/10000000000000000 : Rat) := by
  apply TernaryEndBridge.endStatement_of_solvers (by norm_num : (0:ℚ)≤19202794081847423/10000000000000000)
  intro κ
  let P:=profile κ
  exact ⟨P.hybridProgram,P.hybridMain,P.hybridTime,P.hybridNeed,
    weighted_ternary_hybrid_solves P,P.hybrid_polyNeed,by simpa only [Rat.cast_div,Rat.cast_ofNat] using P.hybrid_time_target⟩

end ThreeSum
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
