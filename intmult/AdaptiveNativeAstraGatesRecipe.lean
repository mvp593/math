/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativeAstraGatesEntries
import AdaptiveNativeAstraPivotMerged

/-! The address used by each `Recipe.walk` route is exactly the physical
column read by the chronological singleton programs and free reindexings.
No claim of implementing free steps on tape. -/
namespace AdaptiveTape.NativeAstraChart.Slab.Wing.Group.Slice
open OAI.Computability.NearSquareRoot.Interchange
open NativeLiveFrame NativeLiveFrame.Radices NativeStrideGather NativeFourier
open InterchangeFrameExec Layout Walk AstraPivot.Physical
noncomputable section
set_option maxHeartbeats 480000
set_option synthInstance.maxSize 512
variable {cutoff parameter : ℕ} (H : Ready cutoff parameter) (i : WidePacket cutoff)
attribute [local instance] prime

abbrev recipeAddress (op : Instr H i) := AstraPivot.Recipe.back
  (shape (reserve_eq H i)) (modulus_spec parameter i).2 op

variable (b : BatchIx H i) (u : Fin (pre (Jb H i))) (v : Lab parameter i)
  (r : Fin (B H i).R) (c : Fin (B H i).C)

include b v in
theorem read_recipe (x : Cell H i) (op : Instr H i) (t : Fin (T (Jb H i))) (p : ℕ) :
    (walk H i x (emit H i op)).atF p (site (sub H i u r c) t) =
      x.atF p (site (sub H i u r c) (recipeAddress H i op t)) := by
  obtain ⟨g,s,z,rfl⟩ := AstraPivot.loc_surj (shape (reserve_eq H i)) t
  exact (route_read H i b u v r c g s x op z p).trans
    (congrArg (fun t => x.atF p (site (sub H i u r c) t))
      (AstraPivot.Recipe.back_at (shape (reserve_eq H i)) (modulus_spec parameter i).2 g s op z).symm)

#print axioms read_recipe
end
end AdaptiveTape.NativeAstraChart.Slab.Wing.Group.Slice
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
