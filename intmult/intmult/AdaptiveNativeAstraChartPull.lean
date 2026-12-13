/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativeAstraChartAll
import AdaptiveNativeAstraChartGrouping

/-! The value produced by `native` in exactly the coordinates of
`Batch.pull` with `AstraPivot.Physical.grouping.head` and its own suffix
`Placement`. Applies to every batch, label, prefix, shift and clock. -/
namespace AdaptiveTape.NativeAstraChart.Slab.Wing.Group
open OAI.Computability.IntegerMultiplication Code Bits
open OAI.Computability.NearSquareRoot.Interchange
open NativeLiveFrame NativeLiveFrame.Radices NativeStrideGather NativeFourier
open NativeFourier.Axis InterchangeFrameExec Layout Walk AstraPivot.Physical
noncomputable section
set_option maxHeartbeats 570000
set_option synthInstance.maxSize 512
variable {cutoff parameter : ℕ} {H : Ready cutoff parameter} (F : Fleet H) (i : WidePacket cutoff)

private theorem at_ofFn {A : Type} {n : ℕ} (f : Fin n → A) (e : Fin n) :
    (List.ofFn f)[e.val]? = some (f e) := by
  rw [List.getElem?_eq_getElem (by simp),List.getElem_ofFn]

theorem request (e : Fin (cols (Jb H i))) :
    (F.masks.requests i)[e.val]? = some (F i e,label (Jb H i) e) := by
  simp only [Fleet.masks,items]; exact at_ofFn _ e

variable (b : BatchIx H i) (u : Fin (pre (Jb H i))) (v : Lab parameter i)
  (r : Fin (B H i).R) (c : Fin (B H i).C) (g : Fin (G (Jb H i))) (s : Fin (S (Jb H i)))

local instance prime (parameter : ℕ) (i : WidePacket cutoff) : Fact (NativeFourier.Batch.modulus parameter i).Prime :=
  ⟨(modulus_spec parameter i).1⟩

abbrev pull (z : LandAt H i) := (B H i).pull (physicalPlan H i).size
  (Wire.input (Jb H i) (Mod (parameter := parameter) i)) r
  (cat (cat ((grouping H i).head ((b,u),v)) c) (AstraPivot.loc (grouping H i).W.count g s z))

theorem source (z : LandAt H i) :
    (label (Jb H i) (col H i b v)).atF (Mod (parameter := parameter) i)
      (atLoc (reserve_eq H i) (sub H i u r c) g s z) = pull i b u v r c g s z := by
  refine (label_eq _ _ _ _).trans ?_
  exact congrArg (Signed.sourceBit (Jb H i) (Mod (parameter := parameter) i))
    (Fin.ext ((site_eq H i b u v r c g s z).symm) : _ = Fin.cast (Wire.preserved (Jb H i)).symm
      ((B H i).addr (physicalPlan H i).size (r,cat (cat ((grouping H i).head ((b,u),v)) c)
        (AstraPivot.loc (grouping H i).W.count g s z))))

abbrev left (z : LandAt H i) := Sweep.read (Mod (parameter := parameter) i)
  (((F.masks.plates.target.get i)[(col H i b v).val]?).getD [])
    (atLoc (reserve_eq H i) (sub H i u r c) g s z).val

theorem masked (z : LandAt H i) : left F i b u v r c g s z =
    let t := AstraPivot.Both.partialSwap (F i (col H i b v)) (z.1,z.2.2)
    pull i b u v r c g s (t.1,z.2.1,t.2) := by
  have hm := F.masks.read i (sub H i u r c) g s z.1 z.2.2 z.2.1 _ _
    (request F i (col H i b v)) (Mod (parameter := parameter) i)
  exact hm.trans (source i b u v r c g s _)

#print axioms request
#print axioms source
#print axioms masked
end
end AdaptiveTape.NativeAstraChart.Slab.Wing.Group
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
