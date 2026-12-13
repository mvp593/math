/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativeAstraFourierClock
import AdaptiveNativeAstraFourierSelect
import AdaptiveNativeThinMarks

/-! Uniform rulers on the two sides of the digit-comparison pass. Their
inputs are actual spatial metadata plus a query number, and never an
assumed tally of an ordinal or a reduced packet description. -/
namespace AdaptiveTape.NativeFourier.ThinRun.Mask
open NativeSite.AstraMint Triangle NativeLiveFrame NativeLiveFrame.Radices
open OAI.Computability.IntegerMultiplication Code Bits Strip Staff Carry
open OAI.Computability.NearSquareRoot Space PhysicalWalsh
open NativeLabelWire NativeAstraChart.Layout NativeStrideGather NativeLabelControls
open Batch.ThinSlabGen (small)
noncomputable section
set_option maxHeartbeats 640000
set_option synthInstance.maxSize 512

abbrev occupied (v : Case) := (Batch.ThinSlabGen.thin (stage v) (depth v)).rows.count

theorem grade : mk (fun v => small (depth v)) :=
  (depth_task.thenDo (Fast.easy depth_task.finish Batch.exponent_easy)).eq (fun v => Batch.exponent_tally _)

theorem depth_positive (v : Case) : 0 < depth v := Wire.Skinny.depth_pos _ _

theorem occupied_eq (v : Case) : occupied v = rows v / depth v * 2 ^ small (depth v) := by
  let j := stage v
  let hm := physicalArity v.H v.i
  have h := Batch.ThinSlabGen.count_thin j (depth v) (Wire.Skinny.L j hm)
    (depth_positive v) (Wire.Skinny.saved_pos j hm) (Wire.Skinny.fits j hm (physicalStride v.H v.i))
  have e : rows v = pre j * tail j * depth v := by
    change pre j * (depth v * tail j) = _; ac_rfl
  rw [e,Nat.mul_div_cancel _ (depth_positive v)]
  exact h.trans (by change pre j * (2 ^ small (depth v) * tail j) = _; ac_rfl)

theorem occupied_le (v : Case) : occupied v ≤ rows v := by
  rw [occupied_eq]
  exact (Nat.mul_le_mul_left _ (Batch.ThinSlabGen.lower _ (depth_positive v))).trans
    (Nat.div_mul_le_self _ _)

theorem physicalRows : mk occupied := by
  have w := Makes.pow grade ((Makes.cost depth_task).mono
    (fun v => Batch.ThinSlabGen.lower _ (depth_positive v)))
  have cost := (Makes.cost rows_task).mono (b := fun v => rows v / depth v * 2 ^ small (depth v))
    (fun v => (occupied_eq v).symm.le.trans (occupied_le v))
  exact (Makes.mul (Makes.div rows_task depth_task) w cost).eq (fun v => congrArg tally (occupied_eq v).symm)

theorem doubled : mk (fun v => 2*occupied v) :=
  (Makes.add physicalRows physicalRows).eq (fun v => congrArg tally (two_mul _).symm)

variable {I : Type} (v : I → Case) (k : (i : I) → Fin (queries (v i)))

abbrev offset (i : I) := Batch.ThinSlabGen.left (stage (v i)) (depth (v i)) (main (stage (v i)) (k i))

theorem offset_task : produces v k (offset v k) := by
  have hk : produces v k (fun i => (k i).val) := Fast.easy (fits v k) Easy.fst
  have c := Makes.cost (use_control v k packetWidth)
  have cs : Cost (Case.R ∘ v) (Case.N ∘ v) (fun i => (a (stage (v i))+(k i).val)*f (stage (v i))) := by
    refine c.mono ?_
    intro i
    let j := stage (v i)
    have hi := inside j (main j (k i))
    exact (Nat.le_add_left _ (frag j)).trans ((Nat.le_add_right _ _).trans hi)
  exact Makes.add (use_control v k grade)
    (Makes.mul (Makes.add (use_control v k reserve) hk) (use_control v k slotWidth) cs)

theorem coordinates : Fast (Case.R ∘ v) (Case.N ∘ v) (input v k)
    (fun i => (tally (offset v k i),tally (offset v k i),tally (f (stage (v i))))) :=
  (offset_task v k).pair ((offset_task v k).pair (use_control v k slotWidth))

#print axioms doubled
#print axioms coordinates
end
end AdaptiveTape.NativeFourier.ThinRun.Mask
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
