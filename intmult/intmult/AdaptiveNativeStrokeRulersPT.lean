/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativeThinAxes
import AdaptiveNativeAstraChartWing

namespace AdaptiveTape.NativeFourier.ThinRun.StrokeRulers
open NativeSite.AstraMint Triangle Mask NativeAstraChart.Layout NativeAstraChart.Slab.Wing
open NativeLarge NativeGood
open OAI.Computability.IntegerMultiplication Code
noncomputable section
set_option maxHeartbeats 650000
set_option synthInstance.maxSize 512

theorem t_le (v : Case) : T (stage v) ≤ v.N :=
  (Nat.le_mul_of_pos_left v.batch.S (Nat.mul_pos v.batch.pre (capacity_pos _))).trans (count_le v)

theorem t_makes : Mask.mk (fun v => T (stage v)) := by
  refine (Makes.div Axes.tail_makes clock).eq ?_
  intro v
  exact congrArg tally (Nat.mul_div_cancel_left v.batch.S (capacity_pos _))

theorem p_makes : Mask.mk (fun v => P (stage v)) := by
  have rc : Cost Case.R Case.N (fun v => v.R * clocks v) := by
    apply (Cost.vol _ _).mono
    intro v
    rw [size_N]
    exact Nat.mul_le_mul_left _ ((Nat.le_mul_of_pos_left _ v.batch.pre).trans
      (Nat.le_mul_of_pos_right v.batch.span v.batch.post))
  have pre : Mask.mk (fun v => NativeAstraChart.Layout.pre (stage v)) :=
    Axes.pre_makes.eq (fun v => congrArg tally (pre_room _).symm)
  have cost : Cost Case.R Case.N (fun v => NativeAstraChart.Layout.pre (stage v) * (v.R * clocks v)) := by
    apply (Cost.vol _ _).mono
    intro v
    have h : NativeAstraChart.Layout.pre (stage v) ≤ v.batch.P :=
      Nat.le_mul_of_pos_left _ (Nat.pos_of_mul_pos_right v.batch.pre)
    rw [← Nat.mul_assoc]
    exact (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ h)).trans
      (Nat.le_mul_of_pos_right _ v.batch.post)
  refine (Makes.mul pre (Makes.mul (shifts ctx_fits) clock rc) cost).eq ?_
  intro v
  exact congrArg tally (congrArg (Nat.mul _) (physicalStride v.H v.i).symm)

#print axioms t_makes
#print axioms p_makes
end
end AdaptiveTape.NativeFourier.ThinRun.StrokeRulers
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
