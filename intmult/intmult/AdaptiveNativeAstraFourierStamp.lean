/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativeAstraFourierMeasure
import AdaptiveNativeAstraFourierCore

namespace AdaptiveTape.NativeFourier.ThinRun.Mask
open NativeSite.AstraMint Triangle NativeLiveFrame NativeLiveFrame.Radices
open OAI.Computability.IntegerMultiplication Code Bits Strip Strip.Dims Staff
open OAI.Computability.NearSquareRoot Space
open NativeLabelWire NativeAstraChart.Layout NativeStrideGather NativeMergeDims
noncomputable section
set_option maxHeartbeats 1050000
set_option synthInstance.maxSize 512

theorem label_cost : Fits Case.R Case.N (fun v => marks (strideLabels (stage v))) := by
  have h : Fits Case.R Case.N (fun v => strideLabels (stage v)) := by
    refine ((((Cost.vol Case.R Case.N).times 30).add (Cost.const _ _ 1)).times 24).mono ?_
    intro v; apply (labelsBound _).trans
    exact Nat.mul_le_mul_left _ (Nat.add_le_add_right (Nat.mul_le_mul_left _ (size_cells v).le) _)
  exact h.easy marks_easy

theorem header_cost : Fits Case.R Case.N (fun v => hdrVal v.H.clock.radices v.i) := by
  have d : Dom Case.R (fun v => (2+queries v)^9200) := ((Dom.const _ 2).add queries_dom).pow _
  have hd := ((((Cost.vol Case.R Case.N).times 32).add (Cost.const _ _ 10))).add ((Cost.small _ d).times 400)
  refine hd.mono ?_
  intro v
  have h := stageBound (parameter := v.parameter) v.i v.H.clock.radices.geometry.fragment
    (stage v).1.fragmentFits
  refine h.trans (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left _ ?_) le_rfl) le_rfl)
  have hle : v.i.val.rows.count ≤ cells v := (live_bounds (stage v)).1
  exact hle.trans ((Nat.le_mul_of_pos_right _ (stage v).1.wordPositive).trans (size_cells v).le)

theorem ctx_fits : Fits Case.R Case.N ctx := header_cost.pair label_cost

theorem packetWidth : mk (fun v => (src (stage v)).n) :=
  Fast.easy ctx_fits (show Easy (fun z : Radices.Meta => z.1.1.1.1) by fun_prop)

theorem slotWidth : mk (fun v => f (stage v)) :=
  Fast.easy ctx_fits (show Easy (fun z : Radices.Meta => z.1.2.2.2.2.2.2.2.2.2) by fun_prop)

theorem reserve : mk (fun v => a (stage v)) :=
  Fast.easy ctx_fits (show Easy (fun z : Radices.Meta => z.1.1.2.2) by fun_prop)

set_option maxHeartbeats 230000 in
theorem fragment : mk (fun v => frag (stage v)) := by
  refine (Fast.easy ctx_fits (show Easy (fun z : Radices.Meta => z.1.1.2.1) by fun_prop)).eq ?_
  intro v
  simp only [ctx,Radices.context,hdrVal,InterchangePivotHeader.mkStageHeader,InterchangePivotHeader.stageWire,frag,stage,job,job_fragment]

#print axioms ctx_fits
#print axioms slotWidth
#print axioms reserve
end
end AdaptiveTape.NativeFourier.ThinRun.Mask
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
