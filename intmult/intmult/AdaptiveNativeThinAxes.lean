/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativeThinInterface
import AdaptiveNativeThinUniform
import AdaptiveNativeThinFleet
import AdaptiveNativeThinRecords
import AdaptiveNativeAstraMintMatrix
import AdaptiveNativeAstraFourierMeasure
import AdaptiveNativeAstraFourierMeasuring
import AdaptiveNativeAstraFourierClock

/-! Thin axes rulers (chapters 03–04): `Rulers Case.R Case.N
(fun v => v.batch.P) (fun v => v.batch.C * v.batch.S) Mask.ctx` from
`hc : Fits Case.R Case.N Mask.ctx`, uniformly over all cases (no `m`,
`p` specialised).  `R`, `count` from `Mask.shifts`/`Mask.length`;
`P = cols * pre` with `Mask.columns` and `pre = room P` from the
header shape via `Triangle.rooms`; tail `C * S = count / P` via
`Triangle.Makes.div`; `P * R` via `Triangle.Makes.mul`. -/
namespace AdaptiveTape.NativeFourier.ThinRun.Axes
open NativeSite.AstraMint
open OAI.Computability.IntegerMultiplication Code Bits Strip Strip.Dims Staff Carry
open OAI.Computability.NearSquareRoot Space
open NativeLiveFrame NativeLiveFrame.Radices NativeLabelWire NativeStrideGather
open NativeLabelControls NativeLiveFragment NativeAstraChart.Layout
open NativeRoomDomain
noncomputable section
set_option maxHeartbeats 1200000
set_option synthInstance.maxSize 512

theorem pre_makes : Triangle.Makes Case.R Case.N Mask.ctx
    (fun v => room (src (Mask.stage v)).P) := by
  have hshape : Fast Case.R Case.N Mask.ctx
      (fun v => shape (src (Mask.stage v)).P) :=
    Fast.easy Mask.ctx_fits (show Easy (fun z : Radices.Meta => z.1.1.1.2.1) by fun_prop)
  have hcost : Cost Case.R Case.N (fun v => room (src (Mask.stage v)).P) := by
    refine (Cost.vol Case.R Case.N).mono (fun v => ?_)
    have hroom : room (src (Mask.stage v)).P = pre (Mask.stage v) :=
      (pre_room (Mask.stage v)).symm
    have hcolspos : 0 < cols (Mask.stage v) := by
      have hb := (fill_bounds (Mask.stage v)).1
      rcases Nat.eq_zero_or_pos (cols (Mask.stage v)) with h | h
      · rw [h] at hb; simp at hb
      · exact h
    have hP : v.batch.P = cols (Mask.stage v) * pre (Mask.stage v) := rfl
    have hprele : pre (Mask.stage v) ≤ v.count := by
      calc pre (Mask.stage v) ≤ cols (Mask.stage v) * pre (Mask.stage v) :=
            Nat.le_mul_of_pos_left _ hcolspos
        _ = v.batch.P := hP.symm
        _ ≤ v.count := by
          show v.batch.P ≤ v.batch.span * v.batch.S
          unfold Batch.span
          calc v.batch.P ≤ v.batch.P * v.batch.C :=
                Nat.le_mul_of_pos_right _ (NativeLarge.capacity_pos _)
            _ ≤ (v.batch.P * v.batch.C) * v.batch.S :=
                Nat.le_mul_of_pos_right _ v.batch.post
    rw [hroom]
    exact hprele.trans (Mask.count_le v)
  exact Triangle.rooms hshape (fun v => two_le_length_shapeP _) hcost

theorem p_makes : Triangle.Makes Case.R Case.N Mask.ctx (fun v => v.batch.P) := by
  have hcost : Cost Case.R Case.N
      (fun v => cols (Mask.stage v) * room (src (Mask.stage v)).P) := by
    refine (Cost.vol Case.R Case.N).mono (fun v => ?_)
    have hP : v.batch.P = cols (Mask.stage v) * pre (Mask.stage v) := rfl
    have hroom : room (src (Mask.stage v)).P = pre (Mask.stage v) :=
      (pre_room (Mask.stage v)).symm
    have hple : v.batch.P ≤ v.count := by
      show v.batch.P ≤ v.batch.span * v.batch.S
      unfold Batch.span
      calc v.batch.P ≤ v.batch.P * v.batch.C :=
            Nat.le_mul_of_pos_right _ (NativeLarge.capacity_pos _)
        _ ≤ (v.batch.P * v.batch.C) * v.batch.S :=
            Nat.le_mul_of_pos_right _ v.batch.post
    rw [hroom, ← hP]
    exact hple.trans (Mask.count_le v)
  have hmul := Triangle.Makes.mul Mask.columns pre_makes hcost
  refine hmul.eq (fun v => congrArg tally ?_)
  show cols (Mask.stage v) * room (src (Mask.stage v)).P = v.batch.P
  rw [(pre_room (Mask.stage v)).symm]
  rfl

theorem split_eq (v : Case) :
    v.batch.P * v.batch.R * (v.batch.C * v.batch.S) = v.batch.N := by
  show v.batch.P * v.batch.R * (v.batch.C * v.batch.S) =
    v.batch.P * v.batch.R * v.batch.C * v.batch.S
  ac_rfl

theorem tail_makes : Triangle.Makes Case.R Case.N Mask.ctx
    (fun v => v.batch.C * v.batch.S) := by
  have hdiv := Triangle.Makes.div (Mask.length Mask.ctx_fits) p_makes
  refine hdiv.eq (fun v => congrArg tally ?_)
  show v.count / v.batch.P = v.batch.C * v.batch.S
  have hcount : v.count = v.batch.P * (v.batch.C * v.batch.S) := by
    show v.batch.span * v.batch.S = _
    unfold Batch.span
    exact Nat.mul_assoc ..
  rw [hcount, Nat.mul_div_cancel_left _ v.batch.pre]

theorem pr_makes : Triangle.Makes Case.R Case.N Mask.ctx
    (fun v => v.batch.P * v.batch.R) := by
  have hcost : Cost Case.R Case.N (fun v => v.batch.P * v.batch.R) := by
    refine (Cost.vol Case.R Case.N).mono (fun v => ?_)
    have htail : 0 < v.batch.C * v.batch.S :=
      Nat.mul_pos (NativeLarge.capacity_pos _) v.batch.post
    calc v.batch.P * v.batch.R ≤ v.batch.P * v.batch.R * (v.batch.C * v.batch.S) :=
          Nat.le_mul_of_pos_right _ htail
      _ = v.batch.N := split_eq v
  exact Triangle.Makes.mul p_makes (Mask.shifts Mask.ctx_fits) hcost

theorem rulers_axes (hc : Fits Case.R Case.N Mask.ctx) :
    Rulers Case.R Case.N (fun v => v.batch.P)
      (fun v => v.batch.C * v.batch.S) Mask.ctx :=
  ⟨fun v => v.batch.pre, fun _ => Nat.two_pow_pos _,
    fun v => Nat.mul_pos (NativeLarge.capacity_pos _) v.batch.post,
    fun v => split_eq v, p_makes, Mask.shifts hc, tail_makes, pr_makes⟩

#print axioms rulers_axes
end
end AdaptiveTape.NativeFourier.ThinRun.Axes
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
