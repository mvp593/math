/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativeAstraFourierRules
import AdaptiveNativeAstraFourierDigit
import AdaptiveNativeThinScript

namespace AdaptiveTape.NativeFourier.ThinRun.Mask
open NativeSite.AstraMint Triangle NativeLiveFrame NativeLiveFrame.Radices
open OAI.Computability.IntegerMultiplication Code Bits Strip Strip.Dims Staff
open OAI.Computability.NearSquareRoot Space
open NativeGood NativeLabelWire NativeAstraChart.Layout NativeLabelControls NativeLiveFragment
noncomputable section
set_option maxHeartbeats 950000
set_option synthInstance.maxSize 512

abbrev ctx (v : Case) := v.H.clock.radices.context v.i
abbrev stage (v : Case) := job v.H v.i
abbrev cells (v : Case) := live (stage v)
abbrev word (v : Case) := (src (stage v)).w
abbrev queries (v : Case) := v.batch.m
abbrev mk := Makes Case.R Case.N ctx

theorem queries_dom : Dom Case.R queries :=
  (Dom.base _).mono (fun v => AstraSolve.arity_rows v.batch.arity)

theorem positive (v : Case) : 0 < v.count :=
  Nat.mul_pos (Nat.mul_pos v.batch.pre (NativeLarge.capacity_pos _)) v.batch.post

theorem size_N (v : Case) : v.N = v.R * v.count := by
  change v.batch.P * v.batch.R * v.batch.C * v.batch.S = v.batch.R * (v.batch.P*v.batch.C*v.batch.S)
  ac_rfl

theorem size_cells (v : Case) : cells v * word v = v.N := by
  let j := stage v
  change live j * (src j).w = (Wire.batch j (physicalArity v.H v.i)).N
  rw [Wire.size j _ (physicalStride v.H v.i),← Wire.preserved j]
  exact (NativeAstraChart.Layout.length j).symm

theorem cells_pos (v : Case) : 0 < cells v :=
  Nat.pos_of_mul_pos_right (((Nat.mul_pos (show 0 < v.R from Nat.two_pow_pos _) (positive v)).trans_eq
    (size_N v).symm).trans_eq (size_cells v).symm)

theorem count_le (v : Case) : v.count ≤ v.N := by
  rw [size_N]; exact Nat.le_mul_of_pos_left _ (Nat.two_pow_pos _)

theorem bounds (v : Case) : room (src (stage v)).G ≤ v.N ∧ room (src (stage v)).B * word v ≤ v.N := by
  let j := stage v
  let p := src j
  have h : tailCount p (frag j) * p.w ≤ v.N :=
    (Nat.le_mul_of_pos_left v.batch.S (Nat.mul_pos v.batch.pre (NativeLarge.capacity_pos _))).trans (count_le v)
  have hg : 0 < room p.G := room_pos_of_admissible p p.G (fun d hd => (p.admissible d (by simp [hd])).1)
  have hb : 0 < room p.B := room_pos_of_admissible p p.B (fun d hd => (p.admissible d (by simp [hd])).1)
  have hw : 0 < p.w := j.1.wordPositive
  constructor
  · refine le_trans ?_ h
    change room p.G ≤ _; unfold tailCount
    exact (((Nat.le_mul_of_pos_left _ (Nat.two_pow_pos _)).trans
      (Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _))).trans (Nat.le_mul_of_pos_right _ hb)).trans
      (Nat.le_mul_of_pos_right _ hw)
  · exact (Nat.mul_le_mul_right p.w (Nat.le_mul_of_pos_left _
      (Nat.mul_pos (Nat.mul_pos (Nat.two_pow_pos _) hg) (Nat.two_pow_pos _)))).trans h

variable (hc : Fits Case.R Case.N ctx)
include hc

theorem arity : mk queries := Fast.easy hc (show Easy (fun z : Radices.Meta => z.1.2.1) by fun_prop)

theorem shifts : mk Case.R := scales (arity hc) queries_dom (fun _ => rfl)

omit hc in
theorem get_counts {u : Case → Marks} (h : Fast Case.R Case.N ctx u)
    (e : ∀ v, u v = marks (NativeStrideGather.strideLabels (stage v))) :
    Fast Case.R Case.N ctx (fun v => List.replicate (cells v) (tally (word v))) := by
  refine (h.thenDo (Fast.easy h.finish rowCounts_easy)).eq ?_
  intro v
  rw [e]; exact NativeAstraChart.Layout.marks_counts (stage v)

set_option maxHeartbeats 230000 in
theorem measure : mk Case.N ∧ mk word := by
  have e : ∀ v : Case, (ctx v).2 = marks (NativeStrideGather.strideLabels (stage v)) := by
    intro v; simp only [ctx,Radices.context,stage,job]
  have r := get_counts (u := fun v => (ctx v).2) (Fast.easy hc Easy.snd) e
  obtain ⟨h,t⟩ := lens r cells_pos
  exact ⟨h.eq (fun v => congrArg tally (size_cells v)),t⟩

theorem length : mk Case.count := by
  refine (Makes.div (measure hc).1 (shifts hc)).eq ?_
  intro v; dsimp only; rw [size_N,Nat.mul_div_cancel_left _ (show 0 < v.R from Nat.two_pow_pos _)]

theorem spaces : mk (fun v => room (src (stage v)).G) ∧ mk (fun v => back (stage v)) := by
  have g : Fast Case.R Case.N ctx (fun v => shape (src (stage v)).G) :=
    Fast.easy hc (show Easy (fun z : Radices.Meta => z.1.1.1.2.2.1) by fun_prop)
  have b : Fast Case.R Case.N ctx (fun v => shape (src (stage v)).B) :=
    Fast.easy hc (show Easy (fun z : Radices.Meta => z.1.1.1.2.2.2) by fun_prop)
  have gv := (Cost.vol Case.R Case.N).mono (fun v => (bounds v).1)
  have bv := (Cost.vol Case.R Case.N).mono (fun v => (bounds v).2)
  have r := bv.mono (b := fun v => room (src (stage v)).B)
    (fun v => Nat.le_mul_of_pos_right _ (stage v).1.wordPositive)
  exact ⟨rooms g (fun v => NativeRoomDomain.two_le_length_shapeG _) gv,
    Makes.mul (rooms b (fun v => NativeRoomDomain.two_le_length_shapeB _) r) (measure hc).2 bv⟩

#print axioms spaces
#print axioms length
end
end AdaptiveTape.NativeFourier.ThinRun.Mask
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
