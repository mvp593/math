/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveWalshAstraPredictInvoice

/-! Shift-count sweeps are affordable at the four sparse marker classes.
Charge their imbalance to the actual charged spines; no upper-bound count
is used for an alleged lower bound. -/
namespace AdaptiveTape.SharedExecution.AstraPredict.Tape.Credit
open OAI.Computability.IntegerMultiplication Code
open OAI.LinearAlgebra.FiniteFourier WalshGeneratedPhysical VisitSplice
open private dim_positive from AdaptiveWalshAstraPredictCount
noncomputable section
set_option maxHeartbeats 900000

variable (p : Parent)

def extra (m : Mark) :=
  if m.2.2.1.length < 2 ∨ 6 < m.2.2.1.length then walshShiftCount p.k else 0

def fee : Event → ℕ
  | .work m .. => extra p m
  | .child .. => 0

private theorem flatten {α β : Type} (f : α → List β) (g : β → ℕ) (xs : List α) :
    ((xs.flatMap f).map g).sum = (xs.map (fun a => ((f a).map g).sum)).sum := by
  induction xs <;> simp_all

private theorem pass_price (n : ℕ) :
    ((pass p.k n).map (extra p ∘ mark p)).sum = 2 * walshShiftCount p.k := by
  simp only [pass,List.map_append,List.sum_append,charged,chargedAt,flatten,common,sides]
  simp [extra,mark,pin,Function.comp_def,tally_length,two_mul]

theorem plan_price :
    ((plan p.k).map (extra p ∘ mark p)).sum = (2*walshWindowDegree p.k+2)*walshShiftCount p.k := by
  simp only [plan,List.map_append,List.sum_append,flatten,pass_price,List.map_const',
    List.sum_replicate_nat,scheduledDescending_length]
  simp [extra,mark,pin,Function.comp_def,tally_length]; ring

private theorem shift_paid (k : ℕ) : walshShiftCount k ≤ (scheduledFilmRequests k).length := by
  rw [scheduledFilmRequests_length_expanded]
  have hq : 0 < walshQueryCount k := by unfold walshQueryCount; positivity
  have hd : 0 < 2 * (Geom k).D := Nat.mul_pos (by decide) (dim_positive k)
  exact (((Nat.le_mul_of_pos_left (walshShiftCount k) hq).trans (Nat.le_mul_of_pos_right _ hd)).trans
    (Nat.le_mul_of_pos_left _ (charged_positive k))).trans (Nat.le_add_left ..)

variable (d : Driver p) (src : CoreSource) (x : State p)

theorem fee_bound :
    ((events p d src x).map (fee p)).sum ≤ 4*(p.predictorVisits src).length := by
  have span_fee (u : Turn p) : ((span p d src u).map (fee p)).sum = (extra p ∘ mark p) u.1 := by
    simp [span,fee,List.map_map,Function.comp_def,List.map_const']
  have z := plan_price p
  rw [← project p d src (plan p.k) x,List.map_map] at z
  simp only [events,log,flatten,span_fee]
  rw [show (fun u : Turn p => (extra p ∘ mark p) u.1) = (extra p ∘ mark p) ∘ Prod.fst from rfl,z]
  rw [Parent.predictorVisits,List.length_map,scheduledOrderedRectangleRequests_length,← Nat.mul_assoc]
  have pos : 0 < walshWindowDegree p.k := Nat.mul_pos (by decide : 0 < 4) (Nat.succ_pos _)
  exact Nat.mul_le_mul (by omega) (shift_paid _)

#print axioms fee_bound
end
end AdaptiveTape.SharedExecution.AstraPredict.Tape.Credit
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
