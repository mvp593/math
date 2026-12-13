/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveWalshAstraLiftingPass

/-! All shifts at one physical place, with one live column. -/
namespace AdaptiveTape.SharedExecution.AstraWeighted.Lift.Site
open OAI.Computability.IntegerMultiplication Code Bits
open OAI.Computability.NearSquareRoot Space FixedPoint
noncomputable section
set_option maxHeartbeats 500000
variable (s : Site)

def order : List s.Idx := (List.finRange _).reverse
def keys := s.order.map s.key
def collected (xs : List s.Idx) : Hold := (s.base,xs.map s.result)
def allResults := List.ofFn s.result
def cap := 801*s.ticket

theorem result_bound (xs : List s.Idx) (h : xs.length ≤ walshShiftCount s.k) :
    size (xs.map s.result) ≤ 400*s.ticket := by
  have width (ys : List s.Idx) : size (ys.map s.result) = ys.length*(384*s.k+24)+1 := by
    induction ys with
    | nil => simp [size_nil]
    | cons i ys ih => rw [List.map_cons,size_cons,result_size,ih,List.length_cons,Nat.succ_mul ys.length]; omega
  rw [width,ticket,Nat.add_mul,Nat.one_mul,Nat.mul_add 400 (_*_)]
  have y := Nat.mul_le_mul h (show 384*s.k+24 ≤ 400*(s.k+1) by omega)
  rw [Nat.mul_left_comm] at y; omega

theorem hold_bound (xs : List s.Idx) (h : xs.length ≤ walshShiftCount s.k) : size (s.collected xs) ≤ s.cap := by
  rw [collected,size_prod,cap]; dsimp only
  have := s.base_size; have := s.least; have := s.result_bound xs h; omega

theorem order_size : s.order.length = walshShiftCount s.k := by simp [order]

theorem keys_size : size s.keys ≤ 3*s.ticket := by
  have width (ys : List s.Idx) : size (ys.map s.key) = ys.length*(2*bits s.k+2)+1 := by
    induction ys with
    | nil => simp [size_nil]
    | cons i ys ih =>
      rw [List.map_cons,size_cons,key,size_word,phrase_length,ih,List.length_cons,Nat.succ_mul ys.length]; omega
  rw [keys,width,order_size,ticket,Nat.add_mul,Nat.one_mul,Nat.mul_add 3 (_*_)]
  have h := Nat.mul_le_mul_left (walshShiftCount s.k) (show 2*bits s.k+2 ≤ 3*(s.k+1) by have := s.bit_bound; omega)
  rw [Nat.mul_left_comm] at h; omega

theorem stage (b : s.Idx) (xs : List s.Idx) : visit (s.key b) (s.collected xs) = s.collected (b::xs) := by
  simp only [visit,collected,compute_eq,List.map_cons]

theorem cert (l xs : List s.Idx) (h : l.length + xs.length ≤ walshShiftCount s.k) :
    ValidStages s.ok visit (l.map s.key) (s.collected xs) ∧
    StageBudget (fun _ _ => s.ticket) s.cap visit (l.map s.key) (s.collected xs) := by
  have hx : xs.length ≤ walshShiftCount s.k := by omega
  induction l generalizing xs with
  | nil => exact ⟨trivial,s.hold_bound xs hx⟩
  | cons i l ih =>
    simp only [List.length_cons] at h
    obtain ⟨v,c⟩ := ih (i::xs) (by rw [List.length_cons]; omega) (by rw [List.length_cons]; omega)
    rw [List.map_cons,ValidStages,StageBudget,stage]
    exact ⟨⟨⟨⟨i,rfl⟩,rfl,s.result_bound xs hx⟩,v⟩,s.hold_bound xs hx,by unfold cap; omega,c⟩

theorem series_eq (l xs : List s.Idx) : runStages visit (l.map s.key) (s.collected xs) =
    s.collected (l.reverse ++ xs) := by
  induction l generalizing xs with
  | nil => rfl
  | cons i l ih => rw [List.map_cons,runStages,stage,ih,List.reverse_cons,List.append_assoc]; rfl

theorem series_task : BoundedTask (fun s : Site => (s.cap+1)*walshShiftCount s.k + size s.keys)
    (fun s => s.cap + size s.keys) (fun s => send (s.keys,s.base,([] : List Dusk.Pair)))
    (fun s => send (s.base,s.allResults)) := by
  let index (s : Site) : {p : Site × ℕ × List Word × Hold //
      ValidStages p.1.ok visit p.2.2.1 p.2.2.2 ∧
      StageBudget (fun _ _ => p.1.ticket) p.2.1 visit p.2.2.1 p.2.2.2} :=
    ⟨(s,s.cap,s.keys,s.collected []),s.cert s.order [] (by simp [order_size])⟩
  have run := (runStages_bounded_budget ok visit (fun s _ _ => s.ticket) visit_task).on index
  refine run.conform ?_ (fun _ => rfl) (fun _ => rfl) ?_
  · intro s; dsimp only [index]; simp only [keys,List.length_map,order_size]
  · intro s; dsimp only [index]; rw [keys,series_eq]; simp [order,collected,allResults,List.ofFn_eq_map]

#print axioms series_task
#print axioms series_eq
end
end AdaptiveTape.SharedExecution.AstraWeighted.Lift.Site
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
