/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveWalshAstraLiftingRow

/-! Complete task for one degree column and shift, with separate time
and peak bounds. The logarithmic factor is the binary ordinal width. -/
namespace AdaptiveTape.SharedExecution.AstraWeighted.Lift.Row
open OAI.Computability.IntegerMultiplication Code
open OAI.Computability.NearSquareRoot Space FixedPoint
noncomputable section
set_option maxHeartbeats 500000

variable (r : Row)

def peak := (r.n+1)*(r.k+r.m+1)
def time := (r.n*(r.m+2)+1)*(r.k+r.m+1)

theorem costs : r.dataSize ≤ 384*r.peak ∧ size r.input ≤ 400*r.peak ∧
    size r.done ≤ 500*r.peak ∧ size (tally (9*r.k)) ≤ 20*r.peak ∧
    arena (r.k,r.m) ≤ 20000000*r.peak ∧ r.peak ≤ r.time ∧
    (clock (r.k,r.m)+1)*r.n ≤ 20000001*r.time := by
  have h : r.k+r.m+1 ≤ r.peak := Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
  have hd : r.dataSize ≤ 384*r.peak := by
    have a := Nat.mul_le_mul_left r.n (show 384*r.k+24 ≤ 384*(r.k+r.m+1) by omega)
    rw [Nat.mul_left_comm] at a
    rw [dataSize,peak,Nat.add_mul,Nat.one_mul,Nat.mul_add 384 (r.n*_)]
    omega
  have hs : r.peak ≤ r.time := Nat.mul_le_mul_right _
    (Nat.add_le_add_right (Nat.le_mul_of_pos_right _ (Nat.succ_pos _)) _)
  refine ⟨hd,?_,?_,?_,Nat.mul_le_mul_left 20000000 h,hs,?_⟩
  · rw [input_size]; omega
  · rw [done_size]; omega
  · rw [size_tally,tally_length]; omega
  · have x : 0 < (r.k+r.m+1)*(r.m+2) := by positivity
    have g : clock (r.k,r.m)+1 ≤ 20000001*((r.k+r.m+1)*(r.m+2)) := by
      change 20000000*(r.k+r.m+1)*(r.m+2)+1 ≤ _
      rw [Nat.mul_assoc]; omega
    apply (Nat.mul_le_mul_right _ g).trans
    rw [show 20000001*((r.k+r.m+1)*(r.m+2))*r.n = 20000001*(r.n*(r.m+2)*(r.k+r.m+1)) by ring]
    exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (Nat.le_succ _))

theorem metered : BoundedTask time peak (fun r => send r.input) (fun r => send (Dusk.mark r.output)) := by
  have loop : BoundedTask (fun r : Row => (clock (r.k,r.m)+1)*r.n + r.dataSize)
      (fun r => arena (r.k,r.m)+r.dataSize+size (tally (9*r.k)))
      (fun r => send r.prepared) (fun r => send r.done) := fold_task.left (fun r => send (tally (9*r.k)))
  have run := (input_task.compose loop).compose output_task
  refine run.bound 20002000 20002000 ?_ ?_
  all_goals
    intro r
    obtain ⟨hd,hi,ho,ht,ha,hp,hc⟩ := r.costs
    omega

#print axioms costs
#print axioms metered
end
end AdaptiveTape.SharedExecution.AstraWeighted.Lift.Row
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
