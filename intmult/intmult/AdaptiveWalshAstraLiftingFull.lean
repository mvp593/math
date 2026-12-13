/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveWalshAstraLiftingSeries
import ScalingRunWords

/-! Generate all ordinal words and complete the site, with no key input.
Clock is one shift-count times one site's volume, peak one site's volume. -/
namespace AdaptiveTape.SharedExecution.AstraWeighted.Lift.Site
open OAI.Computability.IntegerMultiplication Code Bits
open OAI.Computability.NearSquareRoot Space FixedPoint
noncomputable section
set_option maxHeartbeats 500000
variable (s : Site)

theorem dyadic (k : ℕ) : 2 ^ bits k = walshShiftCount k := by
  rw [bits,walshShiftCount,← pow_mul,Nat.clog_pow 2 _ (by decide)]

theorem enumerate : (scalingRunWords (bits s.k)).reverse = s.keys := by
  have h : scalingRunWords (bits s.k) = List.ofFn s.key := by
    apply List.ext_getElem
    · rw [scalingRunWords_length,List.length_ofFn,dyadic]
    · intro i h₁ h₂; simp [scalingRunWords,key]
  rw [h,List.ofFn_eq_map,keys,order,List.map_reverse]

def input := (tally (bits s.k),s.base)
def budget := (walshShiftCount s.k+1)*s.ticket

theorem input_size : size s.input ≤ 404*s.ticket := by
  have := s.base_size; have := s.bit_bound; have := s.least
  rw [input,size_prod,size_tally,tally_length]; dsimp only; omega

theorem out_size : size (s.base,s.allResults) ≤ s.cap := by
  have h := s.hold_bound (List.finRange _) (by simp)
  rwa [allResults,List.ofFn_eq_map]

theorem mint : BoundedTask ticket ticket (fun s => send s.input)
    (fun s => send (s.keys,s.base,([] : List Dusk.Pair))) := by
  let up (s : Site) := (scalingRunWords (bits s.k),s.base)
  have prep : Easy (fun p : List Word × Base => (p.1.reverse,p.2,([] : List Dusk.Pair))) := by fun_prop
  have start : Task (fun s : Site => 12*(bits s.k+1)*walshShiftCount s.k)
      (fun s => send s.input) (fun s => send (up s)) := by
    have t := (scalingRunWords_task.on (fun s : Site => tally (bits s.k))).left (fun s => send s.base)
    refine t.conform ?_ (fun _ => rfl) ?_
    · intro s; simp only [tally_length,dyadic]
    · intro s; simp only [tally_length]; rfl
  have run := BoundedTask.of_time (start.compose (prep.on up))
  refine (run.conform (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) ?_).bound 1000 1000 ?_ ?_
  · intro s; simp only [up,enumerate]
  all_goals
    intro s
    have h : 12*(bits s.k+1)*walshShiftCount s.k ≤ 12*s.ticket := by
      rw [Nat.mul_assoc,Nat.mul_comm (bits s.k+1)]
      exact Nat.mul_le_mul_left _ (Nat.mul_le_mul (Nat.le_succ _) (Nat.add_le_add_right s.bit_bound _))
    have w : size (up s) ≤ 404*s.ticket := by
      unfold up; rw [size_prod,scalingRunWords_size,dyadic]; dsimp only
      have x := Nat.mul_le_mul (Nat.le_succ (walshShiftCount s.k)) (Nat.add_le_add_right s.bit_bound 1)
      have := s.base_size; have := s.least
      rw [Nat.mul_comm (2*bits s.k+2),show 2*bits s.k+2 = 2*(bits s.k+1) by omega,Nat.mul_left_comm]
      change _ ≤ s.ticket at x; omega
    have e : (send s.input).count = size s.input := rfl
    have := s.input_size
    omega

theorem full : BoundedTask budget ticket (fun s => send s.input) (fun s => send s.allResults) := by
  have last : Easy (fun p : Hold => p.2) := Easy.snd
  have run := (mint.compose series_task).compose (BoundedTask.of_time (last.on (fun s : Site => (s.base,s.allResults))))
  refine run.bound 2000 2000 ?_ ?_
  all_goals
    intro s
    have h : s.ticket ≤ s.budget := Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
    have hc : (s.cap+1)*walshShiftCount s.k ≤ 802*s.budget := by
      rw [Nat.mul_comm, budget, Nat.mul_left_comm 802]
      exact Nat.mul_le_mul (Nat.le_succ _) (by unfold cap; have := s.least; omega)
    have ho := s.out_size
    have he : (send (s.base,s.allResults)).count = size (s.base,s.allResults) := rfl
    have := s.keys_size
    have hh : s.cap = 801*s.ticket := rfl
    omega

#print axioms enumerate
#print axioms mint
#print axioms full
end
end AdaptiveTape.SharedExecution.AstraWeighted.Lift.Site
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
