/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveWalshAstraLiftingTask

/-! Pay every rounded MAC, including compact multiplier width, out of
one shift-count allowance per output record, with the actual check count. -/
namespace AdaptiveTape.SharedExecution.AstraWeighted.Lift
open OAI.Computability.IntegerMultiplication Code Bits
open OAI.Computability.NearSquareRoot Space FixedPoint
noncomputable section
set_option maxHeartbeats 500000

def bits (k : ℕ) := Nat.clog 2 (walshShiftCount k)

theorem tickets (k : ℕ) : walshRepairChecks k * (bits k + 2) ≤ 8 * walshShiftCount k := by
  let q := walshQueryCount k
  have h : 0 < q := by unfold q walshQueryCount; positivity
  have hq : walshShiftDegree k ≤ q := Nat.clog_le_of_le_pow Nat.lt_two_pow_self.le
  have hq2 : walshShiftDegree k ^ 2 ≤ q^3 := (Nat.pow_le_pow_left hq _).trans
    (Nat.pow_le_pow_right h (by decide))
  have b : bits k = 6 * walshShiftDegree k ^ 2 := by
    rw [bits,walshShiftCount,← pow_mul,Nat.clog_pow 2 _ (by decide),walshShiftMoment]; ring
  have he : bits k + 2 ≤ 8*q^3 := by have := Nat.pow_pos (n:=3) h; omega
  apply (Nat.mul_le_mul_left _ he).trans
  rw [Nat.mul_left_comm]
  exact Nat.mul_le_mul_left _ (Nat.div_mul_le_self _ _)

structure Site where
  k : ℕ
  narrow : walshShiftCount k ≤ k
  f : Fin (walshRepairChecks k) → Record k

namespace Site
variable (s : Site)

abbrev Idx := Fin (walshShiftCount s.k)
def key (b : s.Idx) := phrase (bits s.k) b.val
def marks := List.ofFn fun l => Dusk.mark (s.f l)
def base := (tally s.k,s.marks)
def row (b : s.Idx) : Row := ⟨s.k,walshRepairChecks s.k,bits s.k,b.val,s.f⟩
def result (b : s.Idx) := Dusk.mark (realLeg b.val s.f)
def ticket := (walshShiftCount s.k+1)*(s.k+1)

theorem bit_bound : bits s.k ≤ s.k := (Nat.clog_le_of_le_pow Nat.lt_two_pow_self.le).trans s.narrow

theorem row_cost (b : s.Idx) : (s.row b).time ≤ 16*s.ticket ∧ (s.row b).peak ≤ 16*s.ticket := by
  have h : (s.row b).time ≤ 16*s.ticket := by
    rw [ticket,show ∀ a b : ℕ, 16*(a*b) = (8*a)*(2*b) by intros; ring]
    exact Nat.mul_le_mul (by dsimp [row]; have := tickets s.k; omega)
      (by dsimp [row]; have := s.bit_bound; omega)
  exact ⟨h,(s.row b).costs.2.2.2.2.2.1.trans h⟩

theorem one : BoundedTask (fun i : (s : Site) × s.Idx => i.1.ticket) (fun i => i.1.ticket)
    (fun i => send (tally i.1.k,i.1.key i.2,i.1.marks)) (fun i => send (i.1.result i.2)) := by
  have run := Row.metered.on (fun i : (s : Site) × s.Idx => i.1.row i.2)
  refine (run.conform (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) ?_).bound 16 16 ?_ ?_
  · intro i
    have h : i.2.val < 2 ^ bits i.1.k := i.2.isLt.trans_le (Nat.le_pow_clog (by decide) _)
    exact congrArg (fun z => send (Dusk.mark z)) ((i.1.row i.2).output_exact h)
  all_goals
    intro i
    obtain ⟨t,p⟩ := i.1.row_cost i.2
    omega

#print axioms tickets
#print axioms row_cost
#print axioms one
end Site
end
end AdaptiveTape.SharedExecution.AstraWeighted.Lift
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
