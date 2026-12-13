/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveWalshFlexAllowance
import AdaptiveWalshFlexEdges

namespace AdaptiveTape.SharedExecution.VisitSplice.Root.Flex.Budget
open OAI.Computability.NearSquareRoot PhysicalWalshNode
open Controlled.PositionProgram.FlexStream (ticks gateRate spanBits)
open WalshGeneratedPhysical AstraPredict Pencil.Film MultiplierWorkDraft Filter AdaptiveWalshVisitStepBudget
noncomputable section
set_option maxHeartbeats 470000

private theorem length_bound (k d : ℕ) :
    labelWidth k * (A k * (A k+3)) + 1 ≤ 29 * W k ^ (3+d) := by
  have l : labelWidth k ≤ W k := by
    have h : 0 < walshShiftCount k := by unfold walshShiftCount; positivity
    exact Nat.le_mul_of_pos_left _ h
  have a := A_le_W k
  have w := batch_pos k
  have t := Nat.mul_le_mul l (Nat.mul_le_mul a (show A k+3 ≤ 7*W k by omega))
  calc
    _ ≤ W k * (4*W k * (7*W k)) + W k^3 := Nat.add_le_add t (Nat.one_le_pow _ _ w)
    _ = 29 * W k^3 := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right w (by omega))

theorem funded (p : InterchangeProgram) (d : ℕ) : (allowance p d).Covers (routeTime p) stepRoom := by
  obtain ⟨B,hB⟩ := Pencil.Film.clock p
  refine ⟨29*B+1,?_⟩
  filter_upwards [narrow,room_bound] with k hn hr P hp
  obtain ⟨rfl,w,l,u⟩ := hp
  have h : Route.Good P P.k := ⟨rfl,w,l,u⟩
  constructor
  · have c := hB _ _ _ (hn P h) (spans P h).1 (one_le_grow P.k P.s.level)
    have step : stepTime p P ≤ P.volume * (B * boost p P.k * ⌊Real.sqrt (grow (A P.k) P.s.level)⌋₊) := by
      apply le_trans _ (Nat.mul_le_mul_left _ c)
      rw [Nat.mul_add,Nat.mul_one]
      exact Nat.add_le_add_right (Nat.mul_le_mul_right _ (mass_le P h)) _
    rw [Nat.add_mul,one_mul]
    apply Nat.add_le_add _ ((show 1 ≤ P.volume from Nat.succ_pos _).trans ((allowance p d).scan_le P))
    calc
      routeTime p P ≤ (labelWidth P.k * (A P.k * (A P.k+3)) + 1) * stepTime p P := by
        rw [Nat.add_mul,one_mul]; exact Nat.add_le_add_left (step_fits p P) _
      _ ≤ _ := Nat.mul_le_mul (length_bound P.k d) step
      _ = 29 * B * (allowance p d).scan P := by
        simp only [scan,factor,allowance]; ring
  · exact (hr P h).trans (Nat.le_mul_of_pos_left _ (Nat.succ_pos _))

theorem outer (p : InterchangeProgram) (d : ℕ) : (allowance p d).Boundary := boundary p (funded p d)

#print axioms funded
#print axioms outer
end
end AdaptiveTape.SharedExecution.VisitSplice.Root.Flex.Budget
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
