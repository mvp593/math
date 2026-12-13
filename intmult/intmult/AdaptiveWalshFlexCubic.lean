/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import Mathlib.Tactic.Ring

namespace AdaptiveTape.SharedExecution.VisitSplice.Root.Flex.Budget

theorem cubic (m v t : ℕ) (hm : 1 ≤ m) (hv : v ≤ t) :
    (m+1)*(t+(m+1)*((m+1)*v))+1 ≤ 16*m^3*(t+1) := by
  have a : t ≤ 2*m*(2*m*t) := (Nat.le_mul_of_pos_left _ (by omega : 0 < 2*m)).trans
    (Nat.le_mul_of_pos_left _ (by omega))
  have h : m+1 ≤ 2*m := by omega
  have b := Nat.mul_le_mul h (Nat.add_le_add a (Nat.mul_le_mul h (Nat.mul_le_mul h hv)))
  rw [show 2*m*(2*m*(2*m*t)+2*m*(2*m*t)) = 16*m^3*t by ring] at b
  rw [Nat.mul_add (16*m^3),Nat.mul_one]
  exact Nat.add_le_add b (Nat.mul_pos (by decide : 0 < 16) (Nat.one_le_pow 3 _ hm))

#print axioms cubic
end AdaptiveTape.SharedExecution.VisitSplice.Root.Flex.Budget
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
