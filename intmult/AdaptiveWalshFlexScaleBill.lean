/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveWalshFlexCubic

namespace AdaptiveTape.SharedExecution.VisitSplice.Root.Flex.Budget

theorem scaleBill (w d v b g t C : ℕ) (hw : 1 ≤ w) (hv : v ≤ t)
    (ht : t+1 ≤ C * (v * (w^(3+0) * b * g))) :
    (w^d+1)*(t+(w^d+1)*((w^d+1)*v))+1 ≤ 16*C*(v*(w^(3+3*d)*b*g)) := by
  apply (cubic _ _ _ (Nat.one_le_pow d _ hw) hv).trans
  apply (Nat.mul_le_mul_left _ ht).trans
  rw [pow_add w 3 (3*d),Nat.mul_comm 3 d,pow_mul]
  exact le_of_eq (by ring)

#print axioms scaleBill
end AdaptiveTape.SharedExecution.VisitSplice.Root.Flex.Budget
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
