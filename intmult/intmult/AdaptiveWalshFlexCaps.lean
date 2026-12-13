/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveWalshFlexTie

namespace AdaptiveTape.SharedExecution.VisitSplice.Root.Flex.Budget
open OAI.Computability.IntegerMultiplication Code
open OAI.Computability.NearSquareRoot PhysicalWalshNode Space FixedPoint PhysicalWalsh
open WalshGeneratedPhysical VisitPlacement VisitBase
noncomputable section
set_option maxHeartbeats 390000

private theorem scale {u v w x y a C : ℕ} (hy : 1 ≤ y)
    (h : u + v ≤ C * (y+1)) (hv : w ≤ a*v) (hx : x ≤ a*u) :
    x+w+1 ≤ (2*C+1)*(a*y+1) := by
  have e : x+w ≤ a * (C * (2*y)) := (Nat.add_le_add hx hv).trans (by
    rw [← Nat.mul_add]; exact Nat.mul_le_mul_left a (h.trans (Nat.mul_le_mul_left C
      (show y+1 ≤ 2*y by omega))))
  rw [show a * (C * (2*y)) = 2*C*(a*y) by ring] at e
  rw [Nat.add_mul,one_mul,Nat.mul_add]; omega

theorem caps (d : Budget) : ∃ C k₀ : ℕ, ∀ o : Occurrence, k₀ ≤ o.k → o.σ ≤ o.k/2 →
    o.node.input.count + o.node.ticks d.M + 1 + 1 ≤
      C * (d.time o.k * guardedClock d.K o.k o.σ o.shape.level + 1) ∧
    o.node.input.count + 2*o.node.frame d.D + 1 ≤ C * (d.room o.k * arena o.k o.σ + 1) := by
  obtain ⟨C,k₀,h⟩ := root_caps d.K
  refine ⟨2*C+1,k₀,fun o hk hs => ?_⟩
  obtain ⟨ht,hr⟩ := h o hk hs
  have pos : 0 < span o.k o.σ := by
    have e := Padding.total (A o.k) (VisitDescent.walshW_pos o.k) (hs.trans (Nat.div_le_self _ _))
    unfold span Pieces.extent
    rw [← A_eq_walshArity]
    exact e ▸ Nat.add_pos_left (Nat.two_pow_pos o.k) _
  rw [o.guardedClock_eq_clock_at_level d.K hs, Nat.add_assoc _ (o.node.ticks d.M) 1]
  rw [Nat.add_assoc] at ht
  constructor
  · exact scale (by unfold clock; exact Nat.add_pos_right _ (Nat.mul_pos (Nat.succ_pos _) pos))
      ht (d.ticks o.node) (Nat.le_mul_of_pos_left _ (d.ht o.k))
  · refine scale (Nat.succ_pos _) hr ?_ (Nat.le_mul_of_pos_left _ (d.hs o.k))
    unfold Node.frame D
    change 2 * (d.room o.k * _ * _) ≤ _
    rw [Nat.mul_assoc (d.room o.k),Nat.mul_left_comm]

#print axioms caps
end
end AdaptiveTape.SharedExecution.VisitSplice.Root.Flex.Budget
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
