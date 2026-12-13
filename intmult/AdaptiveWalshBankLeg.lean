/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveWalshBankInverse

namespace AdaptiveTape.SharedExecution.AstraWeighted.Recenter
open OAI.Computability.NearSquareRoot PhysicalWalshNode FixedPoint
open WalshGeneratedPhysical VisitSplice
noncomputable section
set_option maxHeartbeats 350000
variable {p : Parent} {ε M N : ℝ} {px x y : p.Bank}

def legAt (p : Parent) (ε M N : ℝ) := repairNoise p ε + (walshRepairChecks p.k : ℝ) *
  (((walshShiftCount p.k : ℝ)+1)^walshRepairChecks p.k * (widthGain p * (2 * residualAt p M N)))

theorem leg_relative (hm : 0 ≤ M) (hn : 0 ≤ N) (hp : ∀ i, ‖value p.k (px i)‖ ≤ M)
    (hx : ∀ i, ‖value p.k (x i)‖ ≤ N) (r : Bool)
    (h : ∀ a b, ‖value p.k (y (slot a b)) - correctionLeg (checks px) (checks x) r a b‖ ≤
      repairNoise p ε) (i : Fin (extent p)) : ‖value p.k (y i)‖ ≤ legAt p ε M N := by
  have hpx := sample_relative hm hp
  have hxx := sample_relative hn hx
  obtain ⟨⟨b,j⟩,rfl⟩ := (physical p).surjective i
  obtain ⟨a,rfl⟩ := (placeRank p).surjective j
  rw [physical_slot]
  refine (norm_le_norm_sub_add _ _).trans (add_le_add (h a b) ?_)
  unfold correctionLeg
  refine (norm_sum_le _ _).trans ?_
  refine le_trans (Finset.sum_le_card_nsmul _ _
    (((walshShiftCount p.k : ℝ)+1)^walshRepairChecks p.k * (widthGain p * (2 * residualAt p M N))) ?_) ?_
  · intro l _
    rw [norm_mul,norm_pow,Complex.norm_natCast]
    exact mul_le_mul (le_trans (pow_le_pow_left₀ (by positivity)
      ((Nat.cast_le.mpr b.isLt.le).trans (le_add_of_nonneg_right (by norm_num : (0:ℝ) ≤ 1))) _)
      (pow_le_pow_right₀ (by simp) l.isLt.le)) (inverse_bound hpx hxx r a l) (norm_nonneg _) (by positivity)
  · simp [Check]

#print axioms leg_relative
end
end AdaptiveTape.SharedExecution.AstraWeighted.Recenter
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
