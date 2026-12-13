/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveWalshFlexAllowance
import AdaptiveWalshFlexClosed
import AdaptiveWalshFlexScaleBill

namespace AdaptiveTape.SharedExecution.VisitSplice.Root.Flex.Budget
open WalshGeneratedPhysical AstraPredict Pencil.Film MultiplierWorkDraft Filter
noncomputable section
set_option maxHeartbeats 400000

def waveBill (T : Parent → ℕ) (d : ℕ) (u : Parent) :=
  (W u.k^d+1) * (T u + (W u.k^d+1) * ((W u.k^d+1) * u.volume))

/-- A polynomial number of nested passes costs a fixed multiple of the
exponent in the time allowance and *nothing* in the space exponent. -/
theorem wave_funded (p : InterchangeProgram) (d : ℕ)
    {T U : Parent → ℕ} (hv : ∀ u, u.volume ≤ T u)
    (base : (allowance p 0).Covers T U) :
    (allowance p (3*d)).Covers (waveBill T d) U := by
  obtain ⟨C,h⟩ := base
  refine ⟨16*C,?_⟩
  filter_upwards [h] with k hk u hu
  obtain ⟨ht,hs⟩ := hk u hu
  constructor
  · exact scaleBill _ d _ (boost p u.k) _ _ C (batch_pos u.k) (hv u) ht
  · exact hs.trans (Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_left _ (by decide)))

#print axioms wave_funded
end
end AdaptiveTape.SharedExecution.VisitSplice.Root.Flex.Budget
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
