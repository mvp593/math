/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveWalshBankRoom
import AdaptiveWalshBankGain

namespace AdaptiveTape.SharedExecution.VisitSplice.Root.BankAgenda.Scale
open OAI.Computability.NearSquareRoot PhysicalWalshNode WalshGeneratedPhysical
noncomputable section
set_option maxHeartbeats 320000

def degree : ℕ := 12 + 80

theorem allowance {k l : ℕ} (h : spent degree k (l+1) ≤ 2*k) :
    Room k (width k (l+1)) (cap degree k (l+1)) (tol degree k l)
      (cap degree k l) (tol degree k (l+1)) := by
  have a : width k (l+1) ^ 6 * reserve k ^ 80 ≤ gain degree k (l+1) := pay 12 k (l+1) 80
  refine ⟨le_trans (by norm_num) (two_width _ _),one_le_pow₀ (by norm_num),?_,?_,?_,?_,?_,
    a.trans (local_small h)⟩
  · exact div_le_div_of_nonneg_right (one_le_pow₀ (by norm_num)) (by positivity)
  · exact pow_le_pow_right₀ (by norm_num) (Nat.sub_le ..)
  · exact (tol_end h).trans ((div_le_one (by positivity)).mpr (one_le_pow₀ (by norm_num)))
  · exact (mul_le_mul_of_nonneg_right a (by unfold cap; positivity : 0 ≤ cap degree k (l+1))).trans
      (capacity h)
  · exact (mul_le_mul_of_nonneg_right a (by unfold tol; positivity : 0 ≤ tol degree k l)).trans
      (tolerance degree k l)

#print axioms allowance
end
end AdaptiveTape.SharedExecution.VisitSplice.Root.BankAgenda.Scale
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
