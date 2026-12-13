/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveWalshBankScale

namespace AdaptiveTape.SharedExecution.VisitSplice.Root.BankAgenda.Scale
open OAI.Computability.NearSquareRoot PhysicalWalshNode FixedPoint
open WalshGeneratedPhysical AstraWeighted Filter TreeRun
noncomputable section
set_option maxHeartbeats 320000
variable {d k l : ℕ}

theorem initial (d k : ℕ) : eps k ≤ tol d k 0 := by
  rw [eps,tol,div_le_div_iff₀ (by positivity) (by positivity),one_mul,← pow_add]
  exact pow_le_pow_right₀ (by norm_num) (by omega)

theorem verify_all {t : TreeRun} (branch : ∀ᶠ k : ℕ in atTop, t.Branch (cap d) (tol d) k) :
    ∀ᶠ k : ℕ in atTop, Verified t (cap d) k := by
  apply verified_eventually (tol := tol d)
  filter_upwards [fits d,branch,eventually_ge_atTop 4] with k budget g hk
  refine ⟨fun σ hs s hm => cap_start (budget _ (level_bound hk hs hm)),?_,initial d k,?_,g⟩
  · unfold cap; exact pow_le_pow_right₀ (by norm_num) (Nat.sub_le _ _)
  · intro n e safe
    subst k
    exact tol_end (budget _ (Safe_level hk safe))

/-- The same gain is available for recursive roundoff and for inputs
passed down the tree, in opposite directions. -/
def gain (d k l : ℕ) := (2:ℝ)^(6 * A k ^ l + W k ^ d)

theorem tolerance (d k l : ℕ) : gain d k (l+1) * tol d k l ≤ tol d k (l+1) := by
  unfold gain tol
  rw [← mul_div_assoc,← pow_add,add_comm]
  exact div_le_div_of_nonneg_right (pow_le_pow_right₀ (by norm_num) (step d k l)) (by positivity)

theorem capacity (h : spent d k (l+1) ≤ 2*k) :
    gain d k (l+1) * cap d k (l+1) ≤ cap d k l := by
  unfold gain cap
  rw [← pow_add]
  have := step d k l
  exact pow_le_pow_right₀ (by norm_num) (by omega)

#print axioms verify_all
#print axioms tolerance
#print axioms capacity
end
end AdaptiveTape.SharedExecution.VisitSplice.Root.BankAgenda.Scale
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
