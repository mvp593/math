/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveWalshBankBits

namespace AdaptiveTape.SharedExecution.VisitSplice.Root.BankAgenda.Scale
open OAI.Computability.NearSquareRoot PhysicalWalshNode WalshGeneratedPhysical
open VisitCountBound AstraWeighted.StrokeKernel
noncomputable section
set_option maxHeartbeats 350000

def reserve (k : ℕ) := (2:ℝ)^(W k ^ 12)
variable {k x n : ℕ}

theorem into_reserve (h : x ≤ W k ^ n) (hn : n ≤ 12) : (2:ℝ)^x ≤ reserve k :=
  pow_le_pow_right₀ (by norm_num) (h.trans (Nat.pow_le_pow_right (one_le_W k) hn))

theorem cast_reserve (h : x ≤ W k ^ n) (hn : n ≤ 12) : (x:ℝ) ≤ reserve k :=
  le_trans (by exact_mod_cast (Nat.lt_two_pow_self (n := x)).le : (x:ℝ) ≤ 2^x) (into_reserve h hn)

theorem two_reserve (k : ℕ) : 2 ≤ reserve k := by
  simpa using cast_reserve (x := 2) (k := k) (n := 1) (by simpa using W_two k) (by decide)

theorem predict_reserve (k : ℕ) : (2:ℝ)^walshPredictorBits k ≤ reserve k :=
  into_reserve ((bits_W k).trans (factor (n := 3) (by decide))) (by decide)

theorem weight_reserve (k : ℕ) : (2:ℝ)^weightBits k ≤ reserve k :=
  into_reserve (weight_W k) (by decide)

theorem scale_reserve (k : ℕ) : (2:ℝ)^walshScaledScale k (walshRepairChecks k) ≤ reserve k :=
  into_reserve (scale_W k) (by decide)

theorem power_reserve {y : ℕ} (h : x ≤ W k) (g : y ≤ W k ^ 5) :
    ((x:ℝ)+1)^y ≤ reserve k := by
  have a : (x:ℝ)+1 ≤ 2 ^ W k := by
    exact_mod_cast (Nat.succ_le_succ h).trans (Nat.lt_two_pow_self (n := W k))
  refine (pow_le_pow_left₀ (by positivity) a y).trans ?_
  rw [← pow_mul]
  apply into_reserve (n := 6) _ (by decide)
  rw [show 6 = 5+1 by rfl,pow_succ']
  exact Nat.mul_le_mul_left _ g

theorem horner_reserve (k : ℕ) : ((walshQueryCount k:ℝ)+1)^walshWindowDegree k ≤ reserve k :=
  power_reserve (query_W k) (windowDegree_le_W_pow_five k)

theorem lift_reserve (k : ℕ) : ((walshShiftCount k:ℝ)+1)^walshRepairChecks k ≤ reserve k :=
  power_reserve (shifts_W k) ((checks_W k).trans (le_self_pow₀ (one_le_W k) (by decide)))

#print axioms horner_reserve
#print axioms lift_reserve
#print axioms predict_reserve
#print axioms scale_reserve
#print axioms weight_reserve
end
end AdaptiveTape.SharedExecution.VisitSplice.Root.BankAgenda.Scale
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
