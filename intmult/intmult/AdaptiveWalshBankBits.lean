/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveWalshVisitCountBound
import AdaptiveWalshStrokeMagnitude
import AdaptiveWalshScaledEmitted

namespace AdaptiveTape.SharedExecution.VisitSplice.Root.BankAgenda.Scale
open OAI.Computability.NearSquareRoot PhysicalWalshNode WalshGeneratedPhysical
open VisitCountBound AstraWeighted.StrokeKernel
noncomputable section
set_option maxHeartbeats 350000

theorem query_W (k : ℕ) : walshQueryCount k ≤ W k := by
  have a := two_pow_succ_le_W k
  rw [pow_succ] at a
  have b := Nat.one_le_two_pow (n := walshQueryExponent k)
  unfold walshQueryCount
  omega

theorem W_two (k : ℕ) : 2 ≤ W k := by
  have a := query_W k
  have b := Nat.one_le_two_pow (n := walshQueryExponent k)
  unfold walshQueryCount at a
  omega

theorem shifts_W (k : ℕ) : walshShiftCount k ≤ W k :=
  Nat.le_mul_of_pos_right _ (by positivity : 0 < (2 ^ walshAlphabetExponent k) ^ (2 * walshHalfLabels k))

theorem checks_W (k : ℕ) : walshRepairChecks k ≤ W k :=
  (Nat.div_le_self ..).trans (shifts_W k)

theorem factor {k m n c : ℕ} (h : c ≤ 2^n) : c * W k ^ m ≤ W k ^ (n+m) := by
  rw [pow_add]
  exact Nat.mul_le_mul_right _ (h.trans (Nat.pow_le_pow_left (W_two k) n))

theorem bits_W (k : ℕ) : walshPredictorBits k ≤ 7 * W k ^ 5 := by
  have a := (query_W k).trans (le_self_pow₀ (one_le_W k) (by decide : 5 ≠ 0))
  have b := windowDegree_le_W_pow_five k
  have c := one_le_pow₀ (one_le_W k) (n := 5)
  unfold walshPredictorBits walshWindowDegree at *
  omega

theorem weight_W (k : ℕ) : weightBits k ≤ W k ^ 9 := by
  have a := checks_W k
  have b := shifts_W k
  have c := one_le_W k
  have col : columnBits k ≤ 2 * W k ^ 2 := by
    unfold columnBits
    rw [pow_two,← Nat.mul_assoc]
    exact Nat.mul_le_mul (by omega) a
  have d := bits_W k
  have e := Nat.pow_le_pow_right c (show 2 ≤ 5 by decide)
  have f := le_self_pow₀ c (by decide : 5 ≠ 0)
  refine le_trans ?_ (factor (k := k) (m := 5) (n := 4) (c := 16) (by decide))
  unfold weightBits
  omega

theorem scale_W (k : ℕ) : walshScaledScale k (walshRepairChecks k) ≤ W k ^ 7 := by
  have a := checks_W k
  have b : walshShiftDegree k ≤ W k := by
    rw [walshShiftDegree,walshQueryCount_clog]
    exact Nat.lt_two_pow_self.le.trans (two_pow_succ_le_W k)
  have c := one_le_W k
  have e := Nat.mul_le_mul (Nat.mul_le_mul_left 6 (Nat.pow_le_pow_left b 2))
    (show walshRepairChecks k + 1 ≤ 2 * W k by omega)
  rw [show 6 * W k ^ 2 * (2 * W k) = 12 * W k ^ 3 by ring] at e
  have g := one_le_pow₀ c (n := 3)
  refine le_trans ?_ (factor (k := k) (m := 3) (n := 4) (c := 16) (by decide))
  unfold walshScaledScale
  omega

#print axioms bits_W
#print axioms weight_W
#print axioms scale_W
end
end AdaptiveTape.SharedExecution.VisitSplice.Root.BankAgenda.Scale
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
