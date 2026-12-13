/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveWalshStrokeMagnitude
import AdaptiveWalshStrokeClear

namespace AdaptiveTape.SharedExecution.AstraWeighted.StrokeKernel
open OAI.Computability.IntegerMultiplication Code Bits
noncomputable section
set_option maxHeartbeats 520000

def denBits (k : ℕ) :=
  let r := walshShiftCount k ^ 2 * walshRepairChecks k
  r + (1 + walshWindowDegree k ^ 2) + r

def liftBits (k : ℕ) := 6 * walshShiftDegree k ^ 2 * walshRepairChecks k + 1
def precision (k : ℕ) := denBits k + (weightBits k + liftBits k) + 1

private theorem factorial (n : ℕ) : n.factorial ≤ 2^(n^2) := by
  rw [pow_two n,pow_mul]
  exact (Nat.factorial_le_pow n).trans (Nat.pow_le_pow_left (Nat.lt_two_pow_self (n := n)).le n)

theorem den_bound (k : ℕ) : divisor k ≤ 2^denBits k := by
  have hr : rowDen (walshShiftCount k) (walshRepairChecks k) ≤
      2^(walshShiftCount k ^ 2 * walshRepairChecks k) := by
    rw [pow_mul]; exact Nat.pow_le_pow_left (factorial _) _
  simp only [denBits,pow_add,pow_one]
  exact Nat.mul_le_mul (Nat.mul_le_mul hr (Nat.mul_le_mul_left 2 (factorial _))) hr

theorem den_lt (k : ℕ) : divisor k < 2^precision k :=
  (den_bound k).trans_lt (Nat.pow_lt_pow_right (by decide) (by unfold precision; omega))

theorem lifted_lt {k : ℕ} (j : Check k) : divisor k * liftFactor j < 2^precision k := by
  have h : liftFactor j ≤ 2^liftBits k := by
    apply Nat.pow_le_pow_right (by decide)
    exact (min_le_right ..).trans (Nat.add_le_add_right (Nat.mul_le_mul_left _ j.isLt) _)
  refine (Nat.mul_le_mul (den_bound k) h).trans_lt ?_
  rw [← pow_add]; exact Nat.pow_lt_pow_right (by decide) (by unfold precision; omega)

theorem num_lt {k : ℕ} (sign : Fin (walshQueryCount k) → ZMod 2) (r : Bool) (i j : Check k) :
    (numerator sign r i j).natAbs < 2^precision k := by
  have h : (liftFactor j : ℚ) ≤ 2^liftBits k := by
    unfold liftFactor
    push_cast
    exact pow_le_pow_right₀ (by norm_num) ((min_le_right ..).trans
      (Nat.add_le_add_right (Nat.mul_le_mul_left _ j.isLt) _))
  have hd : (divisor k : ℚ) ≤ 2^denBits k := by exact_mod_cast den_bound k
  have he : |(numerator sign r i j : ℚ)| < 2^precision k := by
    rw [numerator_spec,abs_mul,abs_mul,show |(divisor k : ℚ)| = _ from abs_of_nonneg (Nat.cast_nonneg _),
      show |(liftFactor j : ℚ)| = _ from abs_of_nonneg (Nat.cast_nonneg _)]
    refine (mul_le_mul hd (mul_le_mul (weight_bound sign r i j) h (by positivity) (by positivity))
      (by positivity) (by positivity)).trans_lt ?_
    rw [← pow_add,← pow_add]
    exact pow_lt_pow_right₀ (by norm_num) (Nat.lt_succ_self _)
  rw [← Int.cast_abs,← Int.natCast_natAbs] at he
  exact_mod_cast he

#print axioms num_lt
#print axioms lifted_lt
end
end AdaptiveTape.SharedExecution.AstraWeighted.StrokeKernel
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
