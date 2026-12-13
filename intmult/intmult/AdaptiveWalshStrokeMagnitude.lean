/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveWalshStrokeKernel
import AdaptiveWalshGeneratedSolveBound

namespace AdaptiveTape.SharedExecution.AstraWeighted.StrokeKernel
open Matrix
open private decoder_nat_bound from AdaptiveWalshGeneratedSolveBound
open private querySign from AdaptiveWalshHermite
noncomputable section
set_option maxHeartbeats 620000

def columnBits (k : ℕ) := (walshShiftCount k + 1) * walshRepairChecks k
def weightBits (k : ℕ) := walshRepairChecks k +
  ((columnBits k + (walshPredictorBits k + 1)) + columnBits k)

private theorem smallNat (n : ℕ) : (n:ℚ) ≤ 2^n := by
  exact_mod_cast (Nat.lt_two_pow_self (n := n)).le

theorem weight_bound {k : ℕ} (sign : Fin (walshQueryCount k) → ZMod 2) (right : Bool)
    (i t : Index k) : |hermiteFractionValue (weight sign right i t)| ≤ (2:ℚ)^weightBits k := by
  let e := walshTapeRepairEmbedding k sign
  let j := (walshTapeRepairPositions k sign).length
  let L := lagrangeCheckDecode (fun b => ((e b).val : ℚ)) (walshTapeRepairPositions_fit k sign)
  let d := fun b => -(generatedWalshRepairPredictorValue k sign (e b) + 2*(querySign sign : ℚ)) / 2
  have hj : j ≤ walshRepairChecks k := walshTapeRepairPositions_fit k sign
  have hz : |(querySign sign : ℚ)| = 1 := by simp [querySign,abs_pow]
  have hl (b : Fin j) (s : Index k) : |L b s| ≤ (2:ℚ)^columnBits k := by
    refine (decoder_nat_bound e hj b s).trans ?_
    rw [columnBits,pow_mul]
    exact (pow_le_pow_left₀ (by positivity) (show (1:ℚ)+walshShiftCount k ≤ 2^(walshShiftCount k+1) by
      simpa [add_comm] using smallNat (walshShiftCount k+1)) j).trans (pow_le_pow_right₀ (one_le_pow₀ (by norm_num : (1:ℚ) ≤ 2)) hj)
  have hd (b : Fin j) : |d b| ≤ (2:ℚ)^(walshPredictorBits k + 1) := by
    have hp : |generatedWalshRepairPredictorValue k sign (e b)| ≤ (2:ℚ)^walshPredictorBits k := by
      unfold generatedWalshRepairPredictorValue walshPredictorBits
      dsimp only
      norm_cast
      exact walshCompactPredictor_abs_le k _ _ sign _
    unfold d
    rw [abs_div,abs_neg,abs_of_pos (by norm_num : (0:ℚ)<2),pow_succ]
    apply (div_le_iff₀ (by norm_num : (0:ℚ)<2)).mpr
    refine (abs_add_le ..).trans ?_
    rw [abs_mul,hz,mul_one,abs_of_pos (by norm_num : (0:ℚ)<2)]
    linarith [one_le_pow₀ (by norm_num : (1:ℚ) ≤ 2) (n := walshPredictorBits k)]
  have a := correctionMatrix_entry_bound L d _ _ (by positivity : 0 ≤ (2:ℚ)^columnBits k)
    (by positivity : 0 ≤ (2:ℚ)^(walshPredictorBits k+1)) hl hd i t
  have h : |(Lᵀ * diagonal d * L) i t| ≤ (2:ℚ)^weightBits k := by
    rw [weightBits,pow_add,pow_add _ _ (columnBits k),pow_add _ (columnBits k)]
    exact a.trans (mul_le_mul_of_nonneg_right ((Nat.cast_le.mpr hj).trans (smallNat _)) (by positivity))
  simp only [weight_val,read,binaryHermiteCorrection_matrix,smul_zero,sub_zero,mulVec_single_one]
  cases right
  · exact h
  · simp only [ite_true,Pi.smul_apply,smul_eq_mul,abs_mul,hz,one_mul]
    exact h

#print axioms weight_bound
end
end AdaptiveTape.SharedExecution.AstraWeighted.StrokeKernel
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
