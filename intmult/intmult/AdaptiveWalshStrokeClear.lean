/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveWalshStrokeDen
import AdaptiveWalshStrokeReadout
import AdaptiveWalshSharedDenominator

namespace AdaptiveTape.SharedExecution.AstraWeighted.StrokeKernel
open OAI.Computability.IntegerMultiplication Code Bits Matrix
open private querySign from AdaptiveWalshHermite
noncomputable section
set_option maxHeartbeats 720000
variable {k : ℕ} (sign : Fin (walshQueryCount k) → ZMod 2)

/-- One divisor per width, independent of the spectral sign and check bank. -/
def divisor (k : ℕ) := matrixDen (walshShiftCount k) (walshRepairChecks k) (walshWindowDegree k).factorial

theorem divisor_pos (k : ℕ) : 0 < divisor k :=
  Nat.mul_pos (Nat.mul_pos (rowDen_pos _ _) (Nat.mul_pos (by decide) (Nat.factorial_pos _))) (rowDen_pos _ _)

theorem predictor_integer (r : Fin (walshShiftCount k)) :
    ∃ a : ℤ, ((walshWindowDegree k).factorial : ℚ) * generatedWalshRepairPredictorValue k sign r = a := by
  let y := generatedWalshRepairPredictorAt (k,List.ofFn (fun i => sign i == 1)) r
  have hd : value y.2 = (walshWindowDegree k).factorial := generatedWalshRepairPredictorAt_denWord k _ r
  have hc : hermiteFractionValue y = generatedWalshRepairPredictorValue k sign r :=
    (generatedWalshRepairPredictorAt_correct k sign r).2
  refine ⟨Grid.whole y.1,?_⟩
  rw [← hc,hermiteFractionValue,hd]
  have hp : (0:ℚ) < (walshWindowDegree k).factorial := by exact_mod_cast Nat.factorial_pos _
  field_simp

theorem weight_integer (right : Bool) (i j : Check k) :
    ∃ a : ℤ, (divisor k : ℚ) * hermiteFractionValue (weight sign right i j) = a := by
  obtain ⟨a,ha⟩ := matrix_integer (walshTapeRepairEmbedding k sign) (walshTapeRepairPositions_fit k sign)
    _ (querySign sign) _ (predictor_integer sign) i j
  simp only [weight_val,read,binaryHermiteCorrection_matrix,smul_zero,sub_zero,mulVec_single_one]
  cases right
  · exact ⟨a,ha⟩
  · refine ⟨querySign sign * a,?_⟩
    simp only [ite_true,Pi.smul_apply,smul_eq_mul,Int.cast_mul]
    rw [mul_left_comm]
    exact congrArg (fun v : ℚ => (querySign sign : ℚ) * v) ha

def numerator (right : Bool) (i j : Check k) := (weight_integer sign right i j).choose * liftFactor j

theorem numerator_spec (right : Bool) (i j : Check k) :
    (numerator sign right i j : ℚ) = (divisor k : ℚ) *
      (hermiteFractionValue (weight sign right i j) * (liftFactor j : ℚ)) := by
  rw [numerator,Int.cast_mul,Int.cast_natCast,← (weight_integer sign right i j).choose_spec,mul_assoc]

#print axioms numerator_spec
end
end AdaptiveTape.SharedExecution.AstraWeighted.StrokeKernel
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
