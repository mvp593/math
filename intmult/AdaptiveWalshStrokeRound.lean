/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveWalshAstraPredictCongruence
import AdaptiveWalshInversePreScale

namespace AdaptiveTape.SharedExecution.AstraPredict.Mac
open OAI.Computability.IntegerMultiplication Code Bits
open OAI.Computability.NearSquareRoot FixedPoint
open private component quant_congr grid_quant from AdaptiveWalshAstraPredictCongruence
open private quotient_floor from AdaptiveWalshRationalRecord
noncomputable section
set_option maxHeartbeats 550000

private theorem drop_value (n : ℕ) (x : Word) : Bits.value (x.drop n) = Bits.value x / 2 ^ n := by
  induction n generalizing x with
  | zero => simp
  | succ k ih =>
    cases x with
    | nil => simp
    | cons a l =>
      rw [List.drop_succ_cons, ih, pow_succ', ← Nat.div_div_eq_div_mul, value_half]

/-- Consume the large power of two by dropping low numerator bits before
streaming division. Only the shared short denominator enters the divider. -/
def shiftDivide (p : Tally × Tally × Word × Grid.S) : Grid.S :=
  (p.2.2.2.1,streamingCoefficientQuotient (p.1,p.2.2.1,(cutLists (p.2.1,p.2.2.2.2)).2))

theorem shiftDivide_eq (w n : ℕ) (d : Word) (x : Grid.S) (hd : 0 < Bits.value d) :
    Grid.whole (shiftDivide (tally w,tally n,d,x)) = quant (Grid.whole x) (2^n * Bits.value d) w := by
  unfold shiftDivide
  rw [quotient_floor _ hd]
  simp only [cutLists,tally_length,drop_value,Nat.div_div_eq_div_mul]
  exact grid_quant x _ _

/-- Bit-exact, including negative inputs and wrap; no range premise. -/
theorem shiftDivide_record (k : ℕ) (d : Word) (x : Grid.S) (q : HermiteFraction)
    (hd : 0 < Bits.value d) (hq : hermiteFractionValid q)
    (eq : (Grid.whole x : ℚ) = (Bits.value d : ℚ) * (hermiteFractionValue q * 2^fractionBits k)) :
    Grid.wrapMap (componentBits k)
      ⟨Grid.whole (shiftDivide (tally (componentBits k),tally (9*k),d,x)),0⟩ =
      walshRecordAt k (walshInverseScaledFraction k q) := by
  have h : hermiteFractionValid (walshInverseScaledFraction k q) := walshPreScaleDen_pos _ _ hq
  unfold walshRecordAt walshRecordWrapAt walshRecordEncode walshRecordScale
  rw [shiftDivide_eq _ _ _ _ hd,component _ h,walshPowRow_whole,walshZeroRow_whole,zero_mul,add_zero]
  simp only [walshInverseScaledFraction,walshPreScaleDen_value,tally_length]
  congr 2
  apply quant_congr _ _ (Nat.mul_pos (by positivity) hd) (Nat.mul_pos (by positivity) hq)
  unfold hermiteFractionValue at eq
  have hpos : 0 < Bits.value q.2 := hq
  have e : Grid.whole x * (Bits.value q.2 : ℤ) = Bits.value d * (Grid.whole q.1 * (2:ℤ)^fractionBits k) := by
    field_simp at eq
    rw [← mul_assoc]
    exact_mod_cast eq
  push_cast
  linear_combination (2:ℤ)^(9*k) * e

#print axioms shiftDivide_record
end
end AdaptiveTape.SharedExecution.AstraPredict.Mac
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
