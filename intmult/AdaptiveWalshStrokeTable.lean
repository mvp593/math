/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveWalshStrokePrecision
import AdaptiveWalshStrokeJob

namespace AdaptiveTape.SharedExecution.AstraPredict.Mac
open OAI.Computability.IntegerMultiplication Code Bits
open private component from AdaptiveWalshAstraPredictCongruence
private theorem component_eq (r : Tally) {q : HermiteFraction} (v : hermiteFractionValid q) (x a : Grid.S) :
    Grid.whole (walshRationalMulAdd (r,q,x,a)) =
      quant (Grid.whole x * Grid.whole q.1 + Grid.whole a * value q.2) (value q.2) r.length :=
  component r v x a
end AdaptiveTape.SharedExecution.AstraPredict.Mac

namespace AdaptiveTape.SharedExecution.AstraWeighted.StrokeKernel
open OAI.Computability.IntegerMultiplication Code Bits
open AstraPredict.Mac
open private quant_congr from AdaptiveWalshAstraPredictCongruence
open private component_length from AdaptiveWalshPackedRational
open private querySign from AdaptiveWalshHermite
noncomputable section
set_option maxHeartbeats 570000
variable {k : ℕ} (sign : Fin (walshQueryCount k) → ZMod 2)

def tapeCoeff (p : Tally × Bool × HermiteFraction × Word) : Grid.Coef :=
  let z := walshRationalMulAdd (p.1,p.2.2.1,(false,p.2.2.2),walshZeroRow)
  (z,bif p.2.1 then Grid.neg z else z)

def lifted (j : Check k) := short (precision k) (divisor k * liftFactor j)

def coeff (r : Bool) (i j : Check k) := tapeCoeff (tally (precision k),
    walshCenteringBit (List.ofFn (fun i => sign i == 1)),weight sign r i j,lifted j)

theorem coeff_left (r : Bool) (i j : Check k) :
    Grid.whole (coeff sign r i j).1 = numerator sign r i j := by
  let q := weight sign r i j
  let x : Grid.S := (false,lifted j)
  let n := numerator sign r i j
  have hq : 0 < value q.2 := (weight_spec sign r i j).1
  have hx : Grid.whole x = ((divisor k * liftFactor j : ℕ) : ℤ) := by
    simp [Grid.whole,x,Grid.tag,lifted,value_short,Nat.mod_eq_of_lt (lifted_lt j)]
  have he : Grid.whole x * Grid.whole q.1 = n * (value q.2 : ℤ) := by
    rw [hx]
    have e : (n:ℚ) = (divisor k : ℚ) * (hermiteFractionValue q * liftFactor j) := numerator_spec sign r i j
    unfold hermiteFractionValue at e
    field_simp at e
    have g : ((divisor k * liftFactor j : ℕ) : ℚ) * (Grid.whole q.1 : ℚ) = (n:ℚ) * value q.2 := by
      push_cast
      linear_combination -e
    exact_mod_cast g
  change Grid.whole (walshRationalMulAdd (tally (precision k),q,x,walshZeroRow)) = n
  rw [component_eq _ (show hermiteFractionValid q from hq),walshZeroRow_whole,zero_mul,add_zero,tally_length,
    quant_congr _ n hq (by decide : 0 < 1) _ (by rw [Nat.cast_one,mul_one,he])]
  rw [quant,Nat.div_one,Nat.mod_eq_of_lt (show n.natAbs < _ from num_lt sign r i j),Int.sign_mul_natAbs]

theorem coeff_fit (r : Bool) (i : Check k) : Fits sign r i (coeff sign r i) := by
  intro j
  have h := coeff_left sign r i j
  refine ⟨h,?_⟩
  have hs := walshCenteringBit_value sign
  unfold coeff tapeCoeff at h ⊢
  dsimp only at h ⊢
  cases hb : walshCenteringBit (List.ofFn (fun i => sign i == 1))
  · rw [hb,ite_eq_right (by decide)] at hs
    have he : querySign sign = -1 := by exact_mod_cast (show (querySign sign : ℚ) = -1 by linarith)
    simp only [Bool.cond_false,h,he,mul_neg_one,neg_neg]
  · rw [hb,ite_eq_left rfl] at hs
    have he : querySign sign = 1 := by exact_mod_cast (show (querySign sign : ℚ) = 1 by linarith)
    simp only [Bool.cond_true,Grid.neg_r,h,he,mul_one]

def table : Table k sign (precision k) where
  d := short (precision k) (divisor k)
  c := coeff sign
  denom := by rw [value_short,Nat.mod_eq_of_lt (den_lt k)]
  fit := coeff_fit sign
  denWidth := by simp
  coeffWidth := by
    intro r i j
    unfold coeff tapeCoeff
    cases walshCenteringBit (List.ofFn (fun i => sign i == 1)) <;>
      simp only [Grid.neg,Bool.cond_false,Bool.cond_true,component_length,tally_length,le_refl,and_self]

#print axioms table
#print axioms coeff_fit
end
end AdaptiveTape.SharedExecution.AstraWeighted.StrokeKernel
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
