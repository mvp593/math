/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveWalshAstraWeightedRestore
import AdaptiveWalshAstraPredictCongruence

/-! Replacing both semantic coefficients of the inverse lift by short
binary coefficients, with bit-identical output, *before* billing. -/
namespace AdaptiveTape.SharedExecution.AstraWeighted.Lift
open OAI.Computability.IntegerMultiplication Code
open OAI.Computability.NearSquareRoot Space FixedPoint
open private exactFraction exactFraction_spec from AdaptiveWalshGeneratedNodeIdentity
noncomputable section
set_option maxHeartbeats 450000

variable {k b n R : ℕ}

def compact (w x : ℕ) : HermiteFraction := ((false,Bits.phrase w x),[true])

theorem compact_valid (w x : ℕ) : hermiteFractionValid (compact w x) := by
  change 0 < Bits.value [true]; decide

theorem compact_value {w x : ℕ} (h : x < 2^w) : hermiteFractionValue (compact w x) = x := by
  have whole : Grid.whole (compact w x).1 = x := by
    change Grid.tag false * (Bits.value (Bits.phrase _ _) : ℤ) = _
    rw [Bits.value_phrase h]; simp [Grid.tag]
  rw [hermiteFractionValue,whole]
  change ((x:ℤ):ℚ)/(Bits.value [true]:ℚ) = _
  rw [show Bits.value [true] = 1 by decide]; simp

theorem compact_width (w x : ℕ) : (compact w x).1.2.length + (compact w x).2.length + 1 = w+2 := by
  simp [compact,Bits.phrase_length]

def shortLeg (b : ℕ) (f : Fin n → Record k) :=
  walshGrainMulAdd (compact (9*k+1) (2^(9*k))) (go (compact k b) f (List.finRange n)) 0

def realLeg (b : ℕ) (f : Fin n → Record k) :=
  walshGrainMulAdd (exactFraction ((2:ℚ)^(9*k))) (go (exactFraction b) f (List.finRange n)) 0

theorem short_eq (hb : b < R) (hR : R^2 ≤ k) (f : Fin n → Record k) :
    shortLeg b f = realLeg b f := by
  have h : b < 2^k := (show b ≤ k by nlinarith).trans_lt Nat.lt_two_pow_self
  have hw : 2^(9*k) < (2:ℕ)^(9*k+1) := pow_lt_pow_right₀ (by norm_num) (by omega)
  have hr : hermiteFractionValue (compact (9*k+1) (2^(9*k))) = (2:ℚ)^(9*k) := by
    rw [compact_value hw]; push_cast; rfl
  have e : (fun (a : Record k) (l : Fin n) => walshGrainMulAdd (compact k b) a (f l)) =
      (fun a l => walshGrainMulAdd (exactFraction b) a (f l)) := by
    funext a l; exact AstraPredict.Mac.substitute (compact_valid _ _) (compact_value h) _ _
  unfold shortLeg realLeg go
  rw [e,AstraPredict.Mac.substitute (compact_valid _ _) hr]

theorem real_accuracy (hk : 4 ≤ k) (hb : b < R) (hn : n ≤ R) (hR : R^2 ≤ k)
    (f : Fin n → Record k) (y : Fin n → ℂ) (hy : ∀ i, ‖y i‖ ≤ (2:ℝ)^(12*k+2))
    (hf : ∀ i, ‖value k (f i) - y i‖ ≤ spike (67*k)) :
    ‖value k (realLeg b f) - (2:ℂ)^(9*k) * (∑ i : Fin n, (b:ℂ)^i.val * y i)‖ ≤ 1/(2:ℝ)^(55*k) :=
  accuracy hk hb hn hR (exactFraction_spec b).2 (exactFraction_spec b).1
    (exactFraction_spec ((2:ℚ)^(9*k))).2 (exactFraction_spec _).1 f y hy hf

#print axioms short_eq
#print axioms real_accuracy
end
end AdaptiveTape.SharedExecution.AstraWeighted.Lift
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
