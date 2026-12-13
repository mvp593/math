/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveWalshTapePredictorSigns

/-! Compute the target sign on tape from the encoded spectral sign pattern. -/

namespace AdaptiveTape

open OAI.Computability.IntegerMultiplication OAI.Computability.IntegerMultiplication.Code
open OAI.Computability.IntegerMultiplication.Bits OAI.Computability.NearSquareRoot
open OAI.Computability.NearSquareRoot.Space
open private countTrueTally countTrueTally_poly ofFn_true_count from AdaptiveWalshTapeExceptional
open private querySign from AdaptiveWalshHermite

def walshTapeQuerySign (w : Word) : HermiteFraction :=
  (((Carry.half (countTrueTally w)).2,[true]),[true])

theorem walshTapeQuerySign_poly : Poly walshTapeQuerySign := by
  have encode : Easy (fun b : Bool => (((b,[true]),[true]) : HermiteFraction)) := by fun_prop
  exact countTrueTally_poly.compose (Carry.halfCost.compose (Easy.snd.compose encode)).poly

theorem walshTapeQuerySign_correct {m : ℕ} (sign : Fin m → ZMod 2) :
    let z := walshTapeQuerySign (List.ofFn (fun i => sign i == 1))
    hermiteFractionValid z ∧ hermiteFractionValue z = (querySign sign : ℚ) := by
  intro z
  have count : (countTrueTally (List.ofFn (fun i => sign i == 1))).length = ∑ i, (sign i).val := by
    have bit (x : ZMod 2) : digit (x == 1) = x.val := by decide +revert
    unfold countTrueTally
    rw [List.length_map, ofFn_true_count]
    simp only [bit]
  change (0 < value [true]) ∧ hermiteFractionValue z = (querySign sign : ℚ)
  refine ⟨by decide, ?_⟩
  let n := ∑ i, (sign i).val
  have repr : z = ((Carry.parity n,[true]),[true]) := by
    simp only [z, walshTapeQuerySign, Carry.half_v, count, n]
  have pow : (querySign sign : ℚ) = (-1 : ℚ) ^ (n % 2) := by
    unfold querySign
    rw [Int.cast_pow, Int.cast_neg, Int.cast_one, ← neg_one_pow_eq_pow_mod_two]
  rw [repr,pow]
  have par := Carry.parity_d n
  cases b : Carry.parity n <;> rw [b] at par <;>
    norm_num [hermiteFractionValue, Grid.whole, Grid.tag, Bits.value, Bits.digit, ← par]

#print axioms walshTapeQuerySign_poly
#print axioms walshTapeQuerySign_correct

end AdaptiveTape
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
