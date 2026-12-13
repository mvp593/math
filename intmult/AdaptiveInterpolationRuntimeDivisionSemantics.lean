/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveInterpolationDivisionBank
import LongShortMul

/-! A reusable coefficient-bank arithmetic bridge. Under explicit fit and
exact-multiple hypotheses for each signed numerator, the physical streaming
divider emits the corresponding fixed-width quotient words and one high zero
word. -/

namespace AdaptiveTape

open OAI.Computability.IntegerMultiplication.Code
open OAI.Computability.IntegerMultiplication.Bits
open OAI.Computability.NearSquareRoot.Space

open private divisionBankWord from AdaptiveInterpolationDivisionBank
open private value_fill_false from LongShortMul

def runtimeSignedNumeratorWord (width : ℕ) (x : ℤ) : Bool × Word :=
  (decide (x < 0), short width x.natAbs)

theorem streamingCoefficientBank_exact_of_quotient_contract
    (numerators : List ℤ) (denominator denominatorWidth numeratorWidth quotientWidth : ℕ)
    (hden : 0 < denominator)
    (hdenFit : denominator < 2 ^ denominatorWidth)
    (hquotientFit : ∀ c ∈ numerators,
      Int.toNat (c / (denominator : ℤ)) < 2 ^ quotientWidth)
    (hquotientExact : ∀ c ∈ numerators, 0 ≤ c ∧
      value (short numeratorWidth c.natAbs) =
        denominator * Int.toNat (c / (denominator : ℤ))) :
    streamingCoefficientBank
      (numerators.map (runtimeSignedNumeratorWord numeratorWidth),
        (short denominatorWidth denominator, tally quotientWidth)) =
      (numerators.map (fun c => short quotientWidth
        (Int.toNat (c / (denominator : ℤ)))) ++ [short quotientWidth 0]) := by
  have divisorValue : value (short denominatorWidth denominator) = denominator :=
    by rw [value_short, Nat.mod_eq_of_lt hdenFit]
  have hpos : 0 < value (short denominatorWidth denominator) := by
    rw [divisorValue]
    exact hden
  have zero : fill false (tally quotientWidth) = short quotientWidth 0 := by
    exact word_inject _ _ (by simp [fill_eq])
      (by simp [value_fill_false, value_short])
  have element (c : ℤ) (hc : c ∈ numerators) :
      divisionBankWord (short denominatorWidth denominator, tally quotientWidth)
        (runtimeSignedNumeratorWord numeratorWidth c) =
          short quotientWidth (Int.toNat (c / (denominator : ℤ))) := by
    have hnum : value (short numeratorWidth c.natAbs) =
        value (short denominatorWidth denominator) *
          Int.toNat (c / (denominator : ℤ)) := by
      rw [divisorValue]
      exact (hquotientExact c hc).2
    unfold divisionBankWord runtimeSignedNumeratorWord
    rw [streamingCoefficientQuotient_exact _
      (Int.toNat (c / (denominator : ℤ))) hpos hnum
      (by simpa only [tally_length] using hquotientFit c hc)]
    simp only [tally_length]
  simp only [streamingCoefficientBank, List.map_map, zero]
  congr 1
  exact List.map_congr_left element

#print axioms streamingCoefficientBank_exact_of_quotient_contract

end AdaptiveTape
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
