/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveInterpolationRuntimePreparedSemantics
import AdaptiveInterpolationRuntimeDivisionSemantics

/-! Convert final accumulator representation contracts from the physical
generated scan into the exact signed-word list consumed by the factorial
division bank. The per-row premise records canonical sign, magnitude, and
fixed-width representation explicitly. -/

namespace AdaptiveTape

open OAI.Computability.IntegerMultiplication.Code
open OAI.Computability.IntegerMultiplication.Bits
open OAI.Computability.NearSquareRoot.Space

theorem runtimePreparedDivisionOutput_numerators_eq_signedWords
    (p : RuntimePreparedDivisionInput) (numeratorWidth : ℕ)
    (term : Tally → Tally → ℤ)
    (hrepresentation : ∀ (coefficient : Tally),
      coefficient ∈ Iter.lineup (runtimeLagrangeNodeCount p.1) →
      let state := generatedLagrangeScanFold
        (Iter.lineup (runtimeLagrangeNodeCount p.1))
        (runtimeLagrangeDataAt
          (Iter.lineup (runtimeLagrangeNodeCount p.1), p.1) coefficient)
        p.1.2
      let total := ((Iter.lineup (runtimeLagrangeNodeCount p.1)).map
        (term coefficient)).sum
      state.2.1 = decide (total < 0) ∧
        value state.2.2 = total.natAbs ∧ state.2.2.length = numeratorWidth ∧
        total.natAbs < 2 ^ numeratorWidth) :
    (runtimePreparedDivisionOutput p).2.2 =
      (Iter.lineup (runtimeLagrangeNodeCount p.1)).map (fun coefficient =>
        runtimeSignedNumeratorWord numeratorWidth
          (((Iter.lineup (runtimeLagrangeNodeCount p.1)).map
            (term coefficient)).sum)) := by
  let indices := Iter.lineup (runtimeLagrangeNodeCount p.1)
  have hdecode := runtimeLagrangeCoefficientWords_decode indices (indices, p.1)
  change (indices.map (runtimeLagrangeCoefficientWord (indices, p.1))).map
      interpolationSignedDecode =
    indices.map (fun coefficient => runtimeSignedNumeratorWord numeratorWidth
      ((indices.map (term coefficient)).sum))
  rw [hdecode]
  apply List.map_congr_left
  intro coefficient hcoefficient
  rcases hrepresentation coefficient hcoefficient with
    ⟨hsign, hvalue, hlen, hfit⟩
  let state := generatedLagrangeScanFold indices
    (runtimeLagrangeDataAt (indices, p.1) coefficient) p.1.2
  let total := (indices.map (term coefficient)).sum
  have hword : state.2.2 = short numeratorWidth total.natAbs := by
    apply word_inject
    · rw [hlen, short_length]
    · rw [hvalue, value_short, Nat.mod_eq_of_lt]
      exact hfit
  have hsign' : state.2.1 = decide (total < 0) := by
    exact hsign
  change (state.2.1, state.2.2) =
    (decide (total < 0), short numeratorWidth total.natAbs)
  rw [hsign', hword]

#print axioms runtimePreparedDivisionOutput_numerators_eq_signedWords

end AdaptiveTape
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
