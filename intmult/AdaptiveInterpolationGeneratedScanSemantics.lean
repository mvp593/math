/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveInterpolationBankScan
import AdaptiveInterpolationGeneratedWeightSemantics

/-! Semantic bridge for one emitted weighted sample update.  The bounded
executor is defined in `AdaptiveInterpolationBankScan`; this theorem records
the exact scalar coefficient it adds whenever the accumulator, product, and
signed merge satisfy their explicit no-overflow contracts. -/

namespace AdaptiveTape

open OAI.Computability.IntegerMultiplication.Code
open OAI.Computability.IntegerMultiplication.Bits
open OAI.Computability.NearSquareRoot.Space

theorem generatedLagrangeScanUpdate_value_eq_weighted_coefficient
    (data : GeneratedLagrangeScanData) (node : Tally)
    (state : GeneratedLagrangeAccumulator) (sampleValue coefficient : ℤ)
    (hfit : (Iter.pick (default : Word) (data.2, node)).length +
      (interpolationSignedDecode
        (generatedLagrangeWeight
          (((data.1.1.1.1, (data.1.1.1.2, node)), data.1.1.2), data.1.2))).2.length ≤
        state.1.length)
    (hacc : value state.2.2 < 2 ^ state.1.length)
    (hprod : value (Iter.pick (default : Word) (data.2, node)) *
      value (interpolationSignedDecode
        (generatedLagrangeWeight
          (((data.1.1.1.1, (data.1.1.1.2, node)), data.1.1.2), data.1.2))).2 <
        2 ^ state.1.length)
    (hsum : value state.2.2 +
      value (Iter.pick (default : Word) (data.2, node)) *
        value (interpolationSignedDecode
          (generatedLagrangeWeight
            (((data.1.1.1.1, (data.1.1.1.2, node)), data.1.1.2), data.1.2))).2 <
        2 ^ state.1.length)
    (hsample : (value (Iter.pick (default : Word) (data.2, node)) : ℤ) = sampleValue)
    (hweight : signedMagnitudeValue (interpolationSignedDecode
      (generatedLagrangeWeight
        (((data.1.1.1.1, (data.1.1.1.2, node)), data.1.1.2), data.1.2))) =
          coefficient) :
    signedMagnitudeValue (generatedLagrangeScanUpdate data node state).2 =
      signedMagnitudeValue state.2 + sampleValue * coefficient := by
  rw [generatedLagrangeScanUpdate_value_correct data node state hfit hacc hprod hsum]
  have hterm :
      (if (interpolationSignedDecode
          (generatedLagrangeWeight
            (((data.1.1.1.1, (data.1.1.1.2, node)), data.1.1.2), data.1.2))).1 then
        -((value (Iter.pick (default : Word) (data.2, node)) *
          value (interpolationSignedDecode
            (generatedLagrangeWeight
              (((data.1.1.1.1, (data.1.1.1.2, node)), data.1.1.2), data.1.2))).2 : ℕ) : ℤ)
      else ((value (Iter.pick (default : Word) (data.2, node)) *
          value (interpolationSignedDecode
            (generatedLagrangeWeight
              (((data.1.1.1.1, (data.1.1.1.2, node)), data.1.1.2), data.1.2))).2 : ℕ) : ℤ)) =
        sampleValue * coefficient := by
    rw [← hsample, ← hweight]
    cases h : interpolationSignedDecode
      (generatedLagrangeWeight
        (((data.1.1.1.1, (data.1.1.1.2, node)), data.1.1.2), data.1.2)) with
    | mk negative magnitude =>
      cases negative <;>
      simp [signedMagnitudeValue]
  rw [hterm]

/-- The same physical update, specialized to the generated Lagrange basis
coefficient. The header equality exposes the exact node count, coefficient
width, and output coefficient index consumed by the weight generator. -/
theorem generatedLagrangeScanUpdate_value_eq_lagrangeBasis_coeff
    (data : GeneratedLagrangeScanData) (node : Tally)
    (state : GeneratedLagrangeAccumulator) (sampleValue : ℤ)
    (degree index height widthBits coefficientIndex : ℕ)
    (hheader : data.1 =
      (((tally height, tally (degree + 1)), tally widthBits),
        tally coefficientIndex))
    (hnode : node = tally index)
    (hindex : index ≤ degree) (hfit : degree + 1 ≤ 2 ^ height)
    (hheight : 0 < height)
    (hnumeratorWidth : height * (degree + 1) + 2 ≤ widthBits)
    (hbinomialWidth : degree + 3 ≤ widthBits)
    (houtputWidth : interpolationFactorialBasisWidth degree ≤ widthBits)
    (hcoefficientIndex : coefficientIndex ≤ degree)
    (hlocalFit : (Iter.pick (default : Word) (data.2, node)).length +
      (interpolationSignedDecode
        (generatedLagrangeWeight
          (((data.1.1.1.1, (data.1.1.1.2, node)), data.1.1.2), data.1.2))).2.length ≤
        state.1.length)
    (hacc : value state.2.2 < 2 ^ state.1.length)
    (hprod : value (Iter.pick (default : Word) (data.2, node)) *
      value (interpolationSignedDecode
        (generatedLagrangeWeight
          (((data.1.1.1.1, (data.1.1.1.2, node)), data.1.1.2), data.1.2))).2 <
        2 ^ state.1.length)
    (hsum : value state.2.2 +
      value (Iter.pick (default : Word) (data.2, node)) *
        value (interpolationSignedDecode
          (generatedLagrangeWeight
            (((data.1.1.1.1, (data.1.1.1.2, node)), data.1.1.2), data.1.2))).2 <
        2 ^ state.1.length)
    (hsample : (value (Iter.pick (default : Word) (data.2, node)) : ℤ) = sampleValue) :
    signedMagnitudeValue (generatedLagrangeScanUpdate data node state).2 =
      signedMagnitudeValue state.2 + sampleValue *
        (lagrangeFactorialBasis (⟨index, by omega⟩ : Fin (degree + 1))).coeff
          coefficientIndex := by
  apply generatedLagrangeScanUpdate_value_eq_weighted_coefficient
    data node state sampleValue
    ((lagrangeFactorialBasis (⟨index, by omega⟩ : Fin (degree + 1))).coeff
      coefficientIndex)
    hlocalFit hacc hprod hsum hsample
  have hw := generatedLagrangeWeight_lagrangeBasis_coeff_exact
    degree index height widthBits coefficientIndex hindex hfit hheight
    hnumeratorWidth hbinomialWidth houtputWidth hcoefficientIndex
  simpa [hheader, hnode] using hw

end AdaptiveTape
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
