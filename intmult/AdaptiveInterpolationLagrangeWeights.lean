/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveInterpolationSignedBinomial

/-! A tape-driven adapter for the integer Lagrange weights.  For node `j` in
an ordered prefix of `d+1` candidates, the numerator coefficient is produced
by the pinned delete-node recurrence and the common-denominator multiplier
`(-1)^(d-j) * choose d j` is produced by the signed binomial recurrence.
Their signed product is the coefficient of `d!` times the `j`th Lagrange
basis polynomial. -/

namespace AdaptiveTape

open OAI.Computability.IntegerMultiplication.Code
open OAI.Computability.IntegerMultiplication.Bits
open OAI.Computability.NearSquareRoot.Space

abbrev GeneratedLagrangeWeightInput :=
  ((Tally × (Tally × Tally)) × Tally) × Tally

abbrev GeneratedLagrangeWeightHeader :=
  (Tally × (Tally × Tally)) × Tally

abbrev GeneratedLagrangeWeightBinomialInput :=
  GeneratedLagrangeWeightHeader × (Tally × Tally)

/-- The raw signed weight row coefficient, with all schedule parameters on
tape: node height, candidate count, node index, coefficient width, and
coefficient index. -/
def generatedLagrangeNumeratorWord (p : GeneratedLagrangeWeightInput) : Word :=
  let header := p.1.1
  let width := p.1.2
  let coefficientIndex := p.2
  Iter.pick (default : Word)
    (interpolationFactorDynamicSequenceFold
      (interpolationGeneratedFactorTable header) width, coefficientIndex)

def generatedLagrangeBinomialWord (p : GeneratedLagrangeWeightInput) : Word :=
  let header := p.1.1
  let width := p.1.2
  Iter.pick (default : Word)
    (interpolationSignedBinomialRow header.1 header.2.1 header.2.2 width,
      header.2.2)

def generatedLagrangeWeight (p : GeneratedLagrangeWeightInput) : Word :=
  interpolationSignedWordProduct
    (p.1.2, (generatedLagrangeNumeratorWord p, generatedLagrangeBinomialWord p))

/-- Semantic adapter for the generated weight command. The two hypotheses
are per-word contracts for the generated numerator and binomial rows; the
fit hypothesis is exactly the low-word multiplication condition required by
`LongShortMul`. This keeps the physical coefficient proof independent of any
assumption that an arithmetic recurrence alone realizes its tape trace. -/
theorem generatedLagrangeWeight_value_of_components
    (p : GeneratedLagrangeWeightInput) (numeratorValue binomialValue : ℤ)
    (hnumerator : signedMagnitudeValue (interpolationSignedDecode
      (generatedLagrangeNumeratorWord p)) = numeratorValue)
    (hbinomial : signedMagnitudeValue (interpolationSignedDecode
      (generatedLagrangeBinomialWord p)) = binomialValue)
    (hfit : value (interpolationSignedDecode
        (generatedLagrangeNumeratorWord p)).2 *
      value (interpolationSignedDecode
        (generatedLagrangeBinomialWord p)).2 < 2 ^ p.1.2.length) :
    signedMagnitudeValue (interpolationSignedDecode
      (generatedLagrangeWeight p)) = numeratorValue * binomialValue := by
  change signedMagnitudeValue (interpolationSignedDecode
      (interpolationSignedWordProduct
        (p.1.2, (generatedLagrangeNumeratorWord p,
          generatedLagrangeBinomialWord p)))) = _
  rw [interpolationSignedWordProduct_value_correct]
  · rw [hnumerator, hbinomial]
  · exact hfit

/-- Once the generated component rows are tied to their integer polynomial
coefficients, this is the exact common-factor Lagrange coefficient. -/
theorem generatedLagrangeWeight_coeff_correct
    (p : GeneratedLagrangeWeightInput) (coefficient : ℤ)
    (numeratorValue binomialValue : ℤ)
    (hnumerator : signedMagnitudeValue (interpolationSignedDecode
      (generatedLagrangeNumeratorWord p)) = numeratorValue)
    (hbinomial : signedMagnitudeValue (interpolationSignedDecode
      (generatedLagrangeBinomialWord p)) = binomialValue)
    (hfit : value (interpolationSignedDecode
        (generatedLagrangeNumeratorWord p)).2 *
      value (interpolationSignedDecode
        (generatedLagrangeBinomialWord p)).2 < 2 ^ p.1.2.length)
    (hcoeff : numeratorValue * binomialValue = coefficient) :
    signedMagnitudeValue (interpolationSignedDecode
      (generatedLagrangeWeight p)) =
      coefficient := by
  rw [generatedLagrangeWeight_value_of_components p numeratorValue binomialValue
    hnumerator hbinomial hfit, hcoeff]

theorem generatedLagrangeWeight_bounded :
    ∃ time space, BoundedTask time space
      (fun p : GeneratedLagrangeWeightInput => send p)
      (fun p => send (generatedLagrangeWeight p)) := by
  obtain ⟨numeratorTime, numeratorSpace, numerator⟩ :=
    interpolationGeneratedNumeratorCoefficient_dynamic_bounded
  obtain ⟨binomialTime, binomialSpace, binomialRow⟩ :=
    interpolationSignedBinomialRow_bounded
  obtain ⟨productTime, productSpace, product⟩ :=
    interpolationSignedWordProduct_bounded
  let binomialCoefficientEasy : Easy
      (fun p : (Tally × List Word) × (Tally × Tally) =>
        Iter.pick (default : Word) (p.1.2, p.2.2)) := by
    fun_prop
  let binomialCoefficient0 := BoundedTask.of_time binomialCoefficientEasy
  have binomialCoefficient : BoundedTask
      (fun p : (Tally × List Word) × (Tally × Tally) => size p)
      (fun p => (send p).count + size p)
      (fun p => (send p.1).fork (send p.2))
      (fun p => send (Iter.pick (default : Word) (p.1.2, p.2.2))) :=
    binomialCoefficient0.conform (fun _ => rfl) (fun _ => rfl)
      (fun p => by simp [send_prod]) (fun _ => rfl)
  let rowOn := binomialRow.on
    (Prod.fst : GeneratedLagrangeWeightBinomialInput → GeneratedLagrangeWeightHeader)
  let rowPark := rowOn.left
    (fun p : GeneratedLagrangeWeightBinomialInput => send p.2)
  let rowParkPacked := rowPark
  let prepare : GeneratedLagrangeWeightInput → GeneratedLagrangeWeightBinomialInput :=
    fun p => ⟨p.1, (p.2, p.1.1.2.2)⟩
  have prepareEasy : Easy prepare := by
    unfold prepare
    fun_prop
  let prepare0 := BoundedTask.of_time prepareEasy
  have prepareTask : BoundedTask
      (fun p : GeneratedLagrangeWeightInput => size p)
      (fun p => (send p).count + size p)
      (fun p => send p)
      (fun p => send (prepare p)) :=
    prepare0.conform (fun _ => rfl) (fun _ => rfl)
      (fun _ => rfl) (fun _ => rfl)
  have rowParkPackedFromSend : BoundedTask
      (fun p : GeneratedLagrangeWeightBinomialInput => binomialTime p.1)
      (fun p => binomialSpace p.1 + (send p.2).count)
      (fun p => send p)
      (fun p => (send (p.1.2, interpolationSignedBinomialRow
          p.1.1.1 p.1.1.2.1 p.1.1.2.2 p.1.2)).fork (send p.2)) :=
    rowParkPacked.conform (fun _ => rfl) (fun _ => rfl)
      (fun p => by simp [send_prod]) (fun _ => rfl)
  let rowParkPrepared := rowParkPackedFromSend.on prepare
  let binomialOutputInput (p : GeneratedLagrangeWeightInput) :=
    Prod.mk (Prod.mk p.1.2 (interpolationSignedBinomialRow
      p.1.1.1 p.1.1.2.1 p.1.1.2.2 p.1.2))
      (Prod.mk p.2 p.1.1.2.2)
  let binomialCoefficientPrepared := binomialCoefficient.on binomialOutputInput
  let binomialCoefficientTask := prepareTask.compose
    (rowParkPrepared.compose binomialCoefficientPrepared)
  let duplicateEasy : Easy (fun p : GeneratedLagrangeWeightInput => (p, p)) := by
    fun_prop
  let duplicate0 := BoundedTask.of_time duplicateEasy
  have duplicateTask : BoundedTask
      (fun p : GeneratedLagrangeWeightInput => size p)
      (fun p => (send p).count + size p)
      (fun p => send p)
      (fun p => (send p).fork (send p)) :=
    duplicate0.conform (fun _ => rfl) (fun _ => rfl)
      (fun _ => rfl) (fun p => by simp [send_prod])
  let numeratorPark := (numerator.on Prod.fst).left
    (fun p : GeneratedLagrangeWeightInput × GeneratedLagrangeWeightInput =>
      send p.2)
  have numeratorParkPacked : BoundedTask
      (fun p : GeneratedLagrangeWeightInput × GeneratedLagrangeWeightInput =>
        numeratorTime p.1)
      (fun p => numeratorSpace p.1 + (send p.2).count)
      (fun p => (send p.1).fork (send p.2))
      (fun p => (send (
        Iter.pick (default : Word)
          (interpolationFactorDynamicSequenceFold
            (interpolationGeneratedFactorTable p.1.1.1) p.1.1.2,
            p.1.2))).fork (send p.2)) :=
    numeratorPark.conform (fun _ => rfl) (fun _ => by omega)
      (fun _ => rfl) (fun _ => rfl)
  let first := duplicateTask.compose
    (numeratorParkPacked.on (fun p : GeneratedLagrangeWeightInput => (p, p)))
  let numeratorValue (p : GeneratedLagrangeWeightInput) :=
    Iter.pick (default : Word)
      (interpolationFactorDynamicSequenceFold
        (interpolationGeneratedFactorTable p.1.1) p.1.2, p.2)
  let binomialValue (p : GeneratedLagrangeWeightInput) :=
    Iter.pick (default : Word)
      (interpolationSignedBinomialRow p.1.1.1 p.1.1.2.1 p.1.1.2.2 p.1.2,
        p.1.1.2.2)
  let repackEasy : Easy (fun p : Word × GeneratedLagrangeWeightInput =>
      ((p.1, p.2.1.2), p.2)) := by fun_prop
  let repack0 := BoundedTask.of_time repackEasy
  have repack : BoundedTask
      (fun p : Word × GeneratedLagrangeWeightInput => size p)
      (fun p => (send p).count + size p)
      (fun p => (send p.1).fork (send p.2))
      (fun p => (send (p.1, p.2.1.2)).fork (send p.2)) :=
    repack0.conform (fun _ => rfl) (fun _ => rfl)
      (fun p => by simp [send_prod]) (fun p => by simp [send_prod])
  let firstRepacked := first.compose (repack.on
    (fun p : GeneratedLagrangeWeightInput => (numeratorValue p, p)))
  let binomialWithPark := (binomialCoefficientTask.on Prod.snd).right
    (fun p : (Word × Tally) × GeneratedLagrangeWeightInput => send p.1)
  let withBinomial := firstRepacked.compose (binomialWithPark.on
    (fun p : GeneratedLagrangeWeightInput =>
      ((numeratorValue p, p.1.2), p)))
  let finishEasy : Easy (fun p : (Word × Tally) × Word =>
      (p.1.2, (p.1.1, p.2))) := by fun_prop
  let finish0 := BoundedTask.of_time finishEasy
  have finish : BoundedTask
      (fun p : (Word × Tally) × Word => size p)
      (fun p => (send p).count + size p)
      (fun p => (send p.1).fork (send p.2))
      (fun p => send (p.1.2, (p.1.1, p.2))) :=
    finish0.conform (fun _ => rfl) (fun _ => rfl)
      (fun p => by simp [send_prod]) (fun _ => rfl)
  let finishOnPark (p : GeneratedLagrangeWeightInput) :=
    ((numeratorValue p, p.1.2), binomialValue p)
  let finishTask := (finish.on finishOnPark)
  have withBinomialPacked : BoundedTask _ _
      (fun p : GeneratedLagrangeWeightInput => send p)
      (fun p => send ((numeratorValue p, p.1.2), binomialValue p)) :=
    withBinomial.conform (fun _ => rfl) (fun _ => rfl)
      (fun _ => rfl) (fun p => by simp [send_prod, binomialValue, binomialOutputInput])
  let packed := withBinomialPacked.compose finishTask
  let productInput (p : GeneratedLagrangeWeightInput) :=
    (p.1.2, (numeratorValue p, binomialValue p))
  let productOn := product.on productInput
  let complete := packed.compose productOn
  exact ⟨_, _, complete.conform (fun _ => rfl) (fun _ => rfl)
    (fun _ => rfl) (fun p => by
      simp [generatedLagrangeWeight, productInput, numeratorValue, binomialValue,
        generatedLagrangeNumeratorWord, generatedLagrangeBinomialWord,
        interpolationSignedWordProduct])⟩

#print axioms generatedLagrangeWeight_bounded

end AdaptiveTape
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
