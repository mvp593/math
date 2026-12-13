/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveInterpolationRuntimeCarryOutput
import AdaptiveInterpolationRuntimeDivisionSemantics
import AdaptiveInterpolationRuntimeGeneratedNumerators

/-! Arithmetic postcondition for the bounded runtime executor. The explicit
`hdivision` hypothesis is the only premise left at this seam: it says the
streaming factorial divider's emitted words are the exact signed quotient
coefficients. Once supplied from the numerator correctness and divisor-width
proof, the existing carry theorem gives the exact padded product value. -/

namespace AdaptiveTape

open OAI.Computability.IntegerMultiplication.Code
open OAI.Computability.IntegerMultiplication.Bits
open OAI.Computability.NearSquareRoot.Space

def runtimeInterpolationBankDivisionParameters (p : RuntimeInterpolationBankCarryInput) :
    CoefficientDivisionBankInput :=
  let out := runtimePreparedDivisionOutput
    (runtimeInterpolationBankCarryInitialize p).1
  (out.2.2, (out.2.1, p.2.2))

def runtimeInterpolationBankCarryRadix (p : RuntimeInterpolationBankCarryInput) : Tally :=
  (runtimePreparedDivisionOutput
    (runtimeInterpolationBankCarryInitialize p).1).1.2

def runtimeInterpolationBankPrepared (p : RuntimeInterpolationBankCarryInput) :
    RuntimePreparedDivisionInput :=
  (runtimeInterpolationBankCarryInitialize p).1

noncomputable def runtimeExactQuotientWords (xs ys : List ℕ) (u r : ℕ) : List Word :=
  let quotients := signedExactQuotient (2 * r - 2).factorial
    (signedLagrangeCoefficientStream (fun j : Fin (2 * r - 2 + 1) =>
      (value (interpolationSample u r j.val xs ys) : ℤ)))
  (quotients.map Int.toNat).map (short (2 * u + Nat.clog 2 r + 1)) ++
    [short (2 * u + Nat.clog 2 r + 1) 0]

theorem runtimeInterpolationBankCarryOutput_length_eq_padded2n
    (p : RuntimeInterpolationBankCarryInput) (xs ys : List ℕ) (u r : ℕ)
    (hr : 0 < r) (hu : 0 < u)
    (hxlen : xs.length = r) (hylen : ys.length = r)
    (hx : ∀ x ∈ xs, x < 2 ^ u) (hy : ∀ y ∈ ys, y < 2 ^ u)
    (hradix : runtimeInterpolationBankCarryRadix p = tally u)
    (hdivision : streamingCoefficientBank (runtimeInterpolationBankDivisionParameters p) =
      runtimeExactQuotientWords xs ys u r) :
    (runtimeInterpolationBankCarryOutput p).length = 2 * (u * r) := by
  let coefficients :=
    let quotients := signedExactQuotient (2 * r - 2).factorial
      (signedLagrangeCoefficientStream (fun j : Fin (2 * r - 2 + 1) =>
        (value (interpolationSample u r j.val xs ys) : ℤ)))
    quotients.map Int.toNat ++ [0]
  let coefficientWidth := tally (2 * u + Nat.clog 2 r + 1)
  let coefficientWords := coefficients.map (short coefficientWidth.length)
  let output := (radixCarryFoldOutput coefficientWords (tally u)).1.flatten
  have houtput : runtimeInterpolationBankCarryOutput p = output := by
    unfold runtimeInterpolationBankCarryOutput runtimeInterpolationCarryOutput
    change (radixCarryFoldOutput
      (streamingCoefficientBank (runtimeInterpolationBankDivisionParameters p))
      (runtimeInterpolationBankCarryRadix p)).1.flatten = output
    rw [hradix, hdivision]
    simp [runtimeExactQuotientWords, output, coefficientWords, coefficientWidth,
      coefficients]
  have exact := radixCarryFold_signedProduct_padded2n xs ys u r hr hu
    hxlen hylen hx hy
  have hlength : output.length = 2 * (u * r) := by
    simpa [output, coefficientWords, coefficientWidth, coefficients] using exact.1
  rw [houtput]
  exact hlength

theorem runtimeInterpolationBankCarryOutput_value_eq_product
    (p : RuntimeInterpolationBankCarryInput) (xs ys : List ℕ) (u r : ℕ)
    (hr : 0 < r) (hu : 0 < u)
    (hxlen : xs.length = r) (hylen : ys.length = r)
    (hx : ∀ x ∈ xs, x < 2 ^ u) (hy : ∀ y ∈ ys, y < 2 ^ u)
    (hradix : runtimeInterpolationBankCarryRadix p = tally u)
    (hdivision :
      streamingCoefficientBank (runtimeInterpolationBankDivisionParameters p) =
        runtimeExactQuotientWords xs ys u r) :
    value (runtimeInterpolationBankCarryOutput p) =
      littleEndianValue (2 ^ u) xs * littleEndianValue (2 ^ u) ys := by
  let coefficients :=
    let quotients := signedExactQuotient (2 * r - 2).factorial
      (signedLagrangeCoefficientStream (fun j : Fin (2 * r - 2 + 1) =>
        (value (interpolationSample u r j.val xs ys) : ℤ)))
    quotients.map Int.toNat ++ [0]
  let coefficientWidth := tally (2 * u + Nat.clog 2 r + 1)
  let coefficientWords := coefficients.map (short coefficientWidth.length)
  let output := (radixCarryFoldOutput coefficientWords (tally u)).1.flatten
  have houtput : runtimeInterpolationBankCarryOutput p = output := by
    unfold runtimeInterpolationBankCarryOutput runtimeInterpolationCarryOutput
    change (radixCarryFoldOutput
      (streamingCoefficientBank (runtimeInterpolationBankDivisionParameters p))
      (runtimeInterpolationBankCarryRadix p)).1.flatten = output
    rw [hradix, hdivision]
    simp [runtimeExactQuotientWords, output, coefficientWords, coefficientWidth,
      coefficients]
  have exact := radixCarryFold_signedProduct_padded2n xs ys u r hr hu
    hxlen hylen hx hy
  have hlength : output.length = 2 * (u * r) := by
    simpa [output, coefficientWords, coefficientWidth, coefficients] using exact.1
  have hshort :
      value (short (2 * (u * r)) (value output)) =
        littleEndianValue (2 ^ u) xs * littleEndianValue (2 ^ u) ys := by
    simpa [output, coefficientWords, coefficientWidth, coefficients] using exact.2.2
  rw [houtput]
  calc
    value output = value (short (2 * (u * r)) (value output)) := by
      rw [value_short, Nat.mod_eq_of_lt]
      exact hlength ▸ value_lt output
    _ = littleEndianValue (2 ^ u) xs * littleEndianValue (2 ^ u) ys := hshort

/-- The product postcondition follows directly from coefficient-wise division
contracts and the generated numerator-bank ABI. This exposes the remaining
Section 6 obligations at signed-numerator granularity instead of requiring an
equality about the whole quotient bank. -/
theorem runtimeInterpolationBankCarryOutput_value_eq_product_of_numerator_contracts
    (p : RuntimeInterpolationBankCarryInput) (xs ys : List ℕ) (u r : ℕ)
    (denominator denominatorWidth numeratorWidth quotientWidth : ℕ)
    (samples : List ℤ)
    (hr : 0 < r) (hu : 0 < u)
    (hxlen : xs.length = r) (hylen : ys.length = r)
    (hx : ∀ x ∈ xs, x < 2 ^ u) (hy : ∀ y ∈ ys, y < 2 ^ u)
    (hdenominator : denominator = (2 * r - 2).factorial)
    (hden : 0 < denominator)
    (hdenFit : denominator < 2 ^ denominatorWidth)
    (hquotientFit : ∀ c ∈ samples,
      Int.toNat (c / (denominator : ℤ)) < 2 ^ quotientWidth)
    (hquotientExact : ∀ c ∈ samples, 0 ≤ c ∧
      value (short numeratorWidth c.natAbs) =
        denominator * Int.toNat (c / (denominator : ℤ)))
    (hsamples : samples = signedLagrangeCoefficientStream
      (fun j : Fin (2 * r - 2 + 1) =>
        (value (interpolationSample u r j.val xs ys) : ℤ)))
    (hwidth : quotientWidth = 2 * u + Nat.clog 2 r + 1)
    (hradix : runtimeInterpolationBankCarryRadix p = tally u)
    (hparameters : runtimeInterpolationBankDivisionParameters p =
      (samples.map (runtimeSignedNumeratorWord numeratorWidth),
        (short denominatorWidth denominator, tally quotientWidth))) :
    value (runtimeInterpolationBankCarryOutput p) =
      littleEndianValue (2 ^ u) xs * littleEndianValue (2 ^ u) ys := by
  have hdivision := streamingCoefficientBank_exact_of_quotient_contract
    samples denominator denominatorWidth numeratorWidth quotientWidth hden hdenFit
    hquotientFit hquotientExact
  have hbank : streamingCoefficientBank
      (runtimeInterpolationBankDivisionParameters p) =
      runtimeExactQuotientWords xs ys u r := by
    rw [hparameters]
    simpa [runtimeExactQuotientWords, signedExactQuotient, hdenominator, hwidth,
      hsamples, List.map_map, Function.comp_def] using hdivision
  exact runtimeInterpolationBankCarryOutput_value_eq_product p xs ys u r hr hu
    hxlen hylen hx hy hradix hbank

/-- The generated scan's final accumulator representation contract directly
establishes the signed-word ABI equality consumed by the division proof. The
separate `hrows` hypothesis is the interpolation identity identifying the
coefficient-major node sums with the Section 6 signed coefficient stream. -/
theorem runtimeInterpolationBankDivisionParameters_eq_of_scan_contracts
    (p : RuntimeInterpolationBankCarryInput) (numeratorWidth quotientWidth denominatorWidth
      denominator : ℕ) (samples : List ℤ) (term : Tally → Tally → ℤ)
    (hrows :
      (Iter.lineup
        (runtimeLagrangeNodeCount (runtimeInterpolationBankPrepared p).1)).map
        (fun coefficient =>
          ((Iter.lineup
            (runtimeLagrangeNodeCount (runtimeInterpolationBankPrepared p).1)).map
            (term coefficient)).sum) = samples)
    (hrepresentation : ∀ (coefficient : Tally),
      coefficient ∈ Iter.lineup
        (runtimeLagrangeNodeCount (runtimeInterpolationBankPrepared p).1) →
      let state := generatedLagrangeScanFold
        (Iter.lineup
          (runtimeLagrangeNodeCount (runtimeInterpolationBankPrepared p).1))
        (runtimeLagrangeDataAt
          (Iter.lineup
            (runtimeLagrangeNodeCount (runtimeInterpolationBankPrepared p).1),
            (runtimeInterpolationBankPrepared p).1) coefficient)
        (runtimeInterpolationBankPrepared p).1.2
      let total := ((Iter.lineup
        (runtimeLagrangeNodeCount (runtimeInterpolationBankPrepared p).1)).map
          (term coefficient)).sum
      state.2.1 = decide (total < 0) ∧
        value state.2.2 = total.natAbs ∧ state.2.2.length = numeratorWidth ∧
        total.natAbs < 2 ^ numeratorWidth)
    (hdivisor : (runtimePreparedDivisionOutput
      (runtimeInterpolationBankPrepared p)).2.1 = short denominatorWidth denominator)
    (hquotientWidth : p.2.2 = tally quotientWidth) :
    runtimeInterpolationBankDivisionParameters p =
      (samples.map (runtimeSignedNumeratorWord numeratorWidth),
        (short denominatorWidth denominator, tally quotientWidth)) := by
  have hnums := runtimePreparedDivisionOutput_numerators_eq_signedWords
    (runtimeInterpolationBankPrepared p) numeratorWidth term hrepresentation
  unfold runtimeInterpolationBankDivisionParameters
  change ((runtimePreparedDivisionOutput (runtimeInterpolationBankPrepared p)).2.2,
      ((runtimePreparedDivisionOutput (runtimeInterpolationBankPrepared p)).2.1, p.2.2)) =
    (samples.map (runtimeSignedNumeratorWord numeratorWidth),
      (short denominatorWidth denominator, tally quotientWidth))
  rw [hnums]
  have hmap :
      (Iter.lineup (runtimeLagrangeNodeCount (runtimeInterpolationBankPrepared p).1)).map
          (fun coefficient => runtimeSignedNumeratorWord numeratorWidth
            (((Iter.lineup (runtimeLagrangeNodeCount (runtimeInterpolationBankPrepared p).1)).map
              (term coefficient)).sum)) =
        ((Iter.lineup (runtimeLagrangeNodeCount (runtimeInterpolationBankPrepared p).1)).map
          (fun coefficient =>
            ((Iter.lineup (runtimeLagrangeNodeCount (runtimeInterpolationBankPrepared p).1)).map
              (term coefficient)).sum)).map
                (runtimeSignedNumeratorWord numeratorWidth) := by
    change (Iter.lineup (runtimeLagrangeNodeCount (runtimeInterpolationBankPrepared p).1)).map
        (runtimeSignedNumeratorWord numeratorWidth ∘ fun coefficient =>
          ((Iter.lineup (runtimeLagrangeNodeCount (runtimeInterpolationBankPrepared p).1)).map
            (term coefficient)).sum) = _
    rw [← List.map_map]
  rw [hmap, hrows]
  rw [hdivisor, hquotientWidth]

#print axioms runtimeInterpolationBankCarryOutput_value_eq_product
#print axioms runtimeInterpolationBankCarryOutput_length_eq_padded2n
#print axioms runtimeInterpolationBankCarryOutput_value_eq_product_of_numerator_contracts

end AdaptiveTape
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
