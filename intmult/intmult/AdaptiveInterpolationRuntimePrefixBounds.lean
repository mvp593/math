/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveInterpolationRuntimeSampleStep
import AdaptiveInterpolationNumeratorBudget

/-! Numeric no-overflow certificates for a concrete prefix of the retained
sample sweep. The semantic premise identifies the current accumulator with
the sum of its Section 6 basis terms; word lengths prove the fit, product,
and merge inequalities required by the physical update. -/

namespace AdaptiveTape

open OAI.Computability.IntegerMultiplication.Code
open OAI.Computability.IntegerMultiplication.Bits
open OAI.Computability.NearSquareRoot.Space

theorem sampleInterpolationRuntimePrefix_update_bounds
    (n : ℕ) (x y : Word) (coefficient : Tally) (prefixLength node : ℕ)
    (state : GeneratedLagrangeAccumulator)
    (hcoefficient : coefficient.length ≤ sampleInterpolationDegree n)
    (hheight : 0 < sampleInterpolationHeight n)
    (hnumeratorWidth : sampleInterpolationHeight n *
      (sampleInterpolationDegree n + 1) + 2 ≤ sampleInterpolationWeightWidth n)
    (hbinomialWidth : sampleInterpolationDegree n + 3 ≤
      sampleInterpolationWeightWidth n)
    (houtputWidth : interpolationFactorialBasisWidth
      (sampleInterpolationDegree n) ≤ sampleInterpolationWeightWidth n)
    (hprefix : prefixLength ≤ sampleInterpolationDegree n + 1)
    (hnode : node < sampleInterpolationDegree n + 1)
    (hstateWidth : state.1.length = sampleInterpolationNumeratorWidth n)
    (hcanonical : runtimeAccumulatorCanonical state.2)
    (hvalue : signedMagnitudeValue state.2 =
      ((List.range prefixLength).map (fun j =>
        runtimeLagrangeBasisTerm
          (fun k : Fin (sampleInterpolationDegree n + 1) =>
            (value (sampleInterpolationWord n x y k.val) : ℤ))
          coefficient (tally j))).sum) :
    (Iter.pick (default : Word)
      (selectedSampleStream n x y, tally node)).length +
        (interpolationSignedDecode
          (generatedLagrangeWeight
            (((tally (sampleInterpolationHeight n),
              (tally (sampleInterpolationDegree n + 1), tally node)),
              tally (sampleInterpolationWeightWidth n)), coefficient))).2.length ≤
          state.1.length ∧
      value state.2.2 < 2 ^ state.1.length ∧
      value (Iter.pick (default : Word)
        (selectedSampleStream n x y, tally node)) *
        value (interpolationSignedDecode
          (generatedLagrangeWeight
            (((tally (sampleInterpolationHeight n),
              (tally (sampleInterpolationDegree n + 1), tally node)),
              tally (sampleInterpolationWeightWidth n)), coefficient))).2 <
        2 ^ state.1.length ∧
      value state.2.2 + value (Iter.pick (default : Word)
        (selectedSampleStream n x y, tally node)) *
        value (interpolationSignedDecode
          (generatedLagrangeWeight
            (((tally (sampleInterpolationHeight n),
              (tally (sampleInterpolationDegree n + 1), tally node)),
              tally (sampleInterpolationWeightWidth n)), coefficient))).2 <
        2 ^ state.1.length := by
  let degree := sampleInterpolationDegree n
  let sampleBits := 2 * interpolationOperandWidth
    (sampleLimbWidth n) (sampleSplitCount n)
  let weightBits := sampleInterpolationWeightWidth n
  let basisBits := interpolationFactorialBasisWidth degree
  let termBits := sampleBits + basisBits
  let count := degree + 1
  let envelopeBits := termBits + Nat.clog 2 count + 1
  let outBits := sampleInterpolationNumeratorWidth n
  let p := sampleInterpolationInput n (selectedSampleStream n x y)
  let seed := (runtimeInterpolationBankPrepared p).1
  let data := runtimeLagrangeDataAt
    (Iter.lineup (runtimeLagrangeNodeCount seed), seed) coefficient
  let samples : Fin count → ℤ := fun k =>
    (value (sampleInterpolationWord n x y k.val) : ℤ)
  let term (j : ℕ) := runtimeLagrangeBasisTerm samples coefficient (tally j)
  let terms := (List.range prefixLength).map term
  have hnodeCount : count ≤ 2 ^ sampleInterpolationHeight n := by
    dsimp [count, degree]
    exact sampleInterpolationNodeCount_fits n
  have hclog : Nat.clog 2 count ≤ sampleInterpolationHeight n :=
    (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).2 hnodeCount
  have htermBits : termBits ≤ envelopeBits := by
    dsimp [envelopeBits]
    omega
  have hroom : envelopeBits + 1 ≤ outBits := by
    dsimp [envelopeBits, termBits, sampleBits, basisBits, degree, outBits]
    unfold sampleInterpolationNumeratorWidth
    omega
  have htermBound : ∀ j ∈ List.range prefixLength, |term j| < (2 : ℤ) ^ termBits := by
    intro j hj
    have hjlt : j < count := (List.mem_range.mp hj).trans_le hprefix
    have hcoefflt : coefficient.length < degree + 1 := by omega
    have hsample : (value (Iter.pick (default : Word)
        (selectedSampleStream n x y, tally j)) : ℤ) < (2 : ℤ) ^ sampleBits := by
      have hlookup := sampleInterpolationInput_ordered_sample n x y
        ⟨j, by simpa [count, degree] using hjlt⟩ coefficient
      change (value (Iter.pick (default : Word) (data.2, tally j)) : ℤ) =
          value (sampleInterpolationWord n x y j) ∧
        (Iter.pick (default : Word) (data.2, tally j)).length = sampleBits at hlookup
      have hdata := sampleInterpolationRuntimeData_header_bank n x y coefficient
      change data.1 = _ ∧ data.2 = selectedSampleStream n x y at hdata
      rw [hdata.2] at hlookup
      have hs := hlookup.2
      have hvalue := value_lt (Iter.pick (default : Word)
        (selectedSampleStream n x y, tally j))
      rw [hs] at hvalue
      exact_mod_cast (by simpa [sampleBits] using hvalue)
    have hcoeff := interpolationFactorialBasisCoefficient_fits degree
      ⟨j, by simpa [count, degree] using hjlt⟩ coefficient.length
    have htermEq : term j =
        (value (Iter.pick (default : Word)
          (selectedSampleStream n x y, tally j)) : ℤ) *
          (lagrangeFactorialBasis
            (⟨j, by simpa [count, degree] using hjlt⟩ : Fin count)).coeff
              coefficient.length := by
      have hlookup := sampleInterpolationInput_ordered_sample n x y
        ⟨j, by simpa [count, degree] using hjlt⟩ coefficient
      change (value (Iter.pick (default : Word) (data.2, tally j)) : ℤ) =
          value (sampleInterpolationWord n x y j) ∧
        (Iter.pick (default : Word) (data.2, tally j)).length = sampleBits at hlookup
      have hdata := sampleInterpolationRuntimeData_header_bank n x y coefficient
      change data.1 = _ ∧ data.2 = selectedSampleStream n x y at hdata
      rw [hdata.2] at hlookup
      have hsampleValue := hlookup.1
      have hjle : j ≤ degree := by omega
      simp [term, runtimeLagrangeBasisTerm, samples, tally_length,
        hcoefflt, hjle, hsampleValue]
    rw [htermEq, abs_mul, abs_of_nonneg (Int.natCast_nonneg _)]
    have hcoeff' : |(lagrangeFactorialBasis
        (⟨j, by simpa [count, degree] using hjlt⟩ : Fin count)).coeff
          coefficient.length| < (2 : ℤ) ^ basisBits := by
      simpa [basisBits, degree, count] using hcoeff
    have hmul : (value (Iter.pick (default : Word)
        (selectedSampleStream n x y, tally j)) : ℤ) *
        |(lagrangeFactorialBasis
          (⟨j, by simpa [count, degree] using hjlt⟩ : Fin count)).coeff
            coefficient.length| <
        (2 : ℤ) ^ sampleBits * (2 : ℤ) ^ basisBits := by
      calc
        _ ≤ (2 : ℤ) ^ sampleBits *
            |(lagrangeFactorialBasis
              (⟨j, by simpa [count, degree] using hjlt⟩ : Fin count)).coeff
                coefficient.length| :=
          mul_le_mul_of_nonneg_right hsample.le (abs_nonneg _)
        _ < (2 : ℤ) ^ sampleBits * (2 : ℤ) ^ basisBits :=
          mul_lt_mul_of_pos_left hcoeff' (by positivity)
    calc
      _ < (2 : ℤ) ^ sampleBits * (2 : ℤ) ^ basisBits := hmul
      _ = (2 : ℤ) ^ termBits := by simp [termBits, sampleBits, basisBits, pow_add]
  have hsumAbs := list_abs_sum_lt_log_envelope terms termBits count
    (by simp [terms, count]; exact hprefix)
    (by
      intro z hz
      obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hz
      exact htermBound j hj)
  have hnatCast : ((terms.sum.natAbs : ℕ) : ℤ) = |terms.sum| := by
    cases hsum : terms.sum with
    | ofNat m => simp
    | negSucc m => simp [Int.natAbs, abs_of_neg]
  have hnatCastLt : (terms.sum.natAbs : ℤ) < (2 : ℤ) ^ envelopeBits := by
    rw [hnatCast]
    exact hsumAbs
  have hsumNat : terms.sum.natAbs < 2 ^ envelopeBits := by exact_mod_cast hnatCastLt
  have hrepresentation := signedMagnitudeValue_eq_canonical_representation
    state.2 terms.sum hcanonical (by simpa [terms, term, samples] using hvalue)
  have haccEnvelope : value state.2.2 < 2 ^ envelopeBits := by
    rw [hrepresentation.2]
    exact hsumNat
  have hacc : value state.2.2 < 2 ^ outBits := by
    have hroom' : envelopeBits ≤ outBits := by omega
    exact haccEnvelope.trans_le (Nat.pow_le_pow_right (by omega) hroom')
  have hlocal : (Iter.pick (default : Word)
      (selectedSampleStream n x y, tally node)).length +
      (interpolationSignedDecode
        (generatedLagrangeWeight
          (((tally (sampleInterpolationHeight n),
            (tally (sampleInterpolationDegree n + 1), tally node)),
            tally (sampleInterpolationWeightWidth n)), coefficient))).2.length ≤ outBits := by
    have hsample := (sampleInterpolationOrderedPick_value_length n x y
      ⟨node, by simpa [count, degree] using hnode⟩ coefficient).2
    have hweight : (interpolationSignedDecode
        (generatedLagrangeWeight
          (((tally (sampleInterpolationHeight n),
            (tally (sampleInterpolationDegree n + 1), tally node)),
            tally (sampleInterpolationWeightWidth n)), coefficient))).2.length = weightBits := by
      rw [generatedLagrangeWeight_magnitude_length]
      simp [weightBits]
    rw [hsample, hweight]
    dsimp [sampleBits, weightBits, outBits]
    unfold sampleInterpolationNumeratorWidth
    omega
  have hsampleVal : value (Iter.pick (default : Word)
      (selectedSampleStream n x y, tally node)) < 2 ^ sampleBits := by
    have hlookup := sampleInterpolationInput_ordered_sample n x y
      ⟨node, by simpa [count, degree] using hnode⟩ coefficient
    change (value (Iter.pick (default : Word) (data.2, tally node)) : ℤ) =
        value (sampleInterpolationWord n x y node) ∧
      (Iter.pick (default : Word) (data.2, tally node)).length = sampleBits at hlookup
    have hdata := sampleInterpolationRuntimeData_header_bank n x y coefficient
    change data.1 = _ ∧ data.2 = selectedSampleStream n x y at hdata
    rw [hdata.2] at hlookup
    have hs := hlookup.2
    have hvalue := value_lt (Iter.pick (default : Word)
      (selectedSampleStream n x y, tally node))
    rw [hs] at hvalue
    simpa [sampleBits] using hvalue
  have hweightLen : (interpolationSignedDecode
      (generatedLagrangeWeight
        (((tally (sampleInterpolationHeight n),
          (tally (sampleInterpolationDegree n + 1), tally node)),
          tally (sampleInterpolationWeightWidth n)), coefficient))).2.length = weightBits := by
    rw [generatedLagrangeWeight_magnitude_length]
    simp [weightBits]
  have hweightVal : value (interpolationSignedDecode
      (generatedLagrangeWeight
        (((tally (sampleInterpolationHeight n),
          (tally (sampleInterpolationDegree n + 1), tally node)),
          tally (sampleInterpolationWeightWidth n)), coefficient))).2 <
      2 ^ weightBits := by
    rw [← hweightLen]
    exact value_lt _
  have hprodSmall : value (Iter.pick (default : Word)
      (selectedSampleStream n x y, tally node)) *
      value (interpolationSignedDecode
        (generatedLagrangeWeight
          (((tally (sampleInterpolationHeight n),
            (tally (sampleInterpolationDegree n + 1), tally node)),
            tally (sampleInterpolationWeightWidth n)), coefficient))).2 <
      2 ^ (sampleBits + weightBits) := by
    calc
      _ < 2 ^ sampleBits * 2 ^ weightBits :=
        (Nat.mul_le_mul_right _ hsampleVal.le).trans_lt
          (Nat.mul_lt_mul_of_pos_left hweightVal (by positivity))
      _ = 2 ^ (sampleBits + weightBits) := by rw [← pow_add]
  have hprod : value (Iter.pick (default : Word)
      (selectedSampleStream n x y, tally node)) *
      value (interpolationSignedDecode
        (generatedLagrangeWeight
          (((tally (sampleInterpolationHeight n),
            (tally (sampleInterpolationDegree n + 1), tally node)),
            tally (sampleInterpolationWeightWidth n)), coefficient))).2 <
      2 ^ outBits := by
    have hbit : sampleBits + weightBits ≤ outBits := by
      dsimp [sampleBits, weightBits, outBits]
      unfold sampleInterpolationNumeratorWidth
      omega
    exact hprodSmall.trans_le (Nat.pow_le_pow_right (by omega) hbit)
  have hsum : value state.2.2 + value (Iter.pick (default : Word)
      (selectedSampleStream n x y, tally node)) *
      value (interpolationSignedDecode
        (generatedLagrangeWeight
          (((tally (sampleInterpolationHeight n),
            (tally (sampleInterpolationDegree n + 1), tally node)),
            tally (sampleInterpolationWeightWidth n)), coefficient))).2 <
      2 ^ outBits := by
    let boundBits := outBits - 1
    have hacc' : value state.2.2 < 2 ^ boundBits := by
      have hb : envelopeBits ≤ boundBits := by dsimp [boundBits]; omega
      exact haccEnvelope.trans_le (Nat.pow_le_pow_right (by omega) hb)
    have hprod' : value (Iter.pick (default : Word)
        (selectedSampleStream n x y, tally node)) *
        value (interpolationSignedDecode
          (generatedLagrangeWeight
            (((tally (sampleInterpolationHeight n),
              (tally (sampleInterpolationDegree n + 1), tally node)),
              tally (sampleInterpolationWeightWidth n)), coefficient))).2 <
          2 ^ boundBits := by
      have hb : sampleBits + weightBits ≤ boundBits := by
        dsimp [boundBits, sampleBits, weightBits, outBits]
        unfold sampleInterpolationNumeratorWidth
        omega
      exact hprodSmall.trans_le (Nat.pow_le_pow_right (by omega) hb)
    have hadd := Nat.add_lt_add hacc' hprod'
    have hpow : 2 ^ boundBits + 2 ^ boundBits = 2 ^ (boundBits + 1) := by
      rw [Nat.pow_succ]
      omega
    rw [hpow] at hadd
    have hb : boundBits + 1 = outBits := by dsimp [boundBits]; omega
    simpa [hb] using hadd
  exact ⟨by simpa [hstateWidth] using hlocal,
    by simpa [hstateWidth] using hacc,
    by simpa [hstateWidth] using hprod,
    by simpa [hstateWidth] using hsum⟩

#print axioms sampleInterpolationRuntimePrefix_update_bounds

end AdaptiveTape
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
