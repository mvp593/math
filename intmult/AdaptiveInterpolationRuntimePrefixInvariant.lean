/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveInterpolationRuntimePrefixBounds

namespace AdaptiveTape

open OAI.Computability.IntegerMultiplication.Code
open OAI.Computability.IntegerMultiplication.Bits
open OAI.Computability.NearSquareRoot.Space
open private lineup_range from OAI.Computability.NearSquareRoot.CRTTableStageStream
open private value_fill_false from LongShortMul

theorem sampleInterpolationRuntimePrefix_invariant
    (n outputIndex : ℕ) (x y : Word)
    (hindex : outputIndex ≤ sampleInterpolationDegree n)
    (hheight : 0 < sampleInterpolationHeight n)
    (hnumeratorWidth : sampleInterpolationHeight n * (sampleInterpolationDegree n + 1) + 2 ≤ sampleInterpolationWeightWidth n)
    (hbinomialWidth : sampleInterpolationDegree n + 3 ≤ sampleInterpolationWeightWidth n)
    (houtputWidth : interpolationFactorialBasisWidth (sampleInterpolationDegree n) ≤ sampleInterpolationWeightWidth n) :
    ∀ prefixLength, prefixLength ≤ sampleInterpolationDegree n + 1 →
      let p := sampleInterpolationInput n (selectedSampleStream n x y)
      let seed := (runtimeInterpolationBankPrepared p).1
      let nodes := (List.range prefixLength).map tally
      let data := runtimeLagrangeDataAt (Iter.lineup (runtimeLagrangeNodeCount seed), seed) (tally outputIndex)
      let state := generatedLagrangeScanFold nodes data seed.2
      signedMagnitudeValue state.2 = (nodes.map (fun node => runtimeLagrangeBasisTerm
        (fun j : Fin (sampleInterpolationDegree n + 1) => (value (sampleInterpolationWord n x y j.val) : ℤ))
        (tally outputIndex) node)).sum ∧ runtimeAccumulatorCanonical state.2 := by
  intro k
  induction k with
  | zero =>
      intro _
      dsimp only
      let p := sampleInterpolationInput n (selectedSampleStream n x y)
      let seed := (runtimeInterpolationBankPrepared p).1
      let nodes : List Tally := []
      let data := runtimeLagrangeDataAt (Iter.lineup (runtimeLagrangeNodeCount seed), seed) (tally outputIndex)
      let state := generatedLagrangeScanFold nodes data seed.2
      simp [seed, p, runtimeInterpolationBankPrepared, runtimeInterpolationBankCarryInitialize,
        sampleInterpolationInput, sampleInterpolationFactorialInput, generatedLagrangeScanFold,
        runtimeAccumulatorCanonical, signedMagnitudeValue, value_fill_false]
  | succ k ih =>
      intro hk
      have hk' : k ≤ sampleInterpolationDegree n + 1 := by omega
      have hnode : k < sampleInterpolationDegree n + 1 := by omega
      have hprev := ih hk'
      dsimp only at hprev
      let p := sampleInterpolationInput n (selectedSampleStream n x y)
      let seed := (runtimeInterpolationBankPrepared p).1
      let nodes := (List.range k).map tally
      let nextNodes := (List.range (k + 1)).map tally
      let data := runtimeLagrangeDataAt (Iter.lineup (runtimeLagrangeNodeCount seed), seed) (tally outputIndex)
      let state := generatedLagrangeScanFold nodes data seed.2
      let stateNext := generatedLagrangeScanFold nextNodes data seed.2
      have hw := generatedLagrangeScanFold_width nodes data seed.2 (by
        dsimp [seed, p, runtimeInterpolationBankPrepared, runtimeInterpolationBankCarryInitialize,
          sampleInterpolationInput, sampleInterpolationFactorialInput]
        simp [fill])
      have hstateWidth : state.1.length = sampleInterpolationNumeratorWidth n := by
        have hseedWidth : seed.2.1 = tally (sampleInterpolationNumeratorWidth n) := by
          dsimp [seed, p, runtimeInterpolationBankPrepared, runtimeInterpolationBankCarryInitialize,
            sampleInterpolationInput, sampleInterpolationFactorialInput]
        calc
          state.1.length = seed.2.1.length := by rw [hw.1]
          _ = sampleInterpolationNumeratorWidth n := by simpa [hseedWidth, tally_length]
      have hprevVal : signedMagnitudeValue state.2 =
          ((List.range k).map (fun j => runtimeLagrangeBasisTerm
            (fun t : Fin (sampleInterpolationDegree n + 1) => (value (sampleInterpolationWord n x y t.val) : ℤ))
            (tally outputIndex) (tally j))).sum := by
        simpa [state, nodes, List.map_map, Function.comp_def] using hprev.1
      have hprevCan : runtimeAccumulatorCanonical state.2 := by
        simpa [state, nodes] using hprev.2
      have hb := sampleInterpolationRuntimePrefix_update_bounds n x y (tally outputIndex) k k state
        (by simpa using hindex) hheight hnumeratorWidth hbinomialWidth houtputWidth
        (by omega) hnode hstateWidth hprevCan hprevVal
      have hstep := sampleInterpolationRuntimeScanStep_value n x y (tally outputIndex)
        (by simpa using hindex) (by simp [tally_length]) ⟨k, hnode⟩ hheight
        hnumeratorWidth hbinomialWidth houtputWidth state hb.1 hb.2.1 hb.2.2.1 hb.2.2.2
      have hfold : stateNext = generatedLagrangeScanUpdate data (tally k) state := by
        simp [stateNext, nextNodes, generatedLagrangeScanFold, List.range_succ,
          List.map_append, List.foldl_append, state, nodes]
      let weight := interpolationSignedDecode (generatedLagrangeWeight
        (((data.1.1.1.1, (data.1.1.1.2, tally k)), data.1.1.2), data.1.2))
      let sample := Iter.pick (default : Word) (data.2, tally k)
      let product := longShortWordMul (state.1, (sample, weight.2))
      have hmul := longShortWordMul_correct (state.1, (sample, weight.2)) hb.1
      have hproduct : value product < 2 ^ state.1.length := by
        rw [hmul.2]
        have hlt : value sample * value weight.2 < 2 ^ state.1.length := by
          simpa [sample, weight, data, seed, p, runtimeLagrangeDataAt,
            runtimeInterpolationBankPrepared, runtimeInterpolationBankCarryInitialize,
            sampleInterpolationInput, sampleInterpolationFactorialInput] using hb.2.2.1
        exact hlt
      have hsum : value state.2.2 + value product < 2 ^ state.1.length := by
        rw [hmul.2]
        simpa [sample, weight, data, seed, p, runtimeLagrangeDataAt,
          runtimeInterpolationBankPrepared, runtimeInterpolationBankCarryInitialize,
          sampleInterpolationInput, sampleInterpolationFactorialInput] using hb.2.2.2
      have hmerge := signedMagnitudeMerge_preserves_canonical state.1 state.2
        (weight.1, product) hb.2.1 hproduct hsum
        (by change signedMagnitudeCanonical state.2; exact hprevCan)
      have hcan : runtimeAccumulatorCanonical stateNext.2 := by
        rw [hfold]
        simpa [generatedLagrangeScanUpdate, state, stateNext, weight, sample, product,
          runtimeAccumulatorCanonical, signedMagnitudeCanonical] using hmerge
      have hterm : runtimeLagrangeBasisTerm
          (fun j : Fin (sampleInterpolationDegree n + 1) => (value (sampleInterpolationWord n x y j.val) : ℤ))
          (tally outputIndex) (tally k) =
          (value (sampleInterpolationWord n x y k) : ℤ) *
            (lagrangeFactorialBasis (⟨k, hnode⟩ : Fin (sampleInterpolationDegree n + 1))).coeff outputIndex := by
        have hc : outputIndex < sampleInterpolationDegree n + 1 := by omega
        simp [runtimeLagrangeBasisTerm, tally_length, hc, hnode]
      have hval : signedMagnitudeValue stateNext.2 =
          (nextNodes.map (fun node => runtimeLagrangeBasisTerm
            (fun j : Fin (sampleInterpolationDegree n + 1) => (value (sampleInterpolationWord n x y j.val) : ℤ))
            (tally outputIndex) node)).sum := by
        rw [hfold]
        have hsum : (nextNodes.map (fun node => runtimeLagrangeBasisTerm
              (fun j : Fin (sampleInterpolationDegree n + 1) => (value (sampleInterpolationWord n x y j.val) : ℤ))
              (tally outputIndex) node)).sum =
            ((List.range k).map (fun j => runtimeLagrangeBasisTerm
              (fun t : Fin (sampleInterpolationDegree n + 1) => (value (sampleInterpolationWord n x y t.val) : ℤ))
              (tally outputIndex) (tally j))).sum +
              (value (sampleInterpolationWord n x y k) : ℤ) *
                (lagrangeFactorialBasis (⟨k, hnode⟩ : Fin (sampleInterpolationDegree n + 1))).coeff outputIndex := by
          simp [nextNodes, List.range_succ, List.map_append, List.sum_append, hterm,
            List.map_map, Function.comp_def]
        rw [hsum]
        have hstep' := hstep
        rw [hprevVal] at hstep'
        simpa [generatedLagrangeScanUpdate, state, data, weight, sample, product,
          List.map_map, Function.comp_def] using hstep'
      exact ⟨hval, hcan⟩

#print axioms sampleInterpolationRuntimePrefix_invariant

end AdaptiveTape
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
