/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveInterpolationSampleHandoff
import AdaptiveInterpolationGeneratedScanSemantics
import AdaptiveInterpolationRuntimeBasisRows
import OAI.Computability.NearSquareRoot.CRTTableStageStream

/-! Concrete Section 6 semantics for one generated node update. The header
contract pins the runtime node count, weight width, and coefficient index;
the bank contract pins the lookup to the retained ordered sample stream. -/

namespace AdaptiveTape

open OAI.Computability.IntegerMultiplication.Code
open OAI.Computability.IntegerMultiplication.Bits
open OAI.Computability.NearSquareRoot.Space

open private lineup_range from OAI.Computability.NearSquareRoot.CRTTableStageStream

theorem sampleInterpolationRuntimeData_header_bank
    (n : ℕ) (x y : Word) (coefficient : Tally) :
    let p := sampleInterpolationInput n (selectedSampleStream n x y)
    let seed := (runtimeInterpolationBankPrepared p).1
    let data := runtimeLagrangeDataAt
      (Iter.lineup (runtimeLagrangeNodeCount seed), seed) coefficient
    data.1 =
        (((tally (sampleInterpolationHeight n),
          tally (sampleInterpolationDegree n + 1)),
          tally (sampleInterpolationWeightWidth n)), coefficient) ∧
      data.2 = selectedSampleStream n x y := by
  dsimp only
  constructor <;>
    simp [runtimeLagrangeDataAt, runtimeLagrangeNodeCount,
      runtimeInterpolationBankPrepared, runtimePreparedDivisionOutput,
      runtimeInterpolationBankCarryInitialize,
      sampleInterpolationInput, sampleInterpolationFactorialInput]

theorem sampleInterpolationOrderedPick_value_length
    (n : ℕ) (x y : Word) (j : Fin (sampleInterpolationDegree n + 1))
    (coefficient : Tally) :
    (value (Iter.pick (default : Word)
      (selectedSampleStream n x y, tally j.val)) : ℤ) =
        value (sampleInterpolationWord n x y j.val) ∧
      (Iter.pick (default : Word)
        (selectedSampleStream n x y, tally j.val)).length =
        2 * interpolationOperandWidth (sampleLimbWidth n) (sampleSplitCount n) := by
  have h := sampleInterpolationInput_ordered_sample n x y j coefficient
  change (value (Iter.pick (default : Word)
      (selectedSampleStream n x y, tally j.val)) : ℤ) =
      value (sampleInterpolationWord n x y j.val) ∧
    (Iter.pick (default : Word)
      (selectedSampleStream n x y, tally j.val)).length =
      2 * interpolationOperandWidth (sampleLimbWidth n) (sampleSplitCount n) at h
  exact h

theorem sampleInterpolationGeneratedScanStep_value
    (n : ℕ) (x y : Word) (coefficient : Tally)
    (j : Fin (sampleInterpolationDegree n + 1))
    (data : GeneratedLagrangeScanData)
    (hcoefficient : coefficient.length ≤ sampleInterpolationDegree n)
    (hheader : data.1 =
      (((tally (sampleInterpolationHeight n),
        tally (sampleInterpolationDegree n + 1)),
        tally (sampleInterpolationWeightWidth n)), tally coefficient.length))
    (hbank : data.2 = selectedSampleStream n x y)
    (hheight : 0 < sampleInterpolationHeight n)
    (hnumeratorWidth : sampleInterpolationHeight n *
      (sampleInterpolationDegree n + 1) + 2 ≤ sampleInterpolationWeightWidth n)
    (hbinomialWidth : sampleInterpolationDegree n + 3 ≤
      sampleInterpolationWeightWidth n)
    (houtputWidth : interpolationFactorialBasisWidth
      (sampleInterpolationDegree n) ≤ sampleInterpolationWeightWidth n)
    (state : GeneratedLagrangeAccumulator)
    (hlocalFit : (Iter.pick (default : Word) (data.2, tally j.val)).length +
      (interpolationSignedDecode
        (generatedLagrangeWeight
          (((data.1.1.1.1, (data.1.1.1.2, tally j.val)), data.1.1.2),
            data.1.2))).2.length ≤ state.1.length)
    (hacc : value state.2.2 < 2 ^ state.1.length)
    (hprod : value (Iter.pick (default : Word) (data.2, tally j.val)) *
      value (interpolationSignedDecode
        (generatedLagrangeWeight
          (((data.1.1.1.1, (data.1.1.1.2, tally j.val)), data.1.1.2),
            data.1.2))).2 < 2 ^ state.1.length)
    (hsum : value state.2.2 +
      value (Iter.pick (default : Word) (data.2, tally j.val)) *
        value (interpolationSignedDecode
          (generatedLagrangeWeight
            (((data.1.1.1.1, (data.1.1.1.2, tally j.val)), data.1.1.2),
              data.1.2))).2 < 2 ^ state.1.length) :
    signedMagnitudeValue (generatedLagrangeScanUpdate data (tally j.val) state).2 =
      signedMagnitudeValue state.2 +
        (value (sampleInterpolationWord n x y j.val) : ℤ) *
          (lagrangeFactorialBasis j).coeff coefficient.length := by
  have hsample :
      (value (Iter.pick (default : Word) (data.2, tally j.val)) : ℤ) =
        value (sampleInterpolationWord n x y j.val) := by
    rw [hbank]
    exact (sampleInterpolationInput_ordered_sample n x y j coefficient).1
  exact generatedLagrangeScanUpdate_value_eq_lagrangeBasis_coeff
    data (tally j.val) state (value (sampleInterpolationWord n x y j.val))
    (sampleInterpolationDegree n) j.val (sampleInterpolationHeight n)
    (sampleInterpolationWeightWidth n) coefficient.length hheader rfl
    (by omega) (sampleInterpolationNodeCount_fits n) hheight
    hnumeratorWidth hbinomialWidth houtputWidth
    hcoefficient hlocalFit hacc hprod hsum hsample

/-- The same update instantiated at the actual runtime-prepared bank input.
The only data conditions are the unary coefficient index and the explicit
per-update size/overflow inequalities. -/
theorem sampleInterpolationRuntimeScanStep_value
    (n : ℕ) (x y : Word) (coefficient : Tally)
    (hcoefficient : coefficient.length ≤ sampleInterpolationDegree n)
    (hcoefficientCanonical : coefficient = tally coefficient.length)
    (j : Fin (sampleInterpolationDegree n + 1))
    (hheight : 0 < sampleInterpolationHeight n)
    (hnumeratorWidth : sampleInterpolationHeight n *
      (sampleInterpolationDegree n + 1) + 2 ≤ sampleInterpolationWeightWidth n)
    (hbinomialWidth : sampleInterpolationDegree n + 3 ≤
      sampleInterpolationWeightWidth n)
    (houtputWidth : interpolationFactorialBasisWidth
      (sampleInterpolationDegree n) ≤ sampleInterpolationWeightWidth n)
    (state : GeneratedLagrangeAccumulator)
    (hlocalFit : (Iter.pick (default : Word)
      (selectedSampleStream n x y, tally j.val)).length +
      (interpolationSignedDecode
        (generatedLagrangeWeight
          (((tally (sampleInterpolationHeight n),
            (tally (sampleInterpolationDegree n + 1), tally j.val)),
            tally (sampleInterpolationWeightWidth n)), coefficient))).2.length ≤
        state.1.length)
    (hacc : value state.2.2 < 2 ^ state.1.length)
    (hprod : value (Iter.pick (default : Word)
      (selectedSampleStream n x y, tally j.val)) *
      value (interpolationSignedDecode
        (generatedLagrangeWeight
          (((tally (sampleInterpolationHeight n),
            (tally (sampleInterpolationDegree n + 1), tally j.val)),
            tally (sampleInterpolationWeightWidth n)), coefficient))).2 <
        2 ^ state.1.length)
    (hsum : value state.2.2 +
      value (Iter.pick (default : Word)
        (selectedSampleStream n x y, tally j.val)) *
      value (interpolationSignedDecode
        (generatedLagrangeWeight
          (((tally (sampleInterpolationHeight n),
            (tally (sampleInterpolationDegree n + 1), tally j.val)),
            tally (sampleInterpolationWeightWidth n)), coefficient))).2 <
        2 ^ state.1.length) :
    let p := sampleInterpolationInput n (selectedSampleStream n x y)
    let seed := (runtimeInterpolationBankPrepared p).1
    let data := runtimeLagrangeDataAt
      (Iter.lineup (runtimeLagrangeNodeCount seed), seed) coefficient
    signedMagnitudeValue (generatedLagrangeScanUpdate data (tally j.val) state).2 =
      signedMagnitudeValue state.2 +
        (value (sampleInterpolationWord n x y j.val) : ℤ) *
          (lagrangeFactorialBasis j).coeff coefficient.length := by
  let p := sampleInterpolationInput n (selectedSampleStream n x y)
  let seed := (runtimeInterpolationBankPrepared p).1
  let data := runtimeLagrangeDataAt
    (Iter.lineup (runtimeLagrangeNodeCount seed), seed) coefficient
  change signedMagnitudeValue
      (generatedLagrangeScanUpdate data (tally j.val) state).2 = _
  have hdata0 := sampleInterpolationRuntimeData_header_bank n x y coefficient
  change data.1 =
      (((tally (sampleInterpolationHeight n),
        tally (sampleInterpolationDegree n + 1)),
        tally (sampleInterpolationWeightWidth n)), coefficient) ∧
    data.2 = selectedSampleStream n x y at hdata0
  rcases hdata0 with ⟨hdataHeader, hdataBank⟩
  have hheader : data.1 =
      (((tally (sampleInterpolationHeight n),
        tally (sampleInterpolationDegree n + 1)),
        tally (sampleInterpolationWeightWidth n)), tally coefficient.length) := by
    simpa only [← hcoefficientCanonical] using hdataHeader
  have hfit : (Iter.pick (default : Word) (data.2, tally j.val)).length +
      (interpolationSignedDecode
        (generatedLagrangeWeight
          (((data.1.1.1.1, (data.1.1.1.2, tally j.val)), data.1.1.2),
            data.1.2))).2.length ≤ state.1.length := by
    rw [hdataBank, hheader]
    simpa only [← hcoefficientCanonical] using hlocalFit
  have hprod' : value (Iter.pick (default : Word) (data.2, tally j.val)) *
      value (interpolationSignedDecode
        (generatedLagrangeWeight
          (((data.1.1.1.1, (data.1.1.1.2, tally j.val)), data.1.1.2),
            data.1.2))).2 < 2 ^ state.1.length := by
    rw [hdataBank, hheader]
    simpa only [← hcoefficientCanonical] using hprod
  have hsum' : value state.2.2 +
      value (Iter.pick (default : Word) (data.2, tally j.val)) *
        value (interpolationSignedDecode
          (generatedLagrangeWeight
            (((data.1.1.1.1, (data.1.1.1.2, tally j.val)), data.1.1.2),
              data.1.2))).2 < 2 ^ state.1.length := by
    rw [hdataBank, hheader]
    simpa only [← hcoefficientCanonical] using hsum
  exact sampleInterpolationGeneratedScanStep_value n x y coefficient j data
    hcoefficient hheader hdataBank
    hheight hnumeratorWidth hbinomialWidth houtputWidth state
    hfit hacc hprod' hsum'

/-- Fold the concrete one-node result over the retained sample bank. The
premise `hbounds` is the explicit accumulator, low-product, and signed-merge
fit contract for each actual prefix; no arithmetic recurrence is treated as
a substitute for these physical word bounds. -/
theorem sampleInterpolationRuntimeFold_value_of_prefix_contracts
    (n : ℕ) (x y : Word) (coefficient : Tally)
    (hcoefficient : coefficient.length ≤ sampleInterpolationDegree n)
    (hcoefficientCanonical : coefficient = tally coefficient.length)
    (hheight : 0 < sampleInterpolationHeight n)
    (hnumeratorWidth : sampleInterpolationHeight n *
      (sampleInterpolationDegree n + 1) + 2 ≤ sampleInterpolationWeightWidth n)
    (hbinomialWidth : sampleInterpolationDegree n + 3 ≤
      sampleInterpolationWeightWidth n)
    (houtputWidth : interpolationFactorialBasisWidth
      (sampleInterpolationDegree n) ≤ sampleInterpolationWeightWidth n)
    (initial : GeneratedLagrangeAccumulator)
    (hzero : signedMagnitudeValue initial.2 = 0)
    (hbounds : ∀ (pre : List Tally) (i : ℕ) (suffix : List Tally),
      Iter.lineup (tally (sampleInterpolationDegree n + 1)) =
        pre ++ tally i :: suffix →
      let state := generatedLagrangeScanFold pre
        (runtimeLagrangeDataAt
          (Iter.lineup (tally (sampleInterpolationDegree n + 1)),
            (runtimeInterpolationBankCarryInitialize
              (sampleInterpolationInput n (selectedSampleStream n x y))).1.1)
          coefficient)
        initial
      (Iter.pick (default : Word)
          (selectedSampleStream n x y, tally i)).length +
        (interpolationSignedDecode
          (generatedLagrangeWeight
            (((tally (sampleInterpolationHeight n),
              (tally (sampleInterpolationDegree n + 1), tally i)),
              tally (sampleInterpolationWeightWidth n)), coefficient))).2.length ≤
          state.1.length ∧
      value state.2.2 < 2 ^ state.1.length ∧
      value (Iter.pick (default : Word)
        (selectedSampleStream n x y, tally i)) *
        value (interpolationSignedDecode
          (generatedLagrangeWeight
            (((tally (sampleInterpolationHeight n),
              (tally (sampleInterpolationDegree n + 1), tally i)),
              tally (sampleInterpolationWeightWidth n)), coefficient))).2 <
          2 ^ state.1.length ∧
      value state.2.2 + value (Iter.pick (default : Word)
        (selectedSampleStream n x y, tally i)) *
        value (interpolationSignedDecode
          (generatedLagrangeWeight
            (((tally (sampleInterpolationHeight n),
              (tally (sampleInterpolationDegree n + 1), tally i)),
              tally (sampleInterpolationWeightWidth n)), coefficient))).2 <
          2 ^ state.1.length) :
    let seed := (runtimeInterpolationBankPrepared
      (sampleInterpolationInput n (selectedSampleStream n x y))).1
    let data := runtimeLagrangeDataAt
      (Iter.lineup (runtimeLagrangeNodeCount seed), seed) coefficient
    signedMagnitudeValue (generatedLagrangeScanFold
      (Iter.lineup (runtimeLagrangeNodeCount seed)) data initial).2 =
      ((Iter.lineup (runtimeLagrangeNodeCount seed)).map
        (runtimeLagrangeBasisTerm
          (fun j : Fin (sampleInterpolationDegree n + 1) =>
            (value (sampleInterpolationWord n x y j.val) : ℤ)) coefficient)).sum := by
  let seed := (runtimeInterpolationBankPrepared
    (sampleInterpolationInput n (selectedSampleStream n x y))).1
  let nodes := Iter.lineup (runtimeLagrangeNodeCount seed)
  let data := runtimeLagrangeDataAt (nodes, seed) coefficient
  change signedMagnitudeValue (generatedLagrangeScanFold nodes data initial).2 = _
  have hcount : runtimeLagrangeNodeCount seed =
      tally (sampleInterpolationDegree n + 1) :=
    sampleInterpolationInput_nodeCount n (selectedSampleStream n x y)
  have htermStep : ∀ (pre : List Tally) (node : Tally) (suffix : List Tally),
      nodes = pre ++ node :: suffix →
      signedMagnitudeValue
          (generatedLagrangeScanUpdate data node
            (generatedLagrangeScanFold pre data initial)).2 =
        signedMagnitudeValue
          (generatedLagrangeScanFold pre data initial).2 +
            runtimeLagrangeBasisTerm
              (fun j : Fin (sampleInterpolationDegree n + 1) =>
                (value (sampleInterpolationWord n x y j.val) : ℤ)) coefficient node := by
    intro pre node suffix hdecomp
    have hmem : node ∈ nodes := by
      rw [hdecomp]
      simp
    change node ∈ Iter.lineup (runtimeLagrangeNodeCount seed) at hmem
    rw [hcount] at hmem
    rw [lineup_range] at hmem
    rcases List.mem_map.mp hmem with ⟨i, hi, rfl⟩
    have hilt : i < sampleInterpolationDegree n + 1 := by
      simpa using List.mem_range.mp hi
    let j : Fin (sampleInterpolationDegree n + 1) := ⟨i, hilt⟩
    have hstate : generatedLagrangeScanFold pre data initial =
        generatedLagrangeScanFold pre
          (runtimeLagrangeDataAt
            (Iter.lineup (tally (sampleInterpolationDegree n + 1)),
              (runtimeInterpolationBankCarryInitialize
                (sampleInterpolationInput n (selectedSampleStream n x y))).1.1)
            coefficient)
          initial := by
      congr 2
    have hbound := hbounds pre i suffix (by simpa [nodes, hcount] using hdecomp)
    rcases hbound with ⟨hfit, hacc, hprod, hsum⟩
    have hstep := sampleInterpolationRuntimeScanStep_value n x y coefficient
      hcoefficient hcoefficientCanonical j hheight hnumeratorWidth
      hbinomialWidth houtputWidth (generatedLagrangeScanFold pre data initial)
      (by simpa [j, hstate] using hfit)
      (by simpa [j, hstate] using hacc)
      (by simpa [j, hstate] using hprod)
      (by simpa [j, hstate] using hsum)
    have hterm : runtimeLagrangeBasisTerm
        (fun k : Fin (sampleInterpolationDegree n + 1) =>
          (value (sampleInterpolationWord n x y k.val) : ℤ)) coefficient
        (tally i) =
      (value (sampleInterpolationWord n x y i) : ℤ) *
        (lagrangeFactorialBasis j).coeff coefficient.length := by
      have hcoefflt : coefficient.length < sampleInterpolationDegree n + 1 := by omega
      simp [runtimeLagrangeBasisTerm, j, hcoefflt, hilt]
    simpa [data, j, hstate, hterm] using hstep
  have hvalue := generatedLagrangeScanFold_value_of_prefix_step
    data initial nodes (runtimeLagrangeBasisTerm
      (fun j : Fin (sampleInterpolationDegree n + 1) =>
        (value (sampleInterpolationWord n x y j.val) : ℤ)) coefficient)
    hzero htermStep
  simpa only [← hcount] using hvalue

#print axioms sampleInterpolationGeneratedScanStep_value
#print axioms sampleInterpolationRuntimeScanStep_value
#print axioms sampleInterpolationRuntimeFold_value_of_prefix_contracts

end AdaptiveTape
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
