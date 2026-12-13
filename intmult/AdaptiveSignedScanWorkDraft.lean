/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveMultiplierReconstructionDraft
import AdaptiveInterpolationRadixCarryBudget
import AdaptiveInterpolationSelectedScanBudget
import AdaptiveInterpolationRuntimePrefixInvariant
import OAI.Computability.NearSquareRoot.BoundedProductRight

/-! Executable signed interpolation and carry on the multiplier's sample ABI. -/

namespace AdaptiveTape.MultiplierWorkDraft

open Filter
open OAI.Computability.IntegerMultiplication
open OAI.Computability.IntegerMultiplication.Code
open OAI.Computability.IntegerMultiplication.Bits
open OAI.Computability.NearSquareRoot Space
open AdaptiveTape.MultiplierDraft

/-! ## Section 6. Signed interpolation on the compiler's sample ABI -/

private def split (n : ℕ) := sampleSplitCount n
private def radix (n : ℕ) := sampleLimbWidth n
private def degree (n : ℕ) := 2 * split n - 2
private def coefficientWidth (n : ℕ) := 2 * radix n + Nat.clog 2 (split n) + 1
private def nodeWidth (n : ℕ) := Nat.clog 2 (2 * split n)
private def weightsWidth (n : ℕ) := (degree n + 1) * (nodeWidth n + 1) + 1

private noncomputable def sampleBank (i : MultiplicationInput) : List Word :=
  selectedSampleStream i.width i.operands.1 i.operands.2

private noncomputable def sampleInput (i : MultiplicationInput) : Tree :=
  send (tally i.width, (sampleWidthWords i.width, sampleBank i))

private def signedWord (w : ℕ) (x : ℤ) : Bool × Word :=
  (decide (x < 0), short w x.natAbs)

private def divisor (n : ℕ) : Word :=
  short (weightsWidth n) (degree n).factorial

private noncomputable def exactSampleValue (i : MultiplicationInput) :
    Fin (degree i.width + 1) → ℤ :=
  fun j => (value (interpolationSample (radix i.width) (split i.width) j.val
    ((selectedSampleDigits i.width i.operands.1).map value)
    ((selectedSampleDigits i.width i.operands.2).map value)) : ℤ)

private def accumulationWidth (n : ℕ) :=
  2 * interpolationOperandWidth (radix n) (split n) + weightsWidth n + nodeWidth n + 2

private noncomputable def numerators (i : MultiplicationInput) : List ℤ :=
  signedLagrangeCoefficientStream (exactSampleValue i)

private noncomputable def carryWords (i : MultiplicationInput) : List Word :=
  ((signedExactQuotient (degree i.width).factorial (numerators i)).map Int.toNat ++ [0]).map
    (short (coefficientWidth i.width))

private noncomputable def carryInput (i : MultiplicationInput) : Tree :=
  send (tally i.width, (carryWords i, tally (radix i.width)))

private def scanTick (K d n : ℕ) : ℕ :=
  K * ((n + 1) * (split n ^ 2 * nodeWidth n) + (split n + 1) ^ d)

private def scanArena (K d n : ℕ) : ℕ :=
  K * (n + 1 + (split n + 1) ^ d)

/-- A named stage of the signed scan with the required cost in the top-level
width, including scans and movement of the preserved bank data. -/
private def ScanStage (src dst : MultiplicationInput → Tree) : Prop :=
  ∃ K d : ℕ, BoundedTask (fun i => scanTick K d i.width) (fun i => scanArena K d i.width) src dst

private theorem divisionWidths (n : ℕ) :
    (degree n).factorial < 2 ^ weightsWidth n ∧
      weightsWidth n + coefficientWidth n ≤ accumulationWidth n := by
  let d := degree n
  let h := nodeWidth n
  have hd : d ≤ 2 ^ h := (show d ≤ 2 * split n by dsimp [d, degree]; omega).trans
    (Nat.le_pow_clog (by decide : 1 < (2 : ℕ)) _)
  have hw : h * d < weightsWidth n := by
    change h * d < (d + 1) * (h + 1) + 1
    nlinarith only
  refine ⟨(Nat.factorial_le_pow d).trans_lt ?_, ?_⟩
  · calc
      d ^ d ≤ (2 ^ h) ^ d := Nat.pow_le_pow_left hd _
      _ = 2 ^ (h * d) := (pow_mul _ _ _).symm
      _ < _ := Nat.pow_lt_pow_right (by decide : 1 < (2 : ℕ)) hw
  · have hlog := Nat.clog_mono_right 2 (show split n ≤ 2 * split n by omega)
    change Nat.clog 2 (split n) ≤ h at hlog
    change weightsWidth n + (2 * radix n + Nat.clog 2 (split n) + 1) ≤
      2 * (radix n + split n * h) + weightsWidth n + h + 2
    omega

private noncomputable def divisionParameters (i : MultiplicationInput) : CoefficientDivisionBankInput :=
  ((numerators i).map (signedWord (accumulationWidth i.width)),
    (divisor i.width,tally (coefficientWidth i.width)))

open private divisionBankWord divisionBankWord_length from AdaptiveInterpolationDivisionBank
open private value_fill_false from LongShortMul

private theorem divisionWords_exact (i : MultiplicationInput) :
    streamingCoefficientBank (divisionParameters i) = carryWords i := by
  let n := i.width
  let u := radix n
  let r := split n
  let d := degree n
  let xs := (selectedSampleDigits n i.operands.1).map value
  let ys := (selectedSampleDigits n i.operands.2).map value
  have hr : 0 < r := sampleSplitCount_pos n
  have hx := selectedSampleDigits_spec n i.operands.1 rfl
  have hy := selectedSampleDigits_spec n i.operands.2 i.val.property.symm
  have nx : xs.length ≤ r := by simp only [xs, List.length_map, hx.1, r, split, le_refl]
  have ny : ys.length ≤ r := by simp only [ys, List.length_map, hy.1, r, split, le_refl]
  have fx : ∀ x ∈ xs, x < 2 ^ u := by
    intro x h
    obtain ⟨w, hw, rfl⟩ := List.mem_map.mp h
    simpa only [hx.2.1 w hw, u, radix] using value_lt w
  have fy : ∀ y ∈ ys, y < 2 ^ u := by
    intro y h
    obtain ⟨w, hw, rfl⟩ := List.mem_map.mp h
    simpa only [hy.2.1 w hw, u, radix] using value_lt w
  have widths := divisionWidths n
  have hdiv : value (divisor n) = d.factorial := by
    rw [divisor, value_short, Nat.mod_eq_of_lt widths.1]
  have hpos : 0 < value (divisor n) := hdiv.symm ▸ Nat.factorial_pos d
  have element (c : ℤ) (hc : c ∈ numerators i) :
      divisionBankWord (divisor n,tally (coefficientWidth n)) (signedWord (accumulationWidth n) c) =
        short (coefficientWidth n) (c / (d.factorial : ℤ)).toNat := by
    unfold numerators signedLagrangeCoefficientStream at hc
    obtain ⟨j, _, rfl⟩ := List.mem_map.mp hc
    let prod := (digitPolynomial xs * digitPolynomial ys).coeff j
    let q := prod.toNat
    have nonneg : 0 ≤ prod := (digitPolynomial_mul_coeff_bound (n := j) hr nx fx fy).1
    have cast_q : (q : ℤ) = prod := Int.toNat_of_nonneg nonneg
    have hproduct : (signedLagrangeAccumulation (exactSampleValue i)).coeff j =
        (d.factorial : ℤ) * prod :=
      signedProductCoefficient_exact u r hr xs ys nx ny fx fy j
    have hquot : (signedLagrangeAccumulation (exactSampleValue i)).coeff j / (d.factorial : ℤ) = prod :=
      signedProductCoefficient_ediv u r hr xs ys nx ny fx fy j
    have habs : ((signedLagrangeAccumulation (exactSampleValue i)).coeff j).natAbs =
        d.factorial * q := by
      rw [hproduct, ← cast_q, Int.natAbs_mul, Int.natAbs_natCast, Int.natAbs_natCast]
    have hfit : q < 2 ^ coefficientWidth n :=
      (digitPolynomial_mul_coeff_nat_bound (n := j) hr nx fx fy).trans_lt
        (convolutionEnvelope_fits_safeWidth u r)
    have hnfit : d.factorial * q < 2 ^ accumulationWidth n := calc
      _ ≤ 2 ^ weightsWidth n * q := Nat.mul_le_mul_right _ widths.1.le
      _ < 2 ^ weightsWidth n * 2 ^ coefficientWidth n :=
        Nat.mul_lt_mul_of_pos_left hfit (Nat.two_pow_pos _)
      _ = 2 ^ (weightsWidth n + coefficientWidth n) := (pow_add _ _ _).symm
      _ ≤ _ := Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) widths.2
    rw [hquot]
    unfold divisionBankWord
    rw [streamingCoefficientQuotient_exact _ q hpos ?_ (by simpa only [tally_length] using hfit),
      tally_length]
    change value (short (accumulationWidth n)
      ((signedLagrangeAccumulation (exactSampleValue i)).coeff j).natAbs) =
      value (divisor n) * q
    rw [value_short, habs, Nat.mod_eq_of_lt hnfit, hdiv]
  have zero : fill false (tally (coefficientWidth i.width)) = short (coefficientWidth i.width) 0 := by
    exact word_inject _ _ (by simp [fill_eq]) (by simp [value_fill_false, value_short])
  simp only [divisionParameters, streamingCoefficientBank, List.map_map, carryWords,
    signedExactQuotient, List.map_append, List.map_cons, List.map_nil, zero]
  congr 1
  exact List.map_congr_left element

private theorem nodeWidth_pos (n : ℕ) : 0 < nodeWidth n := by
  have hr : 0 < split n := sampleSplitCount_pos n
  by_contra! hz
  have bound := Nat.le_pow_clog (by decide : 1 < (2 : ℕ)) (2 * split n)
  change Nat.clog 2 (2 * split n) ≤ 0 at hz
  rw [show Nat.clog 2 (2 * split n) = 0 by omega, pow_zero] at bound
  omega

open private list_size_le_of_item_bound from CarrySplit

private noncomputable def carryOutput (i : MultiplicationInput) : Word :=
  (radixCarryFoldOutput (carryWords i) (tally (radix i.width))).1.flatten

private theorem carryOutput_eq (i : MultiplicationInput) :
    carryOutput i = signedReconstructionWord i := by
  let u := radix i.width
  let r := split i.width
  let xs := (selectedSampleDigits i.width i.operands.1).map value
  let ys := (selectedSampleDigits i.width i.operands.2).map value
  have hr : 0 < r := sampleSplitCount_pos _
  have hu : 0 < u := by
    have pad : i.width ≤ sampleSplitCount i.width * sampleLimbWidth i.width :=
      (sampleLimbWidth_padding i.width).1
    by_contra! h
    have hz : sampleLimbWidth i.width = 0 := by simpa [u, radix] using h
    have hn : 0 < i.width := i.property
    exact (Nat.not_le_of_gt hn) (by simpa [hz] using pad)
  have hx := selectedSampleDigits_spec i.width i.operands.1 rfl
  have hy := selectedSampleDigits_spec i.width i.operands.2 i.val.property.symm
  have nx : xs.length = r := by simpa only [xs, List.length_map, r, split] using hx.1
  have ny : ys.length = r := by simpa only [ys, List.length_map, r, split] using hy.1
  have fx : ∀ x ∈ xs, x < 2 ^ u := by
    intro x h
    obtain ⟨w, hw, rfl⟩ := List.mem_map.mp h
    simpa only [hx.2.1 w hw, u, radix] using value_lt w
  have fy : ∀ y ∈ ys, y < 2 ^ u := by
    intro y h
    obtain ⟨w, hw, rfl⟩ := List.mem_map.mp h
    simpa only [hy.2.1 w hw, u, radix] using value_lt w
  have hlen : (carryOutput i).length = 2 * (u * r) := by
    unfold carryOutput carryWords numerators exactSampleValue
    simpa only [degree, coefficientWidth, tally_length, r, u, xs, ys] using
      (radixCarryFold_signedProduct_padded2n xs ys u r hr hu nx ny fx fy).1
  have heq : signedReconstructionWord i = short (2 * (u * r)) (value (carryOutput i)) := by
    unfold carryOutput carryWords numerators exactSampleValue
    simp only [signedReconstructionWord, radixCarryFoldOutput_eq_scan,
      coefficientWidth, degree, r, u, split, radix, tally_length]
  rw [heq]
  exact word_inject _ _ (by simpa using hlen)
    (by rw [value_short, Nat.mod_eq_of_lt (hlen ▸ value_lt (carryOutput i))])

private noncomputable def runtimeScanInput (i : MultiplicationInput) : RuntimeInterpolationBankCarryInput :=
  sampleInterpolationInput i.width (sampleBank i)

private theorem runtimeScanNumerators_of_final_state (i : MultiplicationInput)
    (hfinal :
      let seed := (runtimeInterpolationBankPrepared (runtimeScanInput i)).1
      let indices := Iter.lineup (runtimeLagrangeNodeCount seed)
      ∀ coefficient ∈ indices,
        let state := generatedLagrangeScanFold indices
          (runtimeLagrangeDataAt (indices, seed) coefficient) seed.2
        signedMagnitudeValue state.2 =
          (indices.map (runtimeLagrangeBasisTerm (exactSampleValue i) coefficient)).sum ∧
          runtimeAccumulatorCanonical state.2) :
    (runtimePreparedDivisionOutput (runtimeInterpolationBankPrepared (runtimeScanInput i))).2.2 =
      (numerators i).map (signedWord (accumulationWidth i.width)) := by
  let n := i.width
  let p := runtimeScanInput i
  let seed := (runtimeInterpolationBankPrepared p).1
  let indices := Iter.lineup (runtimeLagrangeNodeCount seed)
  have count : runtimeLagrangeNodeCount seed = tally (degree n + 1) :=
    sampleInterpolationInput_nodeCount n (sampleBank i)
  have initialWidth : seed.2.2.2.length = seed.2.1.length := by
    change (fill false (tally (accumulationWidth n))).length = (tally (accumulationWidth n)).length
    simp only [fill, List.length_map]
  have parameters := runtimeInterpolationBankDivisionParameters_eq_of_basis_scan_contracts
    p (degree n) (accumulationWidth n) (coefficientWidth n) (weightsWidth n) (degree n).factorial
    (exactSampleValue i) (runtimeLagrangeBasisTerm (exactSampleValue i)) count (fun _ _ => rfl)
    (by
      intro coefficient hc
      let data := runtimeLagrangeDataAt (indices, seed) coefficient
      let state := generatedLagrangeScanFold indices data seed.2
      let total := (indices.map (runtimeLagrangeBasisTerm (exactSampleValue i) coefficient)).sum
      have ⟨valueEq, canonical⟩ := hfinal coefficient hc
      have ⟨signEq, magEq⟩ := signedMagnitudeValue_eq_canonical_representation
        state.2 total canonical valueEq
      have width : state.2.2.length = accumulationWidth n :=
        (generatedLagrangeScanFold_width indices data seed.2 initialWidth).2.trans (tally_length _)
      have fit : total.natAbs < 2 ^ accumulationWidth n := by
        rw [← magEq, ← width]
        exact value_lt _
      exact ⟨signEq, magEq, width, fit⟩) rfl rfl
  exact congrArg Prod.fst parameters

#print axioms runtimeScanNumerators_of_final_state

open private lineup_range from OAI.Computability.NearSquareRoot.CRTTableStageStream
open private sampleInterpolation_degree_add_one from AdaptiveInterpolationSampleHandoff

private theorem runtimeScanNumerators (i : MultiplicationInput) :
    (runtimePreparedDivisionOutput (runtimeInterpolationBankPrepared (runtimeScanInput i))).2.2 =
      (numerators i).map (signedWord (accumulationWidth i.width)) := by
  apply runtimeScanNumerators_of_final_state
  dsimp only
  let n := i.width
  let d := sampleInterpolationDegree n
  let h := sampleInterpolationHeight n
  let seed := (runtimeInterpolationBankPrepared (runtimeScanInput i)).1
  let indices := Iter.lineup (runtimeLagrangeNodeCount seed)
  have order : indices = (List.range (d + 1)).map tally := by
    change Iter.lineup (runtimeLagrangeNodeCount seed) = _
    rw [show runtimeLagrangeNodeCount seed = tally (d + 1) from
      sampleInterpolationInput_nodeCount n (sampleBank i), lineup_range]
  intro coefficient member
  change coefficient ∈ indices at member
  rw [order] at member
  obtain ⟨q, hq, rfl⟩ := List.mem_map.mp member
  have qBound : q ≤ d := by have := List.mem_range.mp hq; omega
  have hPos : 0 < h := nodeWidth_pos n
  have weightAcc : h * (d + 1) + 2 ≤ sampleInterpolationWeightWidth n := by
    change h * (d + 1) + 2 ≤ (d + 1) * (h + 1) + 1
    nlinarith
  have weightBinom : d + 3 ≤ sampleInterpolationWeightWidth n := by
    change d + 3 ≤ (d + 1) * (h + 1) + 1
    nlinarith
  have clog : Nat.clog 2 (d + 1) ≤ h := by
    change _ ≤ Nat.clog 2 (2 * sampleSplitCount n)
    apply Nat.clog_mono_right
    change sampleInterpolationDegree n + 1 ≤ _
    rw [sampleInterpolation_degree_add_one]
    exact Nat.sub_le ..
  have weightOutput : interpolationFactorialBasisWidth d ≤ sampleInterpolationWeightWidth n := by
    change d + d * Nat.clog 2 (d + 1) + 1 ≤ (d + 1) * (h + 1) + 1
    have charge := Nat.mul_le_mul_left d clog
    nlinarith
  have final := sampleInterpolationRuntimePrefix_invariant n q i.operands.1 i.operands.2
    qBound hPos weightAcc weightBinom weightOutput (d + 1) le_rfl
  dsimp only at final
  rw [← order] at final
  exact final

#print axioms runtimeScanNumerators

open private sampleWidthWords_size selectedSampleStream_size from AdaptiveInterpolationSampleHeader
open private divisionSource from AdaptiveInterpolationPreparedDivisionBudget

private theorem runtimeQuotientStage : ScanStage sampleInput carryInput := by
  obtain ⟨K, D, reconstruct⟩ := selectedSampleInterpolationQuotients_bounded
  let args (i : MultiplicationInput) := (i.width, i.operands.1, i.operands.2)
  let input (i : MultiplicationInput) := (tally i.width, sampleWidthWords i.width, sampleBank i)
  let spectator (i : MultiplicationInput) := send (tally i.width)
  let parked := (reconstruct.on args).right spectator
  have dup : Easy (fun p : Tally × (Tally × Tally × Tally) × List Word => (p.1, p)) := by
    fun_prop
  let duplicate := (BoundedTask.of_time dup).on input
  let run := duplicate.compose (parked.conform
    (fun _ => rfl) (fun _ => rfl) (fun _ => by simp [input, args, sampleBank, spectator, send_prod]) (fun _ => rfl))
  have checked :
      ∀ i, streamingCoefficientBank
        (runtimeInterpolationBankDivisionParameters (divisionSource (args i))) = carryWords i := by
    intro i
    have parameters : runtimeInterpolationBankDivisionParameters (runtimeScanInput i) =
        divisionParameters i := by
      change ((runtimePreparedDivisionOutput (runtimeInterpolationBankPrepared (runtimeScanInput i))).2.2,
        (divisor i.width, tally (coefficientWidth i.width))) = divisionParameters i
      simp only [runtimeScanNumerators i, divisionParameters]
    change streamingCoefficientBank (runtimeInterpolationBankDivisionParameters (runtimeScanInput i)) =
      carryWords i
    rw [parameters, divisionWords_exact]
  have sourceSize (i : MultiplicationInput) : size (input i) ≤ 100 * (i.width + 1) := by
    let n := i.width
    have width := sampleWidthWords_size n
    have bank : size (sampleBank i) ≤ 65 * (n + 1) := selectedSampleStream_size n _ _
    change size (tally n, sampleWidthWords n, sampleBank i) ≤ _
    rw [size_prod, size_prod]
    change size (tally n) + (size (sampleWidthWords n) + size (sampleBank i) + 1) + 1 ≤ _
    rw [size_tally, tally_length]
    omega
  refine ⟨K + 256, D, (run.conform (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) ?_).mono ?_ ?_⟩
  · intro i
    change .fork (send (tally i.width)) (send (streamingCoefficientBank
      (runtimeInterpolationBankDivisionParameters (divisionSource (args i))),
      tally (radix i.width))) = carryInput i
    rw [checked]
    rfl
  · intro i
    let n := i.width
    let B := (n + 1) * (split n ^ 2 * nodeWidth n)
    let P := (split n + 1) ^ D
    have source := sourceSize i
    have scanPos : 0 < split n ^ 2 * nodeWidth n :=
      Nat.mul_pos (pow_pos (sampleSplitCount_pos n) _) (nodeWidth_pos n)
    have cost : n + 1 ≤ B := Nat.le_mul_of_pos_right _ scanPos
    change size (input i) + (size (tally n) + K * (B + P)) ≤ (K + 256) * (B + P)
    rw [size_tally, tally_length, Nat.add_mul K 256 (B + P), Nat.mul_add 256 B P]
    omega
  · intro i
    let n := i.width
    let P := (split n + 1) ^ D
    have source := sourceSize i
    change max (size (input i) + size (input i))
      (K * (n + 1 + P) + size (tally n)) ≤ (K + 256) * (n + 1 + P)
    rw [size_tally, tally_length, Nat.add_mul K 256 (n + 1 + P), Nat.mul_add 256 (n + 1) P]
    exact max_le (by omega) (by omega)

#print axioms runtimeQuotientStage

private noncomputable def carryParameters (i : MultiplicationInput) : List Word × Tally :=
  (carryWords i,tally (radix i.width))

private theorem carryWords_length (i : MultiplicationInput) :
    (carryWords i).length = 2 * split i.width := by
  have hsplit := sampleSplitCount_pos i.width
  have count : (numerators i).length = degree i.width + 1 :=
    @signedLagrangeCoefficientStream_length (degree i.width) (exactSampleValue i)
  simp only [carryWords, List.length_map, List.length_append, List.length_cons, List.length_nil,
    signedExactQuotient_length, count, degree]
  change 0 < split i.width at hsplit
  omega

private theorem carryParameters_room (i : MultiplicationInput) :
    radixCarryRoom (carryParameters i) ≤ 128 * (i.width + 1) := by
  let n := i.width
  let r := split n
  let u := radix n
  let h := nodeWidth n
  let a := Nat.clog 2 r
  have hr : 0 < r := sampleSplitCount_pos n
  have hh : 0 < h := nodeWidth_pos n
  have ha : a ≤ h := Nat.clog_mono_right 2 (by omega : r ≤ 2 * r)
  have hpadding : r ^ 2 * h ≤ n + 2 := by
    simpa [r,h,n,split,nodeWidth,Nat.add_comm] using sampleSplitCount_padding_le i.width
  have hrsq : r ≤ r ^ 2 := by simpa only [pow_two] using Nat.le_mul_of_pos_left r hr
  have hrh : r * h ≤ r ^ 2 * h := Nat.mul_le_mul_right h hrsq
  have hsmall : r ≤ n + 2 := (Nat.le_mul_of_pos_right r hh).trans (hrh.trans hpadding)
  have hra : r * a ≤ n + 2 := (Nat.mul_le_mul_left r ha).trans (hrh.trans hpadding)
  have hprod : r * u < n + r := (sampleLimbWidth_padding n).2
  have hu : u ≤ r * u := Nat.le_mul_of_pos_left u hr
  have bank : size (carryWords i) ≤ (2 * r) * (2 * (2 * u + a + 1) + 8) + 1 := by
    have widths : ∀ w ∈ carryWords i, w.length ≤ 2 * u + a + 1 := by
      intro w hw
      unfold carryWords at hw
      obtain ⟨x, _, rfl⟩ := List.mem_map.mp hw
      exact (short_length _ _).le
    simpa only [carryWords_length] using size_wordList_le _ (carryWords i) widths
  change radixCarryRoom (carryWords i,tally u) ≤ 128 * (n + 1)
  unfold radixCarryRoom
  rw [size_prod, size_tally, tally_length, carryWords_length]
  change size (carryWords i) + (2 * u + 1) + 1 + (2 * r + 1) * (2 * u + 2) + 4 ≤ _
  nlinarith only [bank, hsmall, hra, hprod, hu]

private theorem runCarry : ScanStage carryInput (fun i => send (tally i.width, carryOutput i)) := by
  have run := (radixCarryFlattenedOutput_with_budget.on carryParameters).right
    (fun i => send (tally i.width))
  refine ⟨4096, 0, (run.conform (fun _ => rfl) (fun _ => rfl) ?_ ?_).mono ?_ ?_⟩
  · intro i
    simp only [carryInput, carryParameters, send_prod]
  · intro i
    simp only [carryParameters, carryOutput, send_prod]
  · intro i
    let n := i.width
    let r := split n
    let b := r ^ 2 * nodeWidth n
    have hr : 0 < r := sampleSplitCount_pos n
    have hh : 0 < nodeWidth n := nodeWidth_pos n
    have hb : r ≤ b := calc
      r ≤ r ^ 2 := by simpa only [pow_two] using Nat.le_mul_of_pos_left r hr
      _ ≤ b := Nat.le_mul_of_pos_right _ hh
    have charge : 6 * (2 * r + 1) ≤ 18 * b := by omega
    have actual := Nat.mul_le_mul charge (carryParameters_room i)
    change size (tally n) +
      (6 * ((carryWords i).length + 1)) * radixCarryRoom (carryParameters i) ≤ scanTick 4096 0 n
    rw [size_tally,tally_length,carryWords_length]
    change 2 * n + 1 + (6 * (2 * r + 1)) * radixCarryRoom (carryParameters i) ≤
      4096 * ((n + 1) * b + (r + 1) ^ 0)
    have clock : n + 1 ≤ (n + 1) * b := Nat.le_mul_of_pos_right _ (by omega)
    calc
      _ ≤ 2 * n + 1 + (18 * b) * (128 * (n + 1)) := Nat.add_le_add_left actual _
      _ = 2 * n + 1 + 2304 * ((n + 1) * b) := by ring
      _ ≤ _ := by rw [pow_zero]; omega
  · intro i
    change 8 * radixCarryRoom (carryParameters i) + size (tally i.width) ≤ scanArena 4096 0 i.width
    rw [size_tally,tally_length]
    have room := carryParameters_room i
    simp only [scanArena,pow_zero]
    omega

#print axioms runCarry

private theorem carryStage :
    ScanStage carryInput (fun i => send (tally i.width, signedReconstructionWord i)) := by
  obtain ⟨K, d, task⟩ := runCarry
  refine ⟨K, d, task.conform (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) ?_⟩
  intro i
  rw [carryOutput_eq]

private theorem ScanStage.compose {x y z : MultiplicationInput → Tree}
    (f : ScanStage x y) (g : ScanStage y z) : ScanStage x z := by
  obtain ⟨K, d, f⟩ := f
  obtain ⟨L, e, g⟩ := g
  refine ⟨K + L, max d e, (f.compose g).mono ?_ ?_⟩
  · intro i
    have h₁ := Nat.pow_le_pow_right (Nat.succ_pos (split i.width)) (le_max_left d e)
    have h₂ := Nat.pow_le_pow_right (Nat.succ_pos (split i.width)) (le_max_right d e)
    let B := (i.width + 1) * (split i.width ^ 2 * nodeWidth i.width)
    change K * (B + (split i.width + 1) ^ d) + L * (B + (split i.width + 1) ^ e) ≤
      (K + L) * (B + (split i.width + 1) ^ max d e)
    rw [Nat.add_mul K L]
    exact Nat.add_le_add (Nat.mul_le_mul_left K (Nat.add_le_add_left h₁ B))
      (Nat.mul_le_mul_left L (Nat.add_le_add_left h₂ B))
  · intro i
    have h₁ := Nat.pow_le_pow_right (Nat.succ_pos (split i.width)) (le_max_left d e)
    have h₂ := Nat.pow_le_pow_right (Nat.succ_pos (split i.width)) (le_max_right d e)
    unfold scanArena
    rw [Nat.add_mul]
    apply max_le
    · exact (Nat.mul_le_mul_left _ (Nat.add_le_add_left h₁ _)).trans (Nat.le_add_right ..)
    · exact (Nat.mul_le_mul_left _ (Nat.add_le_add_left h₂ _)).trans (Nat.le_add_left ..)

theorem reconstructionScan : Nonempty SignedReconstructionScan := by
  obtain ⟨K, d, task⟩ := runtimeQuotientStage.compose carryStage
  refine ⟨⟨scanTick K d, scanArena K d, task, d, K, Nat.cast_nonneg K, ?_, ?_⟩⟩
  · filter_upwards with n
    simp [scanTick, split, nodeWidth]
  · filter_upwards with n
    simp [scanArena, split]

#print axioms reconstructionScan

end AdaptiveTape.MultiplierWorkDraft
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
