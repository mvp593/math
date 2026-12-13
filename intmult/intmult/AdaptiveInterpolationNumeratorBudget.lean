/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveInterpolationSampleHeader
import AdaptiveInterpolationWeightBudget

namespace AdaptiveTape

open OAI.Computability.IntegerMultiplication.Code
open OAI.Computability.IntegerMultiplication.Bits
open OAI.Computability.NearSquareRoot.Space
open private sameSignedBit signedUpdatePrepare signedUpdatePostInput
  from AdaptiveInterpolationSignedUpdate
open private sampleInterpolation_degree_add_one from AdaptiveInterpolationSampleHandoff
open private selectedSampleStream_size sampleInterpolationHeight_le
  sampleInterpolationNumeratorWidth_le from AdaptiveInterpolationSampleHeader
open private generatedLagrangeScanWithWeight generatedLagrangeScanWeightedArgs
  generatedLagrangeScanDecode from AdaptiveInterpolationBankScan

theorem signedMagnitudeMerge_length (width : Tally) (acc term : Bool × Word) :
    (signedMagnitudeMerge width (acc, term)).2.length = width.length := by
  have resizeLength (w : Word) : (resize (width, w)).length = width.length := by
    rw [show resize (width, w) = sized width.length w by
      simp [resize, sized, cutLists, fill], sized_length]
  cases hs : sameSignedBit (acc.1, term.1) <;>
    cases ha : more (acc.2, term.2) <;> cases hb : more (term.2, acc.2) <;>
    simp [signedMagnitudeMerge, hs, ha, hb, resizeLength]

/-- Tape charges for the signed accumulation primitive. The long multiply is
charged against the short weight, with workspace linear in operand sizes. -/
theorem signedMagnitudeUpdate_budget (p : SignedMagnitudeUpdateInput) :
    signedMagnitudeUpdateTime p ≤ 32 * (size p + 1) * (p.2.2.2.2.length + 1) ∧
      signedMagnitudeUpdateSpace p ≤ 32 * (size p + 1) := by
  have mulLength := (longShortWordMul_low (signedUpdatePrepare p).1).1
  change (longShortWordMul (signedUpdatePrepare p).1).length = p.2.1.length at mulLength
  have prepareSize : size (signedUpdatePrepare p).1 + 1 ≤ size p + 1 := by
    simp only [signedUpdatePrepare, size_prod]
    omega
  have parkedSize : size (signedUpdatePrepare p).2 ≤ size p := by
    simp only [signedUpdatePrepare, size_prod]
    omega
  have resultSize : size (signedUpdatePostInput (signedUpdatePrepare p)) ≤ 3 * (size p + 1) := by
    simp only [signedUpdatePostInput, size_prod, size_word (longShortWordMul _), mulLength]
    simp only [signedUpdatePrepare, size_prod, size_tally] at *
    omega
  have mulTime := Nat.mul_le_mul_right (p.2.2.2.2.length + 1)
    (Nat.mul_le_mul_left 8 prepareSize)
  have overheadTime :
      24 * (size p + 1) ≤ 24 * (size p + 1) * (p.2.2.2.2.length + 1) :=
    Nat.le_mul_of_pos_right _ (Nat.succ_pos p.2.2.2.2.length)
  constructor
  · unfold signedMagnitudeUpdateTime
    change size p + (8 * (size (signedUpdatePrepare p).1 + 1) *
      (p.2.2.2.2.length + 1) + size (signedUpdatePostInput (signedUpdatePrepare p))) ≤ _
    calc
      _ ≤ 8 * (size p + 1) * (p.2.2.2.2.length + 1) +
          24 * (size p + 1) * (p.2.2.2.2.length + 1) := by omega
      _ = _ := by ring
  · change max (size p + size p)
      (max (8 * (size (signedUpdatePrepare p).1 + 1) + size (signedUpdatePrepare p).2)
        (size (signedUpdatePostInput (signedUpdatePrepare p)) +
          size (signedUpdatePostInput (signedUpdatePrepare p)))) ≤ _
    exact max_le (by omega) (max_le (by omega) (by omega))

theorem signedMagnitudeUpdate_linearWorkspace_bounded :
    BoundedTask
      (fun p : SignedMagnitudeUpdateInput => 32 * (size p + 1) * (p.2.2.2.2.length + 1))
      (fun p => 32 * (size p + 1)) send
      (fun p => send (p.2.1, signedMagnitudeMerge p.2.1
        (p.2.2.1, (p.2.2.2.1,
          longShortWordMul (p.2.1, p.1, p.2.2.2.2))))) :=
  signedMagnitudeUpdate_boundedWithBudget.mono (fun p => (signedMagnitudeUpdate_budget p).1)
    (fun p => (signedMagnitudeUpdate_budget p).2)

theorem generatedLagrangeWeight_magnitude_length (p : GeneratedLagrangeWeightInput) :
    (interpolationSignedDecode (generatedLagrangeWeight p)).2.length = p.1.2.length := by
  simp only [generatedLagrangeWeight, interpolationSignedWordProduct, interpolationSignedDecode_encode]
  exact (longShortWordMul_low _).1

theorem generatedLagrangeScanFold_width (nodes : List Tally)
    (data : GeneratedLagrangeScanData) (initial : GeneratedLagrangeAccumulator)
    (hwidth : initial.2.2.length = initial.1.length) :
    (generatedLagrangeScanFold nodes data initial).1 = initial.1 ∧
      (generatedLagrangeScanFold nodes data initial).2.2.length = initial.1.length := by
  induction nodes generalizing initial with
  | nil => exact ⟨rfl, hwidth⟩
  | cons node nodes ih =>
      let next := generatedLagrangeScanUpdate data node initial
      have nextWidth : next.1 = initial.1 := rfl
      have nextLength : next.2.2.length = next.1.length :=
        signedMagnitudeMerge_length _ _ _
      simpa only [generatedLagrangeScanFold, List.foldl_cons, ← nextWidth] using
        ih next nextLength

private theorem sampleInterpolationNumeratorWidth_mul_split_le (n : ℕ) :
    sampleSplitCount n * sampleInterpolationNumeratorWidth n ≤ 24 * (n + 1) := by
  let r := sampleSplitCount n
  let h := sampleInterpolationHeight n
  let w := interpolationOperandWidth (sampleLimbWidth n) r
  have hr : 0 < r := sampleSplitCount_pos n
  have height : 0 < h := by
    have bound := Nat.le_pow_clog (by decide : 1 < 2) (2 * r)
    by_contra! zero
    change 2 * r ≤ 2 ^ h at bound
    rw [show h = 0 by omega, pow_zero] at bound
    omega
  have padding : r ^ 2 * h ≤ n + 2 := by
    have bound := sampleSplitCount_padding_le n
    change r ^ 2 * h ≤ 2 + n at bound
    omega
  have square : r * r ≤ n + 2 := by
    rw [← pow_two]
    exact (Nat.le_mul_of_pos_right _ height).trans padding
  have linear : r ≤ n + 2 := by
    have bound := sampleSplitCount_le n
    change r ≤ 2 + n at bound
    omega
  have widths : r * w ≤ 3 * n + 4 := sampleOperandWidth_mul_split_le n
  have count : sampleInterpolationDegree n + 1 ≤ 2 * r := by
    rw [sampleInterpolation_degree_add_one]
    exact Nat.sub_le ..
  have weight : sampleInterpolationWeightWidth n ≤ 2 * r * (h + 1) + 1 :=
    Nat.add_le_add_right (Nat.mul_le_mul_right _ count) _
  have weightTotal := Nat.mul_le_mul_left r weight
  have mulHeight : r * h ≤ n + 2 :=
    (Nat.mul_le_mul_right h (Nat.le_mul_of_pos_right r hr)).trans (by simpa only [pow_two] using padding)
  rw [show r * (2 * r * (h + 1) + 1) = 2 * (r ^ 2 * h) + 2 * (r * r) + r by ring]
    at weightTotal
  calc
    _ = 2 * (r * w) + r * sampleInterpolationWeightWidth n + r * h + 2 * r := by
      change r * (2 * w + sampleInterpolationWeightWidth n + h + 2) = _
      ring
    _ ≤ _ := by omega

/-- Every prefix of the coefficient sweep has linear serialized storage,
including its sign bits and list separators. -/
theorem sampleInterpolationNumeratorPrefix_size (n : ℕ) (bank : List Word)
    (indices : List Tally) (count : indices.length ≤ 2 * sampleSplitCount n) :
    let seed := (runtimeInterpolationBankPrepared (sampleInterpolationInput n bank)).1
    size (indices.map (runtimeLagrangeCoefficientWord
      (Iter.lineup (runtimeLagrangeNodeCount seed), seed))) ≤ 140 * (n + 1) := by
  let seed := (runtimeInterpolationBankPrepared (sampleInterpolationInput n bank)).1
  let data : RuntimeLagrangeOutputData := (Iter.lineup (runtimeLagrangeNodeCount seed), seed)
  change size (indices.map (runtimeLagrangeCoefficientWord data)) ≤ _
  have width (index : Tally) :
      (runtimeLagrangeCoefficientWord data index).length = sampleInterpolationNumeratorWidth n + 1 := by
    have initialWidth : data.2.2.1.length = sampleInterpolationNumeratorWidth n := tally_length _
    have fit : data.2.2.2.2.length = data.2.2.1.length := by
      change (fill false (tally (sampleInterpolationNumeratorWidth n))).length = _
      simpa [fill] using initialWidth.symm
    rw [runtimeLagrangeCoefficientWord, interpolationSignedEncode, List.length_cons]
    rw [(generatedLagrangeScanFold_width _ _ _ fit).2, initialWidth]
  have sizeBound := size_wordList_le (sampleInterpolationNumeratorWidth n + 1)
    (indices.map (runtimeLagrangeCoefficientWord data)) (by
      intro word hw
      obtain ⟨index, _, rfl⟩ := List.mem_map.mp hw
      exact (width index).le)
  have total := sampleInterpolationNumeratorWidth_mul_split_le n
  have split := sampleSplitCount_le n
  calc
    _ ≤ (2 * sampleSplitCount n) * (2 * (sampleInterpolationNumeratorWidth n + 1) + 8) + 1 := by
      simpa only [List.length_map] using sizeBound.trans
        (Nat.add_le_add_right (Nat.mul_le_mul_right _ (by simpa only [List.length_map] using count)) _)
    _ = 4 * (sampleSplitCount n * sampleInterpolationNumeratorWidth n) + 20 * sampleSplitCount n + 1 := by ring
    _ ≤ _ := by omega

noncomputable def sampleInterpolationNodeInput (n : ℕ) (x y : Word) (node coefficient : Tally)
    (accumulator : Bool × Word) : GeneratedLagrangeScanStepInput :=
  let seed := (runtimeInterpolationBankPrepared
    (sampleInterpolationInput n (selectedSampleStream n x y))).1
  (node, (runtimeLagrangeDataAt (Iter.lineup (runtimeLagrangeNodeCount seed), seed) coefficient,
    (tally (sampleInterpolationNumeratorWidth n), accumulator)))

/-- In one node update the bank is scanned at its serialized size. Only the
short weight and the numerator-register operands enter the multiplication. -/
theorem sampleInterpolationNode_budget (n : ℕ) (x y : Word)
    (j : Fin (sampleInterpolationDegree n + 1)) (coefficient : Tally)
    (coefficientBound : coefficient.length ≤ sampleInterpolationDegree n + 1)
    (accumulator : Bool × Word) (accumulatorBound :
      accumulator.2.length ≤ sampleInterpolationNumeratorWidth n)
    (weightTime weightSpace : GeneratedLagrangeWeightInput → ℕ) :
    let p := sampleInterpolationNodeInput n x y (tally j.val) coefficient accumulator
    generatedLagrangeScanStepTime weightTime p ≤
        65536 * (n + 1) * (sampleInterpolationHeight n + 1) +
          weightTime (generatedLagrangeScanGeneratorInput p) ∧
      generatedLagrangeScanStepSpace weightSpace p ≤
        65536 * (n + 1) + weightSpace (generatedLagrangeScanGeneratorInput p) := by
  let r := sampleSplitCount n
  let h := sampleInterpolationHeight n
  let width := sampleInterpolationNumeratorWidth n
  let w := sampleInterpolationWeightWidth n
  let b := selectedSampleStream n x y
  let count := sampleInterpolationDegree n + 1
  let p := sampleInterpolationNodeInput n x y (tally j.val) coefficient accumulator
  let g := generatedLagrangeScanGeneratorInput p
  let full := generatedLagrangeScanWithWeight p
  let args := generatedLagrangeScanWeightedArgs full
  let raw := signedMagnitudeWeightedUpdateArgs generatedLagrangeScanDecode args
  let result := signedMagnitudeWeightedUpdateResult generatedLagrangeScanDecode args
  have rpos : 0 < r := sampleSplitCount_pos n
  have rBound : r ≤ n + 2 := by
    have h := sampleSplitCount_le n
    change r ≤ 2 + n at h
    omega
  have countBound : count ≤ 2 * r := by
    dsimp only [count, r]
    rw [sampleInterpolation_degree_add_one]
    exact Nat.sub_le ..
  have widthTotal : r * width ≤ 24 * (n + 1) :=
    sampleInterpolationNumeratorWidth_mul_split_le n
  have widthBound : width ≤ 23 * (n + 1) := sampleInterpolationNumeratorWidth_le n
  have bankBound : size b ≤ 65 * (n + 1) := selectedSampleStream_size n x y
  have heightBound : h ≤ n + 2 := sampleInterpolationHeight_le n
  have sampleLength : (generatedLagrangeScanSample p).length ≤ width := by
    have length := (sampleInterpolationInput_ordered_sample n x y j coefficient).2
    change (generatedLagrangeScanSample p).length = _ at length
    rw [length]
    simp only [width, sampleInterpolationNumeratorWidth]
    omega
  have weightLength : (interpolationSignedDecode (generatedLagrangeWeight g)).2.length = w := by
    rw [generatedLagrangeWeight_magnitude_length]
    exact tally_length _
  have weightWordLength : (generatedLagrangeWeight g).length = w + 1 := by
    simp only [generatedLagrangeWeight, interpolationSignedWordProduct,
      interpolationSignedEncode, List.length_cons]
    rw [(longShortWordMul_low _).1]
    exact congrArg (· + 1) (tally_length _)
  have weightWidth : w ≤ width := by
    simp only [w, width, sampleInterpolationNumeratorWidth]
    omega
  have shortWeight : w + 1 ≤ 4 * r * (h + 1) := by
    have a := Nat.mul_le_mul_right (h + 1) countBound
    have b : 2 ≤ 2 * r * (h + 1) :=
      (by omega : 2 ≤ 2 * r).trans (Nat.le_mul_of_pos_right _ (Nat.succ_pos h))
    change count * (h + 1) + 1 + 1 ≤ _
    rw [show 4 * r * (h + 1) = 2 * (2 * r * (h + 1)) by ring]
    omega
  have boolSize (z : Bool) : size z = 1 := by cases z <;> rfl
  have nodeLength : (tally j.val).length ≤ count := by
    rw [tally_length]
    exact j.isLt.le
  have psize : size p ≤ 256 * (n + 1) := by
    change size (tally j.val,
      (((((tally h, tally count), tally w), coefficient), b), (tally width, accumulator))) ≤ _
    simp only [size_prod, size_tally, tally_length, size_word, boolSize]
    omega
  have fullSize : size full ≤ 320 * (n + 1) := by
    have packed : size full = (2 * (w + 1) + 1) + size p + 1 := by
      change size (generatedLagrangeWeight g, p) = _
      rw [size_prod, size_word, weightWordLength]
    rw [packed]
    omega
  have argsSize : size args ≤ 400 * (n + 1) := by
    have packed : size args = size p + (2 * (generatedLagrangeScanSample p).length + 1) +
        (2 * (w + 1) + 1) + 2 := by
      change size (generatedLagrangeScanSample p, ((p.1, generatedLagrangeWeight g), p.2)) =
        size (p.1, p.2) + _ + _ + _
      simp only [size_prod, size_word (generatedLagrangeScanSample p),
        size_word (generatedLagrangeWeight g), weightWordLength]
      omega
    rw [packed]
    omega
  have rawSize : size raw + 1 ≤ 12 * (width + 1) := by
    change size (generatedLagrangeScanSample p, (tally width,
      (accumulator, interpolationSignedDecode (generatedLagrangeWeight g)))) + 1 ≤ _
    simp only [size_prod, size_word, size_tally, tally_length, boolSize, weightLength]
    omega
  have resultSize : size result ≤ 400 * (n + 1) := by
    let term := ((generatedLagrangeScanDecode args.2.1).1,
      longShortWordMul (p.2.2.1, (args.1, (generatedLagrangeScanDecode args.2.1).2)))
    let merged := signedMagnitudeMerge p.2.2.1 (p.2.2.2, term)
    have len : merged.2.length = p.2.2.1.length := signedMagnitudeMerge_length _ _ _
    have room : size p.2.1 ≤ size p := by
      change size p.2.1 ≤ size (p.1, (p.2.1, p.2.2))
      simp only [size_prod]
      omega
    have tallyWidth : p.2.2.1.length = width := tally_length _
    have stateSize : size (p.2.2.1, merged) ≤ 4 * width + 8 := by
      simp only [size_prod, size_word, boolSize, size_tally, len, tallyWidth]
      omega
    change size (p.2.1, (p.2.2.1, merged)) ≤ _
    rw [size_prod]
    change size p.2.1 + size (p.2.2.1, merged) + 1 ≤ _
    omega
  have arithmetic := signedMagnitudeUpdate_budget raw
  have rawWeight : raw.2.2.2.2.length = w := weightLength
  rw [rawWeight] at arithmetic
  have totalRaw : r * (size raw + 1) ≤ 312 * (n + 1) := by
    have cap := Nat.mul_le_mul_left r rawSize
    rw [show r * (12 * (width + 1)) = 12 * (r * width + r) by ring] at cap
    omega
  have mulTime : signedMagnitudeUpdateTime raw ≤ 39936 * (n + 1) * (h + 1) := by
    calc
      _ ≤ 32 * (size raw + 1) * (w + 1) := arithmetic.1
      _ ≤ 32 * (size raw + 1) * (4 * r * (h + 1)) := Nat.mul_le_mul_left _ shortWeight
      _ = 128 * (r * (size raw + 1)) * (h + 1) := by ring
      _ ≤ _ := by
        rw [show 39936 * (n + 1) = 128 * (312 * (n + 1)) by ring]
        exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ totalRaw)
  have mulSpace : signedMagnitudeUpdateSpace raw ≤ 16384 * (n + 1) := by
    have bound := Nat.mul_le_mul_left 32 rawSize
    exact arithmetic.2.trans (bound.trans (by omega))
  have kept : size args.2.2.1 ≤ size p := by
    change size p.2.1 ≤ size (p.1, (p.2.1, p.2.2))
    simp only [size_prod]
    omega
  change generatedLagrangeScanStepTime weightTime p ≤ _ ∧ _
  constructor
  · change size p + weightTime g + size full +
      (size args + (signedMagnitudeUpdateTime raw + size result)) ≤
        65536 * (n + 1) * (h + 1) + weightTime g
    have pad : 2656 * (n + 1) ≤ 2656 * (n + 1) * (h + 1) :=
      Nat.le_mul_of_pos_right _ (Nat.succ_pos h)
    rw [show 65536 * (n + 1) = (39936 * (n + 1)) + 25600 * (n + 1) by ring, Nat.add_mul]
    have spare : 2656 * (n + 1) * (h + 1) ≤ 25600 * (n + 1) * (h + 1) :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by decide))
    omega
  · change max (max (max (2 * size p) (weightSpace g + size p)) (2 * size full))
      (max (2 * size args) (max (signedMagnitudeUpdateSpace raw + size args.2.2.1)
        (2 * size result))) ≤ 65536 * (n + 1) + weightSpace g
    exact max_le (max_le (max_le (by omega) (by omega)) (by omega))
      (max_le (by omega) (max_le (by omega) (by omega)))

private theorem sampleInterpolationNodeWeightEnvelope_le (n : ℕ) (x y : Word)
    (j : Fin (sampleInterpolationDegree n + 1)) (coefficient : Tally)
    (coefficientBound : coefficient.length ≤ sampleInterpolationDegree n + 1)
    (accumulator : Bool × Word) :
    interpolationWeightEnvelope (generatedLagrangeScanGeneratorInput
      (sampleInterpolationNodeInput n x y (tally j.val) coefficient accumulator)) ≤
      64 * (sampleSplitCount n + 1) ^ 2 := by
  have unary (a : Tally) : a = tally a.length := by
    induction a with
    | nil => rfl
    | cons x a ih => cases x; exact congrArg (List.cons ()) ih
  change interpolationWeightEnvelope
    (((tally (sampleInterpolationHeight n), (tally (sampleInterpolationDegree n + 1), tally j.val)),
      tally (sampleInterpolationWeightWidth n)), coefficient) ≤ _
  conv_lhs => arg 1; arg 2; rw [unary coefficient]
  apply interpolationWeightEnvelope_le
  · exact Nat.clog_le_of_le_pow Nat.lt_two_pow_self.le
  · rw [sampleInterpolation_degree_add_one]
    exact Nat.sub_le ..
  · exact j.isLt.le
  · exact coefficientBound
  · exact le_rfl
  · exact (sharedSampleNodeCandidateCount_lt _ (sampleSplitCount_pos n)).le

/-- A single physical node consumer has width-uniform costs on the prepared
integer-product sample banks. The polynomial term depends on the split count. -/
theorem sampleInterpolationNode_bounded :
    ∃ (time space : GeneratedLagrangeScanStepInput → ℕ) (C d : ℕ),
      BoundedTask time space
        (fun p => .fork (send p.1) (send (p.2.1, p.2.2)))
        (fun p => send (p.2.1, generatedLagrangeScanUpdate p.2.1 p.1 p.2.2)) ∧
      ∀ (n : ℕ) (x y : Word) (j : Fin (sampleInterpolationDegree n + 1))
        (coefficient : Tally) (coefficientBound : coefficient.length ≤ sampleInterpolationDegree n + 1)
        (accumulator : Bool × Word), accumulator.2.length ≤ sampleInterpolationNumeratorWidth n →
        let p := sampleInterpolationNodeInput n x y (tally j.val) coefficient accumulator
        let compact := 1344 * (sampleSplitCount n + 1) ^ 2 +
          C * (256 * (sampleSplitCount n + 1) ^ 2) ^ d
        time p ≤ 65536 * (n + 1) * (sampleInterpolationHeight n + 1) + compact ∧
          space p ≤ 65536 * (n + 1) + compact := by
  obtain ⟨C, d, weight⟩ := generatedLagrangeWeight_polynomialBudget
  let work (g : GeneratedLagrangeWeightInput) :=
    20 * interpolationWeightEnvelope g + C * (4 * interpolationWeightEnvelope g) ^ d
  let room (g : GeneratedLagrangeWeightInput) := size g + work g
  refine ⟨_, _, C, d, generatedLagrangeNodeConsume_boundedWithBudget weight, ?_⟩
  intro n x y j coefficient coefficientBound accumulator accumulatorBound
  let p := sampleInterpolationNodeInput n x y (tally j.val) coefficient accumulator
  let g := generatedLagrangeScanGeneratorInput p
  let R := (sampleSplitCount n + 1) ^ 2
  let compact := 1344 * R + C * (256 * R) ^ d
  have bound : interpolationWeightEnvelope g ≤ 64 * R :=
    sampleInterpolationNodeWeightEnvelope_le n x y j coefficient coefficientBound accumulator
  have sizeBound : size g ≤ interpolationWeightEnvelope g := by
    unfold interpolationWeightEnvelope
    omega
  have workBound : work g ≤ 20 * (64 * R) + C * (256 * R) ^ d := by
    unfold work
    apply Nat.add_le_add (Nat.mul_le_mul_left _ bound)
    apply Nat.mul_le_mul_left _
    apply Nat.pow_le_pow_left _ d
    rw [show 256 * R = 4 * (64 * R) by ring]
    exact Nat.mul_le_mul_left 4 bound
  have roomBound : room g ≤ compact := by
    unfold room compact
    omega
  have timeBound : work g ≤ compact := (Nat.le_add_left _ _).trans roomBound
  have clock := sampleInterpolationNode_budget n x y j coefficient coefficientBound
    accumulator accumulatorBound work room
  exact ⟨clock.1.trans (Nat.add_le_add_left timeBound _),
    clock.2.trans (Nat.add_le_add_left roomBound _)⟩

#print axioms signedMagnitudeUpdate_linearWorkspace_bounded
#print axioms sampleInterpolationNumeratorPrefix_size
#print axioms sampleInterpolationNode_budget
#print axioms sampleInterpolationNode_bounded

end AdaptiveTape
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
