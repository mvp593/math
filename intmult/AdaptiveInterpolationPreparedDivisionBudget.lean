/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveInterpolationBankFoldBudget

namespace AdaptiveTape

open OAI.Computability.IntegerMultiplication.Code
open OAI.Computability.IntegerMultiplication.Bits
open OAI.Computability.NearSquareRoot.Space
open private selectedSampleStream_size sampleInterpolationHeader sampleInterpolationHeader_size
  sampleInterpolationWeightWidth_le sampleInterpolationQuotientWidth_le from AdaptiveInterpolationSampleHeader
open private sampleInterpolationLineup_budget sampleInterpolationBankFoldData_size
  from AdaptiveInterpolationBankFoldBudget
open private sampleInterpolation_degree_add_one from AdaptiveInterpolationSampleHandoff

private abbrev SamplePair := ℕ × Word × Word

private noncomputable def divisionSource (p : SamplePair) : RuntimeInterpolationBankCarryInput :=
  sampleInterpolationInput p.1 (selectedSampleStream p.1 p.2.1 p.2.2)

private theorem divisionSource_size (p : SamplePair) : size (divisionSource p) ≤ 256 * (p.1 + 1) := by
  have bank := selectedSampleStream_size p.1 p.2.1 p.2.2
  have head := sampleInterpolationHeader_size p.1
  have weight := sampleInterpolationWeightWidth_le p.1
  simp only [sampleInterpolationHeader, sampleInterpolationFactorialInput, size_prod,
    size_tally, tally_length] at head
  simp only [divisionSource, sampleInterpolationInput, sampleInterpolationFactorialInput, size_prod,
    size_tally, tally_length, size_word, short_length]
  omega

private theorem sweepData_size (p : SamplePair) :
    size (sampleInterpolationSweepData p) ≤ 600 * (p.1 + 1) := by
  let data := sampleInterpolationSweepData p
  let empty : SampleInterpolationBankFoldInput := ⟨(p.1, p.2.1, p.2.2, []), by simp⟩
  have body : size (sampleInterpolationBankFoldArgs empty).2 ≤ 512 * (p.1 + 1) :=
    sampleInterpolationBankFoldData_size empty
  have header : size data.2 ≤ size (sampleInterpolationBankFoldArgs empty).2 := by
    change size (((data.2.1.1, data.2.1.2), data.2.2)) ≤
      size ((((data.2.1.1, ([] : Tally)), data.2.1.2), data.2.2))
    simp only [size_prod]
    omega
  have table : size data.1 ≤ 40 * (p.1 + 1) := (sampleInterpolationLineup_budget p.1).2.1
  change size data ≤ _
  rw [size_prod]
  omega

private abbrev DivisionSide := RuntimeDivisionMetadata × Tally

private def divisionSide (p : RuntimeInterpolationBankCarryInput) : DivisionSide :=
  (p.1.2, p.2.2)

private def divisionCount (p : RuntimeInterpolationBankCarryInput) : Tally :=
  p.1.1.1.1.2

private theorem divisionSide_size (p : RuntimeInterpolationBankCarryInput) :
    size (divisionSide p) ≤ size p := by
  simp only [divisionSide, size_prod]
  omega

private def sweepSetup (p : List Tally × RuntimeInterpolationBankCarryInput) :
    (List Tally × RuntimeLagrangeOutputData) × DivisionSide :=
  ((p.1, (p.1, (runtimeInterpolationBankPrepared p.2).1)), divisionSide p.2)

private theorem sweepSetup_easy : Easy sweepSetup := by
  have width : Easy (fun p : List Tally × RuntimeInterpolationBankCarryInput => p.2.2.1) := by
    fun_prop
  have zero := easy_fill false width
  have acc : Easy (fun p : List Tally × RuntimeInterpolationBankCarryInput =>
      (p.2.2.1, (false, fill false p.2.2.1))) :=
    width.pair ((Easy.const false).pair zero)
  have base : Easy (fun p : List Tally × RuntimeInterpolationBankCarryInput => p.2.1.1) := by
    fun_prop
  have indices : Easy (fun p : List Tally × RuntimeInterpolationBankCarryInput => p.1) := Easy.fst
  have side : Easy (fun p : List Tally × RuntimeInterpolationBankCarryInput =>
      divisionSide p.2) := by
    unfold divisionSide
    fun_prop
  exact (indices.pair (indices.pair (base.pair acc))).pair side

private theorem sampleInterpolationSweepSetup_bounded :
    ∃ C d : ℕ,
      let overhead (p : SamplePair) := 2000 * (p.1 + 1) +
        C * (6 * (sampleSplitCount p.1 + 1)) ^ d
      BoundedTask overhead overhead
        (fun p => send (divisionSource p))
        (fun p => .fork (.fork (send (sampleInterpolationSweepData p).1)
          (send (sampleInterpolationSweepData p))) (send (divisionSide (divisionSource p)))) := by
  obtain ⟨_, ⟨d, C, cost⟩, execute⟩ := Iter.poly_line
  refine ⟨C, d, ?_⟩
  let front (p : RuntimeInterpolationBankCarryInput) := (divisionCount p, p)
  have frontEasy : Easy front := by unfold front divisionCount; fun_prop
  let start := (BoundedTask.of_time frontEasy).on divisionSource
  let range := BoundedTask.of_time (execute.mono cost)
  let enumerate := (range.on Prod.fst).left
    (fun p : Tally × RuntimeInterpolationBankCarryInput => send p.2)
  let prepare (p : SamplePair) := (Iter.lineup (divisionCount (divisionSource p)), divisionSource p)
  have lengthEq (p : SamplePair) : (prepare p).1 = (sampleInterpolationSweepData p).1 := rfl
  let package := (BoundedTask.of_time sweepSetup_easy).on prepare
  have run := (start.compose ((enumerate.on (front ∘ divisionSource)).conform
    (fun _ => rfl) (fun _ => rfl) (fun p => by simp [send_prod])
    (fun p => by simp [prepare, front, send_prod]))).compose package
  have task := run.conform (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
    (fun p => by simp [sweepSetup, prepare, send_prod]; rfl)
  apply task.mono
  all_goals
    intro p
    have src := divisionSource_size p
    have table : size (prepare p).1 ≤ 40 * (p.1 + 1) := by
      rw [lengthEq]
      exact (sampleInterpolationLineup_budget p.1).2.1
    have count : size (divisionCount (divisionSource p)) + 1 ≤ 6 * (sampleSplitCount p.1 + 1) := by
      change size (tally (sampleInterpolationDegree p.1 + 1)) + 1 ≤ _
      rw [size_tally, tally_length, sampleInterpolation_degree_add_one]
      omega
    have polyBound := Nat.mul_le_mul_left C (Nat.pow_le_pow_left count d)
    have packageSize : size (prepare p) ≤ 297 * (p.1 + 1) := by
      rw [size_prod]
      change size (prepare p).1 + size (divisionSource p) + 1 ≤ _
      omega
  · change (size (divisionSource p) +
      C * (size (divisionCount (divisionSource p)) + 1)^d) + size (prepare p) ≤ _
    omega
  · change max (max ((send (divisionSource p)).count + size (divisionSource p))
      (size (divisionCount (divisionSource p)) +
        C * (size (divisionCount (divisionSource p)) + 1)^d +
        (send (divisionSource p)).count)) ((send (prepare p)).count + size (prepare p)) ≤ _
    have split := sampleSplitCount_le p.1
    change max (max (size (divisionSource p) + size (divisionSource p))
      (size (divisionCount (divisionSource p)) +
        C * (size (divisionCount (divisionSource p)) + 1)^d +
        size (divisionSource p))) (size (prepare p) + size (prepare p)) ≤ _
    exact max_le (max_le (by omega) (by omega)) (by omega)

private noncomputable def sweepResult (p : SamplePair) : RuntimeLagrangeOutputData × List Word :=
  let data := sampleInterpolationSweepData p
  (data, data.1.map (runtimeLagrangeCoefficientWord data))

private theorem sweepData_count (p : SamplePair) :
    (sampleInterpolationSweepData p).1.length = sampleInterpolationDegree p.1 + 1 :=
  (sampleInterpolationLineup_budget p.1).1

private theorem sweepResult_size (p : SamplePair) : size (sweepResult p) ≤ 800 * (p.1 + 1) := by
  have data := sweepData_size p
  have count : (sampleInterpolationSweepData p).1.length ≤ 2 * sampleSplitCount p.1 := by
    rw [sweepData_count, sampleInterpolation_degree_add_one]
    exact Nat.sub_le ..
  have words := sampleInterpolationNumeratorPrefix_size p.1
    (selectedSampleStream p.1 p.2.1 p.2.2) (sampleInterpolationSweepData p).1 count
  change size (sweepResult p).2 ≤ 140 * (p.1 + 1) at words
  rw [size_prod]
  change size (sampleInterpolationSweepData p) + size (sweepResult p).2 + 1 ≤ _
  omega

private def divisionFinish (q : (RuntimeLagrangeOutputData × List Word) × DivisionSide) :
    CoefficientDivisionBankInput × Tally :=
  let out := runtimeNumeratorFinish (q.1, q.2.1)
  ((out.2.2, (out.2.1, q.2.2)), out.1.2)

private theorem divisionFinish_easy : Easy divisionFinish := by
  unfold divisionFinish runtimeNumeratorFinish interpolationSignedDecode
  fun_prop

/-- Produce the exact streaming-division input from the selected samples,
keeping the denominator and radix fields on tape throughout the sweep. -/
theorem sampleInterpolationPreparedDivision_bounded :
    ∃ C d A e : ℕ,
      let compact (n : ℕ) := 1344 * (sampleSplitCount n + 1) ^ 2 +
        C * (256 * (sampleSplitCount n + 1) ^ 2) ^ d
      let terms (n : ℕ) := sampleInterpolationDegree n + 1
      let tick (n : ℕ) := 100000 * (n + 1) * (sampleInterpolationHeight n + 1) + compact n
      let setup (n : ℕ) := A * (6 * (sampleSplitCount n + 1)) ^ e
      BoundedTask
        (fun p : ℕ × Word × Word => terms p.1 * (terms p.1 * tick p.1 +
          110000 * (p.1 + 1) + compact p.1) + 6000 * (p.1 + 1) + setup p.1 + 1)
        (fun p => 211000 * (p.1 + 1) + 2 * compact p.1 + setup p.1)
        (fun p => send (sampleInterpolationInput p.1 (selectedSampleStream p.1 p.2.1 p.2.2)))
        (fun p => send (runtimeInterpolationBankDivisionParameters (divisionSource p),
          runtimeInterpolationBankCarryRadix (divisionSource p))) := by
  obtain ⟨C, d, sweep⟩ := sampleInterpolationCoefficientSweep_bounded
  obtain ⟨A, e, setup⟩ := sampleInterpolationSweepSetup_bounded
  refine ⟨C, d, A, e, ?_⟩
  let side (p : SamplePair) := divisionSide (divisionSource p)
  let input (p : SamplePair) := (sweepResult p, side p)
  let scan := boundedTask_left sweep (fun p => send (side p))
  let finish := (BoundedTask.of_time divisionFinish_easy).on input
  let run := (setup.compose (scan.conform (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
    (fun p => by simp [input, sweepResult, send_prod]))).compose finish
  have task := run.conform (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
    (fun _ => rfl)
  apply task.mono
  · intro p
    have memory := sweepResult_size p
    have sideSize : size (side p) ≤ 256 * (p.1 + 1) :=
      (divisionSide_size (divisionSource p)).trans (divisionSource_size p)
    change _ + size (input p) ≤ _
    have sizeInput : size (input p) = size (sweepResult p) + size (side p) + 1 := size_prod _
    rw [sizeInput]
    dsimp only []
    omega
  · intro p
    have memory := sweepResult_size p
    have sideSize : size (side p) ≤ 256 * (p.1 + 1) :=
      (divisionSide_size (divisionSource p)).trans (divisionSource_size p)
    change max (max _ (_ + (send (side p)).count)) ((send (input p)).count + size (input p)) ≤ _
    have countSide : (send (side p)).count = size (side p) := rfl
    have countInput : (send (input p)).count = size (input p) := rfl
    have sizeInput : size (input p) = size (sweepResult p) + size (side p) + 1 := size_prod _
    rw [countSide, countInput, sizeInput]
    dsimp only []
    exact max_le (max_le (by omega) (by omega)) (by omega)

#print axioms sampleInterpolationPreparedDivision_bounded

private theorem decodedWords_size (words : List Word) :
    size (words.map interpolationSignedDecode) ≤ 2 * size words := by
  induction words with
  | nil => simp
  | cons w words ih =>
    have h : size (interpolationSignedDecode w) ≤ size w + 2 := by
      cases w with
      | nil => decide
      | cons sign mag =>
        have eq : interpolationSignedDecode (sign :: mag) = (sign, mag) :=
          interpolationSignedDecode_encode (sign, mag)
        have bit : size sign = 1 := by cases sign <;> rfl
        rw [eq, size_prod, bit, size_word, size_word, List.length_cons]
        change 1 + (2 * mag.length + 1) + 1 ≤ 2 * (mag.length + 1) + 1 + 2
        omega
    have one : 1 ≤ size w := by rw [size_word]; omega
    simp only [List.map_cons, size_cons]
    omega

private noncomputable def divisionParameters (p : SamplePair) : CoefficientDivisionBankInput :=
  runtimeInterpolationBankDivisionParameters (divisionSource p)

private theorem divisionParameters_eq (p : SamplePair) :
    divisionParameters p = ((sweepResult p).2.map interpolationSignedDecode,
      (short (sampleInterpolationWeightWidth p.1) (sampleInterpolationDegree p.1).factorial,
        tally (sampleInterpolationQuotientWidth p.1))) := rfl

private theorem divisionBank_budget (p : SamplePair) :
    (divisionParameters p).1.length + 1 ≤ 2 * (sampleSplitCount p.1 + 1) ∧
    (divisionParameters p).2.1.length + 1 ≤
      2 * (sampleSplitCount p.1 + 1) * (sampleInterpolationHeight p.1 + 1) ∧
    divisionBankRoom (divisionParameters p) ≤ 700 * (p.1 + 1) := by
  let n := p.1
  let r := sampleSplitCount n
  let h := sampleInterpolationHeight n
  let q := sampleInterpolationQuotientWidth n
  let W := interpolationOperandWidth (sampleLimbWidth n) r
  have rPos : 0 < r := sampleSplitCount_pos n
  have rFit : r ≤ n + 2 := by
    simpa only [r, Nat.add_comm] using sampleSplitCount_le n
  have count : (sampleInterpolationSweepData p).1.length = sampleInterpolationDegree n + 1 :=
    sweepData_count p
  have countBound : (sampleInterpolationDegree n + 1) + 1 ≤ 2 * r := by
    change (sampleInterpolationDegree n + 1) + 1 ≤ 2 * sampleSplitCount n
    rw [sampleInterpolation_degree_add_one]
    omega
  have numeratorSize : size (sweepResult p).2 ≤ 140 * (n + 1) :=
    sampleInterpolationNumeratorPrefix_size n (selectedSampleStream n p.2.1 p.2.2)
      (sampleInterpolationSweepData p).1 (by omega)
  have total : r * W ≤ 3 * n + 4 := sampleOperandWidth_mul_split_le n
  have logBound : Nat.clog 2 r ≤ h :=
    Nat.clog_mono_right 2 (by change r ≤ 2 * r; omega)
  have twiceLog : Nat.clog 2 r ≤ 2 * (r * h) :=
    logBound.trans (by
      have hrh := Nat.mul_le_mul_right h (show 1 ≤ r by omega)
      rw [Nat.one_mul] at hrh
      omega)
  have quotient : q ≤ 2 * W + 1 := by
    change 2 * sampleLimbWidth n + Nat.clog 2 r + 1 ≤ 2 * (sampleLimbWidth n + r * h) + 1
    omega
  have qTotal : r * (q + 1) ≤ 12 * (n + 1) := by
    calc
      _ ≤ r * (2 * W + 2) := Nat.mul_le_mul_left _ (by omega)
      _ = 2 * (r * W) + 2 * r := by ring
      _ ≤ _ := by omega
  have qSize : q ≤ 8 * (n + 1) := sampleInterpolationQuotientWidth_le n
  have wSize := sampleInterpolationWeightWidth_le n
  have weights : sampleInterpolationWeightWidth n + 1 ≤ 2 * (r + 1) * (h + 1) := by
    change (sampleInterpolationDegree n + 1) * (h + 1) + 1 + 1 ≤ 2 * (r + 1) * (h + 1)
    calc
      _ ≤ (2 * r) * (h + 1) + 2 :=
        Nat.add_le_add_right (Nat.mul_le_mul_right _ (show sampleInterpolationDegree n + 1 ≤
          2 * r by omega)) 2
      _ ≤ _ := by nlinarith
  have bankCount : (divisionParameters p).1.length = sampleInterpolationDegree n + 1 := by
    rw [divisionParameters_eq, List.length_map]
    change ((sampleInterpolationSweepData p).1.map
      (runtimeLagrangeCoefficientWord (sampleInterpolationSweepData p))).length = _
    rwa [List.length_map]
  have bankSize : size (divisionParameters p).1 ≤ 280 * (n + 1) := by
    rw [divisionParameters_eq]
    exact (decodedWords_size _).trans (by omega)
  have tailSize : size (divisionParameters p).2 ≤ 40 * (n + 1) := by
    rw [divisionParameters_eq]
    simp only [size_prod, size_word, short_length, size_tally, tally_length]
    change 2 * sampleInterpolationWeightWidth n + 1 + (2 * q + 1) + 1 ≤ _
    omega
  have divisorWidth : (divisionParameters p).2.1.length = sampleInterpolationWeightWidth n := by
    rw [divisionParameters_eq]
    exact short_length _ _
  have quotientWidth : (divisionParameters p).2.2.length = q := by
    rw [divisionParameters_eq]
    exact tally_length _
  refine ⟨?_, by rw [divisorWidth]; exact weights, ?_⟩
  · rw [bankCount]
    change (sampleInterpolationDegree n + 1) + 1 ≤ 2 * (r + 1)
    omega
  have outputSize : ((divisionParameters p).1.length + 1) *
      (2 * (divisionParameters p).2.2.length + 2) ≤ 48 * (n + 1) := by
    rw [bankCount, quotientWidth]
    calc
      _ ≤ (2 * r) * (2 * q + 2) := Nat.mul_le_mul_right _ countBound
      _ = 4 * (r * (q + 1)) := by ring
      _ ≤ _ := by omega
  unfold divisionBankRoom
  rw [size_prod]
  change size (divisionParameters p).1 + size (divisionParameters p).2 + 1 + _ + 8 ≤ _
  omega

/-- Divide the prepared numerator bank on tape and keep the radix field for
the carry pass. The serialized division bank and output prefix have linear
size in the original width. -/
theorem sampleInterpolationStreamingDivision_bounded :
    BoundedTask
      (fun p : ℕ × Word × Word => 716800 * (p.1 + 1) *
        (sampleSplitCount p.1 + 1) ^ 2 * (sampleInterpolationHeight p.1 + 1))
      (fun p => 180000 * (p.1 + 1))
      (fun p => send (divisionParameters p, runtimeInterpolationBankCarryRadix (divisionSource p)))
      (fun p => send (streamingCoefficientBank (divisionParameters p),
        runtimeInterpolationBankCarryRadix (divisionSource p))) := by
  let radix (p : SamplePair) := runtimeInterpolationBankCarryRadix (divisionSource p)
  have task := boundedTask_left (streamingCoefficientBank_bounded.on divisionParameters)
    (fun p => send (radix p))
  have form : BoundedTask
      (fun p => 256 * (((divisionParameters p).1.length + 1) *
        ((divisionParameters p).2.1.length + 1) * divisionBankRoom (divisionParameters p)))
      (fun p => 256 * divisionBankRoom (divisionParameters p) + size (radix p))
      (fun p => send (divisionParameters p, radix p))
      (fun p => send (streamingCoefficientBank (divisionParameters p), radix p)) :=
    task.conform (fun _ => rfl) (fun _ => rfl)
      (fun _ => by simp only [send_prod]) (fun _ => by simp only [send_prod])
  apply form.mono
  · intro p
    obtain ⟨count, denom, room⟩ := divisionBank_budget p
    calc
      _ ≤ 256 * ((2 * (sampleSplitCount p.1 + 1)) *
          (2 * (sampleSplitCount p.1 + 1) * (sampleInterpolationHeight p.1 + 1)) *
          (700 * (p.1 + 1))) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul (Nat.mul_le_mul count denom) room)
      _ = _ := by ring
  · intro p
    have room := (divisionBank_budget p).2.2
    have head := divisionSource_size p
    have radixPart : size (radix p) ≤ size (divisionSource p) := by
      have h : (radix p) = (divisionSource p).1.2.1.2 := rfl
      rw [h]
      simp only [size_prod]
      omega
    change 256 * divisionBankRoom (divisionParameters p) + size (radix p) ≤ _
    omega

#print axioms sampleInterpolationStreamingDivision_bounded

end AdaptiveTape
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
