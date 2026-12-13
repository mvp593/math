/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveInterpolationRadixCarry
import SampleTraversal

/-! Generated ordered Lagrange numerator rows. This module reuses the pinned
binary node enumeration and deletes one indexed node by two tape splits. -/

namespace AdaptiveTape

open OAI.Computability.IntegerMultiplication.Code
open OAI.Computability.IntegerMultiplication.Bits
open OAI.Computability.NearSquareRoot.Space

/-- Remove the node whose zero-based position is given by the unary index. -/
def interpolationDeleteNodeWord (p : List Word × Tally) : List Word :=
  (cutLists (p.2, p.1)).1 ++
    (cutLists ([()], (cutLists (p.2, p.1)).2)).2

private theorem interpolationDeleteNodeWord_easy :
    Easy interpolationDeleteNodeWord := by
  let reorder : Easy (fun p : List Word × Tally => (p.2, p.1)) := Easy.exchange
  have split : Easy (fun p : List Word × Tally => cutLists (p.2, p.1)) :=
    easy_cut reorder
  have prefixTask : Easy (fun p : List Word × Tally =>
      (cutLists (p.2, p.1)).1) := split.compose Easy.fst
  have remainder : Easy (fun p : List Word × Tally =>
      (cutLists (p.2, p.1)).2) := split.compose Easy.snd
  have tailInput : Easy (fun p : List Word × Tally =>
      ([()], (cutLists (p.2, p.1)).2)) := by
    exact (Easy.const ([()] : Tally)).pair remainder
  have tailSplit : Easy (fun p : List Word × Tally =>
      cutLists ([()], (cutLists (p.2, p.1)).2)) := easy_cut tailInput
  have tail : Easy (fun p : List Word × Tally =>
      (cutLists ([()], (cutLists (p.2, p.1)).2)).2) :=
    tailSplit.compose Easy.snd
  exact (prefixTask.pair tail).compose Easy.append

/-- Physical bounded deletion of a supplied ordered candidate table. The two
cut commands preserve the order and omit exactly the indexed node. -/
theorem interpolationDeleteNodeWord_bounded :
    ∃ time space, BoundedTask time space
      (fun p : List Word × Tally => send p)
      (fun p => send (interpolationDeleteNodeWord p)) := by
  exact ⟨_, _, BoundedTask.of_time interpolationDeleteNodeWord_easy⟩

private def interpolationGeneratedFactorInput (p : Tally × (Tally × Tally)) :=
  ((p.1, p.2.1), p.2.2)

/-- Generate the candidate node prefix with the pinned shared enumerator, park
the requested index, and delete that entry. The caller supplies the padded
height, table length, and index, with `index < tableLength ≤ 2^height`. -/
theorem interpolationGeneratedNumeratorFactors_bounded :
    ∃ time space, BoundedTask time space
      (fun p : Tally × (Tally × Tally) => send p)
      (fun p => send (interpolationDeleteNodeWord
        (sharedSampleNodeWordPrefix (p.1, p.2.1), p.2.2))) := by
  obtain ⟨delTime, delSpace, del⟩ := interpolationDeleteNodeWord_bounded
  have generate := BoundedTask.of_time sharedSampleNodeWordPrefix_computes
  let prep (p : Tally × (Tally × Tally)) := ((p.1, p.2.1), p.2.2)
  have prepEasy : Easy prep := by
    unfold prep
    fun_prop
  have prepTask0 := BoundedTask.of_time prepEasy
  have prepTask : BoundedTask (fun p => size p) (fun p => (send p).count + size p)
      (fun p : Tally × (Tally × Tally) => send p)
      (fun p => send (prep p)) := prepTask0
  let generateOn := generate.on (fun p : (Tally × Tally) × Tally => p.1)
  let parkFork := generateOn.left (fun p : (Tally × Tally) × Tally => send p.2)
  have parkIndex : BoundedTask
      (fun p : (Tally × Tally) × Tally =>
        12 * (p.1.1.length + 1) * 2 ^ p.1.1.length +
          size (scalingRunWords p.1.1.length, p.1.2))
      (fun p => (send p.1).count +
        12 * (p.1.1.length + 1) * 2 ^ p.1.1.length +
          size (scalingRunWords p.1.1.length, p.1.2) + (send p.2).count)
      (fun p => send p)
      (fun p => send (sharedSampleNodeWordPrefix p.1, p.2)) :=
    parkFork.conform (fun _ => rfl) (fun _ => by omega)
      (fun p => by simp [send_prod]) (fun p => by simp [send_prod])
  let deleteOn := del.on (fun p : List Word × Tally => p)
  have complete := (prepTask.compose (parkIndex.on prep)).compose
    (deleteOn.on (fun p : Tally × (Tally × Tally) =>
      (sharedSampleNodeWordPrefix (p.1, p.2.1), p.2.2)))
  exact ⟨_, _, complete.conform (fun _ => rfl) (fun _ => rfl)
    (fun _ => rfl) (fun p => by rfl)⟩

/-- Execute the generated deleted-node factor table through the signed
LongShortMul-backed coefficient recurrence. The output is the fixed-width
coefficient row for the product of the generated linear factors. -/
theorem interpolationGeneratedNumeratorRow_bounded
    (width : Tally) (initial : List Word) :
    ∃ time space, BoundedTask time space
      (fun p : Tally × (Tally × Tally) => send p)
      (fun p => send (width,
        interpolationFactorSequenceFold
          (interpolationDeleteNodeWord
            (sharedSampleNodeWordPrefix (p.1, p.2.1), p.2.2))
          width initial)) := by
  obtain ⟨genTime, genSpace, gen⟩ :=
    interpolationGeneratedNumeratorFactors_bounded
  obtain ⟨rowTime, rowSpace, row⟩ :=
    interpolationFactorSequence_bounded width initial
  have attachEasy : Easy (fun factors : List Word => (factors, width)) := by
    fun_prop
  have attach := BoundedTask.of_time attachEasy
  let factors (p : Tally × (Tally × Tally)) :=
    interpolationDeleteNodeWord
      (sharedSampleNodeWordPrefix (p.1, p.2.1), p.2.2)
  have generatedPair := gen.compose (attach.on factors)
  exact ⟨_, _, generatedPair.compose (row.on factors)⟩

/-- Fixed initial row for a runtime-width numerator product. A one-bit word
encodes one at every admissible width; the first factor pass resizes it into
the selected coefficient register. -/
def interpolationNumeratorInitialRow : List Word :=
  [interpolationSignedEncode (false, [true])]

def interpolationFactorDynamicSequenceFold (factors : List Word) (width : Tally) :
    List Word :=
  factors.foldl (fun row factor =>
    (interpolationFactorNodes row).map
      (fun node => interpolationFactorResult factor width node))
    interpolationNumeratorInitialRow

/-- One reusable command executes a numerator product at the radix width
stored on tape. The width remains parked in the outer accumulator state, so
the compiled command does not depend on a theorem parameter. -/
theorem interpolationFactorDynamicSequence_bounded :
    ∃ time space, BoundedTask time space
      (fun p : List Word × Tally => send p)
      (fun p => send (p.2,
        interpolationFactorDynamicSequenceFold p.1 p.2)) := by
  obtain ⟨rowTime, rowSpace, rowTask⟩ := interpolationFactorDynamicRow_bounded
  let update (width : Tally) (factor : Word) (row : List Word) :=
    (interpolationFactorNodes row).map
      (fun node => interpolationFactorResult factor width node)
  let initial := interpolationNumeratorInitialRow
  let updateOut (p : Word × (Tally × List Word)) :=
    (interpolationFactorNodes p.2.2).map
      (fun node => interpolationFactorResult p.1 p.2.1 node)
  let prepare (p : Word × (Tally × List Word)) := (p, p.2.1)
  have prepareEasy : Easy prepare := by
    unfold prepare
    fun_prop
  have prepare0 := BoundedTask.of_time prepareEasy
  have prepareTask : BoundedTask
      (fun p : Word × (Tally × List Word) => size p)
      (fun p => (send p).count + size p)
      (fun p => (send p.1).fork (send p.2))
      (fun p => (send p).fork (send p.2.1)) :=
    prepare0.conform (fun _ => rfl) (fun _ => rfl)
      (fun p => by simp [send_prod]) (fun p => by simp [prepare, send_prod])
  let rowPark := rowTask.left
    (fun p : Word × (Tally × List Word) => send p.2.1)
  let finish : Easy (fun p : List Word × Tally => (p.2, p.1)) := by
    fun_prop
  let finish0 := BoundedTask.of_time finish
  let finishOn := finish0.on (fun p : Word × (Tally × List Word) =>
    (updateOut p, p.2.1))
  have finishParked : BoundedTask
      (fun p : Word × (Tally × List Word) => size (updateOut p, p.2.1))
      (fun p => (send (updateOut p, p.2.1)).count + size (updateOut p, p.2.1))
      (fun p => (send (updateOut p)).fork (send p.2.1))
      (fun p => send (p.2.1, updateOut p)) :=
    finishOn.conform (fun _ => rfl) (fun _ => rfl)
      (fun p => by simp [send_prod]) (fun _ => rfl)
  let consumeTime (p : Word × (Tally × List Word)) :=
    size p + rowTime p + size (updateOut p, p.2.1)
  let consumeSpace (p : Word × (Tally × List Word)) :=
    max ((send p).count + size p)
      (max (rowSpace p + (send p.2.1).count)
        ((send (updateOut p, p.2.1)).count + size (updateOut p, p.2.1)))
  have consume : BoundedTask consumeTime consumeSpace
      (fun p : Word × (Tally × List Word) =>
        (send p.1).fork (send (p.2.1, p.2.2)))
      (fun p => send (p.2.1, update p.2.1 p.1 p.2.2)) := by
    have composed := (prepareTask.compose rowPark).compose finishParked
    exact composed.conform (fun _ => rfl) (fun _ => by simp [consumeSpace, max_assoc])
      (fun _ => rfl) (fun _ => rfl)
  obtain ⟨foldTime, foldSpace, fold⟩ :=
    sharedListAccumulatorFold_bounded consumeTime consumeSpace initial update consume
  exact ⟨_, _, fold.conform (fun _ => rfl) (fun _ => rfl)
    (fun _ => rfl) (fun _ => by rfl)⟩

/-- The pinned node prefix enumerates the binary spellings of consecutive
integers, with the requested table length. -/
theorem sharedSampleNodeWordPrefix_values (height count : ℕ)
    (hfit : count ≤ 2 ^ height) :
    (sharedSampleNodeWordPrefix (tally height, tally count)).map value =
      List.range count := by
  simp only [sharedSampleNodeWordPrefix, tally_length, scalingRunWords,
    List.map_take, List.map_map]
  rw [← List.map_take, List.take_range, Nat.min_eq_left hfit]
  calc
    List.map (fun n => value (phrase height n)) (List.range count) =
        List.map id (List.range count) := by
      apply List.map_congr_left
      intro n hn
      apply value_phrase
      exact (List.mem_range.mp hn).trans_le hfit
    _ = List.range count := List.map_id _

/-- Deleting a node commutes with decoding every word in the retained table. -/
theorem interpolationDeleteNodeWord_map_value (nodes : List Word) (index : Tally) :
    (interpolationDeleteNodeWord (nodes, index)).map value =
      (cutLists (index, nodes.map value)).1 ++
        (cutLists ([()], (cutLists (index, nodes.map value)).2)).2 := by
  simp [interpolationDeleteNodeWord, cutLists, List.map_append,
    List.map_take, List.map_drop]

/-- The generated deleted-node factor row has exactly the ordered integer
roots of the `j`th Lagrange numerator. -/
theorem interpolationGeneratedNumeratorFactors_values
    (degree index height : ℕ) (hindex : index ≤ degree)
    (hfit : degree + 1 ≤ 2 ^ height) :
    (interpolationDeleteNodeWord
      (sharedSampleNodeWordPrefix (tally height, tally (degree + 1)), tally index)).map value =
      interpolationNumeratorFactorValues degree index := by
  rw [interpolationDeleteNodeWord_map_value,
    sharedSampleNodeWordPrefix_values height (degree + 1) hfit]
  let rest := List.range (degree + 1)
  let pref := List.range index
  let tailFactors := (List.range (degree - index)).map (fun k => k + index + 1)
  have hrange : rest = pref ++ [index] ++ tailFactors := by
    dsimp [rest, pref, tailFactors]
    rw [show degree + 1 = (index + 1) + (degree - index) by omega,
      List.range_add]
    simp only [List.range_succ, List.map_append, List.map_map,
      Function.comp_def]
    simp [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]
  have htake : rest.take index = pref := by
    rw [hrange]
    simp [pref]
  have hdrop : rest.drop (index + 1) = tailFactors := by
    rw [hrange]
    simp [pref, tailFactors, List.drop_append, List.length_range]
  simp only [cutLists, tally_length, List.length_singleton, List.drop_drop]
  rw [htake, hdrop]
  rfl

/-- Register width sufficient for every coefficient of a factorial-scaled
Lagrange numerator. The `d` term pays for the binomial multiplier, and the
`d * clog₂(d+1)` term pays for the `d` linear factors. -/
def interpolationFactorialBasisWidth (degree : ℕ) : ℕ :=
  degree + degree * Nat.clog 2 (degree + 1) + 1

private theorem interpolationPowerCoefficientBound (degree : ℕ) :
    2 ^ degree * (degree + 1) ^ degree ≤
      2 ^ (degree + degree * Nat.clog 2 (degree + 1)) := by
  have hbase : degree + 1 ≤ 2 ^ Nat.clog 2 (degree + 1) :=
    Nat.le_pow_clog (by decide : 1 < 2) (degree + 1)
  have hpow := Nat.pow_le_pow_left hbase degree
  calc
    2 ^ degree * (degree + 1) ^ degree ≤
        2 ^ degree * 2 ^ (Nat.clog 2 (degree + 1) * degree) := by
          exact Nat.mul_le_mul_left _ (by simpa [Nat.pow_mul] using hpow)
    _ = 2 ^ (degree + degree * Nat.clog 2 (degree + 1)) := by
      rw [← Nat.pow_add]
      congr 1
      rw [Nat.mul_comm (Nat.clog 2 (degree + 1)) degree]

theorem interpolationFactorialBasisCoefficient_fits (degree : ℕ)
    (j : Fin (degree + 1)) (n : ℕ) :
    |(lagrangeFactorialBasis j).coeff n| <
      (2 : ℤ) ^ interpolationFactorialBasisWidth degree := by
  have hcoeff := coeff_lagrangeFactorialBasis_abs_le j n
  have hcoeff' : |(lagrangeFactorialBasis j).coeff n| ≤
      (2 : ℤ) ^ degree * ((degree + 1 : ℤ) ^ degree) := by
    simpa [add_comm] using hcoeff
  have hpower := interpolationPowerCoefficientBound degree
  have hstrict : 2 ^ (degree + degree * Nat.clog 2 (degree + 1)) <
      2 ^ (interpolationFactorialBasisWidth degree) := by
    rw [interpolationFactorialBasisWidth]
    rw [show degree + degree * Nat.clog 2 (degree + 1) + 1 =
      (degree + degree * Nat.clog 2 (degree + 1)) + 1 by omega]
    rw [Nat.pow_succ]
    simpa using Nat.mul_lt_mul_of_pos_left (by decide : 1 < 2)
      (by positivity : 0 < 2 ^ (degree + degree * Nat.clog 2 (degree + 1)))
  have hcast :
      (2 : ℤ) ^ degree * ((degree + 1 : ℤ) ^ degree) ≤
        (2 : ℤ) ^ (degree + degree * Nat.clog 2 (degree + 1)) := by
    have hcast' :
        (2 : ℤ) ^ degree * ((degree + 1 : ℤ) ^ degree) ≤
          (2 : ℤ) ^ (degree + degree * Nat.clog 2 (degree + 1)) := by
      exact_mod_cast hpower
    exact hcast'
  have hstrictZ : (2 : ℤ) ^ (degree + degree * Nat.clog 2 (degree + 1)) <
      (2 : ℤ) ^ interpolationFactorialBasisWidth degree := by
    exact_mod_cast hstrict
  exact lt_of_le_of_lt hcoeff' (lt_of_le_of_lt hcast hstrictZ)

/-- Register width for the unscaled deleted-index numerator row generated by
the factor recurrence. -/
def interpolationNumeratorCoefficientWidth (degree : ℕ) : ℕ :=
  degree * Nat.clog 2 (degree + 1) + 1

private theorem interpolationNumeratorPowerBound (degree : ℕ) :
    (degree + 1) ^ degree ≤
      2 ^ (degree * Nat.clog 2 (degree + 1)) := by
  have hbase : degree + 1 ≤ 2 ^ Nat.clog 2 (degree + 1) :=
    Nat.le_pow_clog (by decide : 1 < 2) (degree + 1)
  have hpow := Nat.pow_le_pow_left hbase degree
  calc
    (degree + 1) ^ degree ≤
        (2 ^ Nat.clog 2 (degree + 1)) ^ degree := hpow
    _ = 2 ^ (degree * Nat.clog 2 (degree + 1)) := by
      rw [← Nat.pow_mul, Nat.mul_comm]

theorem interpolationNumeratorCoefficient_fits (degree : ℕ)
    (j : Fin (degree + 1)) (n : ℕ) :
    |(lagrangeNumerator j).coeff n| <
      (2 : ℤ) ^ interpolationNumeratorCoefficientWidth degree := by
  have hcoeff := coeff_lagrangeNumerator_abs_le j n
  have hcoeff' : |(lagrangeNumerator j).coeff n| ≤
      ((degree + 1 : ℤ) ^ degree) := by
    simpa [add_comm] using hcoeff
  have hpow : (degree + 1 : ℤ) ^ degree ≤
      (2 : ℤ) ^ (degree * Nat.clog 2 (degree + 1)) := by
    exact_mod_cast interpolationNumeratorPowerBound degree
  have hstrict : (2 : ℤ) ^ (degree * Nat.clog 2 (degree + 1)) <
      (2 : ℤ) ^ interpolationNumeratorCoefficientWidth degree := by
    rw [interpolationNumeratorCoefficientWidth]
    rw [show degree * Nat.clog 2 (degree + 1) + 1 =
      Nat.succ (degree * Nat.clog 2 (degree + 1)) by omega, pow_succ]
    simpa using mul_lt_mul_of_pos_left (by norm_num : (1 : ℤ) < 2)
      (by positivity : 0 < (2 : ℤ) ^ (degree * Nat.clog 2 (degree + 1)))
  exact lt_of_le_of_lt hcoeff' (lt_of_le_of_lt hpow hstrict)

/-- Width for the signed sum of all `degree+1` common-denominator
Lagrange terms at one coefficient position. `sampleWidth` bounds each raw
sample value; the extra `clog₂(degree+1)+1` bits pay for summing all nodes. -/
def interpolationSignedLagrangeSumWidth (degree sampleWidth : ℕ) : ℕ :=
  sampleWidth + interpolationFactorialBasisWidth degree +
    Nat.clog 2 (degree + 1) + 1

theorem signedLagrangeAccumulationCoefficient_fits {degree : ℕ}
    (samples : Fin (degree + 1) → ℤ) (sampleWidth n : ℕ)
    (hsamples : ∀ j, |samples j| < (2 : ℤ) ^ sampleWidth) :
    |(signedLagrangeAccumulation samples).coeff n| <
      (2 : ℤ) ^ interpolationSignedLagrangeSumWidth degree sampleWidth := by
  let term (j : Fin (degree + 1)) :=
    samples j * (lagrangeFactorialBasis j).coeff n
  have hterm (j : Fin (degree + 1)) :
      |term j| < (2 : ℤ) ^
        (sampleWidth + interpolationFactorialBasisWidth degree) := by
    have hs := hsamples j
    have hc := interpolationFactorialBasisCoefficient_fits degree j n
    calc
      |term j| = |samples j| * |(lagrangeFactorialBasis j).coeff n| := by
        simp [term, abs_mul]
      _ < (2 : ℤ) ^ sampleWidth *
          (2 : ℤ) ^ interpolationFactorialBasisWidth degree := by
        calc
          |samples j| * |(lagrangeFactorialBasis j).coeff n| ≤
              |samples j| * (2 : ℤ) ^ interpolationFactorialBasisWidth degree :=
            mul_le_mul_of_nonneg_left hc.le (abs_nonneg _)
          _ < (2 : ℤ) ^ sampleWidth *
              (2 : ℤ) ^ interpolationFactorialBasisWidth degree :=
            mul_lt_mul_of_pos_right hs (by positivity)
      _ = (2 : ℤ) ^
          (sampleWidth + interpolationFactorialBasisWidth degree) := by
        rw [← pow_add]
  have htermSum :
      ∑ j : Fin (degree + 1), |term j| ≤
        ((degree + 1 : ℤ) *
          (2 : ℤ) ^ (sampleWidth + interpolationFactorialBasisWidth degree)) := by
    calc
      ∑ j : Fin (degree + 1), |term j| ≤
          ∑ _j : Fin (degree + 1),
            (2 : ℤ) ^ (sampleWidth + interpolationFactorialBasisWidth degree) := by
              apply Finset.sum_le_sum
              intro j hj
              exact le_of_lt (hterm j)
      _ = _ := by simp
  have hcount : degree + 1 ≤ 2 ^ Nat.clog 2 (degree + 1) :=
    Nat.le_pow_clog (by decide : 1 < 2) (degree + 1)
  have hsumPower :
      ((degree + 1 : ℤ) *
          (2 : ℤ) ^ (sampleWidth + interpolationFactorialBasisWidth degree)) ≤
        (2 : ℤ) ^
          (Nat.clog 2 (degree + 1) + sampleWidth +
            interpolationFactorialBasisWidth degree) := by
    have hcountZ : (degree + 1 : ℤ) ≤ (2 : ℤ) ^ Nat.clog 2 (degree + 1) := by
      exact_mod_cast hcount
    calc
      _ ≤ (2 : ℤ) ^ Nat.clog 2 (degree + 1) *
          (2 : ℤ) ^ (sampleWidth + interpolationFactorialBasisWidth degree) :=
            mul_le_mul_of_nonneg_right hcountZ (by positivity)
      _ = _ := by rw [← pow_add]; ring_nf
  have hstrict :
      (2 : ℤ) ^
          (Nat.clog 2 (degree + 1) + sampleWidth +
            interpolationFactorialBasisWidth degree) <
        (2 : ℤ) ^ interpolationSignedLagrangeSumWidth degree sampleWidth := by
    rw [interpolationSignedLagrangeSumWidth]
    have heq : sampleWidth + interpolationFactorialBasisWidth degree +
        Nat.clog 2 (degree + 1) + 1 =
          Nat.succ (Nat.clog 2 (degree + 1) + sampleWidth +
            interpolationFactorialBasisWidth degree) := by omega
    rw [heq, pow_succ]
    simpa using mul_lt_mul_of_pos_left (by norm_num : (1 : ℤ) < 2)
      (by positivity : 0 < (2 : ℤ) ^
        (Nat.clog 2 (degree + 1) + sampleWidth +
          interpolationFactorialBasisWidth degree))
  change |(∑ j : Fin (degree + 1),
    Polynomial.C (samples j) * lagrangeFactorialBasis j).coeff n| < _
  simp [signedLagrangeAccumulation, Polynomial.coeff_C_mul, term]
  calc
    |∑ j : Fin (degree + 1), term j| ≤
        ∑ j : Fin (degree + 1), |term j| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ _ := le_trans htermSum hsumPower
    _ < _ := hstrict

/-- Concrete accumulator width for the product-sample interpolation regime.
The first term is the padded raw sample width; the remaining terms pay for
one factorial-scaled basis coefficient and the sum over `2r-1` nodes. -/
def interpolationProductAccumulatorWidth (u r : ℕ) : ℕ :=
  interpolationSignedLagrangeSumWidth (2 * r - 2)
    (2 * interpolationOperandWidth u r)

/-- The actual ordered raw multiplication samples fit the signed coefficient
register used by the common-denominator accumulator. This supplies the
concrete numeric hypothesis for a later physical prefix-scan invariant. -/
theorem signedProductAccumulationCoefficient_fits
    (u r : ℕ) (hr : 0 < r) (xs ys : List ℕ)
    (lx : xs.length ≤ r) (ly : ys.length ≤ r)
    (hx : ∀ a ∈ xs, a < 2 ^ u) (hy : ∀ a ∈ ys, a < 2 ^ u) :
    ∀ n, |(signedLagrangeAccumulation
      (fun j : Fin (2 * r - 2 + 1) =>
        (value (interpolationSample u r j.val xs ys) : ℤ))).coeff n| <
      (2 : ℤ) ^ interpolationProductAccumulatorWidth u r := by
  intro n
  rw [interpolationProductAccumulatorWidth]
  apply signedLagrangeAccumulationCoefficient_fits
  intro j
  let sample := interpolationSample u r j.val xs ys
  have hnode : j.val < 2 * r := by
    have hj := j.isLt
    omega
  have hsize := (interpolationSample_spec lx ly hnode hx hy).1
  have hvalue : value sample < 2 ^ sample.length := value_lt sample
  have hcast : (value sample : ℤ) <
      (2 : ℤ) ^ (2 * interpolationOperandWidth u r) := by
    rw [hsize] at hvalue
    exact_mod_cast hvalue
  have hnonneg : 0 ≤ (value sample : ℤ) := Int.natCast_nonneg _
  simpa [sample, interpolationProductAccumulatorWidth,
    interpolationSignedLagrangeSumWidth, abs_of_nonneg hnonneg] using hcast

private lemma generatedCoeffBound_mul_factor (p : Polynomial ℤ) (a M : ℤ)
    (hM : 0 ≤ M) (h : ∀ n, |p.coeff n| ≤ M) :
    ∀ n, |(p * (Polynomial.X - Polynomial.C a)).coeff n| ≤
      (1 + |a|) * M := by
  intro n
  cases n with
  | zero =>
      have h0 := h 0
      have hn : (p * (Polynomial.X - Polynomial.C a)).coeff 0 =
          p.coeff 0 * (-a) := by simp
      rw [hn, abs_mul, abs_neg]
      calc
        |p.coeff 0| * |a| ≤ (M : ℤ) * |a| :=
          mul_le_mul_of_nonneg_right h0 (abs_nonneg a)
        _ ≤ (1 + |a|) * M := by
          nlinarith [abs_nonneg a, hM]
  | succ n =>
      rw [Polynomial.coeff_mul_X_sub_C]
      have h₁ := h n
      have h₂ := h (n + 1)
      have ha : 0 ≤ |a| := abs_nonneg a
      calc
        |p.coeff n - p.coeff (n + 1) * a|
            ≤ |p.coeff n| + |p.coeff (n + 1) * a| := abs_sub _ _
        _ = |p.coeff n| + |p.coeff (n + 1)| * |a| := by rw [abs_mul]
        _ ≤ (M : ℤ) + (M : ℤ) * |a| := by
          exact add_le_add h₁ (mul_le_mul_of_nonneg_right h₂ ha)
        _ = (1 + |a|) * M := by ring

/-- A product of a prefix of bounded linear factors has coefficients below
`(degree+1)^prefixLength`; this is the numeric envelope for each row prefix. -/
theorem interpolationLinearFactorProduct_coefficient_bound
    (degree : ℕ) (roots : List ℕ)
    (hroots : ∀ root ∈ roots, root ≤ degree) (n : ℕ) :
    |((roots.map (fun root : ℕ =>
        Polynomial.X - Polynomial.C (root : ℤ))).prod).coeff n| ≤
      ((1 + (degree : ℤ)) ^ roots.length) := by
  induction roots generalizing n with
  | nil =>
      by_cases hn : n = 0
      · subst n
        simp
      · simp [Polynomial.coeff_one, hn]
  | cons root roots ih =>
      have hroot : root ≤ degree := hroots root (by simp)
      have htail : ∀ r ∈ roots, r ≤ degree := by
        intro r hr
        exact hroots r (by simp [hr])
      have hprev : ∀ n, |((roots.map (fun r : ℕ =>
          Polynomial.X - Polynomial.C (r : ℤ))).prod).coeff n| ≤
            ((1 + (degree : ℤ)) ^ roots.length) := by
        intro k
        exact ih htail k
      rw [List.map_cons, List.prod_cons]
      let P : Polynomial ℤ :=
        (roots.map (fun r : ℕ => Polynomial.X - Polynomial.C (r : ℤ))).prod
      have hcomm : (Polynomial.X - Polynomial.C (root : ℤ)) * P =
          P * (Polynomial.X - Polynomial.C (root : ℤ)) := mul_comm _ _
      rw [hcomm]
      have hstep := generatedCoeffBound_mul_factor P (root : ℤ)
        ((1 + (degree : ℤ)) ^ roots.length) (by positivity) hprev n
      have hrootZ : (root : ℤ) ≤ (degree : ℤ) := by exact_mod_cast hroot
      have hfactor : 1 + |(root : ℤ)| ≤ 1 + (degree : ℤ) := by
        rw [abs_of_nonneg (Int.natCast_nonneg root)]
        omega
      have hbound : (1 + |(root : ℤ)|) *
          ((1 + (degree : ℤ)) ^ roots.length) ≤
            (1 + (degree : ℤ)) ^ (roots.length + 1) := by
        rw [pow_succ]
        nlinarith [pow_nonneg (show 0 ≤ (1 + (degree : ℤ)) by positivity)
          roots.length]
      exact hstep.trans hbound

private theorem interpolationNumeratorFactorValues_le_degree
    (degree index : ℕ) (hindex : index ≤ degree) :
    ∀ root ∈ interpolationNumeratorFactorValues degree index,
      root ≤ degree := by
  intro root hroot
  rcases List.mem_append.mp hroot with hleft | hright
  · exact Nat.le_of_lt ((List.mem_range.mp hleft).trans_le hindex)
  · rcases List.mem_map.mp hright with ⟨k, hk, heq⟩
    subst root
    have hk := List.mem_range.mp hk
    dsimp [interpolationNumeratorFactorValues] at hroot
    omega

/-- Every coefficient of every prefix product in the generated numerator
table fits a fixed `degree*clog₂(degree+1)+1` bit magnitude register. -/
theorem interpolationNumeratorPrefix_coeff_fits
    (degree index prefixCount n : ℕ) (hindex : index ≤ degree)
    (hprefix : prefixCount ≤ degree) :
    |(((interpolationNumeratorFactorValues degree index).take prefixCount).map
        (fun root : ℕ => Polynomial.X - Polynomial.C (root : ℤ))).prod.coeff n| <
      (2 : ℤ) ^ (degree * Nat.clog 2 (degree + 1) + 1) := by
  let roots := (interpolationNumeratorFactorValues degree index).take prefixCount
  have hroots : ∀ root ∈ roots, root ≤ degree := by
    intro root hroot
    exact interpolationNumeratorFactorValues_le_degree degree index hindex root
      (List.mem_of_mem_take hroot)
  have hcoeff := interpolationLinearFactorProduct_coefficient_bound
    degree roots hroots n
  have hlen : roots.length = prefixCount := by
    simp [roots, List.length_take, Nat.min_eq_left hprefix,
      interpolationNumeratorFactorValues_length degree index hindex]
  have hcount : degree + 1 ≤ 2 ^ Nat.clog 2 (degree + 1) :=
    Nat.le_pow_clog (by decide : 1 < 2) (degree + 1)
  have hpowNat : (degree + 1) ^ degree ≤
      2 ^ (degree * Nat.clog 2 (degree + 1)) := by
    have hp := Nat.pow_le_pow_left hcount degree
    calc
      (degree + 1) ^ degree ≤
          (2 ^ Nat.clog 2 (degree + 1)) ^ degree := hp
      _ = 2 ^ (degree * Nat.clog 2 (degree + 1)) := by
        rw [Nat.mul_comm degree (Nat.clog 2 (degree + 1)), ← Nat.pow_mul]
  have hpowInt : (1 + (degree : ℤ)) ^ degree ≤
      (2 : ℤ) ^ (degree * Nat.clog 2 (degree + 1)) := by
    have hcast : ((degree + 1 : ℕ) : ℤ) ^ degree ≤
        (2 : ℤ) ^ (degree * Nat.clog 2 (degree + 1)) := by exact_mod_cast hpowNat
    simpa [add_comm] using hcast
  have hmono : (1 + (degree : ℤ)) ^ roots.length ≤
      (1 + (degree : ℤ)) ^ degree := by
    rw [hlen]
    exact pow_le_pow_right₀ (by omega) hprefix
  have hcoef : |(((interpolationNumeratorFactorValues degree index).take prefixCount).map
      (fun root : ℕ => Polynomial.X - Polynomial.C (root : ℤ))).prod.coeff n| ≤
      (2 : ℤ) ^ (degree * Nat.clog 2 (degree + 1)) := by
    calc
      _ ≤ (1 + (degree : ℤ)) ^ roots.length := hcoeff
      _ ≤ (1 + (degree : ℤ)) ^ degree := hmono
      _ ≤ (2 : ℤ) ^ (degree * Nat.clog 2 (degree + 1)) := hpowInt
  rw [show degree * Nat.clog 2 (degree + 1) + 1 =
      Nat.succ (degree * Nat.clog 2 (degree + 1)) by omega, pow_succ]
  exact lt_of_le_of_lt hcoef (by
    have hp : (1 : ℤ) < 2 := by norm_num
    nlinarith [pow_pos (by norm_num : (0 : ℤ) < 2)
      (degree * Nat.clog 2 (degree + 1))])

/-- The same prefix coefficient envelope applies directly to the actual
generated-and-deleted word row, after decoding its retained node words. -/
theorem interpolationGeneratedNumeratorPrefix_coeff_fits
    (degree index height prefixCount n : ℕ) (hindex : index ≤ degree)
    (hfit : degree + 1 ≤ 2 ^ height) (hprefix : prefixCount ≤ degree) :
    |((((interpolationDeleteNodeWord
        (sharedSampleNodeWordPrefix (tally height, tally (degree + 1)),
          tally index)).take prefixCount).map value).map
        (fun root : ℕ => Polynomial.X - Polynomial.C (root : ℤ))).prod.coeff n| <
      (2 : ℤ) ^ (degree * Nat.clog 2 (degree + 1) + 1) := by
  have hvalues := interpolationGeneratedNumeratorFactors_values
    degree index height hindex hfit
  have hprefixValues :
      ((interpolationDeleteNodeWord
        (sharedSampleNodeWordPrefix (tally height, tally (degree + 1)),
          tally index)).take prefixCount).map value =
        (interpolationNumeratorFactorValues degree index).take prefixCount := by
    rw [List.map_take, hvalues]
  rw [hprefixValues]
  exact interpolationNumeratorPrefix_coeff_fits degree index prefixCount n
    hindex hprefix

private theorem interpolationDeleteNodeWord_mem
    (nodes : List Word) (index : Tally) {factor : Word}
    (hfactor : factor ∈ interpolationDeleteNodeWord (nodes, index)) :
    factor ∈ nodes := by
  simp only [interpolationDeleteNodeWord, cutLists, List.mem_append] at hfactor
  rcases hfactor with hprefix | htail
  · exact List.mem_of_mem_take hprefix
  · exact List.mem_of_mem_drop (List.mem_of_mem_drop htail)

/-- Generated factor words retain the uniform phrase width of their source
node table. This is the factor-side width premise for the physical row step. -/
theorem interpolationGeneratedFactor_width
    (height nodeCount index : ℕ) :
    ∀ factor ∈ interpolationDeleteNodeWord
      (sharedSampleNodeWordPrefix (tally height, tally nodeCount), tally index),
      factor.length = height := by
  intro factor hfactor
  have hnode := interpolationDeleteNodeWord_mem
    (sharedSampleNodeWordPrefix (tally height, tally nodeCount)) (tally index) hfactor
  have hprefix : factor ∈
      (scalingRunWords height).take nodeCount := by
    simpa [sharedSampleNodeWordPrefix] using hnode
  have hsource : factor ∈ scalingRunWords height := List.mem_of_mem_take hprefix
  rcases List.mem_map.mp hsource with ⟨j, hj, rfl⟩
  simp [scalingRunWords, phrase_length]

/-- The factor update is exact from a value bound alone. `LongShortMul`
returns the low `width` bits; if the mathematical product fits those bits,
padding lengths need not satisfy the stronger sum-of-lengths premise of its
convenience theorem. -/
theorem interpolationFactorResult_value_correct_of_value_bounds
    (factor : Word) (width : Tally) (node : Word × Word)
    (hacc : value (interpolationSignedDecode node.1).2 < 2 ^ width.length)
    (hprod : value factor * value (interpolationFactorTerm node).2 <
      2 ^ width.length)
    (hsum : value (interpolationSignedDecode node.1).2 +
      value factor * value (interpolationFactorTerm node).2 <
        2 ^ width.length) :
    signedMagnitudeValue (interpolationSignedDecode
      (interpolationFactorResult factor width node)) =
      signedMagnitudeValue (interpolationSignedDecode node.1) -
        (value factor : ℤ) * signedMagnitudeValue (interpolationSignedDecode node.2) := by
  let previous := interpolationSignedDecode node.1
  let current := interpolationSignedDecode node.2
  let term := interpolationFactorTerm node
  have htermEq : term = (!current.1, current.2) := by rfl
  have hmul := longShortWordMul_low (width, (factor, term.2))
  have hmulval : value (longShortWordMul (width, (factor, term.2))) =
      value factor * value term.2 := by
    rw [hmul.2, Nat.mod_eq_of_lt hprod]
  have hterm : value (longShortWordMul (width, (factor, term.2))) <
      2 ^ width.length := by rw [hmulval]; exact hprod
  have hsum' : value previous.2 +
      value (longShortWordMul (width, (factor, term.2))) < 2 ^ width.length := by
    rw [hmulval]
    exact hsum
  have hmerge := signedMagnitudeMerge_value_of_bounds width previous
    (term.1, longShortWordMul (width, (factor, term.2))) hacc hterm hsum'
  have htermSign : signedMagnitudeValue term = -signedMagnitudeValue current := by
    rw [htermEq]
    cases hsign : current.1 <;> simp [signedMagnitudeValue, hsign, current]
  have hmulSigned : signedMagnitudeValue
      (term.1, longShortWordMul (width, (factor, term.2))) =
      signedMagnitudeValue term * (value factor : ℤ) := by
    rw [htermEq] at hmulval
    rw [htermEq]
    cases hsign : current.1 <;>
      simp [signedMagnitudeValue, current, hmulval, hsign] <;> ring_nf
  unfold interpolationFactorResult
  rw [interpolationSignedDecode_encode, hmerge, hmulSigned]
  rw [htermSign]
  ring

/-- Map form of the exact per-coefficient row transition under numeric
fit bounds. This is the recurrence lemma used by a prefix-width invariant. -/
theorem interpolationFactorRow_value_map_of_value_bounds
    (factor : Word) (width : Tally) (row : List Word)
    (hacc : ∀ node ∈ interpolationFactorNodes row,
      value (interpolationSignedDecode node.1).2 < 2 ^ width.length)
    (hprod : ∀ node ∈ interpolationFactorNodes row,
      value factor * value (interpolationFactorTerm node).2 < 2 ^ width.length)
    (hsum : ∀ node ∈ interpolationFactorNodes row,
      value (interpolationSignedDecode node.1).2 +
        value factor * value (interpolationFactorTerm node).2 < 2 ^ width.length) :
    List.map (fun node => signedMagnitudeValue
        (interpolationSignedDecode (interpolationFactorResult factor width node)))
      (interpolationFactorNodes row) =
    List.map (fun node => signedMagnitudeValue (interpolationSignedDecode node.1) -
        (value factor : ℤ) * signedMagnitudeValue (interpolationSignedDecode node.2))
      (interpolationFactorNodes row) := by
  apply List.map_congr_left
  intro node hnode
  exact interpolationFactorResult_value_correct_of_value_bounds factor width node
    (hacc node hnode) (hprod node hnode) (hsum node hnode)

/-- Turn a coefficient-magnitude envelope and a factor-width envelope into all
three local no-overflow premises for one row update. The extra bit is the
carry bit for adding the old coefficient to the product. -/
theorem interpolationFactorRow_value_map_of_width_envelopes
    (factor : Word) (width : Tally) (row : List Word)
    (baseWidth factorWidth : ℕ)
    (hfactor : value factor < 2 ^ factorWidth)
    (hfactorWidth : 0 < factorWidth)
    (hwidth : baseWidth + factorWidth + 1 ≤ width.length)
    (hleft : ∀ node ∈ interpolationFactorNodes row,
      value (interpolationSignedDecode node.1).2 < 2 ^ baseWidth)
    (hright : ∀ node ∈ interpolationFactorNodes row,
      value (interpolationSignedDecode node.2).2 < 2 ^ baseWidth) :
    List.map (fun node => signedMagnitudeValue
        (interpolationSignedDecode (interpolationFactorResult factor width node)))
      (interpolationFactorNodes row) =
    List.map (fun node => signedMagnitudeValue (interpolationSignedDecode node.1) -
        (value factor : ℤ) * signedMagnitudeValue (interpolationSignedDecode node.2))
      (interpolationFactorNodes row) := by
  apply interpolationFactorRow_value_map_of_value_bounds
  · intro node hnode
    have h := hleft node hnode
    exact lt_of_lt_of_le h (Nat.pow_le_pow_right (by omega) (by omega))
  · intro node hnode
    have h := hright node hnode
    have hp : value factor * value (interpolationSignedDecode node.2).2 <
        2 ^ (factorWidth + baseWidth) := by
      calc
        _ < 2 ^ factorWidth * 2 ^ baseWidth :=
          Nat.mul_lt_mul_of_lt_of_lt hfactor h
        _ = 2 ^ (factorWidth + baseWidth) := by rw [← pow_add]
    exact lt_of_lt_of_le hp (Nat.pow_le_pow_right (by omega) (by omega))
  · intro node hnode
    have ha := hleft node hnode
    have hc := hright node hnode
    have hp : value factor * value (interpolationSignedDecode node.2).2 <
        2 ^ (factorWidth + baseWidth) := by
      calc
        _ < 2 ^ factorWidth * 2 ^ baseWidth :=
          Nat.mul_lt_mul_of_lt_of_lt hfactor hc
        _ = 2 ^ (factorWidth + baseWidth) := by rw [← pow_add]
    have hpbase : 2 ^ baseWidth ≤ 2 ^ (baseWidth + factorWidth) := by
      rw [pow_add]
      calc
        2 ^ baseWidth = 2 ^ baseWidth * 1 := by simp
        _ ≤ 2 ^ baseWidth * 2 ^ factorWidth := by
          exact Nat.mul_le_mul_left _ (by omega)
    have hsum : value (interpolationSignedDecode node.1).2 +
        value factor * value (interpolationSignedDecode node.2).2 <
        2 ^ (baseWidth + factorWidth + 1) := by
      calc
        _ < 2 ^ baseWidth + 2 ^ (baseWidth + factorWidth) :=
          Nat.add_lt_add ha (by simpa [Nat.add_comm] using hp)
        _ ≤ 2 ^ (baseWidth + factorWidth) +
            2 ^ (baseWidth + factorWidth) := by
              exact Nat.add_le_add_right hpbase _
        _ = 2 ^ (baseWidth + factorWidth + 1) := by
          rw [pow_succ]
          omega
    exact lt_of_lt_of_le hsum
      (Nat.pow_le_pow_right (by omega) (by omega))

/-- Signed coefficient values represented by a row of sign-magnitude words. -/
def interpolationFactorRowSignedValues (row : List Word) : List ℤ :=
  row.map (fun word => signedMagnitudeValue (interpolationSignedDecode word))

/-- Numeric recurrence induced by multiplying the represented polynomial by
`X-factor`: adjacent coefficients are paired with zero sentinels. -/
def interpolationFactorRowValueRecurrence (factor : ℕ) (row : List Word) : List ℤ :=
  List.zipWith (fun previous current => previous - (factor : ℤ) * current)
    (0 :: interpolationFactorRowSignedValues row)
    (interpolationFactorRowSignedValues row ++ [0])

def interpolationAddFirst (a : ℤ) : List ℤ → List ℤ
  | [] => [a]
  | b :: bs => (a + b) :: bs

noncomputable def interpolationPolynomialOfCoefficients : List ℤ → Polynomial ℤ
  | [] => 0
  | c :: cs => Polynomial.C c + Polynomial.X * interpolationPolynomialOfCoefficients cs

def interpolationIntegerValueRecurrence (factor : ℕ) (coefficients : List ℤ) :
    List ℤ :=
  List.zipWith (fun previous current => previous - (factor : ℤ) * current)
    (0 :: coefficients) (coefficients ++ [0])

private theorem interpolationPolynomial_addFirst (a : ℤ) (xs : List ℤ) :
    interpolationPolynomialOfCoefficients (interpolationAddFirst a xs) =
      Polynomial.C a + interpolationPolynomialOfCoefficients xs := by
  cases xs with
  | nil => simp [interpolationAddFirst, interpolationPolynomialOfCoefficients]
  | cons b bs =>
      simp [interpolationAddFirst, interpolationPolynomialOfCoefficients]
      ring

private theorem interpolationFactorRecurrence_tail (factor a : ℤ) (xs : List ℤ) :
    List.zipWith (fun previous current => previous - factor * current)
        (a :: xs) (xs ++ [0]) =
      interpolationAddFirst a
        (List.zipWith (fun previous current => previous - factor * current)
          (0 :: xs) (xs ++ [0])) := by
  cases xs with
  | nil => simp [interpolationAddFirst, List.zipWith]
  | cons b bs =>
      simp [interpolationAddFirst, List.zipWith]
      ring

/-- The adjacent-value recurrence is polynomial multiplication by its linear
factor, independently of any tape encoding. -/
theorem interpolationFactorRowRecurrence_polynomial (factor : ℕ)
    (coefficients : List ℤ) :
    interpolationPolynomialOfCoefficients
      (interpolationIntegerValueRecurrence factor coefficients) =
      interpolationPolynomialOfCoefficients coefficients *
        (Polynomial.X - Polynomial.C (factor : ℤ)) := by
  induction coefficients with
  | nil =>
      simp [interpolationIntegerValueRecurrence,
        interpolationPolynomialOfCoefficients, List.zipWith]
  | cons a rest ih =>
      have hrec : interpolationIntegerValueRecurrence factor (a :: rest) =
          (-(factor : ℤ) * a) ::
            interpolationAddFirst a (interpolationIntegerValueRecurrence factor rest) := by
        change List.zipWith (fun previous current =>
            previous - (factor : ℤ) * current) (0 :: a :: rest)
            (a :: rest ++ [0]) = _
        change (0 - (factor : ℤ) * a) ::
          List.zipWith (fun previous current =>
            previous - (factor : ℤ) * current) (a :: rest) (rest ++ [0]) = _
        rw [interpolationFactorRecurrence_tail]
        simp [interpolationIntegerValueRecurrence]
      rw [hrec]
      simp only [interpolationPolynomialOfCoefficients]
      rw [interpolationPolynomial_addFirst, ih]
      have hconst : Polynomial.C (-(factor : ℤ) * a) =
          -(Polynomial.C a * Polynomial.C (factor : ℤ)) := by
        calc
          Polynomial.C (-(factor : ℤ) * a) = Polynomial.C (-(a * (factor : ℤ))) := by
            congr 1 <;> ring
          _ = -Polynomial.C (a * (factor : ℤ)) := map_neg _ _
          _ = -(Polynomial.C a * Polynomial.C (factor : ℤ)) := by
            rw [Polynomial.C_mul]
      rw [hconst]
      ring

/-- Exact integer coefficient row obtained by the adjacent update after a
sequence of linear factors. This gives the signed numerator interpretation
of the generated physical row once each bounded row step is instantiated. -/
def interpolationIntegerFactorCoefficients (factors : List ℕ) : List ℤ :=
  factors.foldl (fun row factor =>
    interpolationIntegerValueRecurrence factor row) [1]

noncomputable def interpolationIntegerFactorPolynomial (factors : List ℕ) : Polynomial ℤ :=
  factors.foldl (fun p factor =>
    p * (Polynomial.X - Polynomial.C (factor : ℤ))) 1

theorem interpolationIntegerFactorCoefficients_polynomial
    (factors : List ℕ) :
    interpolationPolynomialOfCoefficients
      (interpolationIntegerFactorCoefficients factors) =
      interpolationIntegerFactorPolynomial factors := by
  have hgeneral (initial : List ℤ) :
      interpolationPolynomialOfCoefficients
          (factors.foldl (fun row factor =>
            interpolationIntegerValueRecurrence factor row) initial) =
        factors.foldl (fun p factor =>
          p * (Polynomial.X - Polynomial.C (factor : ℤ)))
          (interpolationPolynomialOfCoefficients initial) := by
    induction factors generalizing initial with
    | nil => simp
    | cons factor rest ih =>
        change interpolationPolynomialOfCoefficients
            (rest.foldl (fun row factor =>
              interpolationIntegerValueRecurrence factor row)
              (interpolationIntegerValueRecurrence factor initial)) =
          rest.foldl (fun p factor =>
            p * (Polynomial.X - Polynomial.C (factor : ℤ)))
            ((interpolationPolynomialOfCoefficients initial) *
              (Polynomial.X - Polynomial.C (factor : ℤ)))
        rw [ih (interpolationIntegerValueRecurrence factor initial)]
        rw [interpolationFactorRowRecurrence_polynomial]
  simpa [interpolationIntegerFactorCoefficients,
    interpolationIntegerFactorPolynomial,
    interpolationPolynomialOfCoefficients] using hgeneral [1]

private theorem map_zip_eq_zipWith {α β γ : Type*} (f : α × β → γ)
    (xs : List α) (ys : List β) :
    (List.zip xs ys).map f = List.zipWith (fun x y => f (x, y)) xs ys := by
  induction xs generalizing ys with
  | nil => cases ys <;> rfl
  | cons x xs ih =>
      cases ys with
      | nil => rfl
      | cons y ys => simp [ih]

private theorem map_zip_map {α β γ δ : Type*} (f : α → γ) (g : β → δ)
    (xs : List α) (ys : List β) :
    (List.zip xs ys).map (fun pair => (f pair.1, g pair.2)) =
      List.zip (xs.map f) (ys.map g) := by
  induction xs generalizing ys with
  | nil => cases ys <;> rfl
  | cons x xs ih =>
      cases ys with
      | nil => rfl
      | cons y ys => simp [ih]

/-- Under the explicit width envelope, the physical row update emits exactly
the coefficient recurrence of multiplication by the next linear factor. -/
theorem interpolationFactorRow_semantic_step
    (factor : Word) (width : Tally) (row : List Word)
    (baseWidth factorWidth : ℕ)
    (hfactor : value factor < 2 ^ factorWidth)
    (hfactorWidth : 0 < factorWidth)
    (hwidth : baseWidth + factorWidth + 1 ≤ width.length)
    (hleft : ∀ node ∈ interpolationFactorNodes row,
      value (interpolationSignedDecode node.1).2 < 2 ^ baseWidth)
    (hright : ∀ node ∈ interpolationFactorNodes row,
      value (interpolationSignedDecode node.2).2 < 2 ^ baseWidth) :
    interpolationFactorRowSignedValues
      ((interpolationFactorNodes row).map
        (interpolationFactorResult factor width)) =
      interpolationFactorRowValueRecurrence (value factor) row := by
  have hstep := interpolationFactorRow_value_map_of_width_envelopes factor width row
    baseWidth factorWidth hfactor hfactorWidth hwidth hleft hright
  have hnodes : (interpolationFactorNodes row).map
      (fun node =>
        (signedMagnitudeValue (interpolationSignedDecode node.1),
          signedMagnitudeValue (interpolationSignedDecode node.2))) =
      List.zip (0 :: interpolationFactorRowSignedValues row)
        (interpolationFactorRowSignedValues row ++ [0]) := by
    have hzero : signedMagnitudeValue
        (interpolationSignedDecode interpolationSignedZero) = 0 := by
      rw [interpolationSignedZero, interpolationSignedDecode_encode]
      simp [interpolationSignedEncode, signedMagnitudeValue]
    change (List.zip (interpolationSignedZero :: row)
        (row ++ [interpolationSignedZero])).map
      (fun node =>
        (signedMagnitudeValue (interpolationSignedDecode node.1),
          signedMagnitudeValue (interpolationSignedDecode node.2))) = _
    rw [map_zip_map (fun word =>
        signedMagnitudeValue (interpolationSignedDecode word))
      (fun word => signedMagnitudeValue (interpolationSignedDecode word))]
    simp [interpolationFactorRowSignedValues, hzero, List.map_append]
  calc
    interpolationFactorRowSignedValues
        ((interpolationFactorNodes row).map
          (interpolationFactorResult factor width)) =
        (interpolationFactorNodes row).map (fun node =>
          signedMagnitudeValue (interpolationSignedDecode (interpolationFactorResult factor width node))) := by
            simp [interpolationFactorRowSignedValues, List.map_map]
    _ = (interpolationFactorNodes row).map (fun node =>
          signedMagnitudeValue (interpolationSignedDecode node.1) -
            (value factor : ℤ) * signedMagnitudeValue (interpolationSignedDecode node.2)) := hstep
    _ = List.zipWith (fun previous current => previous -
          (value factor : ℤ) * current)
          (0 :: interpolationFactorRowSignedValues row)
          (interpolationFactorRowSignedValues row ++ [0]) := by
            calc
              _ = List.map (fun pair : ℤ × ℤ =>
                    pair.1 - (value factor : ℤ) * pair.2)
                    ((interpolationFactorNodes row).map (fun node =>
                      (signedMagnitudeValue (interpolationSignedDecode node.1),
                        signedMagnitudeValue (interpolationSignedDecode node.2)))) := by
                      simp [List.map_map]
              _ = _ := by
                rw [hnodes]
                exact map_zip_eq_zipWith
                  (fun pair : ℤ × ℤ => pair.1 - (value factor : ℤ) * pair.2)
                  (0 :: interpolationFactorRowSignedValues row)
                  (interpolationFactorRowSignedValues row ++ [0])
    _ = interpolationFactorRowValueRecurrence (value factor) row := rfl

set_option maxHeartbeats 1000000
/-- One width-polymorphic task generates the deleted-node factor list and
executes its signed coefficient recurrence. Both the factor table and width
are tape data, so the compiler command is shared across interpolation nodes
and all admissible register widths. -/
def interpolationGeneratedFactorTable (p : Tally × (Tally × Tally)) : List Word :=
  interpolationDeleteNodeWord
    (sharedSampleNodeWordPrefix (p.1, p.2.1), p.2.2)

theorem interpolationGeneratedNumeratorRow_dynamic_bounded :
    ∃ time space, BoundedTask time space
      (fun p : (Tally × (Tally × Tally)) × Tally => send p)
      (fun p => send (p.2,
        interpolationFactorDynamicSequenceFold
          (interpolationGeneratedFactorTable p.1)
          p.2)) := by
  obtain ⟨genTime, genSpace, gen⟩ :=
    interpolationGeneratedNumeratorFactors_bounded
  obtain ⟨seqTime, seqSpace, sequence⟩ :=
    interpolationFactorDynamicSequence_bounded
  let genPark := (gen.on (fun p : (Tally × (Tally × Tally)) × Tally => p.1)).left
    (fun p : (Tally × (Tally × Tally)) × Tally => send p.2)
  have generatedPair : BoundedTask
      (fun p : (Tally × (Tally × Tally)) × Tally => genTime p.1)
      (fun p => genSpace p.1 + (send p.2).count)
      (fun p => send p)
      (fun p => (send (interpolationGeneratedFactorTable p.1)).fork (send p.2)) :=
    genPark.conform (fun _ => rfl) (fun _ => rfl)
      (fun p => by simp [send_prod]) (fun _ => rfl)
  have sequenceFork : BoundedTask seqTime seqSpace
      (fun p : List Word × Tally => (send p.1).fork (send p.2))
      (fun p => send (p.2,
        interpolationFactorDynamicSequenceFold p.1 p.2)) :=
    sequence.conform (fun _ => rfl) (fun _ => rfl)
      (fun p => by simp [send_prod]) (fun _ => rfl)
  exact ⟨_, _, generatedPair.compose
    (sequenceFork.on fun p : (Tally × (Tally × Tally)) × Tally =>
      (interpolationGeneratedFactorTable p.1, p.2))⟩

/-- Select one coefficient from the runtime-width generated numerator row.
The node index, polynomial coefficient index, and register width are all tape
data, so this is one compiled command for every numerator coefficient. -/
theorem interpolationGeneratedNumeratorCoefficient_dynamic_bounded :
    ∃ time space, BoundedTask time space
      (fun p : ((Tally × (Tally × Tally)) × Tally) × Tally => send p)
      (fun p => send (Iter.pick (default : Word)
        (interpolationFactorDynamicSequenceFold
          (interpolationGeneratedFactorTable p.1.1) p.1.2,
          p.2))) := by
  obtain ⟨rowTime, rowSpace, row⟩ :=
    interpolationGeneratedNumeratorRow_dynamic_bounded
  let rowOn := row.on (fun p :
      ((Tally × (Tally × Tally)) × Tally) × Tally => p.1)
  let parked := rowOn.left (fun p :
      ((Tally × (Tally × Tally)) × Tally) × Tally => send p.2)
  have selectEasy : Easy (fun p : (Tally × List Word) × Tally =>
      Iter.pick (default : Word) (p.1.2, p.2)) := by
    have hpair : Easy (fun p : (Tally × List Word) × Tally =>
        (p.1.2, p.2)) := by fun_prop
    have hpick : Easy (fun p : List Word × Tally =>
        Iter.pick (default : Word) p) := Iter.facile (x := (default : Word))
    exact hpair.compose hpick
  let select := BoundedTask.of_time selectEasy
  have selector : BoundedTask
      (fun p : (Tally × List Word) × Tally => size p)
      (fun p => (send p).count + size p)
      (fun p => .fork (send p.1) (send p.2))
      (fun p => send (Iter.pick (default : Word) (p.1.2, p.2))) :=
    select.conform (fun _ => rfl) (fun _ => rfl)
      (fun p => by simp [send_prod]) (fun _ => rfl)
  let selectOn := selector.on (fun p :
      ((Tally × (Tally × Tally)) × Tally) × Tally =>
    ((p.1.2, interpolationFactorDynamicSequenceFold
      (interpolationGeneratedFactorTable p.1.1) p.1.2), p.2))
  let complete := parked.compose selectOn
  exact ⟨_, _, complete.conform (fun _ => rfl) (fun _ => rfl)
    (fun _ => by simp [send_prod]) (fun p => by rfl)⟩

/-- Runtime weighted candidate format. Sample indices address the one retained
bank; the working width is also input data, carried outside the accumulator. -/
abbrev RuntimeSignedIndexedTerm := Tally × (Bool × Word)
abbrev RuntimeSignedAccumulator := Bool × Word

def runtimeSignedIndexedWeightUpdate (bank : List Word)
    (width : Tally) (node : RuntimeSignedIndexedTerm)
    (acc : RuntimeSignedAccumulator) : RuntimeSignedAccumulator :=
  signedMagnitudeMerge width (acc, (node.2.1,
    longShortWordMul (width, Iter.pick (default : Word) (bank, node.1), node.2.2)))

def runtimeSignedIndexedWeightFold (nodes : List RuntimeSignedIndexedTerm)
    (bank : List Word) (width : Tally) : RuntimeSignedAccumulator :=
  nodes.foldl (fun acc node => runtimeSignedIndexedWeightUpdate bank width node acc)
    (false, [])

theorem runtimeSignedIndexedWeightUpdate_eq (bank : List Word) (width : Tally)
    (node : RuntimeSignedIndexedTerm) (acc : RuntimeSignedAccumulator) :
    runtimeSignedIndexedWeightUpdate bank width node acc =
      (signedBankWeightUpdate bank node (width, acc)).2 := rfl

private theorem runtimeSignedIndexedWeightFoldFrom_eq
    (nodes : List RuntimeSignedIndexedTerm) (bank : List Word) (width : Tally)
    (initial : RuntimeSignedAccumulator) :
    nodes.foldl (fun acc node => runtimeSignedIndexedWeightUpdate bank width node acc)
        initial =
      (nodes.foldl (fun state node => signedBankWeightUpdate bank node state)
        (width, initial)).2 := by
  induction nodes generalizing initial with
  | nil => rfl
  | cons node rest ih =>
      simp only [List.foldl_cons]
      rw [ih (runtimeSignedIndexedWeightUpdate bank width node initial)]
      rw [runtimeSignedIndexedWeightUpdate_eq]
      rfl

theorem runtimeSignedIndexedWeightFold_eq_signedBankWeightFold
    (nodes : List RuntimeSignedIndexedTerm) (bank : List Word) (width : Tally) :
    runtimeSignedIndexedWeightFold nodes bank width =
      (signedBankWeightFold nodes bank (width, (false, []))).2 := by
  exact runtimeSignedIndexedWeightFoldFrom_eq nodes bank width (false, [])

/-- A single bounded indexed weighted fold keeps the sample bank and register
width in its runtime state. Its accumulator starts at signed zero, so the
compiled update command is independent of both the selected width and node. -/
theorem runtimeSignedIndexedWeightFold_bounded :
    ∃ taskTime taskSpace, BoundedTask taskTime taskSpace
      (fun p : List RuntimeSignedIndexedTerm × (List Word × Tally) => send p)
      (fun p => send (p.2, runtimeSignedIndexedWeightFold p.1 p.2.1 p.2.2)) := by
  obtain ⟨updateTime, updateSpace, weighted⟩ :=
    signedMagnitudeWeightedUpdate_bounded
      (A := RuntimeSignedIndexedTerm) (D := List Word × Tally)
      (term := fun node : RuntimeSignedIndexedTerm => node.2) (by fun_prop)
  let prepare (p : RuntimeSignedIndexedTerm ×
      ((List Word × Tally) × RuntimeSignedAccumulator)) :=
    (Iter.pick (default : Word) (p.2.1.1, p.1.1),
      (p.1, (p.2.1,
        (p.2.1.2, p.2.2))))
  have prepareEasy : Easy prepare := by
    unfold prepare
    have pickEasy : Easy (fun p : List Word × Tally =>
        Iter.pick (default : Word) p) := Iter.facile (x := (default : Word))
    have selected : Easy (fun p : RuntimeSignedIndexedTerm ×
        ((List Word × Tally) × RuntimeSignedAccumulator) =>
        Iter.pick (default : Word) (p.2.1.1, p.1.1)) := by
      fun_prop
    fun_prop
  let prepareTask0 := BoundedTask.of_time prepareEasy
  have prepareTask : BoundedTask
      (fun p : RuntimeSignedIndexedTerm ×
        ((List Word × Tally) × RuntimeSignedAccumulator) => size p)
      (fun p => (send p).count + size p)
      (fun p => .fork (send p.1) (send p.2))
      (fun p => send (prepare p)) :=
    prepareTask0.conform (fun _ => rfl) (fun _ => rfl)
      (fun p => by simp [send_prod]) (fun _ => rfl)
  let finish : Easy (fun p : (List Word × Tally) ×
      (Tally × RuntimeSignedAccumulator) => (p.1, p.2.2)) := by
    fun_prop
  let finishTask := BoundedTask.of_time finish
  let consumed := prepareTask.compose (weighted.on prepare)
  let finishInput (p : RuntimeSignedIndexedTerm ×
      ((List Word × Tally) × RuntimeSignedAccumulator)) :=
    Prod.mk p.2.1 (Prod.mk p.2.1.2
      (runtimeSignedIndexedWeightUpdate p.2.1.1 p.2.1.2 p.1 p.2.2))
  let full := consumed.compose (finishTask.on finishInput)
  have full' : BoundedTask
      (fun p : RuntimeSignedIndexedTerm ×
        ((List Word × Tally) × RuntimeSignedAccumulator) =>
          size p + updateTime (prepare p) + size (finishInput p))
      (fun p => max (max ((send p).count + size p) (updateSpace (prepare p)))
        ((send (finishInput p)).count + size (finishInput p)))
      (fun p => (send p.1).fork (send (p.2.1, p.2.2)))
      (fun p => send (p.2.1,
        runtimeSignedIndexedWeightUpdate p.2.1.1 p.2.1.2 p.1 p.2.2)) :=
    full.conform (fun _ => rfl) (fun _ => rfl)
      (fun p => by simp [send_prod]) (fun _ => rfl)
  obtain ⟨foldTime, foldSpace, fold⟩ :=
    sharedListAccumulatorFold_bounded
      (fun p : RuntimeSignedIndexedTerm × ((List Word × Tally) × RuntimeSignedAccumulator) =>
        size p + updateTime (prepare p) + size (finishInput p))
      (fun p => max (max ((send p).count + size p) (updateSpace (prepare p)))
        ((send (finishInput p)).count + size (finishInput p)))
      (false, []) (fun d node acc =>
        runtimeSignedIndexedWeightUpdate d.1 d.2 node acc) full'
  exact ⟨foldTime, foldSpace, fold⟩

#print axioms AdaptiveTape.interpolationGeneratedNumeratorFactors_bounded
#print axioms AdaptiveTape.interpolationGeneratedNumeratorRow_dynamic_bounded
#print axioms AdaptiveTape.interpolationGeneratedNumeratorFactors_values
#print axioms AdaptiveTape.interpolationFactorialBasisCoefficient_fits
#print axioms AdaptiveTape.signedLagrangeAccumulationCoefficient_fits
#print axioms AdaptiveTape.interpolationGeneratedNumeratorCoefficient_dynamic_bounded
#print axioms AdaptiveTape.signedProductAccumulationCoefficient_fits
#print axioms AdaptiveTape.interpolationFactorResult_value_correct_of_value_bounds
#print axioms AdaptiveTape.interpolationFactorRow_value_map_of_width_envelopes
#print axioms AdaptiveTape.interpolationLinearFactorProduct_coefficient_bound
#print axioms AdaptiveTape.interpolationNumeratorPrefix_coeff_fits
#print axioms AdaptiveTape.interpolationGeneratedNumeratorPrefix_coeff_fits
#print axioms AdaptiveTape.interpolationGeneratedFactor_width
#print axioms AdaptiveTape.interpolationFactorRow_semantic_step
#print axioms AdaptiveTape.runtimeSignedIndexedWeightFold_bounded
#print axioms AdaptiveTape.runtimeSignedIndexedWeightFold_eq_signedBankWeightFold

end AdaptiveTape
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
