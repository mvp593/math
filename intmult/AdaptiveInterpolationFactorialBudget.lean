/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveInterpolationFactorial

namespace AdaptiveTape

open OAI.Computability.IntegerMultiplication.Code
open OAI.Computability.IntegerMultiplication.Bits
open OAI.Computability.NearSquareRoot.Space
open private factorialStep factorialNodes from AdaptiveInterpolationFactorial
open private interpolationDeleteNodeWord_easy from AdaptiveInterpolationGeneratedWeights
open private interpolationFoldAcc interpolationForestRangeSend from AdaptiveInterpolationFold
open private size_mem_le_bank from AdaptiveInterpolationBank

private def stepClock (p : Word × Tally × Word) : ℕ :=
  32 * (size p + 1) * (p.1.length + 1)

private def stepRoom (p : Word × Tally × Word) : ℕ := 32 * (size p + 1)

private theorem factorialStep_budget :
    BoundedTask stepClock stepRoom (fun p => send p)
      (fun p => send (p.2.1, factorialStep p.2.1 p.1 p.2.2)) := by
  let args (p : Word × Tally × Word) : LongShortInput := (p.2.1,p.2.2,p.1)
  let product (p : Word × Tally × Word) : Word := longShortWordMul (args p)
  have prepare : Easy (fun p : Word × Tally × Word => (args p,p.2.1)) := by
    unfold args
    fun_prop
  have multiply := boundedTask_left (longShortWordMul_bounded.on args) (fun p => send p.2.1)
  have finish : Easy (fun p : Word × Tally => (p.2,p.1)) := Easy.exchange
  have run := ((BoundedTask.of_time prepare).compose multiply).compose
    ((BoundedTask.of_time finish).on (fun p => (product p,p.2.1)))
  have argSize (p : Word × Tally × Word) : size (args p) = size p := by
    simp only [args, size_prod]
    omega
  have outSize (p : Word × Tally × Word) : size (product p,p.2.1) ≤ 2 * size p := by
    have h := (longShortWordMul_low (args p)).1
    change (product p).length = p.2.1.length at h
    rw [size_prod, size_word, h]
    simp only [size_prod, size_tally]
    omega
  refine run.mono ?_ ?_
  · intro p
    change size p + (8 * (size (args p) + 1) * (p.1.length + 1)) +
      size (product p,p.2.1) ≤ stepClock p
    have h := outSize p
    rw [argSize, stepClock, show 32 * (size p + 1) =
      8 * (size p + 1) + 24 * (size p + 1) by omega, Nat.add_mul]
    have more : 24 * (size p + 1) ≤ 24 * (size p + 1) * (p.1.length + 1) :=
      Nat.le_mul_of_pos_right _ (Nat.succ_pos p.1.length)
    omega
  · intro p
    change max (max (size p + size p) (8 * (size (args p) + 1) + size p.2.1))
      (size (product p,p.2.1) + size (product p,p.2.1)) ≤ stepRoom p
    rw [argSize, stepRoom]
    have h := outSize p
    have w : size p.2.1 ≤ size p := by simp only [size_prod]; omega
    exact max_le (max_le (by omega) (by omega)) (by omega)

private theorem factorialFold_length_le (width : Tally) (nodes : List Word) (acc : Word)
    (hacc : acc.length ≤ width.length + 1) :
    (nodes.foldl (fun z node => factorialStep width node z) acc).length ≤ width.length + 1 := by
  induction nodes generalizing acc with
  | nil => exact hacc
  | cons node rest ih =>
    apply ih
    change (longShortWordMul (width, acc, node)).length ≤ width.length + 1
    rw [(longShortWordMul_low (width,acc,node)).1]
    exact Nat.le_succ _

private def foldRoom (p : List Word × Tally) : ℕ := size p + 1

private def factorialFoldWord (p : List Word × Tally) : Word :=
  resize (p.2, interpolationFoldAcc p.1 p.2 [true] factorialStep)

private theorem factorialFold_budget :
    BoundedTask (fun p => (p.1.length + 1) * (foldRoom p)^2) foldRoom
      send (fun p => send (factorialFoldWord p)) := by
  let A := List Word × Tally
  let partialAcc (p : A) (j : ℕ) :=
    interpolationFoldAcc (p.1.take j) p.2 [true] factorialStep
  let frame (p : A) (j : ℕ) := (p.2, partialAcc p j)
  have consume : BoundedTask stepClock stepRoom
      (fun p => .fork (send p.1) (send (p.2.1,p.2.2)))
      (fun p => send (p.2.1, factorialStep p.2.1 p.1 p.2.2)) :=
    factorialStep_budget
  have frameSize (p : A) (j : ℕ) : size (frame p j) ≤ 3 * foldRoom p := by
    have hl : (partialAcc p j).length ≤ p.2.length + 1 :=
      factorialFold_length_le p.2 (p.1.take j) [true] (by simp)
    change size (p.2, partialAcc p j) ≤ _
    simp only [size_prod, foldRoom, size_tally, size_word]
    omega
  have nodeSize (p : A) (j : ℕ) (hj : j < p.1.length) :
      size (p.1[j]?.getD (default : Word)) ≤ foldRoom p := by
    rw [List.getElem?_eq_getElem hj, Option.getD_some]
    have h := size_mem_le_bank p.1 p.1[j] (List.getElem_mem hj)
    simp only [foldRoom, size_prod]
    omega
  have live (p : A) (j : ℕ) (hj : j < p.1.length) :
      size (p.1[j]?.getD (default : Word), frame p j) + 1 ≤ 6 * foldRoom p := by
    change size (p.1[j]?.getD (default : Word)) + size (frame p j) + 1 + 1 ≤ _
    have q := frameSize p j
    have h := nodeSize p j hj
    unfold foldRoom at *
    omega
  have lastSize (p : A) : size (p.2, interpolationFoldAcc p.1 p.2 [true] factorialStep) ≤
      3 * foldRoom p := by
    simpa only [frame, partialAcc, List.take_length] using frameSize p p.1.length
  have scan := sharedInterpolationFold_bounded stepClock stepRoom [true] factorialStep consume
    (fun p : A => 256 * foldRoom p)
    (fun p => by
      rw [interpolationForestRangeSend]
      change size p.1 ≤ _
      simp only [foldRoom, size_prod]
      omega)
    (fun p j _ => by
      change size (frame p j) ≤ _
      have h := frameSize p j
      omega)
    (fun p j hj => by
      change 32 * (size (p.1[j]?.getD (default : Word), frame p j) + 1) ≤ _
      have h := live p j hj
      omega)
  have prepare : Easy (fun p : A => (p.1,p.2,([true] : Word))) := by fun_prop
  have finish : Easy (fun p : Tally × Word => resize p) := easy_resize Easy.identity
  have run := ((BoundedTask.of_time prepare).compose scan).compose
    ((BoundedTask.of_time finish).on (fun p : A =>
      (p.2, interpolationFoldAcc p.1 p.2 [true] factorialStep)))
  refine run.bound 512 512 ?_ ?_
  · intro p
    let B := foldRoom p
    have hp : 0 < B := Nat.succ_pos _
    have linear : B ≤ B ^ 2 := by
      rw [pow_two]
      exact Nat.le_mul_of_pos_right B hp
    have stepBound (j : ℕ) (hj : j ∈ Finset.range p.1.length) :
        stepClock (p.1[j]?.getD default, frame p j) +
          size (p.1[j]?.getD (default : Word)) + 1 ≤ 256 * B ^ 2 := by
      let node := p.1[j]?.getD (default : Word)
      have hw : node.length + 1 ≤ B := by
        have h := nodeSize p j (Finset.mem_range.mp hj)
        change size node ≤ B at h
        rw [size_word] at h
        omega
      have hz := live p j (Finset.mem_range.mp hj)
      have hclock := Nat.mul_le_mul (Nat.mul_le_mul_left 32 hz) hw
      change stepClock (node, frame p j) ≤ 32 * (6 * B) * B at hclock
      rw [show 32 * (6 * B) * B = 192 * B ^ 2 by ring] at hclock
      have hn := nodeSize p j (Finset.mem_range.mp hj)
      change size node ≤ B at hn
      change stepClock (node, frame p j) + size node + 1 ≤ _
      omega
    have hsum := Finset.sum_le_sum stepBound
    simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_id] at hsum
    have final := lastSize p
    have input : size p ≤ B := Nat.le_succ _
    change size p + (((∑ j ∈ Finset.range p.1.length,
        (stepClock (p.1[j]?.getD default, frame p j) +
          size (p.1[j]?.getD (default : Word)) + 1)) + 1) +
      size (p.2, interpolationFoldAcc p.1 p.2 [true] factorialStep)) +
      size (p.2, interpolationFoldAcc p.1 p.2 [true] factorialStep) + 1 ≤
      512 * ((p.1.length + 1) * B ^ 2 + 1)
    change size (p.2, interpolationFoldAcc p.1 p.2 [true] factorialStep) ≤ 3 * B at final
    rw [show 512 * ((p.1.length + 1) * B ^ 2 + 1) =
      2 * (p.1.length * (256 * B ^ 2)) + 512 * B ^ 2 + 512 by ring]
    omega
  · intro p
    have final := lastSize p
    have input : size p ≤ foldRoom p := Nat.le_succ _
    let out := (p.2, interpolationFoldAcc p.1 p.2 [true] factorialStep)
    change max (max (size p + size p) (max (256 * foldRoom p) (size out + size out)))
      (size out + size out) + 1 ≤ _
    change size out ≤ _ at final
    simp only [← Nat.add_max_add_right]
    exact max_le (max_le (by omega) (max_le (by omega) (by omega))) (by omega)

private abbrev FactorialHeader := (Tally × Tally) × Tally

def interpolationFactorialRoom (p : FactorialHeader) : ℕ :=
  size p + ((p.1.1.length + 1) * 2 ^ p.1.1.length) + 1

def interpolationFactorialClock (p : FactorialHeader) : ℕ :=
  (p.1.2.length + 1) * (interpolationFactorialRoom p) ^ 2

/-- Include enumeration, deletion of the zero node, and all multiplication
passes in one bound depending only on the three header fields. -/
theorem interpolationFactorialWord_budget :
    BoundedTask interpolationFactorialClock interpolationFactorialRoom
      send (fun p => send (interpolationFactorialWord p)) := by
  let I := FactorialHeader
  let table (p : I) := sharedSampleNodeWordPrefix p.1
  let E (p : I) := interpolationFactorialRoom p
  let k (p : I) := (p.1.1.length + 1) * 2 ^ p.1.1.length
  let takePositive (q : List Word × Tally) := (interpolationDeleteNodeWord (q.1, []), q.2)
  have select : Easy (fun q : List Word × Tally => (q.1, ([] : Tally))) := by fun_prop
  have selectPositive : Easy takePositive :=
    (select.compose interpolationDeleteNodeWord_easy).pair Easy.snd
  have enumerate := boundedTask_left ((BoundedTask.of_time
    sharedSampleNodeWordPrefix_computes).on (fun p : I => p.1)) (fun p => send p.2)
  have removeZero := (BoundedTask.of_time selectPositive).on (fun p : I => (table p,p.2))
  have multiply := factorialFold_budget.on (fun p : I => (factorialNodes p,p.2))
  have run := (enumerate.compose removeZero).compose multiply
  have tableSize (p : I) : size (scalingRunWords p.1.1.length) = 2 * k p + 1 := by
    rw [scalingRunWords_size]
    unfold k
    ring
  have prefixSize (p : I) : size (table p) ≤ 2 * k p + 1 := by
    rw [← tableSize]
    change size ((scalingRunWords p.1.1.length).take p.1.2.length) ≤ _
    simpa only [List.map_id] using
      size_prefix_map_bank (scalingRunWords p.1.1.length) id p.1.2.length
  have isTail (p : I) : factorialNodes p = (table p).drop 1 := by
    simp [factorialNodes, table, interpolationDeleteNodeWord, cutLists]
  have tailSize (p : I) : size (factorialNodes p) ≤ size (table p) := by
    rw [isTail]
    cases table p <;> simp [size_cons]
    omega
  have tailLength (p : I) : (factorialNodes p).length ≤ p.1.2.length := by
    rw [isTail]
    simp only [table, sharedSampleNodeWordPrefix, List.length_drop, List.length_take]
    exact (Nat.sub_le ..).trans (Nat.min_le_left ..)
  have packedSize (p : I) : size (table p,p.2) ≤ 3 * E p := by
    have hs := prefixSize p
    simp only [E, interpolationFactorialRoom, size_prod]
    change _ ≤ 3 * (size p.1 + size p.2 + 1 + k p + 1)
    omega
  have foldSize (p : I) : foldRoom (factorialNodes p,p.2) ≤ 3 * E p := by
    have hs := (tailSize p).trans (prefixSize p)
    simp only [foldRoom, E, interpolationFactorialRoom, size_prod]
    change _ ≤ 3 * (size p.1 + size p.2 + 1 + k p + 1)
    omega
  have enumSize (p : I) : 12 * k p + size (scalingRunWords p.1.1.length,p.1.2) ≤ 16 * E p := by
    simp only [size_prod, tableSize, E, interpolationFactorialRoom]
    change _ ≤ 16 * (size p.1.1 + size p.1.2 + 1 + size p.2 + 1 + k p + 1)
    omega
  refine run.bound 64 64 ?_ ?_
  · intro p
    have he := enumSize p
    have hp := packedSize p
    have head : 0 < E p := Nat.succ_pos _
    have linear : E p ≤ E p ^ 2 := by
      rw [pow_two]
      exact Nat.le_mul_of_pos_right _ head
    have nested := Nat.mul_le_mul (Nat.succ_le_succ (tailLength p))
      (Nat.pow_le_pow_left (foldSize p) 2)
    change _ ≤ (p.1.2.length + 1) * (3 * E p) ^ 2 at nested
    rw [show (p.1.2.length + 1) * (3 * E p) ^ 2 = 9 * interpolationFactorialClock p by
      unfold interpolationFactorialClock E
      ring] at nested
    change ((factorialNodes p).length + 1) * (foldRoom (factorialNodes p,p.2)) ^ 2 ≤
      9 * interpolationFactorialClock p at nested
    have overhead : E p ^ 2 ≤ interpolationFactorialClock p :=
      Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
    rw [Nat.mul_assoc 12]
    change (12 * k p + size (scalingRunWords p.1.1.length,p.1.2)) + size (table p,p.2) +
      ((factorialNodes p).length + 1) * (foldRoom (factorialNodes p,p.2)) ^ 2 + 1 ≤
      64 * (interpolationFactorialClock p + 1)
    omega
  · intro p
    have he := enumSize p
    have hp := packedSize p
    have hf := foldSize p
    have hi : size p.1 + size p.2 ≤ E p := by
      simp only [E, interpolationFactorialRoom, size_prod]
      omega
    rw [Nat.mul_assoc 12]
    change max
      (max (size p.1 + (12 * k p + size (scalingRunWords p.1.1.length, p.1.2)) + size p.2)
        (size (table p,p.2) + size (table p,p.2))) (foldRoom (factorialNodes p,p.2)) + 1 ≤
      64 * (E p + 1)
    simp only [← Nat.add_max_add_right]
    exact max_le (max_le (by omega) (by omega)) (by omega)

/-- For the selected interpolation geometry the factorial work is
polynomial in the limb count, independently of the sample payload. -/
theorem interpolationFactorial_budget_of_geometry (r h count width : ℕ)
    (height : h ≤ 2 * r) (nodes : count ≤ 2 * r) (enumeration : 2 ^ h ≤ 4 * r)
    (register : width ≤ count * (h + 1) + 1) :
    let p := ((tally h, tally count), tally width)
    interpolationFactorialClock p ≤ 8192 * (r + 1) ^ 5 ∧
      interpolationFactorialRoom p ≤ 64 * (r + 1) ^ 2 := by
  intro p
  have widthBound : width ≤ (2 * r) * (2 * r + 1) + 1 :=
    register.trans (Nat.add_le_add_right (Nat.mul_le_mul nodes (Nat.add_le_add_right height 1)) 1)
  have enumBound : (h + 1) * 2 ^ h ≤ (2 * r + 1) * (4 * r) :=
    Nat.mul_le_mul (Nat.add_le_add_right height 1) enumeration
  have room : interpolationFactorialRoom p ≤ 64 * (r + 1) ^ 2 := by
    simp only [p, interpolationFactorialRoom, size_prod, size_tally, tally_length]
    nlinarith only [height, nodes, widthBound, enumBound]
  refine ⟨?_,room⟩
  have countBound : count + 1 ≤ 2 * (r + 1) := by omega
  calc
    interpolationFactorialClock p ≤ 2 * (r + 1) * (64 * (r + 1) ^ 2) ^ 2 :=
      Nat.mul_le_mul (show (tally count).length + 1 ≤ _ by simpa only [tally_length] using countBound)
        (Nat.pow_le_pow_left room 2)
    _ = 8192 * (r + 1) ^ 5 := by ring

#print axioms interpolationFactorialWord_budget
#print axioms interpolationFactorial_budget_of_geometry

end AdaptiveTape
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
