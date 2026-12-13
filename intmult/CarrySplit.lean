/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import Interpolation
import Mathlib.Data.Nat.Log
import OAI.Computability.IntegerMultiplication.Bits.Add
import OAI.Computability.IntegerMultiplication.Code.Slice
import OAI.Computability.IntegerMultiplication.Code.Loop

/-! A machine-friendly single coefficient carry step.

The coefficient and incoming carry are supplied as little-endian bit words.
Adding them and cutting after the base width returns the low word and the
remaining high word.  This is the actual binary operation needed by the abstract
`carryNormalize` scan, without computing natural-number division by `2^width`.
-/

namespace AdaptiveTape

open OAI.Computability.IntegerMultiplication
open OAI.Computability.IntegerMultiplication.Code
open OAI.Computability.IntegerMultiplication.Bits

/-- Split a binary sum at the base width: first output is the remainder word,
second output is the quotient word. -/
def binaryCarrySplit (p : Tally × Word × Word) : Word × Word :=
  cutLists (p.1, Bits.add (p.2.1, p.2.2))

/-- The binary split is realizable by a linear-cost structured tape task. Its
input includes the unary base width, so the cost of the split is charged rather
than hidden in a program parameter. -/
@[fun_prop] theorem easy_binaryCarrySplit : Easy binaryCarrySplit := by
  unfold binaryCarrySplit
  fun_prop

/-- A width-normalized carry step: retain exactly the low base-width bits and
return the untruncated high suffix as the next carry word. Unlike
`binaryCarrySplit`, this remains defined when the sum is shorter than the base
width, by zero-padding its low word. -/
def binaryCarryStep (p : Tally × Word × Word) : Word × Word :=
  let sum := Bits.add (p.2.1, p.2.2)
  (Bits.resize (p.1, sum), (cutLists (p.1, sum)).2)

/-- A carry step with a fixed-width outgoing carry. The raw high suffix is
padded/truncated to the input radix width; value preservation is established
under the usual coefficient/carry bounds below. -/
def binaryCarryStepFixed (p : Tally × Word × Word) : Word × Word :=
  let step := binaryCarryStep p
  (step.1, Bits.resize (p.1, step.2))

/-- The little-endian scan obtained by repeatedly applying the concrete
binary carry operation. The accumulator is represented as a list of words so
that the mathematical output order is explicit. -/
def binaryCarryScan (width : Tally) : List Word → Word → List Word × Word
  | [], carry => ([], carry)
  | coefficient :: rest, carry =>
      let step := binaryCarryStep (width, coefficient, carry)
      let tail := binaryCarryScan width rest step.2
      (step.1 :: tail.1, tail.2)

/-- The bounded-width implementation of the same radix scan. Unlike
`binaryCarryScan`, each intermediate carry is kept at exactly `width.length`
bits by `binaryCarryStepFixed`. -/
def binaryCarryScanFixed (width : Tally) : List Word → Word → List Word × Word
  | [], carry => ([], carry)
  | coefficient :: rest, carry =>
      let step := binaryCarryStepFixed (width, coefficient, carry)
      let tail := binaryCarryScanFixed width rest step.2
      (step.1 :: tail.1, tail.2)

@[fun_prop] theorem easy_binaryCarryStep : Easy binaryCarryStep := by
  have hin : Easy (fun p : Tally × Word × Word => (p.1, Bits.add (p.2.1, p.2.2))) := by
    fun_prop
  have hlow := Bits.easy_resize hin
  have hhigh : Easy (fun p : Tally × Word × Word =>
      (cutLists (p.1, Bits.add (p.2.1, p.2.2))).2) := by
    exact (easy_cut (g := fun p : Tally × Word × Word =>
      (p.1, Bits.add (p.2.1, p.2.2))) (by fun_prop)).sndCompose
  change Easy (fun p : Tally × Word × Word =>
    (Bits.resize (p.1, Bits.add (p.2.1, p.2.2)),
      (cutLists (p.1, Bits.add (p.2.1, p.2.2))).2))
  exact hlow.pair hhigh

@[fun_prop] theorem easy_binaryCarryStepFixed : Easy binaryCarryStepFixed := by
  unfold binaryCarryStepFixed
  fun_prop

/-- One iteration of the executable fold form of the fixed-width carry scan.
The output digits are accumulated in reverse order so that the current digit
is emitted at the front of the output bank. -/
def binaryCarryFoldStep (p : Word × ((Tally × Word) × List Word)) :
    (Tally × Word) × List Word :=
  let step := binaryCarryStepFixed (p.2.1.1, p.1, p.2.1.2)
  ((p.2.1.1, step.2), step.1 :: p.2.2)

/-- State-first form of one list-fold iteration. -/
def binaryCarryFoldNext
    (p : ((Tally × Word) × List Word) × Word) : (Tally × Word) × List Word :=
  binaryCarryFoldStep (p.2, p.1)

@[fun_prop] theorem easy_binaryCarryFoldStep : Easy binaryCarryFoldStep := by
  unfold binaryCarryFoldStep
  fun_prop

@[fun_prop] theorem easy_binaryCarryFoldNext : Easy binaryCarryFoldNext := by
  unfold binaryCarryFoldNext
  fun_prop

/-- A single list-fold implementation of the bounded carry scan, retaining the
radix width and carry in the state and reversing the accumulated digits once. -/
def binaryCarryScanFixedFold
    (p : List Word × (Tally × Word)) : List Word × Word :=
  let state := p.1.foldl (fun state coefficient =>
    binaryCarryFoldNext (state, coefficient)) ((p.2.1, p.2.2), [])
  (state.2.reverse, state.1.2)

private theorem resize_eq_sized (width : Tally) (word : Word) :
    Bits.resize (width, word) = Bits.sized width.length word := by
  simp [Bits.resize, Bits.sized, cutLists, fill]

private theorem resize_value_eq_of_lt (width : Tally) (word : Word)
    (hfit : value word < 2 ^ width.length) :
    value (Bits.resize (width, word)) = value word := by
  rw [resize_eq_sized, Bits.sized_low, Nat.mod_eq_of_lt hfit]

/-- The normalized machine step implements natural-number quotient and
remainder by the radix represented by its unary width. -/
theorem binaryCarryStep_value (width : Tally) (a c : Word) :
    value (Bits.add (a, c)) =
      value (binaryCarryStep (width, a, c)).1 +
        2 ^ width.length * value (binaryCarryStep (width, a, c)).2 := by
  let sum := Bits.add (a, c)
  let n := width.length
  have hresize : Bits.resize (width, sum) = Bits.sized n sum := by
    simpa [n] using resize_eq_sized width sum
  by_cases h : n ≤ sum.length
  · have htake : (sum.take n).length = n := by
      simp [List.length_take, Nat.min_eq_left h]
    have happend := Bits.value_append (sum.take n) (sum.drop n)
    rw [List.take_append_drop] at happend
    rw [htake] at happend
    have hlowBound : value (sum.take n) < 2 ^ n := by
      have hh := Bits.value_lt (sum.take n)
      simpa [htake] using hh
    have hmod : value sum % 2 ^ n = value (sum.take n) := by
      rw [happend, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlowBound]
    have hlow : value (Bits.resize (width, sum)) = value (sum.take n) := by
      rw [hresize, Bits.sized_low, hmod]
    change value sum = value (Bits.resize (width, sum)) +
      2 ^ n * value (sum.drop n)
    rw [happend, hlow]
  · have hlen : sum.length ≤ n := by omega
    have hhigh : sum.drop n = [] := List.drop_eq_nil_of_le hlen
    have hsumBound : value sum < 2 ^ n := by
      have hh := Bits.value_lt sum
      exact hh.trans_le (pow_le_pow_right' (M := ℕ) (by decide : 1 ≤ 2) hlen)
    have hmod : value sum % 2 ^ n = value sum := Nat.mod_eq_of_lt hsumBound
    have hlow : value (Bits.resize (width, sum)) = value sum := by
      rw [hresize, Bits.sized_low, hmod]
    change value sum = value (Bits.resize (width, sum)) +
      2 ^ n * value (sum.drop n)
    rw [hhigh, Bits.value_nil]
    simp [hlow]

/-- Correctness of the low/high split: the low `width` bits are the digit and
the remaining bits encode the next carry. -/
theorem binaryCarrySplit_value (width : Tally) (a c : Word)
    (hwidth : width.length ≤ (Bits.add (a, c)).length) :
    value a + value c =
      value (binaryCarrySplit (width, a, c)).1 +
        2 ^ width.length * value (binaryCarrySplit (width, a, c)).2 := by
  let sum := Bits.add (a, c)
  have hwidth' : width.length ≤ a.length + c.length + 1 := by
    simpa [sum] using hwidth
  have htake : (sum.take width.length).length = width.length := by
    simp [List.length_take, sum, hwidth']
  have hsplit := Bits.value_append (sum.take width.length) (sum.drop width.length)
  rw [List.take_append_drop, htake] at hsplit
  calc
    value a + value c = value sum := by
      dsimp [sum]
      exact (Bits.add_val a c).symm
    _ = value (binaryCarrySplit (width, a, c)).1 +
        2 ^ width.length * value (binaryCarrySplit (width, a, c)).2 := by
      simpa [binaryCarrySplit, cutLists, sum] using hsplit

/-- Whenever the allocated width is available in the sum word, the low
remainder has exactly that width. -/
theorem binaryCarrySplit_low_length (width : Tally) (a c : Word)
    (hwidth : width.length ≤ (Bits.add (a, c)).length) :
    (binaryCarrySplit (width, a, c)).1.length = width.length := by
  have hwidth' : width.length ≤ a.length + c.length + 1 := by simpa using hwidth
  simp [binaryCarrySplit, cutLists, List.length_take, hwidth']

/-- Consequently the low word is a valid radix-`2^width` digit. -/
theorem binaryCarrySplit_low_bound (width : Tally) (a c : Word)
    (hwidth : width.length ≤ (Bits.add (a, c)).length) :
    value (binaryCarrySplit (width, a, c)).1 < 2 ^ width.length := by
  rw [← binaryCarrySplit_low_length width a c hwidth]
  exact Bits.value_lt _

/-- If the allocated base word covers the whole sum, the outgoing carry word
is empty. This is the zero-overflow case used by exact-width multiplication. -/
theorem binaryCarrySplit_high_empty (width : Tally) (a c : Word)
    (hwidth : a.length + c.length + 1 ≤ width.length) :
    (binaryCarrySplit (width, a, c)).2 = [] := by
  apply List.drop_eq_nil_iff.mpr
  simpa [binaryCarrySplit, cutLists, Bits.add_length] using hwidth

/-- The normalized step always emits exactly one base-width digit. -/
theorem binaryCarryStep_low_length (width : Tally) (a c : Word) :
    (binaryCarryStep (width, a, c)).1.length = width.length := by
  simp only [binaryCarryStep, Bits.resize, cutLists, List.length_take,
    List.length_append, List.length_replicate, Code.fill_eq]
  exact Nat.min_eq_left (by omega)

/-- Cutting the sum cannot make the outgoing carry longer than the sum word.
This deliberately accounts for the concrete padded representation, not merely
its numeric value. -/
theorem binaryCarryStep_high_length_le (width : Tally) (a c : Word) :
    (binaryCarryStep (width, a, c)).2.length ≤ a.length + c.length + 1 := by
  simp only [binaryCarryStep, Bits.add_length, cutLists, List.length_drop]
  omega

/-- With an exact-width coefficient, the untrimmed high suffix grows by one
bit at every step, regardless of the numeric value of the words. -/
theorem binaryCarryStep_high_length_eq_succ (width : Tally) (a c : Word)
    (ha : a.length = width.length) :
    (binaryCarryStep (width, a, c)).2.length = c.length + 1 := by
  simp only [binaryCarryStep, Bits.add_length, cutLists, List.length_drop]
  omega

/-- The emitted word is strictly smaller than the represented radix. -/
theorem binaryCarryStep_low_bound (width : Tally) (a c : Word) :
    value (binaryCarryStep (width, a, c)).1 < 2 ^ width.length := by
  rw [← binaryCarryStep_low_length]
  exact Bits.value_lt _

/-- The concrete word scan preserves the value of the coefficient stream,
with the final carry placed at the first unprocessed radix position. -/
theorem binaryCarryScan_value (width : Tally) :
    ∀ (coefficients : List Word) (carry : Word),
      littleEndianValue (2 ^ width.length) (coefficients.map value) + value carry =
        littleEndianValue (2 ^ width.length)
          ((binaryCarryScan width coefficients carry).1.map value) +
          value (binaryCarryScan width coefficients carry).2 *
            (2 ^ width.length) ^ coefficients.length := by
  intro coefficients
  induction coefficients with
  | nil => intro carry; simp [binaryCarryScan, littleEndianValue]
  | cons coefficient rest ih =>
      intro carry
      let step := binaryCarryStep (width, coefficient, carry)
      let tail := binaryCarryScan width rest step.2
      have hstep := binaryCarryStep_value width coefficient carry
      have hstep' : value coefficient + value carry = value step.1 +
          (2 ^ width.length) * value step.2 := by
        rw [← Bits.add_val]
        exact hstep
      have htail := ih step.2
      change value coefficient + (2 ^ width.length) *
          littleEndianValue (2 ^ width.length) (rest.map value) + value carry =
        value step.1 + (2 ^ width.length) *
          littleEndianValue (2 ^ width.length) (tail.1.map value) +
          value tail.2 * (2 ^ width.length) ^ (rest.length + 1)
      calc
        _ = (value coefficient + value carry) + (2 ^ width.length) *
            littleEndianValue (2 ^ width.length) (rest.map value) := by omega
        _ = value step.1 + (2 ^ width.length) *
            (value step.2 + littleEndianValue (2 ^ width.length) (rest.map value)) := by
              rw [hstep']
              ring
        _ = value step.1 + (2 ^ width.length) *
            (littleEndianValue (2 ^ width.length) (tail.1.map value) +
              value tail.2 * (2 ^ width.length) ^ rest.length) := by
                rw [Nat.add_comm (value step.2)
                  (littleEndianValue (2 ^ width.length) (rest.map value)), htail]
        _ = value step.1 + (2 ^ width.length) *
              littleEndianValue (2 ^ width.length) (tail.1.map value) +
              value tail.2 * (2 ^ width.length) ^ (rest.length + 1) := by
                rw [pow_succ]
                ring

/-- The two words returned by a concrete carry step are the ordinary
remainder and quotient of the summed coefficient by the radix. -/
theorem binaryCarryStep_mod_div (width : Tally) (a c : Word) :
    value (binaryCarryStep (width, a, c)).1 =
        (value a + value c) % (2 ^ width.length) ∧
      value (binaryCarryStep (width, a, c)).2 =
        (value a + value c) / (2 ^ width.length) := by
  have hdecomp := binaryCarryStep_value width a c
  have hsum : value a + value c =
      value (binaryCarryStep (width, a, c)).1 +
        2 ^ width.length * value (binaryCarryStep (width, a, c)).2 := by
    rw [← Bits.add_val]
    exact hdecomp
  have hlow := binaryCarryStep_low_bound width a c
  constructor
  · rw [hsum, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlow]
  · rw [hsum, Nat.add_mul_div_left, Nat.div_eq_of_lt hlow, Nat.zero_add]
    positivity

/-- Under the ordinary digit/carry word bounds, resizing the outgoing suffix
to one radix-width preserves its value and prevents representation growth. -/
theorem binaryCarryStepFixed_high_value_eq (width : Tally) (a c : Word)
    (ha : a.length ≤ width.length) (hc : c.length ≤ width.length) :
    value (binaryCarryStepFixed (width, a, c)).2 =
      value (binaryCarryStep (width, a, c)).2 := by
  have haVal : value a < 2 ^ width.length :=
    (Bits.value_lt a).trans_le
      (pow_le_pow_right' (M := ℕ) (by decide : 1 ≤ 2) ha)
  have hcVal : value c < 2 ^ width.length :=
    (Bits.value_lt c).trans_le
      (pow_le_pow_right' (M := ℕ) (by decide : 1 ≤ 2) hc)
  have hsum : value a + value c < 2 ^ (width.length + 1) := by
    rw [pow_succ]
    omega
  have hcarry : value (binaryCarryStep (width, a, c)).2 < 2 ^ width.length := by
    rw [(binaryCarryStep_mod_div width a c).2]
    by_cases hw : width.length = 0
    · have hzeroA : value a = 0 := by
        cases a with
        | nil => rfl
        | cons bit tail => simp [hw] at ha
      have hzeroC : value c = 0 := by
        cases c with
        | nil => rfl
        | cons bit tail => simp [hw] at hc
      simp [hw, hzeroA, hzeroC]
    · have hwpos : 0 < width.length := by omega
      have hexp : width.length + 1 ≤ width.length + width.length := by omega
      have hpows := Nat.pow_le_pow_right (by decide : 0 < 2) hexp
      have hpow : 2 ^ (width.length + 1) ≤ 2 ^ width.length * 2 ^ width.length := by
        rw [← pow_add]
        exact hpows
      apply (Nat.div_lt_iff_lt_mul (by positivity)).2
      exact hsum.trans_le hpow
  change value (Bits.resize (width, (binaryCarryStep (width, a, c)).2)) = _
  exact resize_value_eq_of_lt width _ hcarry

/-- The fixed-width carry step still decomposes the sum exactly when both
operands fit in the radix width. -/
theorem binaryCarryStepFixed_value (width : Tally) (a c : Word)
    (ha : a.length ≤ width.length) (hc : c.length ≤ width.length) :
    value a + value c =
      value (binaryCarryStepFixed (width, a, c)).1 +
        2 ^ width.length * value (binaryCarryStepFixed (width, a, c)).2 := by
  change value a + value c =
    value (binaryCarryStep (width, a, c)).1 +
      2 ^ width.length * value (Bits.resize (width, (binaryCarryStep (width, a, c)).2))
  have heq := binaryCarryStepFixed_high_value_eq width a c ha hc
  change value (Bits.resize (width, (binaryCarryStep (width, a, c)).2)) =
    value (binaryCarryStep (width, a, c)).2 at heq
  rw [heq, ← Bits.add_val]
  exact binaryCarryStep_value width a c

/-- The outgoing carry in the fixed variant always has exactly the radix
width; unlike `binaryCarryStep`, its representation cannot grow with time. -/
theorem binaryCarryStepFixed_high_length (width : Tally) (a c : Word) :
    (binaryCarryStepFixed (width, a, c)).2.length = width.length := by
  change (Bits.resize (width, (binaryCarryStep (width, a, c)).2)).length = _
  rw [resize_eq_sized, Bits.sized_length]

/-- Quotient/remainder semantics for the bounded-width step. -/
theorem binaryCarryStepFixed_mod_div (width : Tally) (a c : Word)
    (ha : a.length ≤ width.length) (hc : c.length ≤ width.length) :
    value (binaryCarryStepFixed (width, a, c)).1 =
        (value a + value c) % (2 ^ width.length) ∧
      value (binaryCarryStepFixed (width, a, c)).2 =
        (value a + value c) / (2 ^ width.length) := by
  have h := binaryCarryStep_mod_div width a c
  constructor
  · simpa [binaryCarryStepFixed] using h.1
  · rw [binaryCarryStepFixed_high_value_eq width a c ha hc]
    exact h.2

/-- At every coefficient position, the word-level scan agrees exactly with the
abstract natural-number quotient/remainder normalization already proved in
`Interpolation.lean`. -/
theorem binaryCarryScan_agrees (width : Tally) :
    ∀ (coefficients : List Word) (carry : Word),
      carryNormalize (2 ^ width.length) (coefficients.map value) (value carry) =
        ((binaryCarryScan width coefficients carry).1.map value,
          value (binaryCarryScan width coefficients carry).2) := by
  intro coefficients
  induction coefficients with
  | nil => intro carry; simp [binaryCarryScan, carryNormalize]
  | cons coefficient rest ih =>
      intro carry
      let step := binaryCarryStep (width, coefficient, carry)
      let tail := binaryCarryScan width rest step.2
      have hstep := binaryCarryStep_mod_div width coefficient carry
      have htail := ih step.2
      simp only [binaryCarryScan, carryNormalize, List.map_cons]
      rw [hstep.1, ← hstep.2, htail]

/-- The fixed-width word scan agrees with abstract quotient/remainder
normalization provided every input coefficient and the initial carry fit the
chosen radix. The implementation's outgoing carry then always fits as well. -/
theorem binaryCarryScanFixed_agrees (width : Tally) :
    ∀ (coefficients : List Word) (carry : Word),
      carry.length ≤ width.length →
      (∀ c ∈ coefficients, c.length ≤ width.length) →
      carryNormalize (2 ^ width.length) (coefficients.map value) (value carry) =
        ((binaryCarryScanFixed width coefficients carry).1.map value,
          value (binaryCarryScanFixed width coefficients carry).2) := by
  intro coefficients
  induction coefficients with
  | nil =>
      intro carry _ _
      simp [binaryCarryScanFixed, carryNormalize]
  | cons coefficient rest ih =>
      intro carry hcarry hcoeffs
      have hcoefficient : coefficient.length ≤ width.length := hcoeffs coefficient (by simp)
      have hrest : ∀ c ∈ rest, c.length ≤ width.length := by
        intro c hc
        exact hcoeffs c (List.mem_cons_of_mem coefficient hc)
      let step := binaryCarryStepFixed (width, coefficient, carry)
      let tail := binaryCarryScanFixed width rest step.2
      have hstep := binaryCarryStepFixed_mod_div width coefficient carry hcoefficient hcarry
      have hstepWidth := binaryCarryStepFixed_high_length width coefficient carry
      have htail := ih step.2 hstepWidth.le hrest
      simp only [binaryCarryScanFixed, carryNormalize, List.map_cons]
      rw [hstep.1, ← hstep.2, htail]

/-- For every nonempty suffix, the bounded-width scan's returned carry has
exactly the radix width, independent of how many further coefficients remain. -/
theorem binaryCarryScanFixed_finalCarry_length (width : Tally) :
    ∀ (coefficients : List Word) (carry : Word), coefficients ≠ [] →
      (binaryCarryScanFixed width coefficients carry).2.length = width.length := by
  intro coefficients
  induction coefficients with
  | nil => intro carry h; contradiction
  | cons coefficient rest ih =>
      intro carry _
      cases rest with
      | nil => simp [binaryCarryScanFixed, binaryCarryStepFixed_high_length]
      | cons next more =>
          change (binaryCarryScanFixed width (next :: more)
            (binaryCarryStepFixed (width, coefficient, carry)).2).2.length = _
          exact ih _ (by simp)

/-- Every digit emitted by the fixed-width scan has exactly the radix width. -/
theorem binaryCarryScanFixed_digit_lengths (width : Tally) :
    ∀ (coefficients : List Word) (carry : Word) (digit : Word),
      digit ∈ (binaryCarryScanFixed width coefficients carry).1 →
      digit.length = width.length := by
  intro coefficients
  induction coefficients with
  | nil => intro carry digit h; simp [binaryCarryScanFixed] at h
  | cons coefficient rest ih =>
      intro carry digit h
      simp only [binaryCarryScanFixed, List.mem_cons] at h
      rcases h with h | h
      · rw [h]
        exact binaryCarryStep_low_length width coefficient carry
      · exact ih _ _ h

/-- The word-level scan emits exactly one digit for every input
coefficient, independently of the values and the incoming carry. -/
theorem binaryCarryScan_output_length (width : Tally) :
    ∀ (coefficients : List Word) (carry : Word),
      (binaryCarryScan width coefficients carry).1.length = coefficients.length := by
  intro coefficients
  induction coefficients with
  | nil => intro carry; simp [binaryCarryScan]
  | cons coefficient rest ih =>
      intro carry
      simp [binaryCarryScan, ih]

/-- The actual untrimmed carry representation can grow by at most one
coefficient width per processed term. The hypothesis is on every coefficient's
*word length*, making this a concrete representation-size statement. -/
theorem binaryCarryScan_finalCarry_length_le (width : Tally) :
    ∀ (coefficients : List Word) (carry : Word),
      (∀ c ∈ coefficients, c.length ≤ width.length) →
      (binaryCarryScan width coefficients carry).2.length ≤
        carry.length + coefficients.length * (width.length + 1) := by
  intro coefficients
  induction coefficients with
  | nil =>
      intro carry _
      simp [binaryCarryScan]
  | cons coefficient rest ih =>
      intro carry hbound
      have hcoeff : coefficient.length ≤ width.length := hbound coefficient (by simp)
      have hrest : ∀ c ∈ rest, c.length ≤ width.length := by
        intro c hc
        exact hbound c (List.mem_cons_of_mem coefficient hc)
      have hstep := binaryCarryStep_high_length_le width coefficient carry
      have htail := ih (binaryCarryStep (width, coefficient, carry)).2 hrest
      change (binaryCarryScan width rest
        (binaryCarryStep (width, coefficient, carry)).2).2.length ≤ _
      calc
        _ ≤ (binaryCarryStep (width, coefficient, carry)).2.length +
            rest.length * (width.length + 1) := htail
        _ ≤ carry.length + (rest.length + 1) * (width.length + 1) := by
          have hstep' : (binaryCarryStep (width, coefficient, carry)).2.length ≤
              width.length + carry.length + 1 := by
            calc
              _ ≤ coefficient.length + carry.length + 1 := hstep
              _ ≤ width.length + carry.length + 1 :=
                Nat.add_le_add_right hcoeff (carry.length + 1)
          rw [Nat.succ_mul]
          omega

/-- An exact-width input stream increases the encoded carry length by exactly
one bit per processed term, irrespective of the numeric values. -/
theorem binaryCarryScan_finalCarry_length_eq (width : Tally) :
    ∀ (coefficients : List Word) (carry : Word),
      (∀ c ∈ coefficients, c.length = width.length) →
      (binaryCarryScan width coefficients carry).2.length =
        carry.length + coefficients.length := by
  intro coefficients
  induction coefficients with
  | nil =>
      intro carry _
      simp [binaryCarryScan]
  | cons coefficient rest ih =>
      intro carry hwidth
      have hcoeff : coefficient.length = width.length := hwidth coefficient (by simp)
      have hrest : ∀ c ∈ rest, c.length = width.length := by
        intro c hc
        exact hwidth c (List.mem_cons_of_mem coefficient hc)
      have htail := ih (binaryCarryStep (width, coefficient, carry)).2 hrest
      have hstep := binaryCarryStep_high_length_eq_succ width coefficient carry hcoeff
      change (binaryCarryScan width rest
        (binaryCarryStep (width, coefficient, carry)).2).2.length = _
      rw [htail, List.length_cons, hstep]
      omega

/-- In particular, starting with the empty carry leaves a word whose encoded
length equals the number of terms, even for an all-zero digit stream. -/
theorem binaryCarryScan_emptyCarry_length_eq (width : Tally)
    (coefficients : List Word)
    (hwidth : ∀ c ∈ coefficients, c.length = width.length) :
    (binaryCarryScan width coefficients []).2.length = coefficients.length := by
  simpa using binaryCarryScan_finalCarry_length_eq width coefficients [] hwidth

/-- Every emitted word has exactly the allocated binary width. -/
theorem binaryCarryScan_digit_lengths (width : Tally) :
    ∀ (coefficients : List Word) (carry : Word) (digit : Word),
      digit ∈ (binaryCarryScan width coefficients carry).1 →
      digit.length = width.length := by
  intro coefficients
  induction coefficients with
  | nil => intro carry digit h; simp [binaryCarryScan] at h
  | cons coefficient rest ih =>
      intro carry digit h
      simp only [binaryCarryScan, List.mem_cons] at h
      rcases h with h | h
      · rw [h]
        exact binaryCarryStep_low_length width coefficient carry
      · exact ih _ _ h

/-- Encoding bounded natural coefficients by fixed-width words preserves every
coefficient value. This is the representation bridge from the algebraic
convolution stream to the concrete word-level scan. -/
theorem shortCoefficientWords_values (width : Tally) (coefficients : List ℕ)
    (hcoeff : ∀ c ∈ coefficients, c < 2 ^ width.length) :
    (coefficients.map (Bits.short width.length)).map value = coefficients := by
  induction coefficients with
  | nil => rfl
  | cons c cs ih =>
      have hc : c < 2 ^ width.length := hcoeff c (by simp)
      have hcs : ∀ x ∈ cs, x < 2 ^ width.length := by
        intro x hx
        exact hcoeff x (by simp [hx])
      simp only [List.map_cons, Bits.value_short, Nat.mod_eq_of_lt hc]
      rw [ih hcs]

/-- If the supplied word coefficients are the polynomial convolution
coefficients, the concrete scan produces a correctly sized representation of
exactly the product, with no overflow. This is an end-to-end correctness bridge
for the *mathematical word scan*; it does not claim a tape-resource bound. -/
theorem binaryCarryScan_digitProduct_correct (width : Tally)
    (digitsA digitsB : List ℕ) (coefficients : List Word)
    (hBase : 1 < 2 ^ width.length)
    (hA : ∀ d ∈ digitsA, d < 2 ^ width.length)
    (hB : ∀ d ∈ digitsB, d < 2 ^ width.length)
    (hCoefficients : coefficients.map value =
      digitProductCoeffStream digitsA digitsB (digitsA.length + digitsB.length)) :
    let output := binaryCarryScan width coefficients []
    (∀ d ∈ output.1, d.length = width.length) ∧
      (∀ d ∈ output.1, value d < 2 ^ width.length) ∧
      value output.2 = 0 ∧
      littleEndianValue (2 ^ width.length) (output.1.map value) =
        littleEndianValue (2 ^ width.length) digitsA *
          littleEndianValue (2 ^ width.length) digitsB := by
  let output := binaryCarryScan width coefficients []
  have hscan : carryNormalize (2 ^ width.length)
      (digitProductCoeffStream digitsA digitsB (digitsA.length + digitsB.length)) 0 =
      (output.1.map value, value output.2) := by
    simpa [output, hCoefficients, Bits.value_nil] using
      binaryCarryScan_agrees width coefficients []
  have hcorrect := digitProductCoeffStream_exactWidth_correct_all
    digitsA digitsB hBase hA hB
  rw [hscan] at hcorrect
  have hwidths : ∀ d ∈ output.1, d.length = width.length := by
    intro d hd
    exact binaryCarryScan_digit_lengths width coefficients [] d hd
  simpa [output] using And.intro hwidths hcorrect

/-- Product correctness for the bounded-width implementation. This composes the
fixed-carry scan theorem with the existing abstract convolution/carry proof;
its only omitted resource obligation is compiling the recursion to a machine. -/
theorem binaryCarryScanFixed_digitProduct_correct (width : Tally)
    (digitsA digitsB : List ℕ) (coefficients : List Word)
    (hBase : 1 < 2 ^ width.length)
    (hA : ∀ d ∈ digitsA, d < 2 ^ width.length)
    (hB : ∀ d ∈ digitsB, d < 2 ^ width.length)
    (hCoefficients : coefficients.map value =
      digitProductCoeffStream digitsA digitsB (digitsA.length + digitsB.length))
    (hWordWidths : ∀ c ∈ coefficients, c.length ≤ width.length) :
    let output := binaryCarryScanFixed width coefficients []
    (∀ d ∈ output.1, d.length = width.length) ∧
      (∀ d ∈ output.1, value d < 2 ^ width.length) ∧
      value output.2 = 0 ∧
      littleEndianValue (2 ^ width.length) (output.1.map value) =
        littleEndianValue (2 ^ width.length) digitsA *
          littleEndianValue (2 ^ width.length) digitsB := by
  let output := binaryCarryScanFixed width coefficients []
  have hscan : carryNormalize (2 ^ width.length)
      (digitProductCoeffStream digitsA digitsB (digitsA.length + digitsB.length)) 0 =
      (output.1.map value, value output.2) := by
    simpa [output, hCoefficients, Bits.value_nil] using
      binaryCarryScanFixed_agrees width coefficients [] (by simp) hWordWidths
  have hcorrect := digitProductCoeffStream_exactWidth_correct_all
    digitsA digitsB hBase hA hB
  rw [hscan] at hcorrect
  have hwidths : ∀ d ∈ output.1, d.length = width.length := by
    intro d hd
    exact binaryCarryScanFixed_digit_lengths width coefficients [] d hd
  simpa [output] using And.intro hwidths hcorrect

/-- Every entry of the finite convolution stream obeys the coefficient bound
proved for the product of the finite digit polynomials in `Interpolation.lean`.
This connects that algebraic estimate to the exact stream consumed by the scan. -/
theorem digitProductCoeffStream_bounded (digitsA digitsB : List ℕ) (u r : ℕ)
    (hr : 0 < r) (hlenA : digitsA.length ≤ r)
    (hA : ∀ d ∈ digitsA, d < 2 ^ u)
    (hB : ∀ d ∈ digitsB, d < 2 ^ u) :
    ∀ c ∈ digitProductCoeffStream digitsA digitsB
      (digitsA.length + digitsB.length),
      c ≤ r * (2 ^ u - 1) ^ 2 := by
  intro c hc
  rcases List.mem_map.mp hc with ⟨i, hi, rfl⟩
  exact digitPolynomial_mul_coeff_nat_bound hr hlenA hA hB

/-- End-to-end exact-width correctness for the word scan, starting directly
from natural convolution coefficients. The only representation-side condition
is that every coefficient fits in the chosen fixed-width word. -/
theorem binaryCarryScan_digitProduct_correct_of_boundedCoefficients
    (width : Tally) (digitsA digitsB : List ℕ)
    (hBase : 1 < 2 ^ width.length)
    (hA : ∀ d ∈ digitsA, d < 2 ^ width.length)
    (hB : ∀ d ∈ digitsB, d < 2 ^ width.length)
    (hCoeff : ∀ c ∈ digitProductCoeffStream digitsA digitsB
      (digitsA.length + digitsB.length), c < 2 ^ width.length) :
    let words := (digitProductCoeffStream digitsA digitsB
      (digitsA.length + digitsB.length)).map (Bits.short width.length)
    let output := binaryCarryScan width words []
    (∀ d ∈ output.1, d.length = width.length) ∧
      (∀ d ∈ output.1, value d < 2 ^ width.length) ∧
      value output.2 = 0 ∧
      littleEndianValue (2 ^ width.length) (output.1.map value) =
        littleEndianValue (2 ^ width.length) digitsA *
          littleEndianValue (2 ^ width.length) digitsB := by
  let coefficients := digitProductCoeffStream digitsA digitsB
    (digitsA.length + digitsB.length)
  let words := coefficients.map (Bits.short width.length)
  have hvalues : words.map value = coefficients := by
    simpa [words, coefficients] using
      shortCoefficientWords_values width coefficients hCoeff
  simpa [words, coefficients] using
    binaryCarryScan_digitProduct_correct width digitsA digitsB words hBase hA hB hvalues

/-- A direct product-correctness corollary under the convolution envelope from
`Interpolation.lean`. It makes explicit the chosen widths must contain both
input digits and every uncarried convolution coefficient. -/
theorem binaryCarryScan_digitProduct_correct_of_convolutionEnvelope
    (width : Tally) (digitsA digitsB : List ℕ) (u r : ℕ)
    (hBase : 1 < 2 ^ width.length) (hu : u ≤ width.length)
    (hr : 0 < r) (hlenA : digitsA.length ≤ r)
    (hA : ∀ d ∈ digitsA, d < 2 ^ u)
    (hB : ∀ d ∈ digitsB, d < 2 ^ u)
    (hEnvelope : r * (2 ^ u - 1) ^ 2 < 2 ^ width.length) :
    let coefficients := digitProductCoeffStream digitsA digitsB
      (digitsA.length + digitsB.length)
    let words := coefficients.map (Bits.short width.length)
    let output := binaryCarryScan width words []
    (∀ d ∈ output.1, d.length = width.length) ∧
      (∀ d ∈ output.1, value d < 2 ^ width.length) ∧
      value output.2 = 0 ∧
      littleEndianValue (2 ^ width.length) (output.1.map value) =
        littleEndianValue (2 ^ width.length) digitsA *
          littleEndianValue (2 ^ width.length) digitsB := by
  have hA' : ∀ d ∈ digitsA, d < 2 ^ width.length := by
    intro d hd
    exact lt_of_lt_of_le (hA d hd)
      (pow_le_pow_right' (M := ℕ) (by decide : 1 ≤ 2) hu)
  have hB' : ∀ d ∈ digitsB, d < 2 ^ width.length := by
    intro d hd
    exact lt_of_lt_of_le (hB d hd)
      (pow_le_pow_right' (M := ℕ) (by decide : 1 ≤ 2) hu)
  have hCoeff := digitProductCoeffStream_bounded digitsA digitsB u r hr hlenA hA hB
  apply binaryCarryScan_digitProduct_correct_of_boundedCoefficients
    width digitsA digitsB hBase hA' hB'
  intro c hc
  exact (hCoeff c hc).trans_lt hEnvelope

/-- The interpolation coefficient envelope always fits in a concrete width
of `2*u + clog(2,r) + 1` bits. This removes the abstract fit assumption: the
width is large enough for each coefficient in the product of two length-bounded
base-`2^u` digit polynomials. -/
theorem convolutionEnvelope_fits_safeWidth (u r : ℕ) :
    r * (2 ^ u - 1) ^ 2 < 2 ^ (2 * u + Nat.clog 2 r + 1) := by
  have hrpow : r ≤ 2 ^ Nat.clog 2 r := by
    apply (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mp
    exact le_rfl
  have hsquare : (2 ^ u - 1) ^ 2 ≤ (2 ^ u) ^ 2 :=
    Nat.pow_le_pow_left (Nat.sub_le _ _) 2
  have hpow : (2 ^ u) ^ 2 = 2 ^ (2 * u) := by
    rw [← pow_mul]
    congr 1
    omega
  calc
    r * (2 ^ u - 1) ^ 2 ≤ 2 ^ Nat.clog 2 r * 2 ^ (2 * u) := by
      rw [← hpow]
      exact Nat.mul_le_mul hrpow hsquare
    _ = 2 ^ (Nat.clog 2 r + 2 * u) := by rw [← pow_add]
    _ < 2 ^ (Nat.clog 2 r + 2 * u + 1) := by
      rw [Nat.pow_succ]
      have hp : 0 < 2 ^ (Nat.clog 2 r + 2 * u) := Nat.pow_pos (by decide)
      omega
    _ = 2 ^ (2 * u + Nat.clog 2 r + 1) := by
      congr 1
      omega

/-- Exact-width correctness with an automatically selected coefficient width.
All arithmetic hypotheses are just the actual input digit bound and the usual
length bound for the first factor's convolution degree. -/
theorem binaryCarryScan_digitProduct_correct_atSafeWidth
    (digitsA digitsB : List ℕ) (u r : ℕ)
    (hr : 0 < r) (hlenA : digitsA.length ≤ r)
    (hA : ∀ d ∈ digitsA, d < 2 ^ u)
    (hB : ∀ d ∈ digitsB, d < 2 ^ u) :
    let width := tally (2 * u + Nat.clog 2 r + 1)
    let coefficients := digitProductCoeffStream digitsA digitsB
      (digitsA.length + digitsB.length)
    let words := coefficients.map (Bits.short width.length)
    let output := binaryCarryScan width words []
    (∀ d ∈ output.1, d.length = width.length) ∧
      (∀ d ∈ output.1, value d < 2 ^ width.length) ∧
      value output.2 = 0 ∧
      littleEndianValue (2 ^ width.length) (output.1.map value) =
        littleEndianValue (2 ^ width.length) digitsA *
          littleEndianValue (2 ^ width.length) digitsB := by
  let width := tally (2 * u + Nat.clog 2 r + 1)
  have hWidth : u ≤ width.length := by simp [width, tally_length]; omega
  have hBase : 1 < 2 ^ width.length := by
    have hlen : width.length = 2 * u + Nat.clog 2 r + 1 := by
      simp [width, tally_length]
    have hpos : 0 < width.length := by rw [hlen]; omega
    exact one_lt_pow₀ (by decide : 1 < 2) (Nat.ne_of_gt hpos)
  have hEnvelope : r * (2 ^ u - 1) ^ 2 < 2 ^ width.length := by
    simpa [width, tally_length] using convolutionEnvelope_fits_safeWidth u r
  simpa [width] using binaryCarryScan_digitProduct_correct_of_convolutionEnvelope
    width digitsA digitsB u r hBase hWidth hr hlenA hA hB hEnvelope

/-- Safe-width product correctness for the fixed-carry scan. This upgrades the
abstract convolution proof to exact-width coefficients while keeping every
intermediate carry word bounded by the chosen radix width. -/
theorem binaryCarryScanFixed_digitProduct_correct_atSafeWidth
    (digitsA digitsB : List ℕ) (u r : ℕ)
    (hr : 0 < r) (hlenA : digitsA.length ≤ r)
    (hA : ∀ d ∈ digitsA, d < 2 ^ u)
    (hB : ∀ d ∈ digitsB, d < 2 ^ u) :
    let width := tally (2 * u + Nat.clog 2 r + 1)
    let coefficients := digitProductCoeffStream digitsA digitsB
      (digitsA.length + digitsB.length)
    let words := coefficients.map (Bits.short width.length)
    let output := binaryCarryScanFixed width words []
    (∀ d ∈ output.1, d.length = width.length) ∧
      (∀ d ∈ output.1, value d < 2 ^ width.length) ∧
      value output.2 = 0 ∧
      littleEndianValue (2 ^ width.length) (output.1.map value) =
        littleEndianValue (2 ^ width.length) digitsA *
          littleEndianValue (2 ^ width.length) digitsB := by
  let width := tally (2 * u + Nat.clog 2 r + 1)
  let coefficients := digitProductCoeffStream digitsA digitsB
    (digitsA.length + digitsB.length)
  let words := coefficients.map (Bits.short width.length)
  have hWidth : u ≤ width.length := by simp [width, tally_length]; omega
  have hBase : 1 < 2 ^ width.length := by
    have hlen : width.length = 2 * u + Nat.clog 2 r + 1 := by
      simp [width, tally_length]
    have hpos : 0 < width.length := by rw [hlen]; omega
    exact one_lt_pow₀ (by decide : 1 < 2) (Nat.ne_of_gt hpos)
  have hEnvelope : r * (2 ^ u - 1) ^ 2 < 2 ^ width.length := by
    simpa [width, tally_length] using convolutionEnvelope_fits_safeWidth u r
  have hCoeffBound := digitProductCoeffStream_bounded digitsA digitsB u r hr hlenA hA hB
  have hCoeffFit : ∀ c ∈ coefficients, c < 2 ^ width.length := by
    intro c hc
    exact (hCoeffBound c (by simpa [coefficients] using hc)).trans_lt hEnvelope
  have hA' : ∀ d ∈ digitsA, d < 2 ^ width.length := by
    intro d hd
    exact lt_of_lt_of_le (hA d hd)
      (pow_le_pow_right' (M := ℕ) (by decide : 1 ≤ 2) hWidth)
  have hB' : ∀ d ∈ digitsB, d < 2 ^ width.length := by
    intro d hd
    exact lt_of_lt_of_le (hB d hd)
      (pow_le_pow_right' (M := ℕ) (by decide : 1 ≤ 2) hWidth)
  have hvalues : words.map value = coefficients := by
    simpa [words] using shortCoefficientWords_values width coefficients hCoeffFit
  have hwordWidths : ∀ c ∈ words, c.length ≤ width.length := by
    intro c hc
    rcases List.mem_map.mp hc with ⟨n, _, rfl⟩
    exact (Bits.short_length _ _).le
  simpa [width, coefficients, words] using
    binaryCarryScanFixed_digitProduct_correct width digitsA digitsB words
      hBase hA' hB' (by simpa [coefficients] using hvalues) hwordWidths

/-- The fold implementation is extensionally equal to the recursive fixed-width
scan. This identifies the list fold whose resource behavior can be handled by
the pinned `Task.foldLeft` compiler with the product-correct scan above. -/
theorem binaryCarryScanFixedFold_eq (width : Tally)
    (coefficients : List Word) (carry : Word) :
    binaryCarryScanFixedFold (coefficients, (width, carry)) =
      binaryCarryScanFixed width coefficients carry := by
  have hfold : ∀ (xs : List Word) (c : Word) (out : List Word),
      xs.foldl (fun state coefficient => binaryCarryFoldNext (state, coefficient))
          ((width, c), out) =
        ((width, (binaryCarryScanFixed width xs c).2),
          (binaryCarryScanFixed width xs c).1.reverse ++ out) := by
    intro xs
    induction xs with
    | nil => intro c out; simp [binaryCarryScanFixed]
    | cons a rest ih =>
        intro c out
        simp only [List.foldl_cons]
        simpa [binaryCarryFoldNext, binaryCarryFoldStep,
          binaryCarryScanFixed, List.reverse_cons, List.append_assoc] using
            (ih (binaryCarryStepFixed (width, a, c)).2
              ((binaryCarryStepFixed (width, a, c)).1 :: out))
  have h := hfold coefficients carry []
  simp [binaryCarryScanFixedFold, h]

/-- Every emitted word is a valid digit in the chosen binary radix. -/
theorem binaryCarryScan_digits_bound (width : Tally) :
    ∀ (coefficients : List Word) (carry : Word) (digit : Word),
      digit ∈ (binaryCarryScan width coefficients carry).1 →
      value digit < 2 ^ width.length := by
  intro coefficients
  induction coefficients with
  | nil => intro carry digit h; simp [binaryCarryScan] at h
  | cons coefficient rest ih =>
      intro carry digit h
      simp only [binaryCarryScan, List.mem_cons] at h
      rcases h with h | h
      · rw [h]
        exact binaryCarryStep_low_bound width coefficient carry
      · exact ih _ _ h

/-- In the pinned tree codec, a binary word of length `n` occupies exactly
`2*n+1` nodes. -/
private theorem size_word_eq (word : Word) : size word = 2 * word.length + 1 := by
  induction word with
  | nil => simp
  | cons bit rest ih =>
      simp only [size_cons, size_bit, List.length_cons, ih]
      omega

/-- A list of records of size at most `a` occupies at most `n*(a+1)+1`
codec nodes. The extra unit per record is the cons/branch node. -/
private theorem list_size_eq_of_uniform_item_size {A : Type} [Codec A]
    (items : List A) (a : ℕ) (h : ∀ x ∈ items, size x = a) :
    size items = items.length * (a + 1) + 1 := by
  induction items with
  | nil => simp
  | cons x xs ih =>
      have hx : size x = a := h x (by simp)
      have hxs : ∀ y ∈ xs, size y = a := by
        intro y hy
        exact h y (List.mem_cons_of_mem x hy)
      have htail := ih hxs
      simp only [size_cons, List.length_cons, Nat.succ_mul]
      omega

private theorem list_size_le_of_item_bound {A : Type} [Codec A] (items : List A)
    (a : ℕ) (h : ∀ x ∈ items, size x ≤ a) :
    size items ≤ items.length * (a + 1) + 1 := by
  induction items with
  | nil => simp
  | cons x xs ih =>
      have hx : size x ≤ a := h x (by simp)
      have hxs : ∀ y ∈ xs, size y ≤ a := by
        intro y hy
        exact h y (List.mem_cons_of_mem x hy)
      have htail := ih hxs
      simp only [size_cons, List.length_cons, Nat.succ_mul]
      omega

/-- The generated fixed-width digit bank has linear encoded volume, with the
constant shown explicitly. This is a representation bound for the tape ledger,
not a running-time theorem for the scan. -/
theorem binaryCarryScan_output_size_le (width : Tally)
    (coefficients : List Word) (carry : Word) :
    size (binaryCarryScan width coefficients carry).1 ≤
      coefficients.length * (2 * width.length + 2) + 1 := by
  have hlen := binaryCarryScan_output_length width coefficients carry
  rw [← hlen]
  apply list_size_le_of_item_bound
  intro digit hd
  have hlen := binaryCarryScan_digit_lengths width coefficients carry digit hd
  rw [size_word_eq, hlen]

/-- If the input coefficient bank consists of exact-width words, the emitted
bank has exactly the same encoded tree volume: every input word is replaced
by one output word of the same width. This proves payload-volume preservation
for the mathematical scan, but not that a tape program achieves it in time. -/
theorem binaryCarryScan_output_size_eq (width : Tally)
    (coefficients : List Word) (carry : Word)
    (hwidth : ∀ c ∈ coefficients, c.length = width.length) :
    size (binaryCarryScan width coefficients carry).1 = size coefficients := by
  have hin : ∀ c ∈ coefficients, size c = 2 * width.length + 1 := by
    intro c hc
    rw [size_word_eq, hwidth c hc]
  have hout : ∀ d ∈ (binaryCarryScan width coefficients carry).1,
      size d = 2 * width.length + 1 := by
    intro d hd
    rw [size_word_eq, binaryCarryScan_digit_lengths width coefficients carry d hd]
  rw [list_size_eq_of_uniform_item_size _ _ hin,
    list_size_eq_of_uniform_item_size _ _ hout,
    binaryCarryScan_output_length]

/-- The fixed-width variant also preserves the exact encoded payload volume
of a bank of radix-width coefficient words, without relying on value bounds.
Every emitted digit is physically padded to the radix width; this is a
representation invariant useful when proving an in-place tape refinement. -/
theorem binaryCarryScanFixed_output_size_eq (width : Tally)
    (coefficients : List Word) (carry : Word)
    (hwidth : ∀ c ∈ coefficients, c.length = width.length) :
    size (binaryCarryScanFixed width coefficients carry).1 = size coefficients := by
  have hin : ∀ c ∈ coefficients, size c = 2 * width.length + 1 := by
    intro c hc
    rw [size_word_eq, hwidth c hc]
  have hout : ∀ d ∈ (binaryCarryScanFixed width coefficients carry).1,
      size d = 2 * width.length + 1 := by
    intro d hd
    rw [size_word_eq, binaryCarryScanFixed_digit_lengths width coefficients carry d hd]
  have hlen : ∀ (cs : List Word) (c : Word),
      (binaryCarryScanFixed width cs c).1.length = cs.length := by
    intro cs c
    induction cs generalizing c with
    | nil => rfl
    | cons a rest ih =>
        simp only [binaryCarryScanFixed, List.length_cons]
        exact congrArg Nat.succ (ih _)
  have hlen := hlen coefficients carry
  rw [list_size_eq_of_uniform_item_size _ _ hin,
    list_size_eq_of_uniform_item_size _ _ hout, hlen]

/-- Regardless of how coefficient words are represented, the fixed-width scan
emits exactly one full-width word per coefficient. Thus its output bank has an
exact linear tree-volume formula, not merely an upper bound. -/
theorem binaryCarryScanFixed_output_size (width : Tally)
    (coefficients : List Word) (carry : Word) :
    size (binaryCarryScanFixed width coefficients carry).1 =
      coefficients.length * (2 * width.length + 2) + 1 := by
  have hlen : ∀ (cs : List Word) (c : Word),
      (binaryCarryScanFixed width cs c).1.length = cs.length := by
    intro cs c
    induction cs generalizing c with
    | nil => rfl
    | cons a rest ih =>
        simp only [binaryCarryScanFixed, List.length_cons]
        exact congrArg Nat.succ (ih _)
  have hlen := hlen coefficients carry
  have hout : ∀ digit ∈ (binaryCarryScanFixed width coefficients carry).1,
      size digit = 2 * width.length + 1 := by
    intro digit hd
    rw [size_word_eq, binaryCarryScanFixed_digit_lengths width coefficients carry digit hd]
  rw [list_size_eq_of_uniform_item_size _ _ hout, hlen]

#print axioms easy_binaryCarrySplit
#print axioms easy_binaryCarryStep
#print axioms easy_binaryCarryStepFixed
#print axioms binaryCarryStep_value
#print axioms binaryCarryStep_mod_div
#print axioms binaryCarryStepFixed_high_value_eq
#print axioms binaryCarryStepFixed_value
#print axioms binaryCarryStepFixed_high_length
#print axioms binaryCarryStepFixed_mod_div
#print axioms binaryCarryStep_low_length
#print axioms binaryCarryStep_low_bound
#print axioms binaryCarryStep_high_length_le
#print axioms binaryCarryStep_high_length_eq_succ
#print axioms binaryCarryScan_value
#print axioms binaryCarryScan_agrees
#print axioms binaryCarryScanFixed_agrees
#print axioms binaryCarryScanFixed_finalCarry_length
#print axioms binaryCarryScanFixed_digit_lengths
#print axioms binaryCarryScanFixed_output_size_eq
#print axioms binaryCarryScanFixed_output_size
#print axioms binaryCarryScanFixed_digitProduct_correct
#print axioms binaryCarryScanFixed_digitProduct_correct_atSafeWidth
#print axioms binaryCarryScan_output_length
#print axioms binaryCarryScan_finalCarry_length_le
#print axioms binaryCarryScan_finalCarry_length_eq
#print axioms binaryCarryScan_emptyCarry_length_eq
#print axioms binaryCarryScan_digit_lengths
#print axioms shortCoefficientWords_values
#print axioms digitProductCoeffStream_bounded
#print axioms binaryCarryScan_digitProduct_correct
#print axioms binaryCarryScan_digitProduct_correct_of_boundedCoefficients
#print axioms binaryCarryScan_digitProduct_correct_of_convolutionEnvelope
#print axioms convolutionEnvelope_fits_safeWidth
#print axioms binaryCarryScan_digitProduct_correct_atSafeWidth
#print axioms binaryCarryScan_digits_bound
/-- In particular, the exact-width encoding of any natural coefficient
stream has the same codec volume before and after the concrete word scan. -/
theorem binaryCarryScan_shortWords_output_size_eq (width : Tally)
    (coefficients : List ℕ) :
    size (binaryCarryScan width (coefficients.map (Bits.short width.length)) []).1 =
      size (coefficients.map (Bits.short width.length)) := by
  apply binaryCarryScan_output_size_eq
  intro coefficient hc
  rcases List.mem_map.mp hc with ⟨n, _, rfl⟩
  exact Bits.short_length _ _

#print axioms binaryCarryScan_output_size_le
#print axioms binaryCarryScan_output_size_eq
#print axioms binaryCarryScan_shortWords_output_size_eq
#print axioms binaryCarrySplit_value
#print axioms binaryCarrySplit_low_length
#print axioms binaryCarrySplit_low_bound
#print axioms binaryCarrySplit_high_empty

end AdaptiveTape
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
