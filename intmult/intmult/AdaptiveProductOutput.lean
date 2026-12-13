/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveSampleRaw

/-! Emit the exact original-width product after radix reconstruction. -/

namespace AdaptiveTape

open OAI.Computability.IntegerMultiplication
open OAI.Computability.IntegerMultiplication.Code
open OAI.Computability.IntegerMultiplication.Bits
open OAI.Computability.NearSquareRoot
open OAI.Computability.NearSquareRoot.Space

def finishAdaptiveProduct (p : Tally × Word) : Word :=
  (Bits.resize (p.1 ++ p.1, p.2)).reverse

private theorem finishAdaptiveProduct_easy : Easy finishAdaptiveProduct := by
  unfold finishAdaptiveProduct
  fun_prop

theorem finishAdaptiveProduct_exact (i : MultiplicationInput) (q : Word)
    (hq : value q = bitValue i.operands.1 * bitValue i.operands.2) :
    (finishAdaptiveProduct (tally i.width, q)).length = 2 * i.width ∧
      bitValue (finishAdaptiveProduct (tally i.width, q)) =
        bitValue i.operands.1 * bitValue i.operands.2 := by
  have resize (w : Tally) (x : Word) : Bits.resize (w, x) = Bits.sized w.length x := by
    simp [Bits.resize, Bits.sized, cutLists, fill]
  have width : (tally i.width ++ tally i.width).length = 2 * i.width := by
    simp only [List.length_append, tally_length, two_mul]
  have hleft : bitValue i.operands.1 < 2 ^ i.width := by
    rw [endianness]
    simpa only [List.length_reverse] using value_lt i.operands.1.reverse
  have hright : bitValue i.operands.2 < 2 ^ i.width := by
    rw [endianness]
    simpa only [List.length_reverse, ← i.val.property] using value_lt i.operands.2.reverse
  have hfit : bitValue i.operands.1 * bitValue i.operands.2 < 2 ^ (2 * i.width) := by
    rw [two_mul, pow_add]
    exact Nat.mul_lt_mul_of_lt_of_le hleft hright.le (by positivity)
  unfold finishAdaptiveProduct
  simp only [resize, width]
  constructor
  · simp
  · rw [endianness, List.reverse_reverse, sized_low, hq, Nat.mod_eq_of_lt hfit]

/-- The radix scan can leave its usual final limb padding. This command uses
the original width tally to remove that padding and writes the result MSB-first. -/
theorem finishAdaptiveProduct_bounded (q : MultiplicationInput → Word)
    (hq : ∀ i, (q i).length ≤ 2 *
      (sampleSplitCount i.width * sampleLimbWidth i.width)) :
    BoundedTask (fun i => 12 * (i.width + 1)) (fun i => 24 * (i.width + 1))
      (fun i => send (tally i.width, q i))
      (fun i => send (finishAdaptiveProduct (tally i.width, q i))) := by
  let input (i : MultiplicationInput) := (tally i.width, q i)
  have task := (BoundedTask.of_time finishAdaptiveProduct_easy).on input
  have hsize (i : MultiplicationInput) : size (input i) ≤ 12 * (i.width + 1) := by
    have hr := sampleSplitCount_le i.width
    have hp := (sampleLimbWidth_padding i.width).2
    have hl := hq i
    simp only [input, size_prod, size_word, size_tally, tally_length]
    omega
  exact task.mono hsize (fun i => by
    change size (input i) + size (input i) ≤ _
    have hi := hsize i
    omega)

def adaptiveProductClock (T R : ℕ → ℕ) (n : ℕ) : ℕ :=
  (2 * sampleSplitCount n - 1) * T (sampleRawWidth n) +
    15103 * (n + 1) * ((sampleSplitCount n) ^ 2 * Nat.clog 2 (2 * sampleSplitCount n)) +
    R n + 12 * (n + 1)

def adaptiveProductArena (A B : ℕ → ℕ) (n : ℕ) : ℕ :=
  max (A (sampleRawWidth n) + 2805 * (n + 1)) (max (B n) (24 * (n + 1)))

/-- Connect the raw sample sweep and the actual output command around a
reconstruction pass that consumes the ordered bank. The three phases reuse
their workspace, so their arena bound is the maximum. -/
theorem selectedProduct_of_msbRaw_and_reconstruction (T A R B : ℕ → ℕ)
    (q : MultiplicationInput → Word)
    (raw : BoundedTask (fun i : MultiplicationInput => T i.width) (fun i => A i.width)
      (fun i => send i.operands) (fun i => send (Lea.answer i.operands)))
    (reconstruct : BoundedTask (fun i : MultiplicationInput => R i.width) (fun i => B i.width)
      (fun i => send (tally i.width,
        (sampleWidthWords i.width, selectedSampleStream i.width i.operands.1 i.operands.2)))
      (fun i => send (tally i.width, q i)))
    (hqlen : ∀ i, (q i).length ≤ 2 * (sampleSplitCount i.width * sampleLimbWidth i.width))
    (hqval : ∀ i, value (q i) = bitValue i.operands.1 * bitValue i.operands.2) :
    BoundedTask
      (fun i : MultiplicationInput => adaptiveProductClock T R i.width)
      (fun i => adaptiveProductArena A B i.width)
      (fun i => send i.operands)
      (fun i => send (Lea.answer i.operands)) := by
  have samples := selectedSampleSweepWithWidth_of_msbRaw T A raw
  have run := samples.compose (reconstruct.compose (finishAdaptiveProduct_bounded q hqlen))
  refine run.conform (fun _ => Nat.add_assoc .. |>.symm) (fun _ => rfl) (fun _ => rfl) ?_
  intro i
  have exactOut := finishAdaptiveProduct_exact i (q i) (hqval i)
  have canonical := ProductRecovery.product_postcondition_iff i.operands.1 i.operands.2
    (finishAdaptiveProduct (tally i.width, q i)) rfl i.val.property.symm
  exact congrArg send (canonical.mp exactOut)

end AdaptiveTape

#print axioms AdaptiveTape.finishAdaptiveProduct_exact
#print axioms AdaptiveTape.finishAdaptiveProduct_bounded
#print axioms AdaptiveTape.selectedProduct_of_msbRaw_and_reconstruction
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
