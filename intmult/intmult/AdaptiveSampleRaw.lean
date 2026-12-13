/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveSampleSweep
import AdaptiveRawPipeline
import OAI.Computability.NearSquareRoot.UniformMultiplicationRelease

/-! Apply one raw multiplication command at every selected sample width. -/

namespace AdaptiveTape

open OAI.Computability.IntegerMultiplication
open OAI.Computability.IntegerMultiplication.Code
open OAI.Computability.IntegerMultiplication.Bits
open OAI.Computability.NearSquareRoot
open OAI.Computability.NearSquareRoot.Space

def sampleRawWidth (n : ℕ) : ℕ :=
  interpolationOperandWidth (sampleLimbWidth n) (sampleSplitCount n)

private theorem sampleRawWidth_pos (n : ℕ) : 0 < sampleRawWidth n := by
  have hr := sampleSplitCount_pos n
  have hh : 0 < Nat.clog 2 (2 * sampleSplitCount n) := Nat.clog_pos (by decide) (by omega)
  change 0 < sampleLimbWidth n + sampleSplitCount n * Nat.clog 2 (2 * sampleSplitCount n)
  exact Nat.add_pos_right _ (Nat.mul_pos hr hh)

private theorem sampleRawWidth_le (n : ℕ) : sampleRawWidth n ≤ 3 * n + 4 :=
  (Nat.le_mul_of_pos_left _ (sampleSplitCount_pos n)).trans (sampleOperandWidth_mul_split_le n)

private theorem sampleReversalSweepTime_le (n T : ℕ) :
    (2 * sampleSplitCount n - 1) *
        (T + 8 * sampleRawWidth n + 4 + 602 * sampleHornerWork n + 1200 * (n + 1)) +
        541 * (n + 1) ≤
      (2 * sampleSplitCount n - 1) * T +
        15100 * (n + 1) * ((sampleSplitCount n) ^ 2 * Nat.clog 2 (2 * sampleSplitCount n)) := by
  let r := sampleSplitCount n
  let h := Nat.clog 2 (2 * r)
  let d := 2 * r - 1
  let w := sampleRawWidth n
  have hr : r ≤ n + 2 := by simpa [r, Nat.add_comm] using sampleSplitCount_le n
  have hrpos : 0 < r := sampleSplitCount_pos n
  have hh : 0 < h := Nat.clog_pos (by decide) (by omega)
  have hf : 1 ≤ r ^ 2 * h := Nat.mul_pos (Nat.pow_pos hrpos) hh
  have hw : d * w ≤ 6 * n + 8 := sampleOperandWidths_total_le n
  have hsteps : d * (8 * w + 4) ≤ 80 * (n + 1) := by
    rw [show d * (8 * w + 4) = 8 * (d * w) + 4 * d by ring]
    have hd : d ≤ 2 * (n + 2) := (Nat.sub_le _ _).trans (Nat.mul_le_mul_left _ hr)
    omega
  have hdom : n + 1 ≤ (n + 1) * (r ^ 2 * h) := Nat.le_mul_of_pos_right _ hf
  have hcost := selectedSampleSweep_overhead_le n (T + 8 * w + 4)
  change d * (T + 8 * w + 4 + 602 * sampleHornerWork n + 1200 * (n + 1)) +
    541 * (n + 1) ≤ d * T + 15100 * (n + 1) * (r ^ 2 * h)
  change _ ≤ d * (T + 8 * w + 4) + 15000 * (n + 1) * (r ^ 2 * h) at hcost
  rw [show d * (T + 8 * w + 4) = d * T + d * (8 * w + 4) by ring,
    Nat.mul_assoc 15000] at hcost
  rw [Nat.mul_assoc 15100]
  exact hcost.trans (by omega)

set_option maxHeartbeats 1000000 in
/-- Evaluate the whole selected sample table from the original input with a
single positive-width MSB-first raw command. Input and output reversals are
included in the clock and arena. -/
theorem selectedSampleSweep_of_msbRaw (T A : ℕ → ℕ)
    (raw : BoundedTask (fun i : MultiplicationInput => T i.width) (fun i => A i.width)
      (fun i => send i.operands) (fun i => send (Lea.answer i.operands))) :
    BoundedTask
      (fun i : MultiplicationInput => (2 * sampleSplitCount i.width - 1) * T (sampleRawWidth i.width) +
        15100 * (i.width + 1) *
          ((sampleSplitCount i.width) ^ 2 * Nat.clog 2 (2 * sampleSplitCount i.width)))
      (fun i => A (sampleRawWidth i.width) + 2803 * (i.width + 1))
      (fun i => send i.operands)
      (fun i => send (sampleWidthWords i.width, selectedSampleStream i.width i.operands.1 i.operands.2)) := by
  let n := MultiplicationInput.width
  let x (i : MultiplicationInput) := i.operands.1
  let y (i : MultiplicationInput) := i.operands.2
  let hx (i : MultiplicationInput) : (x i).length = n i := rfl
  let hy (i : MultiplicationInput) : (y i).length = n i := i.val.property.symm
  let J := (i : MultiplicationInput) × Fin (selectedSampleNodes (n i)).length
  let p (j : J) := sharedSamplePair (selectedSampleRow (n j.1) (x j.1) (y j.1)
    (hx j.1) (hy j.1) j.2)
  let w i := sampleRawWidth (n i)
  let pair (j : J) := (sampleOperandWord (p j).val.1, sampleOperandWord (p j).val.2)
  let reverse (j : J) := ((pair j).1.reverse, (pair j).2.reverse)
  have widths (j : J) : (pair j).1.length = w j.1 ∧ (pair j).2.length = w j.1 :=
    sampleOperandPair_widths _ _ (p j)
  have reverseWidths (j : J) : (reverse j).1.length = w j.1 ∧ (reverse j).2.length = w j.1 := by
    simpa only [reverse, List.length_reverse] using widths j
  let input (j : J) : MultiplicationInput :=
    ⟨⟨reverse j, (reverseWidths j).1.trans (reverseWidths j).2.symm⟩,
      by
        change 1 ≤ (reverse j).1.length
        rw [(reverseWidths j).1]
        exact sampleRawWidth_pos (n j.1)⟩
  have core : BoundedTask (fun j : J => T (w j.1)) (fun j => A (w j.1))
      (fun j => send (reverse j)) (fun j => send (Lea.answer (reverse j))) :=
    (raw.on input).conform (fun j => congrArg T (reverseWidths j).1)
      (fun j => congrArg A (reverseWidths j).1) (fun _ => rfl) (fun _ => rfl)
  have calls := RawPipeline.msbRawTask_to_sampleCalls (I := J) (fun j => sampleLimbWidth (n j.1))
    (fun j => sampleSplitCount (n j.1)) (fun j => T (w j.1)) (fun j => A (w j.1)) p core
  let t i := T (w i) + 8 * w i + 4
  let s i := max (A (w i)) (8 * w i + 6)
  have hpair (j : J) : size (pair j) = 4 * w j.1 + 3 := by
    rw [size_prod, size_word, size_word, (widths j).1, (widths j).2]
    omega
  have hanswer (j : J) : size (Lea.answer (reverse j)) = 4 * w j.1 + 1 := by
    rw [size_word, Lea.date_length, (reverseWidths j).1]
    omega
  have calls' : BoundedTask (t ∘ Sigma.fst) (s ∘ Sigma.fst)
      (fun j => send (pair j)) (fun j => send (sampleCallWord (p j))) := by
    apply calls.mono
    · intro j
      change size (pair j) + T (w j.1) + size (Lea.answer (reverse j)) ≤ t j.1
      rw [hpair, hanswer]
      unfold t
      omega
    · intro j
      change max (size (pair j) + size (pair j))
        (max (A (w j.1)) (size (Lea.answer (reverse j)) + size (Lea.answer (reverse j)))) ≤ s j.1
      rw [hpair, hanswer]
      have ha : A (w j.1) ≤ s j.1 := le_max_left _ _
      have hs : 8 * w j.1 + 6 ≤ s j.1 := le_max_right _ _
      simp only [max_le_iff]
      omega
  have sweep := selectedSampleSweep_bounded_of_raw (I := MultiplicationInput) n t s x y hx hy calls'
  refine sweep.mono (fun i => ?_) (fun i => ?_)
  · exact sampleReversalSweepTime_le (n i) (T (w i))
  · have hw := sampleRawWidth_le (n i)
    change w i ≤ 3 * n i + 4 at hw
    change s i + 2765 * (n i + 1) ≤ A (w i) + 2803 * (n i + 1)
    unfold s
    omega

/-- Retain the original bit width when handing the samples to reconstruction.
Thus the output command can remove the high limb padding using runtime data. -/
theorem selectedSampleSweepWithWidth_of_msbRaw (T A : ℕ → ℕ)
    (raw : BoundedTask (fun i : MultiplicationInput => T i.width) (fun i => A i.width)
      (fun i => send i.operands) (fun i => send (Lea.answer i.operands))) :
    BoundedTask
      (fun i : MultiplicationInput => (2 * sampleSplitCount i.width - 1) * T (sampleRawWidth i.width) +
        15103 * (i.width + 1) *
          ((sampleSplitCount i.width) ^ 2 * Nat.clog 2 (2 * sampleSplitCount i.width)))
      (fun i => A (sampleRawWidth i.width) + 2805 * (i.width + 1))
      (fun i => send i.operands)
      (fun i => send (tally i.width,
        (sampleWidthWords i.width, selectedSampleStream i.width i.operands.1 i.operands.2))) := by
  have prepare := inputWithWidth_bounded (n := MultiplicationInput.width)
    (fun i => i.operands.1) (fun i => i.operands.2) (fun _ => rfl) (fun i => i.val.property.symm)
  have sweep := (selectedSampleSweep_of_msbRaw T A raw).right
    (fun i => send (tally i.width))
  refine (prepare.compose sweep).mono (fun i => ?_) (fun i => ?_)
  · let f := (sampleSplitCount i.width) ^ 2 * Nat.clog 2 (2 * sampleSplitCount i.width)
    have hr := sampleSplitCount_pos i.width
    have hh : 0 < Nat.clog 2 (2 * sampleSplitCount i.width) := Nat.clog_pos (by decide) (by omega)
    have hf : 0 < f := Nat.mul_pos (Nat.pow_pos hr) hh
    have hn : i.width + 1 ≤ (i.width + 1) * f := Nat.le_mul_of_pos_right _ hf
    change i.width + 1 + (size (tally i.width) +
        ((2 * sampleSplitCount i.width - 1) * T (sampleRawWidth i.width) +
          15100 * (i.width + 1) * f)) ≤
      (2 * sampleSplitCount i.width - 1) * T (sampleRawWidth i.width) +
        15103 * (i.width + 1) * f
    rw [size_tally, tally_length, Nat.mul_assoc 15100, Nat.mul_assoc 15103]
    omega
  · change max (5 * (i.width + 1))
      (A (sampleRawWidth i.width) + 2803 * (i.width + 1) + size (tally i.width)) ≤ _
    rw [size_tally, tally_length]
    omega

end AdaptiveTape

#print axioms AdaptiveTape.selectedSampleSweep_of_msbRaw
#print axioms AdaptiveTape.selectedSampleSweepWithWidth_of_msbRaw
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
