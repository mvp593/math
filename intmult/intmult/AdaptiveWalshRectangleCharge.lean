/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveWalshParameters
import AdaptiveWalshChargedRectangles
import RecursionCost

/-! The paid common kernel is called once per rectangle/query/shift, not
once per pair of endpoints. The alphabet sizing pays for the query count
using the number of labels. These are ledger lemmas, not an executable
rectangle scheduler. -/

namespace AdaptiveTape

/-- The entire charged-query schedule has at most one entry per label
before multiplying by shifts or common-kernel axes. -/
theorem walshChargedQueryEntries_le_labels (k : ℕ) :
    walshQueryCount k *
      (walshChargedRectangles (2 * walshHalfLabels k) (walshAlphabetExponent k)
        (walshHalfLabels k)).length ≤
      (2 ^ walshAlphabetExponent k) ^ (2 * walshHalfLabels k) := by
  let h := walshHalfLabels k
  let b := walshAlphabetExponent k
  let q := 2 ^ b
  let m := walshQueryCount k
  have halphabet : m * 2^(2*h) ≤ q^h := (walshLabelAlphabet_bounds k).1
  calc
    _ ≤ m * (2^(2*h) * q^h) :=
      Nat.mul_le_mul_left _ (walshChargedRectangles_length_le _ _ _)
    _ = (m * 2^(2*h)) * q^h := (Nat.mul_assoc _ _ _).symm
    _ ≤ q^h * q^h := Nat.mul_le_mul_right _ halphabet
    _ = q^(2*h) := by rw [two_mul, pow_add]

/-- Expand the three call classes without multiplying free endpoint work by
the query count. `rect` counts common-kernel queries, before shifts/axes. -/
theorem walshRectanglePencilCalls_le {k free rect axes : ℕ}
    (hfree : free ≤ 2 * axes * walshBatchWidth k *
      (1 + walshAlphabetExponent k)^(2 * walshHalfLabels k))
    (hrect : rect ≤ walshQueryCount k *
      (walshChargedRectangles (2 * walshHalfLabels k) (walshAlphabetExponent k)
        (walshHalfLabels k)).length) :
    free + axes * walshShiftCount k * rect ≤
      axes * walshBatchWidth k *
        (2 * (1 + walshAlphabetExponent k)^(2 * walshHalfLabels k) + 1) := by
  have hp : axes * walshShiftCount k * rect ≤ axes * walshBatchWidth k := by
    calc
      _ ≤ axes * walshShiftCount k *
          ((2^walshAlphabetExponent k)^(2 * walshHalfLabels k)) :=
        Nat.mul_le_mul_left _ (hrect.trans (walshChargedQueryEntries_le_labels k))
      _ = axes * walshBatchWidth k := Nat.mul_assoc _ _ _
  calc
    _ ≤ _ + axes * walshBatchWidth k := Nat.add_le_add hfree hp
    _ = _ := by rw [Nat.mul_add, Nat.mul_one]; congr 1; ac_rfl

/-- Use the active width itself as the Walsh edge weight. If a child has
exactly one slot of the parent, the `sqrt A` normalization is exact;
there is no extra constant loss per recursive edge. -/
theorem walshExactSlot_childWeight {ι : Type*} [Fintype ι]
    (volume : ι → ℝ) {A f V B : ℝ} (hA : 0 < A) (hf : 0 ≤ f)
    (hTotal : ∑ i, volume i ≤ B * V) :
    ∑ i, volume i * Real.sqrt f ≤
      (B / Real.sqrt A) * (V * Real.sqrt (A*f)) := by
  rw [← Finset.sum_mul, Real.sqrt_mul hA.le]
  calc
    _ ≤ (B * V) * Real.sqrt f := mul_le_mul_of_nonneg_right hTotal (Real.sqrt_nonneg _)
    _ = _ := by field_simp [ne_of_gt (Real.sqrt_pos.2 hA)]

end AdaptiveTape

#print axioms AdaptiveTape.walshChargedQueryEntries_le_labels
#print axioms AdaptiveTape.walshRectanglePencilCalls_le
#print axioms AdaptiveTape.walshExactSlot_childWeight
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
