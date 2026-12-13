/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativeAstraChartGrouping
import AdaptiveNativeEntry
import AdaptiveNativeDyadicPrice

/-! Two-batch bound and batch×label column equivalence, universally quantified.

For every `Ready` clock `H` and wide packet `i`, the stage `Jb H i`
is the dyadic stage of `H.clock.radices`, so `Radices.layout` gives its
dyadic fragment and `NativeDyadicPrice.geometry_batches_le_two` gives
`batches ≤ 2`; positivity is `geometry.cover` at positive width.
`Group.col` is `Axis.cat` of the batch index with the cast label index,
hence `BatchIx H i × Lab parameter i ≃ Fin (cols (Jb H i))` via
`finProdFinEquiv`, and every batch index is `0` or the last one. -/
namespace AdaptiveTape.NativeSite.AstraMint.StrokeTwo
open NativeSite.AstraMint
open AdaptiveTape.NativeAstraChart.Slab.Wing AdaptiveTape.NativeAstraChart.Slab.Wing.Group
open AdaptiveTape.NativeLiveFrame AdaptiveTape.NativeLiveFrame.Radices
open AdaptiveTape.NativeDyadicPrice AdaptiveTape.NativeAstraChart.Layout
open AdaptiveTape.InterchangeFrameExec
noncomputable section
set_option maxHeartbeats 600000
set_option synthInstance.maxSize 512
variable {cutoff parameter : ℕ} (H : Ready cutoff parameter) (i : WidePacket cutoff)

theorem batches_le_two : (Jb H i).1.geometry.batches ≤ 2 :=
  AdaptiveTape.NativeDyadicPrice.geometry_batches_le_two _
    (AdaptiveTape.NativeLiveFrame.Radices.layout H.clock.radices i)

theorem batches_pos : 0 < (Jb H i).1.geometry.batches := by
  by_contra hc
  push Not at hc
  interval_cases hb : (Jb H i).1.geometry.batches
  · have hge := (Jb H i).1.geometry.cover
    simp only [hb, Nat.zero_mul] at hge
    have hw : 0 < (Jb H i).1.geometry.width := by
      show 0 < 2 ^ (Jb H i).1.fragment
      positivity
    omega

theorem batches_between : 1 ≤ (Jb H i).1.geometry.batches ∧
    (Jb H i).1.geometry.batches ≤ 2 :=
  ⟨batches_pos H i, batches_le_two H i⟩

/-- Every batch index is the first (`0`) or the last (`batches - 1`). -/
theorem batchIx_zero_or_last (b : BatchIx H i) :
    b = ⟨0, batches_pos H i⟩ ∨
      b = ⟨(Jb H i).1.geometry.batches - 1, by have h := batches_pos H i; omega⟩ := by
  have hb := batches_between H i
  have hv : b.val = 0 ∨ b.val = (Jb H i).1.geometry.batches - 1 := by omega
  rcases hv with h | h
  · left; exact Fin.ext h
  · right; exact Fin.ext h

/-- The column equivalence: batch × label is exactly the column index,
with forward map `Group.col`. -/
def colEquiv : BatchIx H i × Lab parameter i ≃ Fin (cols (Jb H i)) where
  toFun p := col H i p.1 p.2
  invFun e :=
    let p := finProdFinEquiv.symm e
    (p.1, AstraPivot.labelIndex _ _ |>.symm
      (Fin.cast (AstraPivot.Physical.labels_eq H i) p.2))
  left_inv p := by
    obtain ⟨b, v⟩ := p
    simp only [col, AdaptiveTape.NativeFourier.Axis.cat]
    simp [Fin.cast_cast]
  right_inv e := by
    obtain ⟨⟨b, w⟩, rfl⟩ := finProdFinEquiv.surjective e
    have hcast : ∀ w : Fin (Jb H i).1.geometry.labels,
        Fin.cast (AstraPivot.Physical.labels_eq H i).symm
          (Fin.cast (AstraPivot.Physical.labels_eq H i) w) = w := fun w => Fin.ext rfl
    simp only [col, AdaptiveTape.NativeFourier.Axis.cat, Equiv.apply_symm_apply, hcast]
    rw [Equiv.symm_apply_apply]

theorem colEquiv_apply (b : BatchIx H i) (v : Lab parameter i) :
    colEquiv H i (b, v) = col H i b v := rfl

theorem batches_and_colEquiv :
    1 ≤ (Jb H i).1.geometry.batches ∧ (Jb H i).1.geometry.batches ≤ 2 ∧
    (∀ b : BatchIx H i, b = ⟨0, batches_pos H i⟩ ∨
      b = ⟨(Jb H i).1.geometry.batches - 1, by have h := batches_pos H i; omega⟩) ∧
    Nonempty (BatchIx H i × Lab parameter i ≃ Fin (cols (Jb H i))) :=
  ⟨batches_pos H i, batches_le_two H i, batchIx_zero_or_last H i, ⟨colEquiv H i⟩⟩

#print axioms batches_le_two
#print axioms batches_pos
#print axioms batches_between
#print axioms batchIx_zero_or_last
#print axioms colEquiv
#print axioms colEquiv_apply
#print axioms batches_and_colEquiv
end
end AdaptiveTape.NativeSite.AstraMint.StrokeTwo
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
