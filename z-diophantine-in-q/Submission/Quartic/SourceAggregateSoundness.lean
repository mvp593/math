/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import Quartic.SourceAggregateCharts
import Quartic.SourceAggregateShift
import Quartic.SourceHeightTransfer

namespace Quartic

/-- The v21 aggregate height bound for the two retained rational coordinates
of an exact old-row witness. -/
theorem sourceAggregate_height_oldRows {c : ℚ} {x : Fin 258 → ℚ} (h : OldRows c x)
    {i : Fin 4} (hi : ∀ j, |sourceGapIndex h j| ≤ |sourceGapIndex h i|) :
    (sourceGapIndex h i : ℝ)^2 ≤ 2 * sourceRationalLogHeight (sourceAggregateS₀ x) +
      2 * sourceRationalLogHeight (sourceAggregateS₀ x + sourceAggregateS₁ x) + 82 := by
  have hs := sourceAggregate_index_le h hi
  rw [sourceAggregateX_sum] at hs
  have ht := sourceAggregate_shift_height (sourceAggregateS₀ x)
    (sourceAggregateS₀ x + sourceAggregateS₁ x)
  rw [← sourceRationalLogHeight_eq_mathlib, ← sourceRationalLogHeight_eq_mathlib] at ht
  linarith only [hs, ht, sourceAggregate_log_seven_lt_two]

/-- A common bound on the magnitudes of the four actual gap indices. -/
theorem sourceAggregate_common_bound_oldRows {c : ℚ} {x : Fin 258 → ℚ} (h : OldRows c x) :
    ∃ B : ℝ, (∀ j : Fin 4, |(sourceGapIndex h j : ℝ)| ≤ B) ∧
      B^2 ≤ 2 * sourceRationalLogHeight (sourceAggregateS₀ x) +
        2 * sourceRationalLogHeight (sourceAggregateS₀ x + sourceAggregateS₁ x) + 82 := by
  obtain ⟨i, _, hi⟩ := Finset.exists_max_image Finset.univ
    (fun j => |sourceGapIndex h j|) Finset.univ_nonempty
  have hi' j := hi j (Finset.mem_univ j)
  refine ⟨|(sourceGapIndex h i : ℝ)|, ?_, ?_⟩
  · intro j
    exact_mod_cast hi' j
  · rw [sq_abs]
    exact sourceAggregate_height_oldRows h hi'

end Quartic
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
