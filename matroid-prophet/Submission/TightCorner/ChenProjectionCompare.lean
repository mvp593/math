/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import Submission.OAI.Probability.MatroidProphet.Residual.Statistics
import Submission.OAI.Probability.MatroidProphet.LayerRank

namespace TightCorner
open OAI.MatroidProphet Set Pivots

/-- Projecting the test labels to Y changes neither the layer bases nor the
competition; only the left argument of conditional rank gets smaller. -/
theorem chen_nominal_project_le {α : Type*} [Fintype α]
    (M : Matroid α) (hE : M.E = univ) (κ : ℕ)
    (D C T : ℕ → Set α) (h : ℕ) (Y U P O : Set α) (hY : Y ⊆ U)
    (hO : O ∩ Y ⊆ P) (ε : Fin 2) :
    nominalRankStatistic M hE κ D C T h Y P ε ≤
      nominalRankStatistic M hE κ D C T h U O ε := by
  unfold nominalRankStatistic
  apply Finset.sum_le_sum
  intro b _
  apply conditionalRank_mono_left
  rintro x ⟨⟨hx, hrest⟩, hxP⟩
  exact ⟨⟨hY hx, hrest⟩, fun hxO => hxP (hO ⟨hxO, hx⟩)⟩

/-- Writing the safe count with `Y` as domain and all focal draws is equivalent
 to writing it with the whole group as domain and draws intersected with `Y`. -/
theorem chen_safe_project {α : Type*} [Fintype α]
    (M : Matroid α) (hE : M.E = univ) (κ : ℕ)
    (D C T : ℕ → Set α) (h : ℕ) (Y U : Set α) (hY : Y ⊆ U) (ε : Fin 2) :
    safeLayerStatistic M hE κ D C T h Y (D h) ε =
      safeLayerStatistic M hE κ D C T h U (D h ∩ Y) ε := by
  unfold safeLayerStatistic
  apply Finset.sum_congr rfl
  intro b _
  congr 1
  ext x
  change ((x ∈ D h ∧ x ∈ Y ∧ _) ∧ _) ↔ (((x ∈ D h ∧ x ∈ Y) ∧ x ∈ U ∧ _) ∧ _)
  constructor
  · rintro ⟨⟨hd, hy, hr⟩, hex⟩
    exact ⟨⟨⟨hd, hy⟩, hY hy, hr⟩, hex⟩
  · rintro ⟨⟨⟨hd, hy⟩, _, hr⟩, hex⟩
    exact ⟨⟨hd, hy, hr⟩, hex⟩

end TightCorner
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
