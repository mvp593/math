/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import OAI.Probability.MatroidProphet.RankCost
import OAI.Probability.MatroidProphet.PathStatistics

/-!
# Instantiation of the checked nominal/guarded path resource accounting

The shared OpenAI source contains a stronger, policy-specific path rank-cost theorem than the
abstract telescoping lemma in `RankAccounting.lean`.  This specialization records the exact
algorithmic coefficient κ = 164 from the Chen construction, while keeping all path and generator
hypotheses explicit.
-/

open Finset
open OAI.MatroidProphet

namespace TightCorner

variable {α : Type*} [Fintype α]

/-- Path rank-cost bound at the Chen/record density threshold κ = 164.  The conclusion includes
both the guarded-path error terms and the future-generator budget. -/
theorem record_actual_path_rank_cost_finset
    (M : Matroid α) (hE : M.E = Set.univ)
    (D C T : ℕ → Set α) (h later : ℕ)
    (L : Finset ℤ) (lo hi : ℤ) (hlohi : lo ≤ hi)
    (hlo : ∀ b ∈ L, lo + 2 ≤ b) (hhi : ∀ b ∈ L, b ≤ hi)
    (hgap : ∀ b ∈ L, ∀ c ∈ L, b < c → b + 2 ≤ c)
    (S : ℤ → Set α) (hS : ∀ b, S b ⊆ nominalPath M hE 164 D C h b) :
    164 * (∑ b ∈ L, conditionalRank M (S b)
      (nominalPath M hE 164 D C h (b - 2) ∪ lowerCompetition M hE 164 D C T b h)) ≤
    164 * (∑ b ∈ L, conditionalRank M (S b)
      (guardedPath M hE 164 D C (h + 1 + later) (b - 2) ∪
        lowerCompetition M hE 164 D C T b h)) +
      164 * (C h).ncard +
        ∑ j ∈ range later, (164 * (C (h + 1 + j)).ncard + (D (h + 1 + j)).ncard) := by
  exact actual_path_rank_cost_finset M hE 164 (by norm_num) D C T h later
    L lo hi hlohi hlo hhi hgap S hS

/-- The full no-mask nominal statistic is charged to the corresponding future guarded
final-rank statistic plus the already certified path-cost error terms. -/
theorem nominalRankStatistic_le_final_path_cost
    {α : Type*} [Fintype α] [DecidableEq α]
    (M : Matroid α) (hE : M.E = Set.univ) (κ : ℕ) (hκ : 0 < κ)
    (D C T : ℕ → Set α) (h later : ℕ) (U : Set α) (ε : Fin 2) :
    κ * OAI.MatroidProphet.nominalRankStatistic M hE κ D C T h U ∅ ε ≤
      κ * OAI.MatroidProphet.finalRankStatistic M hE κ D C T h (h + 1 + later)
        U ∅ Set.univ ε +
        κ * (C h).ncard +
          ∑ j ∈ Finset.range later,
            (κ * (C (h + 1 + j)).ncard + (D (h + 1 + j)).ncard) := by
  have hcost := OAI.MatroidProphet.testRankStatistic_le_final_cost
    M hE κ hκ D C T h later U ∅ Set.univ ε
  have heq : OAI.MatroidProphet.testRankStatistic M hE κ D C T h U ∅ Set.univ ε =
      OAI.MatroidProphet.nominalRankStatistic M hE κ D C T h U ∅ ε := by
    simp [OAI.MatroidProphet.testRankStatistic,
      OAI.MatroidProphet.nominalRankStatistic, Set.inter_univ]
  rw [heq] at hcost
  exact hcost

end TightCorner
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
