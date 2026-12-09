/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import Submission.TightCorner.ChenSafety
import Submission.OAI.Probability.MatroidProphet.SafeStatistics

namespace TightCorner
open OAI.MatroidProphet Finset

attribute [local instance] Classical.propDecidable

/-- The activation correction is its rank, not the number of density draws.
Before averaging parity each nonloop outside the activation flat contributes
at least a half. No independence between the labels' safety events is used. -/
theorem chen_safeLayer_mean_of_half {α : Type*} [Fintype α] [DecidableEq α]
    (M : Matroid α) (hE : M.E = Set.univ) (κ : ℕ) (D : ℕ → Set α) (G : ℕ → Finset α)
    (hG : Pairwise (fun i j => Disjoint (G i) (G j))) (q : α → ℝ)
    (hq0 : ∀ e, 0 ≤ q e) (hq1 : ∀ e, q e ≤ 1)
    (h : ℕ) (U : Set α) (I : Finset α) (hIU : (I : Set α) ⊆ U) (hI : M.Indep (I : Set α))
    (hhalf : ∀ e ∈ I, e ∉ densityExpansion M hE κ (D h) (M.closure ∅) →
      (1 : ℝ) / 2 ≤ ∑ i ∈ range (pathHorizon h + 1),
        bitsExpectation q univ (pathExitSquare M hE κ D G q e h i)) :
    ((I.card : ℝ) - natRank M (densityExpansion M hE κ (D h) (M.closure ∅))) / 4 ≤
      bitsExpectation q univ (fun C => bitsExpectation q univ (fun T =>
        fairParityExpectation (fun parity => (safeLayerStatistic M hE κ D
          (fun i => (C : Set α) ∩ (G i : Set α)) (fun i => (T : Set α) ∩ (G i : Set α))
          h U (I : Set α) (boolParity parity) : ℝ)))) := by
  let Q := densityExpansion M hE κ (D h) (M.closure ∅)
  let J := I.filter (fun d => d ∈ Q)
  have hind : M.Indep (J : Set α) := hI.subset (coe_subset.mpr (filter_subset _ _))
  have hJQ : (J : Set α) ⊆ Q := fun d hd => (mem_filter.mp hd).2
  have hJ : J.card ≤ natRank M Q := by
    have he : natRank M (J : Set α) = J.card := by
      calc
        natRank M (J : Set α) = (J : Set α).ncard := by
          rw [natRank, hind.eRk_eq_encard, Set.ncard_def]
        _ = J.card := Set.ncard_coe_finset J
    rw [← he]
    exact natRank_mono M hJQ
  have hpoint (e : α) (he : e ∈ I) :
      (1 : ℝ) / 2 - (if e ∈ Q then 1 / 2 else 0) ≤
        bitsExpectation q univ (fun C => bitsExpectation q univ
          (safeEndpointCount M hE κ D G h e C)) := by
    by_cases hQ : e ∈ Q
    · rw [if_pos hQ, sub_self]
      apply bitsExpectation_nonneg q hq0 hq1
      intro C hC
      apply bitsExpectation_nonneg q hq0 hq1
      intro T hT
      unfold safeEndpointCount
      exact sum_nonneg (fun _ _ => by split_ifs <;> norm_num)
    · simp only [if_neg hQ, sub_zero]
      exact half_le_safeEndpointCount_of_square_sum M hE κ D G hG q hq0 hq1 h e
        (indep_not_loop M I hI he) hQ (hhalf e he hQ)
  have hsum := sum_le_sum hpoint
  have hc : (∑ e ∈ I, if e ∈ Q then (1 : ℝ) / 2 else 0) = (J.card : ℝ) / 2 := by
    rw [← sum_filter]; simp [J, nsmul_eq_mul, div_eq_mul_inv]
  rw [sum_sub_distrib, hc, sum_const, nsmul_eq_mul] at hsum
  have hpre : (∑ e ∈ I, bitsExpectation q univ (fun C => bitsExpectation q univ
        (safeEndpointCount M hE κ D G h e C))) =
      bitsExpectation q univ (fun C => bitsExpectation q univ (safeCountBeforeParity M hE κ D G h I C)) := by
    symm
    change bitsExpectation q univ (fun C => bitsExpectation q univ (fun T =>
      ∑ e ∈ I, safeEndpointCount M hE κ D G h e C T)) = _
    simp_rw [bitsExpectation_sum]
  rw [hpre] at hsum
  have heq : bitsExpectation q univ (fun C => bitsExpectation q univ (fun T =>
        fairParityExpectation (fun parity => (safeLayerStatistic M hE κ D
          (fun i => (C : Set α) ∩ (G i : Set α)) (fun i => (T : Set α) ∩ (G i : Set α))
          h U (I : Set α) (boolParity parity) : ℝ)))) =
      bitsExpectation q univ (fun C => bitsExpectation q univ
        (safeCountBeforeParity M hE κ D G h I C)) / 2 := by
    simp_rw [← safeSampleCount_eq_layerStatistic M hE κ D G h U I _ _ hIU
      (fun e he => indep_not_loop M I hI he), safeSampleCount_fair_parity, div_eq_mul_inv,
      bitsExpectation_mul_right]
  rw [heq]
  have hj : (J.card : ℝ) ≤ natRank M Q := by exact_mod_cast hJ
  linarith

end TightCorner
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
