/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
/- The parity-sensitive bound is due to Mathing Lab 56. This proof specializes
OpenAI’s rank-cost, own-guard, and conditional thinning lemmas. -/
import Submission.OAI.Probability.MatroidProphet.PathStatistics

namespace OAI.MatroidProphet
open Finset Set Pivots

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- At every stage use the layer endpoints of the focal group. -/
noncomputable def stageGuardCost (M : Matroid α) (hE : M.E = Set.univ) (κ : ℕ)
    (D C : ℕ → Set α) (h j : ℕ) (ε : Fin 2) : ℕ :=
  ∑ b ∈ parityPoints (activation h) ε, (ownGuards M hE κ D C j b).ncard

theorem stageGuardCost_both (M : Matroid α) (hE : M.E = Set.univ) (κ : ℕ)
    (D C : ℕ → Set α) (h j : ℕ) :
    stageGuardCost M hE κ D C h j 0 + stageGuardCost M hE κ D C h j 1 ≤ (C j).ncard :=
  ownGuards_both_parities M hE κ D C j (activation h)

/-- Density changes are bounded separately at each stage. Guard losses on both
parities can then be added with the same focal endpoint window throughout. -/
theorem rank_cost_by_stage (M : Matroid α) (hE : M.E = Set.univ)
    (κ : ℕ) (hκ : 0 < κ) (D C T : ℕ → Set α) (h later : ℕ)
    (L : Finset ℤ) (lo hi : ℤ) (hlohi : lo ≤ hi)
    (hlo : ∀ b ∈ L, lo+2 ≤ b) (hhi : ∀ b ∈ L, b ≤ hi)
    (hgap : ∀ b ∈ L, ∀ c ∈ L, b < c → b+2 ≤ c)
    (S : ℤ → Set α) (hS : ∀ b, S b ⊆ nominalPath M hE κ D C h b) :
    κ * (∑ b ∈ L, conditionalRank M (S b)
      (nominalPath M hE κ D C h (b-2) ∪ lowerCompetition M hE κ D C T b h)) ≤
    κ * (∑ b ∈ L, conditionalRank M (S b)
      (guardedPath M hE κ D C (h+1+later) (b-2) ∪ lowerCompetition M hE κ D C T b h)) +
      κ * (∑ b ∈ L, (ownGuards M hE κ D C h b).ncard) +
        ∑ r ∈ range later, (κ * (∑ b ∈ L, (ownGuards M hE κ D C (h+1+r) b).ncard) +
          (D (h+1+r)).ncard) := by
  let Z := fun (X : ℤ → Set α) => ∑ b ∈ L, conditionalRank M (S b)
    (X (b-2) ∪ lowerCompetition M hE κ D C T b h)
  let W := fun j => ∑ b ∈ L, (ownGuards M hE κ D C j b).ncard
  let X := guardedPath M hE κ D C
  let Y := nominalPath M hE κ D C
  have guard (j : ℕ) : Z (Y j) ≤ Z (X (j+1)) + W j := by
    dsimp only [Z, W, X, Y]
    rw [← sum_add_distrib]
    apply sum_le_sum
    intro b _
    exact ownGuard_step M hE κ D C j b _ _
  have gmono (b : ℤ) : Monotone (fun j => X j b) :=
    monotone_nat_of_le_succ (fun j => (guarded_subset_nominal M hE κ D C j b).trans
      (nominal_subset_guarded M hE κ D C j b))
  have density (j : ℕ) (hj : h+1 ≤ j) :
      κ * Z (X j) ≤ κ * Z (Y j) + (D j).ncard := by
    obtain ⟨J, _, hcard, τ, _, hgen⟩ := nominalPath_all_time_generators M hE κ hκ D C j
    have hspan (b : ℤ) : Y j b ⊆ M.closure (X j b ∪ J) := by
      dsimp only [Y, X]
      rw [hgen b]
      apply M.closure_subset_closure
      exact union_subset_union_right _ (fun _ he => he.1)
    have hYh (b : ℤ) : Y h b ⊆ X j b :=
      (nominal_subset_guarded M hE κ D C h b).trans (gmono b hj)
    have hr := rankCost_spaced M J L lo hi hlohi hlo hhi hgap (X j)
      (fun b => X j (b-2) ∪ lowerCompetition M hE κ D C T b h)
      (fun b => Y j (b-2) ∪ lowerCompetition M hE κ D C T b h) S
      (guardedPath_mono M hE κ D C j)
      (fun _ _ => Set.subset_union_left)
      (fun b _ => Set.union_subset_union_left _ (guarded_subset_nominal M hE κ D C j (b-2)))
      (by
        intro b _
        apply Set.union_subset
        · exact (hspan _).trans (M.closure_subset_closure (by
            rintro e (he | he)
            · exact Or.inl (Or.inl he)
            · exact Or.inr he))
        · intro e he
          exact M.mem_closure_of_mem (Or.inl (Or.inr he)) (by simp [hE]))
      (by
        intro b _
        apply Set.union_subset
        · apply Set.union_subset
          · exact guardedPath_mono M hE κ D C j (by omega)
          · exact (lowerCompetition_subset_guarded M hE κ D C T b h).trans (gmono b (by omega))
        · exact (hS b).trans (hYh b))
    change Z (X j) ≤ Z (Y j) + natRank M J at hr
    have hm := Nat.mul_le_mul_left κ hr
    rw [Nat.mul_add] at hm
    exact hm.trans (Nat.add_le_add_left ((Nat.mul_le_mul_left κ (natRank_le_ncard M J)).trans hcard) _)
  change κ * Z (Y h) ≤ κ * Z (X (h+1+later)) + κ * W h +
    ∑ r ∈ range later, (κ * W (h+1+r) + (D (h+1+r)).ncard)
  induction later with
  | zero =>
    simpa [Nat.mul_add] using Nat.mul_le_mul_left κ (guard h)
  | succ r ih =>
    let j := h+1+r
    have hd := density j (by dsimp [j]; omega)
    have hg := Nat.mul_le_mul_left κ (guard j)
    rw [Nat.mul_add] at hg
    rw [sum_range_succ]
    change κ * Z (Y h) ≤ κ * Z (X (j+1)) + κ * W h +
      ((∑ k ∈ range r, (κ * W (h+1+k) + (D (h+1+k)).ncard)) + (κ * W j + (D j).ncard))
    change κ * Z (Y h) ≤ κ * Z (X j) + κ * W h +
      ∑ k ∈ range r, (κ * W (h+1+k) + (D (h+1+k)).ncard) at ih
    omega

theorem testRankStatistic_le_final_cost_by_stage
    {α : Type u_1} [Fintype α] [DecidableEq α] (M : Matroid α) (hE : M.E = Set.univ)
    (κ : ℕ) (hκ : 0 < κ) (D C T : ℕ → Set α) (h later : ℕ)
    (U O test : Set α) (ε : Fin 2) :
    κ * testRankStatistic M hE κ D C T h U O test ε ≤
      κ * finalRankStatistic M hE κ D C T h (h+1+later) U O test ε +
        κ * stageGuardCost M hE κ D C h h ε +
          ∑ j ∈ range later, (κ * stageGuardCost M hE κ D C h (h+1+j) ε + (D (h+1+j)).ncard) := by
  let S : ℤ → Set α := fun b => unobservedBirthRegion M hE κ D C U O h b ∩ test
  have hc := rank_cost_by_stage M hE κ hκ D C T h later
    (parityPoints (activation h) ε) (activation h-4) 1
    (by dsimp [activation]; omega)
    (by intro b hb; have := (mem_parityPoints _ _ _).mp hb; omega)
    (by intro b hb; exact ((mem_parityPoints _ _ _).mp hb).2.1)
    (by
      intro b hb c hc hbc
      have hbm := ((mem_parityPoints _ _ _).mp hb).2.2
      have hcm := ((mem_parityPoints _ _ _).mp hc).2.2
      omega)
    S (fun b e he => unobservedBirthRegion_subset M hE κ D C U O h b he.1)
  rw [sum_parityPoints, sum_parityPoints] at hc
  have hS (b : ParityWindow (activation h) ε) : S b.val.val =
      (nominalLayerSet M hE κ D C h U ε b \ O) ∩ test := by
    dsimp [S]
    rw [unobservedBirthRegion_eq_nominalLayer M hE κ D C h U O ε b]
  simp_rw [hS] at hc
  exact hc

/-- `expected_nominal_to_final` with the own-guard cost restricted to layer bases. -/
theorem expected_nominal_to_final_by_stage (M : Matroid α) (hE : M.E = Set.univ)
    (κ : ℕ) (hκ : 0 < κ) (D C : ℕ → Set α) (G : ℕ → Finset α)
    (hG : Pairwise (fun i j => Disjoint (G i) (G j)))
    (h later : ℕ) (O : Set α) (ε : Fin 2) (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    (κ:ℝ) * t * bitsExpectation (fun _ : α => t) univ (fun T =>
      (nominalRankStatistic M hE κ D C (fun j => (T : Set α) ∩ (G j : Set α)) h (G h) O ε : ℝ)) ≤
    (κ:ℝ) * bitsExpectation (fun _ : α => t) univ (fun T =>
      (finalRankStatistic M hE κ D C (fun j => (T : Set α) ∩ (G j : Set α)) h
        (h+1+later) (G h) O (T : Set α) ε : ℝ)) +
      t * (κ * stageGuardCost M hE κ D C h h ε + ∑ j ∈ range later,
        (κ * stageGuardCost M hE κ D C h (h+1+j) ε + (D (h+1+j)).ncard) : ℕ) := by
  have ht := thinning_finalRankStatistic M hE κ D C G hG h (h+1+later) O ε t ht0 ht1
  have hp (T : Finset α) :
      (κ:ℝ) * (nominalRankStatistic M hE κ D C (fun j => (T : Set α) ∩ (G j : Set α))
        h (G h) O ε : ℝ) ≤
      (κ:ℝ) * (finalRankStatistic M hE κ D C (fun j => (T : Set α) ∩ (G j : Set α))
        h (h+1+later) (G h) O Set.univ ε : ℝ) +
        (κ * stageGuardCost M hE κ D C h h ε + ∑ j ∈ range later,
          (κ * stageGuardCost M hE κ D C h (h+1+j) ε + (D (h+1+j)).ncard) : ℕ) := by
    have hn := testRankStatistic_le_final_cost_by_stage M hE κ hκ D C
      (fun j => (T : Set α) ∩ (G j : Set α)) h later (G h) O Set.univ ε
    have htest : testRankStatistic M hE κ D C (fun j => (T : Set α) ∩ (G j : Set α))
        h (G h) O Set.univ ε = nominalRankStatistic M hE κ D C
        (fun j => (T : Set α) ∩ (G j : Set α)) h (G h) O ε := by
      simp only [testRankStatistic, nominalRankStatistic, Set.inter_univ]
    rw [htest, Nat.add_assoc] at hn
    exact_mod_cast hn
  have hm := bitsExpectation_mono (fun _ : α => t) (fun _ => ht0) (fun _ => ht1)
    univ (fun T _ => hp T)
  simp only [bitsExpectation_add, bitsExpectation_mul_left, bitsExpectation_const] at hm
  have hs := mul_le_mul_of_nonneg_left ht (Nat.cast_nonneg κ : (0:ℝ) ≤ κ)
  have hc := mul_le_mul_of_nonneg_left hm ht0
  nlinarith

/-- Two parity budgets share all guards. Density generators are allowed
once in each parity comparison. -/
theorem stageGuard_budgets_both (M : Matroid α) (hE : M.E = Set.univ)
    (κ : ℕ) (D C : ℕ → Set α) (h later : ℕ) :
    let budget := fun ε : Fin 2 => κ * stageGuardCost M hE κ D C h h ε +
      ∑ r ∈ range later, (κ * stageGuardCost M hE κ D C h (h+1+r) ε + (D (h+1+r)).ncard)
    budget 0 + budget 1 ≤ κ * (C h).ncard +
      ∑ r ∈ range later, (κ * (C (h+1+r)).ncard + 2 * (D (h+1+r)).ncard) := by
  dsimp only
  have hh := Nat.mul_le_mul_left κ (stageGuardCost_both M hE κ D C h h)
  rw [Nat.mul_add] at hh
  have hs : (∑ r ∈ range later, (κ * stageGuardCost M hE κ D C h (h+1+r) 0 +
        (D (h+1+r)).ncard)) +
      (∑ r ∈ range later, (κ * stageGuardCost M hE κ D C h (h+1+r) 1 +
        (D (h+1+r)).ncard)) ≤
      ∑ r ∈ range later, (κ * (C (h+1+r)).ncard + 2 * (D (h+1+r)).ncard) := by
    rw [← sum_add_distrib]
    apply sum_le_sum
    intro r _
    have hr := Nat.mul_le_mul_left κ (stageGuardCost_both M hE κ D C h (h+1+r))
    rw [Nat.mul_add] at hr
    omega
  omega

end OAI.MatroidProphet
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
