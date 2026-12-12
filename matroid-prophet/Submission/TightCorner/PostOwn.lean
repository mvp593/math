/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import Submission.OAI.Probability.MatroidProphet.PathStatistics

/- Adapted from the OpenAI proof's OwnGuard and PathStatistics files.
Here the starting flat already includes the focal guards. -/
namespace TightCorner.Zen
open OAI.MatroidProphet OAI.MatroidProphet.Pivots Set Finset
variable {α : Type*} [Fintype α]

theorem post_own_cost (M : Matroid α) (hE : M.E = Set.univ)
    (κ : ℕ) (hκ : 0 < κ) (D C T : ℕ → Set α) (h later : ℕ)
    (L : Finset ℤ) (lo hi : ℤ) (hlohi : lo ≤ hi)
    (hlo : ∀ b ∈ L, lo+2 ≤ b) (hhi : ∀ b ∈ L, b ≤ hi)
    (hgap : ∀ b ∈ L, ∀ c ∈ L, b < c → b+2 ≤ c)
    (S : ℤ → Set α) (hS : ∀ b, S b ⊆ nominalPath M hE κ D C h b) :
    κ * (∑ b ∈ L, conditionalRank M (S b)
      (guardedPath M hE κ D C (h+1) (b-2) ∪ lowerCompetition M hE κ D C T b h)) ≤
    κ * (∑ b ∈ L, conditionalRank M (S b)
      (guardedPath M hE κ D C (h+1+later) (b-2) ∪ lowerCompetition M hE κ D C T b h)) +
        ∑ j ∈ range later, (κ * (C (h+1+j)).ncard + (D (h+1+j)).ncard) := by
  obtain ⟨J, hJcost, hJ⟩ := exists_higherPathBudget M hE κ hκ D C h later
  have hlevel (b : ℤ) : guardedPath M hE κ D C (h+1) b ⊆
      guardedPath M hE κ D C (h+1+later) b := by
    have hm : Monotone (fun j => guardedPath M hE κ D C j b) :=
      monotone_nat_of_le_succ (fun j => (guarded_subset_nominal M hE κ D C j b).trans
        (nominal_subset_guarded M hE κ D C j b))
    exact hm (by omega)
  have hr := rankCost_spaced M J L lo hi hlohi hlo hhi hgap
    (guardedPath M hE κ D C (h+1))
    (fun b => guardedPath M hE κ D C (h+1) (b-2) ∪ lowerCompetition M hE κ D C T b h)
    (fun b => guardedPath M hE κ D C (h+1+later) (b-2) ∪ lowerCompetition M hE κ D C T b h)
    S (guardedPath_mono M hE κ D C (h+1))
    (fun _ _ => Set.subset_union_left)
    (fun b _ => Set.union_subset_union_left _ (hlevel _))
    (by
      intro b hb
      apply Set.union_subset
      · exact (hJ _).trans (M.closure_subset_closure (by
          intro e he
          rcases he with he | he
          · exact Or.inl (Or.inl he)
          · exact Or.inr he))
      · intro e he
        exact M.mem_closure_of_mem (Or.inl (Or.inr he)) (by simp [hE]))
    (by
      intro b hb
      apply Set.union_subset
      · apply Set.union_subset
        · exact guardedPath_mono M hE κ D C (h+1) (by omega)
        · exact ((lowerCompetition_subset_guarded M hE κ D C T _ h).trans
            (guarded_subset_nominal M hE κ D C h _)).trans (nominal_subset_guarded M hE κ D C h _)
      · exact (hS _).trans (nominal_subset_guarded M hE κ D C h _))
  have hmul := Nat.mul_le_mul_left κ hr
  simp only [Nat.mul_add] at hmul
  have hcard := natRank_le_ncard M J
  have hbound := (Nat.mul_le_mul_left κ hcard).trans hJcost
  omega

theorem later_cost
    (M : Matroid α) (hE : M.E = Set.univ)
    (κ : ℕ) (hκ : 0 < κ) (D C T : ℕ → Set α) (h later : ℕ)
    (U O test : Set α) (ε : Fin 2) :
    κ * finalRankStatistic M hE κ D C T h (h+1) U O test ε ≤
      κ * finalRankStatistic M hE κ D C T h (h+1+later) U O test ε +
          ∑ j ∈ range later, (κ * (C (h+1+j)).ncard + (D (h+1+j)).ncard) := by
  let S : ℤ → Set α := fun b => unobservedBirthRegion M hE κ D C U O h b ∩ test
  have hc := post_own_cost M hE κ hκ D C T h later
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

end TightCorner.Zen
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
