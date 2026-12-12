/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import Submission.TightCorner.MixedTransfer

namespace TightCorner.Zen
open OAI.MatroidProphet OAI.MatroidProphet.Pivots Set Finset
variable {α : Type*} [Fintype α]

/-- Contract V before the spaced rank comparison. Only the remaining
common generators J are charged at full rank price. -/
theorem later_proxy (M : Matroid α) (hE : M.E = Set.univ)
    (κ : ℕ) (D C T : ℕ → Set α) (h later : ℕ)
    (U O test : Set α) (ε : Fin 2) (V J : Set α)
    (hj : ∀ k, guardedPath M hE κ D C (h+1+later) k ⊆
      M.closure ((guardedPath M hE κ D C (h+1) k ∪ V) ∪ J)) :
    proxyRank M hE κ D C T h U O test ε V ≤
      finalRankStatistic M hE κ D C T h (h+1+later) U O test ε + J.ncard := by
  let S : ℤ → Set α := fun b => unobservedBirthRegion M hE κ D C U O h b ∩ test
  let L := parityPoints (activation h) ε
  let X := guardedPath M hE κ D C (h+1)
  let Y := guardedPath M hE κ D C (h+1+later)
  let K := fun b => lowerCompetition M hE κ D C T b h
  have hX : Monotone X := guardedPath_mono M hE κ D C (h+1)
  have hlevel (b : ℤ) : X b ⊆ Y b := by
    have hm : Monotone (fun j => guardedPath M hE κ D C j b) :=
      monotone_nat_of_le_succ (fun j => (guarded_subset_nominal M hE κ D C j b).trans
        (nominal_subset_guarded M hE κ D C j b))
    exact hm (by omega : h+1 ≤ h+1+later)
  have hr := rankCost_spaced M J L (activation h-4) 1 (by dsimp [activation];omega)
    (fun b hb => by have := (mem_parityPoints _ _ _).mp hb; omega)
    (fun b hb => ((mem_parityPoints _ _ _).mp hb).2.1)
    (fun b hb c hc hbc => by
      have he := ((mem_parityPoints _ _ _).mp hb).2.2
      have hf := ((mem_parityPoints _ _ _).mp hc).2.2
      omega)
    (fun b => X b ∪ V) (fun b => X (b-2) ∪ K b ∪ V) (fun b => Y (b-2) ∪ K b ∪ V) S
    (fun _ _ hab => Set.union_subset_union (hX hab) Set.Subset.rfl)
    (fun b _ => Set.union_subset_union Set.subset_union_left Set.Subset.rfl)
    (fun b _ => Set.union_subset_union (Set.union_subset_union (hlevel _) Set.Subset.rfl) Set.Subset.rfl)
    (by
      intro b _
      refine Set.union_subset (Set.union_subset ?_ ?_) ?_
      · exact (hj _).trans (M.closure_mono (Set.union_subset_union
          (Set.union_subset_union Set.subset_union_left Set.Subset.rfl) Set.Subset.rfl))
      · exact fun e he => M.mem_closure_of_mem (Or.inl (Or.inl (Or.inr he))) (by simp [hE])
      · exact fun e he => M.mem_closure_of_mem (Or.inl (Or.inr he)) (by simp [hE]))
    (by
      intro b _
      refine Set.union_subset (Set.union_subset_union (Set.union_subset ?_ ?_) Set.Subset.rfl) ?_
      · exact hX (by omega)
      · exact ((lowerCompetition_subset_guarded M hE κ D C T b h).trans
          (guarded_subset_nominal M hE κ D C h b)).trans (nominal_subset_guarded M hE κ D C h b)
      · exact ((Set.inter_subset_left.trans (unobservedBirthRegion_subset M hE κ D C U O h b)).trans
          (nominal_subset_guarded M hE κ D C h b)).trans Set.subset_union_left)
  unfold L at hr
  rw [sum_parityPoints,sum_parityPoints] at hr
  have he (b : ParityWindow (activation h) ε) : S b.val.val =
      (nominalLayerSet M hE κ D C h U ε b \ O) ∩ test := by
    dsimp only [S]; rw [unobservedBirthRegion_eq_nominalLayer M hE κ _ _ h U O ε b]
  simp only [he] at hr
  exact hr.trans (add_le_add (Finset.sum_le_sum (fun _ _ => conditionalRank_antitone M _ Set.subset_union_left))
    (natRank_le_ncard M J))

end TightCorner.Zen
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
