/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import Submission.TightCorner.SoftRank
import Submission.TightCorner.Holes
import Submission.TightCorner.GuardedLater

namespace TightCorner.ChenPolicy
open OAI.MatroidProphet OAI.MatroidProphet.Pivots Finset
variable {n : ℕ}

private theorem boosted {H R Z C : ℝ}
    (hZ : (kappa : ℝ) * Z ≤ (kappa : ℝ) * R + C + (kappa : ℝ) * (4 / (K : ℝ)) * H)
    (hH : (tau : ℝ) * H ≤ (1 - (tau : ℝ)) * R) (hR : 0 ≤ R) :
    (kappa : ℝ) * (boost : ℝ) * Z ≤ (kappa : ℝ) * R + (boost : ℝ) * C := by
  norm_num [K,kappa,nu,tau,boost] at hZ hH ⊢
  linarith only [hZ,hH,hR]

/-- Redundancy-aware thinning. The deletion set may be selected after seeing the tests.
It suffices that the path charge is uniform in that set, and that each layer's
contracting set is insensitive to its own tests. -/
theorem soft_thinning {β : Type} [Fintype β] (M : Matroid (Fin n)) (hE : M.E = Set.univ)
    (S : β → Set (Fin n)) (P : β → Finset (Fin n) → Set (Fin n))
    (hP : ∀ b e, e ∈ S b → ∀ T, P b (insert e T) = P b T)
    (z : Finset (Fin n) → Finset (Fin n) → ℕ) (cost : ℕ)
    (hz : ∀ T W, kappa * z T W ≤ kappa *
      (∑ b, conditionalRank M (S b \ (W : Set (Fin n))) (P b T)) + cost) :
    (kappa : ℝ) * (boost : ℝ) * bitsExpectation (fun _ : Fin n => (tau : ℝ)) univ
        (fun T => robust (z T)) ≤
    (kappa : ℝ) * bitsExpectation (fun _ : Fin n => (tau : ℝ)) univ
        (fun T => ((∑ b, conditionalRank M (S b ∩ (T : Set (Fin n))) (P b T) : ℕ) : ℝ)) +
      (boost : ℝ) * cost := by
  classical
  let q := fun _ : Fin n => (tau : ℝ)
  have hp0 : 0 ≤ (tau : ℝ) := by norm_num [tau]
  have hp1 : (tau : ℝ) ≤ 1 := by norm_num [tau]
  let H := fun (b : β) (T : Finset (Fin n)) => holes M (S b) (P b T) (S b ∩ (T : Set (Fin n)))
  let R := fun (b : β) (T : Finset (Fin n)) => conditionalRank M (S b ∩ (T : Set (Fin n))) (P b T)
  have hZ (T : Finset (Fin n)) : (kappa : ℝ) * robust (z T) ≤
      (kappa : ℝ) * ((∑ b, R b T : ℕ) : ℝ) + cost +
        (kappa : ℝ) * (4 / (K : ℝ)) * ∑ b, ((H b T).card : ℝ) := by
    let W := univ.biUnion (fun b => H b T)
    have hcard : (W.card : ℝ) ≤ ∑ b, ((H b T).card : ℝ) := by
      exact_mod_cast (card_biUnion_le : W.card ≤ ∑ b, (H b T).card)
    have hr : kappa * z T W ≤ kappa * (∑ b, R b T) + cost := by
      refine (hz T W).trans (Nat.add_le_add_right (Nat.mul_le_mul_left _ (sum_le_sum ?_)) _)
      intro b _
      apply rank_after_deleting_holes M hE (S b) (P b T) (S b ∩ (T : Set (Fin n)))
      exact fun x hx => ⟨hx.1, fun h => hx.2 (mem_biUnion.mpr ⟨b, mem_univ _,h⟩)⟩
    have hr' : (kappa : ℝ) * z T W ≤ (kappa : ℝ) * ((∑ b, R b T : ℕ) : ℝ) + cost := by
      exact_mod_cast hr
    have hW : robust (z T) ≤ (z T W : ℝ) + 4 / (K : ℝ) * W.card := inf'_le _ (mem_univ W)
    refine (mul_le_mul_of_nonneg_left hW (Nat.cast_nonneg _)).trans ?_
    rw [mul_add, ← mul_assoc]
    exact add_le_add hr' (mul_le_mul_of_nonneg_left hcard (by norm_num [K, kappa, nu]))
  have hm := bitsExpectation_mono q (fun _ => hp0) (fun _ => hp1) univ (fun T _ => hZ T)
  simp only [bitsExpectation_add, bitsExpectation_mul_left, bitsExpectation_const] at hm
  refine boosted hm ?_ ?_
  · simp only [Nat.cast_sum, bitsExpectation_sum, mul_sum]
    exact sum_le_sum (fun b _ => holes_mean M hE _ hp0 hp1 (S b) (P b) (hP b))
  · exact bitsExpectation_nonneg _ (fun _ => hp0) (fun _ => hp1) _ (fun _ _ => Nat.cast_nonneg _)

theorem expected_soft_by_stage (M : Matroid (Fin n)) (hE : M.E = Set.univ)
    (D C : ℕ → Set (Fin n)) (G : ℕ → Finset (Fin n))
    (hG : Pairwise (fun i j => Disjoint (G i) (G j)))
    (h later : ℕ) (O : Set (Fin n)) (ε : Fin 2) :
    (kappa:ℝ) * (boost : ℝ) * bitsExpectation (fun _ : Fin n => (tau : ℝ)) univ (fun T =>
      robust (fun W : Finset (Fin n) => nominalRankStatistic M hE kappa D C
        (fun j => (T : Set (Fin n)) ∩ (G j : Set (Fin n))) h (G h) (O ∪ (W : Set (Fin n))) ε)) ≤
    (kappa:ℝ) * bitsExpectation (fun _ : Fin n => (tau : ℝ)) univ (fun T =>
      (finalRankStatistic M hE kappa D C (fun j => (T : Set (Fin n)) ∩ (G j : Set (Fin n))) h
        (h+1+later) (G h) O (T : Set (Fin n)) ε : ℝ)) +
      (boost : ℝ) * (kappa * stageGuardCost M hE kappa D C h h ε + ∑ j ∈ range later,
        (kappa * stageGuardCost M hE kappa D C h (h+1+j) ε + (D (h+1+j)).ncard) : ℕ) := by
  let S := fun b : ParityWindow (activation h) ε => nominalLayerSet M hE kappa D C h (G h) ε b \ O
  let P := fun (b : ParityWindow (activation h) ε) (T : Finset (Fin n)) =>
    guardedPath M hE kappa D C (h+1+later) (b.val.val - 2) ∪
      lowerCompetition M hE kappa D C (fun j => (T : Set (Fin n)) ∩ (G j : Set (Fin n))) b.val.val h
  refine soft_thinning M hE S P ?_ _ _ ?_
  · intro b e he T
    have heG := nominalLayerSet_subset M hE kappa D C h (G h) ε b he.1
    have hi := lowerCompetition_ignore_focal M hE kappa D C G hG b.val.val h T {e}
      (singleton_subset_iff.mpr heG)
    rw [union_singleton] at hi
    dsimp only [P]
    rw [hi]
  · intro T W
    have hn := testRankStatistic_le_final_cost_by_stage M hE kappa (by norm_num [kappa]) D C
      (fun j => (T : Set (Fin n)) ∩ (G j : Set (Fin n))) h later (G h)
      (O ∪ (W : Set (Fin n))) Set.univ ε
    rw [Nat.add_assoc] at hn
    have hd (B : Set (Fin n)) : B \ (O ∪ (W : Set (Fin n))) = (B \ O) \ (W : Set (Fin n)) := by
      ext x; simp only [Set.mem_diff, Set.mem_union]; tauto
    simpa only [testRankStatistic, nominalRankStatistic, finalRankStatistic, S, P, Set.inter_univ, hd] using hn

end TightCorner.ChenPolicy
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
