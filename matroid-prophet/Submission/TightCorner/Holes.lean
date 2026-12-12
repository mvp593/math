/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import Submission.OAI.Probability.MatroidProphet.PathStatistics
import Submission.OAI.Probability.MatroidProphet.Pivots.Greedy
import Submission.OAI.Probability.MatroidProphet.WeightedPayoff

namespace TightCorner
open OAI.MatroidProphet OAI.MatroidProphet.Pivots Finset
noncomputable section
variable {α : Type*} [Fintype α] [DecidableEq α]

def holes (M : Matroid α) (S P A : Set α) : Finset α := by
  classical
  exact univ.filter (fun x => x ∈ S ∧ x ∉ M.closure (P ∪ A))

theorem rank_after_deleting_holes (M : Matroid α) (hE : M.E = Set.univ)
    (S P A X : Set α) (h : ∀ x ∈ X, x ∈ S ∧ x ∉ holes M S P A) :
    conditionalRank M X P ≤ conditionalRank M A P := by
  have hc : X ⊆ M.closure (P ∪ A) := by
    intro x hx
    by_contra hn
    exact (h _ hx).2 (by simp [holes, (h _ hx).1, hn])
  have hP : P ⊆ M.closure (P ∪ A) := Set.subset_union_left.trans (M.subset_closure _ (by simp [hE]))
  have hr := natRank_mono M (Set.union_subset hc hP)
  rw [natRank_closure, Set.union_comm P A] at hr
  exact Nat.sub_le_sub_right hr _

private def budget (M : Matroid α) (p : ℝ) (S P A : Set α) : ℝ :=
  (1-p) * conditionalRank M A P - p * (holes M S P A).card

private theorem flip (M : Matroid α) (hE : M.E = Set.univ) (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (S P A : Set α) (e : α) :
    budget M p S P A ≤ (1-p) * budget M p (insert e S) P A +
      p * budget M p (insert e S) P (insert e A) := by
  classical
  have h1 : holes M (insert e S) P (insert e A) ⊆ holes M S P A := by
    intro x hx
    simp only [holes, mem_filter] at hx
    obtain ⟨_, hS, hn⟩ := hx
    refine mem_filter.mpr ⟨mem_univ _, ?_, ?_⟩
    · rcases hS with rfl | h
      · exact (hn (M.mem_closure_of_mem (Or.inr (Or.inl rfl)) (by simp [hE]))).elim
      · exact h
    · exact fun h => hn (M.closure_mono (Set.union_subset_union Set.Subset.rfl (Set.subset_insert _ _)) h)
  have h1' : ((holes M (insert e S) P (insert e A)).card : ℝ) ≤ (holes M S P A).card := by
    exact_mod_cast card_le_card h1
  have heA : conditionalRank M (insert e A) P =
      conditionalRank M A P + conditionalRank M {e} (P ∪ A) := by
    rw [← conditionalRank_union_chain, Set.union_singleton]
  have hpp := sub_nonneg.mpr hp1
  unfold budget
  rw [heA, Nat.cast_add]
  by_cases he : e ∈ M.closure (P ∪ A)
  · have h0 : holes M (insert e S) P A ⊆ holes M S P A := by
      intro x hx
      simp only [holes, mem_filter] at hx
      obtain ⟨_, hS, hn⟩ := hx
      exact mem_filter.mpr ⟨mem_univ _, (show x = e ∨ x ∈ S from hS).resolve_left (fun h => hn (h ▸ he)), hn⟩
    have h0' : ((holes M (insert e S) P A).card : ℝ) ≤ (holes M S P A).card := by
      exact_mod_cast card_le_card h0
    rw [conditionalRank_singleton_of_mem_closure M _ he, Nat.cast_zero]
    linarith only [mul_le_mul_of_nonneg_left h0' (mul_nonneg hpp hp0), mul_le_mul_of_nonneg_left h1' (sq_nonneg p)]
  · have h0 : holes M (insert e S) P A ⊆ insert e (holes M S P A) := by
      intro x hx
      simp only [holes, mem_filter] at hx
      obtain ⟨_, hS, hn⟩ := hx
      rcases hS with rfl | h
      · exact mem_insert_self ..
      · exact mem_insert_of_mem (mem_filter.mpr ⟨mem_univ _, h, hn⟩)
    have h0' : ((holes M (insert e S) P A).card : ℝ) ≤ (holes M S P A).card + 1 := by
      exact_mod_cast (card_le_card h0).trans (card_insert_le _ _)
    rw [conditionalRank_singleton_of_notMem_closure M _ (by simp [hE]) he, Nat.cast_one]
    linarith only [mul_le_mul_of_nonneg_left h0' (mul_nonneg hpp hp0), mul_le_mul_of_nonneg_left h1' (sq_nonneg p)]

/-- The expected number of holes costs (1-p)/p per unit of tested rank.
The contracting flat may itself depend on every nonfocal test. -/
theorem holes_mean (M : Matroid α) (hE : M.E = Set.univ) (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (S : Set α) (P : Finset α → Set α) (hP : ∀ e ∈ S, ∀ T, P (insert e T) = P T) :
    p * bitsExpectation (fun _ : α => p) univ
      (fun T => ((holes M S (P T) (S ∩ (T : Set α))).card : ℝ)) ≤
    (1-p) * bitsExpectation (fun _ : α => p) univ
      (fun T => (conditionalRank M (S ∩ (T : Set α)) (P T) : ℝ)) := by
  classical
  let q := fun _ : α => p
  let f (V : Set α) (T : Finset α) := budget M p V (P T) (V ∩ (T : Set α))
  have aux (V : Finset α) (hv : (V : Set α) ⊆ S) : 0 ≤ bitsExpectation q univ (f V) := by
    induction V using Finset.induction_on with
    | empty => simp [f, budget, holes, conditionalRank, bitsExpectation_const]
    | @insert e V he ih =>
      have hm := ih (fun x hx => hv (mem_insert_of_mem hx))
      refine hm.trans ?_
      let U := univ.erase e
      have hu : insert e U = univ := insert_erase (mem_univ _)
      have step (W : Set α) : bitsExpectation q univ (f W) =
          bitsExpectation q U (fun T => (1-p) * f W T + p * f W (insert e T)) := by
        rw [← hu, bitsExpectation_insert q U e (notMem_erase e univ), bitsExpectation_add,
          bitsExpectation_mul_left, bitsExpectation_mul_left]
      rw [step, step, coe_insert]
      apply bitsExpectation_mono _ (fun _ => hp0) (fun _ => hp1)
      intro T hT
      have heT : e ∉ T := fun hh => (notMem_erase e univ) (hT hh)
      have hs : (V : Set α) ∩ ↑(insert e T) = (V : Set α) ∩ ↑T := by
        ext x; by_cases hx : x = e <;> simp [hx, he]
      have ha : (insert e (V : Set α)) ∩ ↑T = (V : Set α) ∩ ↑T := by
        ext x; by_cases hx : x = e <;> simp [hx, heT]
      have hb : (insert e (V : Set α)) ∩ ↑(insert e T) = insert e ((V : Set α) ∩ ↑T) := by
        ext x; by_cases hx : x = e <;> simp [hx]
      dsimp only [f]
      rw [hP e (hv (mem_insert_self ..)) T, hs, ha, hb]
      linarith only [flip M hE p hp0 hp1 (V : Set α) (P T) ((V : Set α) ∩ ↑T) e]
  have hm := aux S.toFinset (by simp)
  rw [Set.coe_toFinset] at hm
  simp only [f, q, budget, bitsExpectation_sub, bitsExpectation_mul_left, sub_nonneg] at hm
  exact hm

end
end TightCorner
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
