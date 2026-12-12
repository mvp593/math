/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import Submission.TightCorner.ChenRankPayoff
import Submission.OAI.Probability.MatroidProphet.GroupConditioning

namespace TightCorner.ChenPolicy
open Finset OAI.MatroidProphet OAI.MatroidProphet.MainAlgorithm
variable {n : ℕ}
noncomputable section

/-- Robust rank certificate, charging a deletion at 4/K instead of full rank. -/
def robust (z : Finset (Fin n) → ℕ) : ℝ :=
  univ.inf' univ_nonempty (fun W => (z W : ℝ) + 4 / (K : ℝ) * W.card)

def listedSoft (M : Matroid (Fin n)) (hE : M.E = Set.univ)
    (d : MainMasks n) (w : Fin n → Option ℤ) (h : ℕ) : ℝ :=
  robust (fun W : Finset (Fin n) => nominalRankStatistic M hE kappa (groupMask M d w d.D) (groupMask M d w d.C)
    (groupMask M d w d.T) h (groupMask M d w univ h)
    (((d.H ∪ d.D ∪ d.C : Finset (Fin n)) : Set (Fin n)) ∪ (W : Set (Fin n))) (boolParity d.odd))

def trueSoft (M : Matroid (Fin n)) (hE : M.E = Set.univ)
    (d : MainMasks n) (w : Fin n → Option ℤ) (i : ℤ) : ℝ :=
  if i ∈ groups M d w then listedSoft M hE d w ((groups M d w).idxOf i) else 0

def deleted (M : Matroid (Fin n)) (hE : M.E = Set.univ) (d : MainMasks n)
    (w : Fin n → Option ℤ) (i : ℤ) (ε : Fin 2) (W : Finset (Fin n)) : ℕ :=
  if i ∈ groups M d w then
    nominalRankStatistic M hE kappa (groupMask M d w d.D) (groupMask M d w d.C)
      (groupMask M d w d.T) ((groups M d w).idxOf i) (trueGroup M d w i : Set (Fin n))
      (((d.H ∪ d.D ∪ d.C : Finset (Fin n)) : Set (Fin n)) ∪ (W : Set (Fin n))) ε
  else 0

theorem soft_realized (M : Matroid (Fin n)) (hE : M.E = Set.univ) (m : MainMasks n)
    (w : Fin n → Option ℤ) (i : ℤ) : ∃ W : Finset (Fin n),
    trueSoft M hE m w i = (deleted M hE m w i (boolParity m.odd) W : ℝ) + 4 / (K : ℝ) * W.card := by
  by_cases hi : i ∈ groups M m w
  · simp only [trueSoft, deleted, if_pos hi, listedSoft,
      groupMask_at_key M m w Finset.univ _ i (groups_get?_idxOf M m w i hi), Finset.univ_inter]
    unfold robust
    obtain ⟨W,_,hW⟩ := exists_mem_eq_inf' univ_nonempty (fun W =>
      (deleted M hE m w i (boolParity m.odd) W : ℝ) + 4 / (K : ℝ) * W.card)
    simp only [deleted, if_pos hi] at hW
    exact ⟨W,hW⟩
  · exact ⟨∅, by simp [trueSoft, deleted, hi]⟩

end
end TightCorner.ChenPolicy
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
