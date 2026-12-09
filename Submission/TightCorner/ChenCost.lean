/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import Submission.TightCorner.ChenRankPayoff
import Submission.OAI.Probability.MatroidProphet.GroupPayoff

namespace TightCorner.ChenPolicy
open OAI.MatroidProphet OAI.MatroidProphet.MainAlgorithm Finset
variable {n : ℕ}

/-- Keep the D mask in the budget for later groups: dropping it would charge
`1/κ` instead of the exact mean `ρ/κ` for every later label. -/
theorem chen_listed_cost_le_masks (M : Matroid (Fin n)) (d : MainMasks n)
    (w : Fin n → Option ℤ) {j : ℕ} {i : ℤ} (hi : (groups M d w)[j]? = some i) :
    kappa * (groupMask M d w d.C j).ncard +
      ∑ k ∈ range ((groups M d w).length - (j+1)),
        (kappa * (groupMask M d w d.C (j+1+k)).ncard +
          (groupMask M d w d.D (j+1+k)).ncard) ≤
    kappa * (d.C ∩ trueGroup M d w i).card +
      kappa * (d.C ∩ higherTrueGroups M d w i).card +
      (d.D ∩ higherTrueGroups M d w i).card := by
  classical
  let J := range ((groups M d w).length - (j+1))
  let high := higherTrueGroups M d w i
  have hj := (List.getElem?_eq_some_iff.mp hi).1
  have h (A : Finset (Fin n)) : (∑ k ∈ J, (groupMask M d w A (j+1+k)).ncard) ≤ (A ∩ high).card := by
    apply sum_groupMask_card_le M d w J (fun k => j+1+k)
      (by intro a _ b _ hab; change j+1+a = j+1+b at hab; omega)
    intro k hk
    have hk' := mem_range.mp hk
    exact groupMask_later_subset M d w A hi (by omega) (by omega)
  have hf : (groupMask M d w d.C j).ncard = (d.C ∩ trueGroup M d w i).card := by
    rw [groupMask_at_key M d w d.C j i hi, Set.ncard_coe_finset]
  rw [hf, sum_add_distrib, ← mul_sum]
  have hC := Nat.mul_le_mul_left kappa (h d.C)
  have hD := h d.D
  change _ ≤ _ at hC hD
  dsimp only [J, high] at hC hD
  omega

/-- The exact test marginal can now be averaged before the two other masks. -/
theorem chen_true_expected_nominal_to_final (M : Matroid (Fin n)) (hE : M.E = Set.univ)
    (d : MainMasks n) (w : Fin n → Option ℤ) (i : ℤ) :
    (t : ℝ) * (bitsExpectation (fun _ : Fin n => (t : ℝ)) univ
        (fun T => (trueZ M hE {d with T := T} w i : ℝ)) -
      ((d.C ∩ trueGroup M d w i).card + (d.C ∩ higherTrueGroups M d w i).card +
        ((d.D ∩ higherTrueGroups M d w i).card : ℝ) / kappa)) ≤
    bitsExpectation (fun _ : Fin n => (t : ℝ)) univ
      (fun T => (trueLambda M hE {d with T := T} w i : ℝ)) := by
  classical
  have ht0 : 0 ≤ (t : ℝ) := by norm_num [t]
  have ht1 : (t : ℝ) ≤ 1 := by norm_num [t]
  have hk : 0 < (kappa : ℝ) := by norm_num [kappa]
  by_cases hi : i ∈ groups M d w
  · let j := (groups M d w).idxOf i
    have hj : j < (groups M d w).length := List.idxOf_lt_length_of_mem hi
    have H := expected_listedZ_to_listedLambda M hE d w j hj (t : ℝ) ht0 ht1
    have hc := chen_listed_cost_le_masks M d w (groups_get?_idxOf M d w i hi)
    have hc' : ((kappa * (groupMask M d w d.C j).ncard +
      ∑ k ∈ range ((groups M d w).length - (j+1)),
        (kappa * (groupMask M d w d.C (j+1+k)).ncard +
          (groupMask M d w d.D (j+1+k)).ncard) : ℕ) : ℝ) ≤
      ((kappa * (d.C ∩ trueGroup M d w i).card +
        kappa * (d.C ∩ higherTrueGroups M d w i).card +
        (d.D ∩ higherTrueGroups M d w i).card : ℕ) : ℝ) := by exact_mod_cast hc
    have H' := H.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left hc' ht0))
    have hz (T : Finset (Fin n)) : trueZ M hE {d with T := T} w i =
        listedZ M hE {d with T := T} w j := by
      change (if i ∈ groups M d w then _ else 0) = _
      rw [if_pos hi]
      rfl
    have hl (T : Finset (Fin n)) : trueLambda M hE {d with T := T} w i =
        listedLambda M hE {d with T := T} w j := by
      change (if i ∈ groups M d w then _ else 0) = _
      rw [if_pos hi]
      rfl
    simp only [hz, hl]
    apply (mul_le_mul_iff_of_pos_left hk).mp
    push_cast at H'
    norm_num [kappa] at H' ⊢
    nlinarith only [H']
  · have hz (T : Finset (Fin n)) : trueZ M hE {d with T := T} w i = 0 := by
      change (if i ∈ groups M d w then _ else 0) = 0
      rw [if_neg hi]
    have hl (T : Finset (Fin n)) : trueLambda M hE {d with T := T} w i = 0 := by
      change (if i ∈ groups M d w then _ else 0) = 0
      rw [if_neg hi]
    simp only [hz, hl, Nat.cast_zero, bitsExpectation_const, zero_sub, mul_neg, neg_nonpos]
    exact mul_nonneg ht0 (by positivity)

end TightCorner.ChenPolicy
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
