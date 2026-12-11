/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
/- Adapted from Max Petersen’s ChenCost and ChenCost (Apache-2.0).
The later-guard accounting follows the parity principle of Mathing Lab 56. -/
import Submission.TightCorner.ChenCost
import Submission.OAI.Probability.MatroidProphet.Algorithm.Mean
import Submission.TightCorner.GuardedLater

namespace TightCorner.ChenPolicy
open Finset OAI.MatroidProphet OAI.MatroidProphet.MainAlgorithm
variable {n : ℕ}

theorem expected_listed_by_stage (M : Matroid (Fin n)) (hE : M.E = Set.univ)
    (d : MainMasks n) (w : Fin n → Option ℤ) (h : ℕ) (hh : h < (groups M d w).length)
    (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    (kappa : ℝ) * p * bitsExpectation (fun _ : Fin n => p) univ
      (fun T => (listedZ M hE {d with T := T} w h : ℝ)) ≤
    (kappa : ℝ) * bitsExpectation (fun _ : Fin n => p) univ
      (fun T => (listedLambda M hE {d with T := T} w h : ℝ)) +
    p * (kappa * stageGuardCost M hE kappa (groupMask M d w d.D) (groupMask M d w d.C) h h (boolParity d.odd) +
      ∑ j ∈ range ((groups M d w).length - (h+1)),
        (kappa * stageGuardCost M hE kappa (groupMask M d w d.D) (groupMask M d w d.C) h (h+1+j) (boolParity d.odd) +
          (groupMask M d w d.D (h+1+j)).ncard) : ℕ) := by
  let later := (groups M d w).length - (h+1)
  have hfinal : h+1+later = (groups M d w).length := by dsimp [later]; omega
  have hb := expected_nominal_to_final_by_stage M hE kappa (by norm_num [kappa])
    (groupMask M d w d.D) (groupMask M d w d.C) (pathGroups M d w)
    (pathGroups_disjoint M d w) h later
    ((d.H ∪ d.D ∪ d.C : Finset (Fin n)) : Set (Fin n)) (boolParity d.odd) p hp0 hp1
  have hmask (T : Finset (Fin n)) :
      groupMask M {d with T := T} w T =
        fun j => (T : Set (Fin n)) ∩ (pathGroups M d w j : Set (Fin n)) := by
    funext j
    exact groupMask_eq_inter M d w T j
  have hg (T : Finset (Fin n)) : groups M {d with T := T} w = groups M d w := rfl
  have hm (T S : Finset (Fin n)) : groupMask M {d with T := T} w S = groupMask M d w S := rfl
  simpa only [listedZ, listedLambda, hmask, hm, hg, pathGroups_coe, hfinal, later] using hb

theorem chen_listed_cost_le_masks_twice_density (M : Matroid (Fin n)) (d : MainMasks n)
    (w : Fin n → Option ℤ) {j : ℕ} {i : ℤ} (hi : (groups M d w)[j]? = some i) :
    kappa * (groupMask M d w d.C j).ncard +
      ∑ k ∈ range ((groups M d w).length - (j+1)),
        (kappa * (groupMask M d w d.C (j+1+k)).ncard +
          2 * (groupMask M d w d.D (j+1+k)).ncard) ≤
    kappa * (d.C ∩ trueGroup M d w i).card +
      kappa * (d.C ∩ higherTrueGroups M d w i).card +
      2 * (d.D ∩ higherTrueGroups M d w i).card := by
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
  rw [hf, sum_add_distrib, ← mul_sum, ← mul_sum]
  have hC := Nat.mul_le_mul_left kappa (h d.C)
  have hD := Nat.mul_le_mul_left 2 (h d.D)
  change _ ≤ _ at hC hD
  dsimp only [J, high] at hC hD
  omega

theorem chen_true_expected_by_parity (M : Matroid (Fin n)) (hE : M.E = Set.univ)
    (d : MainMasks n) (w : Fin n → Option ℤ) (i : ℤ) :
    (t : ℝ) * (bitsExpectation (fun _ : Fin n => (t : ℝ)) univ
        (fun T => fairParityExpectation (fun p =>
          (trueZ M hE {d with T := T, odd := p} w i : ℝ))) -
      (((d.C ∩ trueGroup M d w i).card : ℝ) / 2 +
        ((d.C ∩ higherTrueGroups M d w i).card : ℝ) / 2 +
        ((d.D ∩ higherTrueGroups M d w i).card : ℝ) / kappa)) ≤
    bitsExpectation (fun _ : Fin n => (t : ℝ)) univ
        (fun T => fairParityExpectation (fun p =>
          (trueLambda M hE {d with T := T, odd := p} w i : ℝ))) := by
  classical
  have ht0 : 0 ≤ (t : ℝ) := by norm_num [t]
  have ht1 : (t : ℝ) ≤ 1 := by norm_num [t]
  by_cases hi : i ∈ groups M d w
  · let j := (groups M d w).idxOf i
    let r := (groups M d w).length - (j+1)
    let D := groupMask M d w d.D
    let C := groupMask M d w d.C
    let E := fun ε : Fin 2 => kappa * stageGuardCost M hE kappa D C j j ε +
      ∑ z ∈ range r, (kappa * stageGuardCost M hE kappa D C j (j+1+z) ε + (D (j+1+z)).ncard)
    let Z := fun p : Bool => bitsExpectation (fun _ : Fin n => (t : ℝ)) univ
      (fun T => (trueZ M hE {d with T := T, odd := p} w i : ℝ))
    let F := fun p : Bool => bitsExpectation (fun _ : Fin n => (t : ℝ)) univ
      (fun T => (trueLambda M hE {d with T := T, odd := p} w i : ℝ))
    have hj : j < (groups M d w).length := List.idxOf_lt_length_of_mem hi
    have per (p : Bool) : (kappa : ℝ) * (t : ℝ) * Z p ≤
        (kappa : ℝ) * F p + (t : ℝ) * (E (boolParity p) : ℝ) := by
      have hh := expected_listed_by_stage M hE {d with odd := p} w j hj (t : ℝ) ht0 ht1
      have hz (T : Finset (Fin n)) : trueZ M hE {d with T := T, odd := p} w i =
          listedZ M hE {{d with odd := p} with T := T} w j := by
        change (if i ∈ groups M d w then _ else 0) = _
        rw [if_pos hi]
        rfl
      have hf (T : Finset (Fin n)) : trueLambda M hE {d with T := T, odd := p} w i =
          listedLambda M hE {{d with odd := p} with T := T} w j := by
        change (if i ∈ groups M d w then _ else 0) = _
        rw [if_pos hi]
        rfl
      dsimp only [Z, F]
      simp only [hz, hf]
      exact hh
    have hb : E 0 + E 1 ≤ kappa * (d.C ∩ trueGroup M d w i).card +
        kappa * (d.C ∩ higherTrueGroups M d w i).card + 2 * (d.D ∩ higherTrueGroups M d w i).card :=
      (stageGuard_budgets_both M hE kappa D C j r).trans
        (chen_listed_cost_le_masks_twice_density M d w (groups_get?_idxOf M d w i hi))
    have hbR : (E 0 : ℝ) + (E 1 : ℝ) ≤ (kappa : ℝ) * (d.C ∩ trueGroup M d w i).card +
        (kappa : ℝ) * (d.C ∩ higherTrueGroups M d w i).card + 2 * (d.D ∩ higherTrueGroups M d w i).card := by
      exact_mod_cast hb
    have hh := mul_le_mul_of_nonneg_left hbR ht0
    have hfalse := per false
    have htrue := per true
    rw [bitsExpectation_fairParity, bitsExpectation_fairParity]
    change (t : ℝ) * ((Z false + Z true) / 2 -
      (((d.C ∩ trueGroup M d w i).card : ℝ) / 2 +
        ((d.C ∩ higherTrueGroups M d w i).card : ℝ) / 2 +
        ((d.D ∩ higherTrueGroups M d w i).card : ℝ) / kappa)) ≤ (F false + F true) / 2
    change (kappa : ℝ) * (t : ℝ) * Z false ≤ (kappa : ℝ) * F false + (t : ℝ) * (E 0 : ℝ) at hfalse
    change (kappa : ℝ) * (t : ℝ) * Z true ≤ (kappa : ℝ) * F true + (t : ℝ) * (E 1 : ℝ) at htrue
    norm_num [kappa] at hfalse htrue hh ⊢
    linarith only [hfalse, htrue, hh]
  · have hz (T : Finset (Fin n)) (p : Bool) : trueZ M hE {d with T := T, odd := p} w i = 0 := by
      change (if i ∈ groups M d w then _ else 0) = 0
      rw [if_neg hi]
    have hf (T : Finset (Fin n)) (p : Bool) : trueLambda M hE {d with T := T, odd := p} w i = 0 := by
      change (if i ∈ groups M d w then _ else 0) = 0
      rw [if_neg hi]
    simp only [hz, hf, Nat.cast_zero, fairParityExpectation_const, bitsExpectation_const,
      zero_sub, mul_neg, neg_nonpos]
    exact mul_nonneg ht0 (by positivity)

end TightCorner.ChenPolicy
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
