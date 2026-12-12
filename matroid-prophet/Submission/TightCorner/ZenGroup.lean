/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import Submission.TightCorner.ChenListedResource
import Submission.TightCorner.ChenCost
import Submission.TightCorner.PostOwn
import Submission.TightCorner.MixedTransfer

namespace TightCorner.ChenPolicy
open OAI.MatroidProphet OAI.MatroidProphet.MainAlgorithm Finset TightCorner.Zen
noncomputable section
variable {n : ℕ} (M : Matroid (Fin n)) (hE : M.E = Set.univ) (d : MainMasks n)
  (w : Fin n → Option ℤ) (i : ℤ)
set_option maxHeartbeats 1600000

private def liveGroups (j : ℕ) := pathGroups M d w j \ d.D

private theorem live_mask (C : Finset (Fin n)) :
    mask (liveGroups M d w) C = groupMask M d w (C \ d.D) := by
  funext j
  rw [groupMask_eq_inter]
  ext e
  simp only [mask,liveGroups,Set.mem_inter_iff,mem_coe,mem_sdiff]
  tauto

private theorem listed_later {j : ℕ} (hj : (groups M d w)[j]? = some i)
    (C T : Finset (Fin n)) (a : Bool) :
    let G := liveGroups M d w
    let high := higherTrueGroups M d w i
    let m : MainMasks n := ⟨d.H,d.D,C \ d.D,T \ d.D,a⟩
    (finalRankStatistic M hE kappa (groupMask M d w d.D) (mask G C) (mask G T) j (j+1)
      (G j) C T (boolParity a) : ℝ) ≤ (listedLambda M hE m w j : ℝ) +
      ((((C \ d.D) ∩ high).card : ℝ) + ((d.D ∩ high).card : ℝ) / kappa) := by
  intro G high m
  let l := (groups M d w).length - (j+1)
  have hlen : j+1+l = (groups M d w).length := by
    have := (List.getElem?_eq_some_iff.mp hj).1; unfold l; omega
  have hr := later_cost M hE kappa (by norm_num [kappa]) (groupMask M d w d.D) (mask G C) (mask G T)
    j l (G j) C T (boolParity a)
  rw [hlen] at hr
  rw [show mask G C = _ from live_mask M d w C,show mask G T = _ from live_mask M d w T] at hr ⊢
  have he : finalRankStatistic M hE kappa (groupMask M d w d.D) (groupMask M d w (C \ d.D))
      (groupMask M d w (T \ d.D)) j (groups M d w).length (G j) C T (boolParity a) =
      listedLambda M hE m w j := by
    unfold listedLambda finalRankStatistic
    apply sum_congr rfl
    intro b _
    congr 1
    ext e
    have hg : (G j : Set (Fin n)) = groupMask M d w univ j \ (d.D : Set (Fin n)) := by
      rw [show G j = pathGroups M d w j \ d.D from rfl,coe_sdiff,pathGroups_coe]
    have hm : groupMask M m w univ j = groupMask M d w univ j := rfl
    have ho : m.H = d.H := rfl
    have hn : e ∈ groupMask M d w univ j → e ∉ d.H := fun he => he.2.1.2.1
    simp only [nominalLayerSet,Set.mem_inter_iff,Set.mem_sdiff,Set.mem_ofPred_eq,hg,hm,ho,
      show m.D = d.D from rfl,show m.C = C \ d.D from rfl,show m.T = T \ d.D from rfl,
      mem_coe,mem_sdiff,mem_union,show groupMask M m w = groupMask M d w from rfl]
    tauto
  rw [he] at hr
  have hc := chen_listed_cost_le_masks M m w (j := j) (i := i) hj
  have hf := hr.trans (Nat.add_le_add_left hc _)
  have hf' := (Nat.cast_le (α := ℝ)).mpr hf
  simp only [Nat.cast_add,Nat.cast_mul] at hf'
  apply le_of_mul_le_mul_left _ (by norm_num [kappa] : (0:ℝ) < kappa)
  refine hf'.trans_eq ?_
  rw [mul_add,mul_add,mul_div_cancel₀ _ (by norm_num [kappa] : (kappa:ℝ) ≠ 0)]
  rfl

private theorem parity_cost (α β cost x y : ℝ) (h0 : α ≤ x + cost) (h1 : β ≤ y + cost) :
    (α + β) / 2 ≤ (x + y) / 2 + cost := by linear_combination h0 / 2 + h1 / 2

theorem group_transfer (Y : Finset (Fin n)) (hY : Y ⊆ trueGroup M d w i) :
    let ET := bitsExpectation (fun _ : Fin n => (tau : ℝ)) univ
    let high := higherTrueGroups M d w i
    (tau : ℝ) / 4 * ET (fun C => ((listedMiss M hE ⟨d.H,d.D,C \ d.D,∅,false⟩ w i Y).card : ℝ)) ≤
    ET (fun C => ET (fun T => fairParityExpectation (fun a =>
      (trueLambda M hE ⟨d.H,d.D,C \ d.D,T \ d.D,a⟩ w i : ℝ)))) +
    ET (fun C => (((C \ d.D) ∩ high).card : ℝ) + ((d.D ∩ high).card : ℝ) / kappa) := by
  classical
  intro ET high
  let q := fun _ : Fin n => (tau : ℝ)
  have hp0 : 0 ≤ (tau : ℝ) := by norm_num [tau]
  have hp1 : (tau : ℝ) ≤ 1 := by norm_num [tau]
  let G := liveGroups M d w
  let D := groupMask M d w d.D
  let j := (groups M d w).idxOf i
  let cost := fun C : Finset (Fin n) => (((C \ d.D) ∩ high).card : ℝ) + ((d.D ∩ high).card : ℝ) / kappa
  have hG : Pairwise (fun r s => Disjoint (G r) (G s)) := fun r s hrs =>
    (pathGroups_disjoint M d w hrs).mono sdiff_subset sdiff_subset
  by_cases hi : i ∈ groups M d w
  · have hj : (groups M d w)[j]? = some i := groups_get?_idxOf M d w i hi
    have hy (e : Fin n) (he : e ∈ Y) (hn : e ∉ D j) : e ∈ G j := by
      have he' : e ∈ pathGroups M d w j := by
        rw [← mem_coe,pathGroups_coe,groupMask_at_key M d w univ j i hj,univ_inter]
        exact hY he
      refine mem_sdiff.mpr ⟨he',fun hd => hn ?_⟩
      unfold D
      rw [groupMask_at_key M d w d.D j i hj]; exact mem_inter.mpr ⟨hd,hY he⟩
    have hm (C : Finset (Fin n)) : listedMiss M hE ⟨d.H,d.D,C \ d.D,∅,false⟩ w i Y =
        misses M hE kappa D (mask G C) j Y (mask G C j) := by
      rw [listedMiss,ite_eq_left (show i ∈ groups M ⟨d.H,d.D,C \ d.D,∅,false⟩ w from hi),
        show mask G C = _ from live_mask M d w C]
      rfl
    have hl (C T : Finset (Fin n)) (a : Bool) :
        (finalRankStatistic M hE kappa D (mask G C) (mask G T) j (j+1) (G j) C T (boolParity a) : ℝ) ≤
        (trueLambda M hE ⟨d.H,d.D,C \ d.D,T \ d.D,a⟩ w i : ℝ) + cost C := by
      rw [trueLambda,ite_eq_left (show i ∈ groups M ⟨d.H,d.D,C \ d.D,T \ d.D,a⟩ w from hi)]
      exact listed_later M hE d w i hj C T a
    simp_rw [hm]
    refine (mixed_transfer M hE kappa D G j (tau : ℝ) hG hp0 hp1 Y hy).trans ?_
    unfold ET
    rw [← bitsExpectation_add]
    apply bitsExpectation_mono q (fun _ => hp0) (fun _ => hp1)
    intro C _
    refine le_trans (bitsExpectation_mono q (fun _ => hp0) (fun _ => hp1) univ (fun T _ =>
      parity_cost _ _ _ _ _ (hl C T false) (hl C T true))) ?_
    rw [bitsExpectation_add,bitsExpectation_const]; exact le_rfl
  · have hm (C : Finset (Fin n)) : listedMiss M hE ⟨d.H,d.D,C \ d.D,∅,false⟩ w i Y = ∅ := by
      rw [listedMiss,ite_eq_right (show i ∉ groups M ⟨d.H,d.D,C \ d.D,∅,false⟩ w from hi)]
    simp only [ET,hm,card_empty,Nat.cast_zero,bitsExpectation_const,mul_zero]
    exact add_nonneg (bitsExpectation_nonneg q (fun _ => hp0) (fun _ => hp1) univ (fun _ _ =>
      bitsExpectation_nonneg q (fun _ => hp0) (fun _ => hp1) univ (fun _ _ =>
        div_nonneg (add_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) (by norm_num))))
      (bitsExpectation_nonneg q (fun _ => hp0) (fun _ => hp1) univ (fun _ _ =>
        add_nonneg (Nat.cast_nonneg _) (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))))

end
end TightCorner.ChenPolicy
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
