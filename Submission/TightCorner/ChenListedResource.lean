/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import Submission.TightCorner.ChenFocalMasks
import Submission.TightCorner.GhostTail
import Submission.TightCorner.SoftRank
import Submission.TightCorner.ChenFocalResourceM
import Submission.TightCorner.ChenResidualExcessM
import Submission.TightCorner.ChenProjectionCompare
import Submission.OAI.Probability.MatroidProphet.FocalTransfer

namespace TightCorner.ChenPolicy
open OAI.MatroidProphet OAI.MatroidProphet.MainAlgorithm OAI.MatroidProphet.Pivots Set

/-- Rank of the activation flat, extended by zero on an unlisted true group. -/
noncomputable def listedActivationRank {n : ℕ} (M : Matroid (Fin n))
    (hE : M.E = univ) (d : MainMasks n) (w : Fin n → Option ℤ) (i : ℤ) : ℕ := by
  classical
  exact if i ∈ groups M d w then
    let j := (groups M d w).idxOf i
    natRank M (nominalPath M hE kappa (groupMask M d w d.D) (groupMask M d w d.C) j (activation j))
  else 0

/-- Pointwise resource bound in the true-group index, with charge to a family
fixed independently of the focal D/C draw, including draws that do not list the group. -/
theorem chen_listed_resource {n : ℕ} (M : Matroid (Fin n)) (hE : M.E = univ)
    (w : Fin n → Option ℤ) (i : ℤ) (s : ChenDCTop n) (U Y : Finset (Fin n)) (hYU : Y ⊆ U)
    (o : {i // i ∉ U} → ChenDCSeed) (b b₀ : Fin U.card → ChenDCSeed)
    (hU : trueGroup M (masks (chenFocalSeed s U o b₀)) w i = U)
    (W : Finset (Fin n)) (J : Finset (Fin U.card))
    (hJ : Finset.univ.filter (fun i => groupLabel U i ∈ W) ⊆ J) :
    let d₀ := masks (chenFocalSeed s U o b₀)
    let r := focalReference M d₀ w i
    let j := focalIndex M d₀ w i
    let ε := boolParity d₀.odd
    let label := groupLabel U
    let Yloc := Finset.univ.filter (fun a => label a ∈ Y)
    let F := guardedPath M hE kappa (groupMask M r w r.D) (groupMask M r w r.C) j
    let L := fun a : ParityWindow (activation j) ε => lowerCompetition M hE kappa
      (groupMask M r w r.D) (groupMask M r w r.C) (groupMask M r w r.T) a.val.val j
    let Q := chenFixedRoleFamily M F L label Yloc
    let err := chenMultiplicityExcess Q (chenFocalRoleEvent (aug b J))
    let d := masks (chenFocalSeed s U o b)
    (listedSafeStatistic M hE kappa d w i (Y : Set (Fin n)) ε : ℝ) +
        (listedActivationRank M hE d w i : ℝ) / 4 ≤
      (K : ℝ) * deleted M hE d w i ε W +
      (mGen : ℝ) * ((d.D ∩ U).card / (kappa : ℝ)) + err := by
  classical
  intro d₀ r j ε label Yloc F L Q err d
  let A := d.D ∩ U
  let G := d.C ∩ U
  let T := d.T ∩ U
  have hd : d = focalMasks d₀ (trueGroup M d₀ w i) A G T := by
    rw [hU]
    exact chen_focal_masks_replace s U o b b₀
  have hA : A ⊆ trueGroup M d₀ w i := hU.symm ▸ Finset.inter_subset_right
  have hG : G ⊆ trueGroup M d₀ w i := hU.symm ▸ Finset.inter_subset_right
  have hT : T ⊆ trueGroup M d₀ w i := hU.symm ▸ Finset.inter_subset_right
  by_cases hne : A.Nonempty
  · let D := groupMask M d w d.D
    let C := groupMask M d w d.C
    let P := groupMask M d w d.T
    have hD : D j = (A : Set (Fin n)) := by
      dsimp only [D]
      rw [hd]
      exact focal_group_mask M d₀ w i A G T d₀.D A hA hne hA
    have hC : C j = (G : Set (Fin n)) := by
      dsimp only [C]
      rw [hd]
      exact focal_group_mask M d₀ w i A G T d₀.C G hA hne hG
    have hF : guardedPath M hE kappa D C j = F := by
      funext k
      dsimp only [D, C]
      rw [hd]
      exact focal_incoming_path M hE kappa d₀ w i A G T hA hG hT hne k
    have hL : (fun a : ParityWindow (activation j) ε =>
        lowerCompetition M hE kappa D C P a.val.val j) = L := by
      funext a
      dsimp only [D, C, P]
      rw [hd]
      exact focal_lowerCompetition M hE kappa d₀ w i A G T hA hG hT hne a.val.val
    have hY : ∀ x ∈ Y, x ∉ M.closure ∅ :=
      fun x hx => trueGroup_nonloop M d₀ w i x (hU.symm ▸ hYU hx)
    let z := chenFocalSeed s U o (aug b J)
    have inside (b' : Fin U.card → ChenDCSeed) (l : Fin U.card) :
        (recordDBits (chenFocalSeed s U o b') (groupLabel U l),
         recordCBits (chenFocalSeed s U o b') (groupLabel U l)) = b' l := by
      have ha := chenFocalSeed_dc_inside s U o b' _ (groupLabel_mem U l)
      change _ = b' (U.equivFin (U.equivFin.symm l)) at ha
      simpa only [Equiv.apply_symm_apply] using ha
    have hd' (x : Fin n) (hx : x ∈ U) : x ∈ recordDMask z ↔ x ∈ d.D := by
      obtain ⟨l, rfl⟩ := exists_groupLabel U hx
      change _ ↔ groupLabel U l ∈ recordDMask (chenFocalSeed s U o b)
      simp only [z, recordDMask, Finset.mem_filter, Finset.mem_univ, true_and]
      rw [show recordDBits (chenFocalSeed s U o (aug b J)) (groupLabel U l) = (aug b J l).1 from
        congrArg Prod.fst (inside _ _), show recordDBits (chenFocalSeed s U o b) (groupLabel U l) = (b l).1 from
        congrArg Prod.fst (inside _ _)]
      rfl
    have hcover (x : Fin n) (hx : x ∈ U) (hh : x ∈ d.C ∨ x ∈ W) : x ∈ recordCMask z := by
      obtain ⟨l, rfl⟩ := exists_groupLabel U hx
      simp only [z, recordCMask, Finset.mem_filter, Finset.mem_univ, true_and]
      rw [show recordCBits (chenFocalSeed s U o (aug b J)) (groupLabel U l) = (aug b J l).2 from
        congrArg Prod.snd (inside _ _), aug_code]
      rcases hh with h | h
      · left
        have hraw : groupLabel U l ∈ liveC (chenFocalSeed s U o b) := (Finset.mem_sdiff.mp h).1
        have he : recordCBits (chenFocalSeed s U o b) (groupLabel U l) = (b l).2 := congrArg Prod.snd (inside _ _)
        rw [← he]; exact (Finset.mem_filter.mp hraw).2
      · exact Or.inr (hJ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩))
    have hc := chen_focal_resourceM M hE s U Y hYU hY o (aug b J) D C P j ε (by
      rw [hD]
      intro x hx
      obtain ⟨hdx,hux⟩ := Finset.mem_inter.mp hx
      exact Finset.mem_inter.mpr ⟨(hd' _ hux).mpr hdx,hux⟩) (by
      intro x hx hm
      rw [hD]
      rcases Finset.mem_union.mp hm with h | h
      · exact Or.inl (Finset.mem_inter.mpr ⟨(hd' _ (hYU hx)).mp h,hYU hx⟩)
      · exact Or.inr h) F L hF hL
    dsimp only at hc
    have hlisted : i ∈ groups M d w := by
      rw [hd, focal_listed_iff_nonempty M d₀ w i A G T hA]
      exact hne
    have hj : (groups M d w).idxOf i = j := by
      rw [hd, groups_focalMasks M d₀ w i A G T hA hne]
      rfl
    have htrue : trueGroup M d w i = U := by
      rw [hd, trueGroup_focalMasks, hU]
    have hI : (d.D : Set (Fin n)) ∩ (Y : Set (Fin n)) = D j ∩ (Y : Set (Fin n)) := by
      rw [hD]
      ext x
      simp only [mem_inter_iff, Finset.mem_coe, A, Finset.mem_inter]
      exact ⟨fun ⟨h, hx⟩ => ⟨⟨h, hYU hx⟩, hx⟩, fun ⟨⟨h, _⟩, hx⟩ => ⟨h, hx⟩⟩
    have hobs : (((d.H ∪ d.D ∪ d.C : Finset (Fin n)) : Set (Fin n)) ∪ (W : Set (Fin n))) ∩
        (Y : Set (Fin n)) ⊆ D j ∪ (recordCMask z : Set (Fin n)) := by
      intro x hx
      have hxU : x ∈ trueGroup M d w i := htrue.symm ▸ hYU hx.2
      have hxH : x ∉ d.H := fun h => Finset.disjoint_left.mp (trueGroup_disjoint_H M d w i) hxU h
      rcases hx.1 with h | h
      · rcases Finset.mem_union.mp h with h | h
        · rcases Finset.mem_union.mp h with h | h
          · exact (hxH h).elim
          · rw [hD]; exact Or.inl (Finset.mem_inter.mpr ⟨h, hYU hx.2⟩)
        · exact Or.inr (hcover _ (hYU hx.2) (Or.inl h))
      · exact Or.inr (hcover _ (hYU hx.2) (Or.inr h))
    have hz := chen_nominal_project_le M hE kappa D C P j (Y : Set (Fin n)) (U : Set (Fin n))
      _ _ (Finset.coe_subset.mpr hYU) hobs ε
    simp only [listedSafeStatistic, listedActivationRank, deleted,
      if_pos hlisted, hj, htrue, hI]
    rw [← chen_safe_project M hE kappa D C P j (Y : Set (Fin n)) (U : Set (Fin n))
      (Finset.coe_subset.mpr hYU) ε]
    have hdraw : (D j).ncard = A.card := by rw [hD, Set.ncard_coe_finset]
    rw [hdraw] at hc
    exact hc.trans (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (by exact_mod_cast hz)
      (by norm_num [K, kappa, nu])) le_rfl) le_rfl)
  · have hlisted : i ∉ groups M d w := by
      rw [hd, focal_listed_iff_nonempty M d₀ w i A G T hA]
      exact hne
    simp only [listedSafeStatistic, listedActivationRank, deleted, if_neg hlisted,
      Nat.cast_zero, zero_div, add_zero, mul_zero, zero_add]
    exact add_nonneg (mul_nonneg (by exact_mod_cast mGen_pos.le)
      (div_nonneg (Nat.cast_nonneg _) (by norm_num [kappa])))
      (chenMultiplicityExcess_nonneg _ _)

end TightCorner.ChenPolicy
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
