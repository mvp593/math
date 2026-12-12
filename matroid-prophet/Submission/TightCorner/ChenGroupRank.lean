/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import Submission.TightCorner.ChenGroupSafety
import Submission.TightCorner.ChenFocalTail
import Submission.TightCorner.ChenRankMean
import Submission.TightCorner.ChenMaskLaw
import Submission.TightCorner.ChenRankPayoff
import Submission.TightCorner.ChenResidualExcessM

namespace TightCorner.ChenPolicy
open Finset Set OAI.MatroidProphet OAI.MatroidProphet.Pivots OAI.MatroidProphet.MainAlgorithm

private def groupDrawTop {n : ℕ} (H : Fin n → Fin 8 → Bool)
    (s : (Fin n → Fin 18 → Bool) × Bool) : ChenDCTop n :=
  (fun e => (false, (H e, s.1 e)), (fun _ => false, (fun _ => false, s.2)))

noncomputable def observedMask {n : ℕ} (H : Fin n → Fin 8 → Bool) : Finset (Fin n) :=
  localMask (fun _ b => recordBitCode b < 173) H

private theorem groupDraw_masks {n : ℕ} (H : Fin n → Fin 8 → Bool) (x : ChenGroupDraw n) :
    masks ((recordDCLayoutEquiv n).symm (x.1, groupDrawTop H x.2)) =
    ⟨observedMask H,
      localMask (fun _ b => recordBitCode b < 143) (fun i => (x.1 i).1),
      localMask (fun _ b => recordBitCode b < 80) (fun i => (x.1 i).2) \
        localMask (fun _ b => recordBitCode b < 143) (fun i => (x.1 i).1),
      localMask (fun _ b => recordBitCode b < 80) x.2.1 \
        localMask (fun _ b => recordBitCode b < 143) (fun i => (x.1 i).1), x.2.2⟩ := by
  classical
  have hH : recordHMask ((recordDCLayoutEquiv n).symm (x.1, groupDrawTop H x.2)) = observedMask H := by
    unfold recordHMask observedMask localMask
    exact filter_eq_of_iff Finset.univ _ _ _ _ (fun _ => Iff.rfl)
  have hD : recordDMask ((recordDCLayoutEquiv n).symm (x.1, groupDrawTop H x.2)) =
      localMask (fun _ b => recordBitCode b < 143) (fun i => (x.1 i).1) := by
    unfold recordDMask localMask
    exact filter_eq_of_iff Finset.univ _ _ _ _ (fun _ => Iff.rfl)
  have hC : liveC ((recordDCLayoutEquiv n).symm (x.1, groupDrawTop H x.2)) =
      localMask (fun _ b => recordBitCode b < 80) (fun i => (x.1 i).2) := by
    unfold liveC localMask
    exact filter_eq_of_iff Finset.univ _ _ _ _ (fun _ => Iff.rfl)
  have hT : liveT ((recordDCLayoutEquiv n).symm (x.1, groupDrawTop H x.2)) =
      localMask (fun _ b => recordBitCode b < 80) x.2.1 := by
    unfold liveT localMask
    exact filter_eq_of_iff Finset.univ _ _ _ _ (fun _ => Iff.rfl)
  simp only [masks, hH, hD, hC, hT]
  rfl

private theorem groupLabel_inj {n : ℕ} (U : Finset (Fin n)) : Function.Injective (groupLabel U) :=
  fun _ _ h => U.equivFin.symm.injective (Subtype.ext h)

private theorem focal_card {n : ℕ} {U Y : Finset (Fin n)} (h : Y ⊆ U) :
    (univ.filter (fun i => groupLabel U i ∈ Y)).card = Y.card := by
  classical
  let R := univ.filter (fun i => groupLabel U i ∈ Y)
  have hmap : R.image (groupLabel U) = Y := by
    ext e
    constructor
    · intro he
      obtain ⟨i, hi, rfl⟩ := mem_image.mp he
      exact (mem_filter.mp hi).2
    · intro he
      obtain ⟨i, rfl⟩ := exists_groupLabel U (h he)
      exact mem_image.mpr ⟨i, mem_filter.mpr ⟨mem_univ _, he⟩, rfl⟩
  exact (Finset.card_image_of_injective R (groupLabel_inj U)).symm.trans (congrArg Finset.card hmap)

private theorem soft_squeeze {n : ℕ} (M : Matroid (Fin n)) (hE : M.E = Set.univ)
    (m : MainMasks n) (w : Fin n → Option ℤ) (i : ℤ) (U : Finset (Fin n))
    (b : Fin U.card → ChenDCSeed) (Q : (Fin U.card → Fin 6) → Finset (Finset (Fin U.card)))
    (score cost : ℝ) (h : ∀ W : Finset (Fin n), ∀ J : Finset (Fin U.card),
      Finset.univ.filter (fun l => groupLabel U l ∈ W) ⊆ J →
      score ≤ (K : ℝ) * deleted M hE m w i (boolParity m.odd) W + cost +
        chenMultiplicityExcess Q (chenFocalRoleEvent (aug b J))) :
    score ≤ (K : ℝ) * trueSoft M hE m w i + cost + softErr Q b := by
  obtain ⟨W,hW⟩ := soft_realized M hE m w i
  let P := Finset.univ.filter (fun l => groupLabel U l ∈ W)
  have hP : P.image (groupLabel U) ⊆ W := by
    intro x hx
    obtain ⟨l,hl,rfl⟩ := mem_image.mp hx
    exact (mem_filter.mp hl).2
  have hcard : (P.card : ℝ) ≤ W.card := by
    exact_mod_cast (Finset.card_image_of_injective P (groupLabel_inj U)).symm.le.trans (card_le_card hP)
  obtain ⟨J,hJ,herr⟩ := exists_aug_le Q b P
  rw [hW]
  refine (h W J hJ).trans ?_
  have heq : (K : ℝ) * (4 / (K : ℝ)) = 4 := by norm_num [K,kappa,nu]
  rw [mul_add, ← mul_assoc (K : ℝ) (4 / (K : ℝ)), heq]
  linarith only [herr, hcard]

private theorem rho_mask_inter {n : ℕ} (Y : Finset (Fin n)) :
    bitsExpectation (fun _ : Fin n => (rho : ℝ)) univ (fun D => ((D ∩ Y).card : ℝ)) =
      (rho : ℝ) * Y.card := by
  simp_rw [Finset.inter_comm _ Y]
  rw [bitsExpectation_card_inter _ _ _ (subset_univ _)]
  simp [nsmul_eq_mul, mul_comm]

/-- Chen (22) for a given true group, before conditioning on being listed.
The frozen family changes with the outside coordinates, but its bound does not. -/
theorem chen_group_nominal_mean {n : ℕ} (nonempty : Nonempty (Fin n))
    (M : Matroid (Fin n)) (hE : M.E = Set.univ)
    (H : Fin n → Fin 8 → Bool) (w : Fin n → Option ℤ) (i : ℤ) (Y : Finset (Fin n))
    (hY : Y ⊆ trueGroup M ⟨observedMask H, ∅, ∅, ∅, false⟩ w i) (hI : M.Indep (Y : Set (Fin n))) :
    let ED := bitsExpectation (fun _ : Fin n => (rho : ℝ)) Finset.univ
    let ET := bitsExpectation (fun _ : Fin n => (tau : ℝ)) Finset.univ
    let U := trueGroup M ⟨observedMask H, ∅, ∅, ∅, false⟩ w i
    ((gamma : ℝ) * Y.card - (epsilon : ℝ) * U.card - (a0 : ℝ)) / (K : ℝ) ≤
      ED (fun D => ET (fun C => ET (fun T => fairParityExpectation (fun p =>
        (trueSoft M hE ⟨observedMask H, D, C \ D, T \ D, p⟩ w i : ℝ))))) := by
  classical
  intro ED ET U
  obtain ⟨fallback⟩ := nonempty
  let d₀ : MainMasks n := ⟨observedMask H, ∅, ∅, ∅, false⟩
  let md := fun x : ChenGroupDraw n => masks ((recordDCLayoutEquiv n).symm (x.1, groupDrawTop H x.2))
  let σ := fun x => (listedSafeStatistic M hE kappa (md x) w i (Y : Set (Fin n)) (boolParity (md x).odd) : ℝ)
  let j₀ := fun x => (listedActivationRank M hE (md x) w i : ℝ)
  let z := fun x => trueSoft M hE (md x) w i
  let draw := fun x => (((md x).D ∩ U).card : ℝ)
  let b₀ : Fin U.card → ChenDCSeed := fun _ => (fun _ => false, fun _ => false)
  let E (s : (Fin n → Fin 18 → Bool) × Bool) (o : {e // e ∉ U} → ChenDCSeed)
      (b : Fin U.card → ChenDCSeed) :=
    let base := masks (chenFocalSeed (groupDrawTop H s) U o b₀)
    let r := focalReference M base w i
    let j := focalIndex M base w i
    let F := guardedPath M hE kappa (groupMask M r w r.D) (groupMask M r w r.C) j
    let L := fun a : ParityWindow (activation j) (boolParity base.odd) => lowerCompetition M hE kappa
      (groupMask M r w r.D) (groupMask M r w r.C) (groupMask M r w r.T) a.val.val j
    softErr (chenFixedRoleFamily M F L (groupLabel U)
      (univ.filter (fun a => groupLabel U a ∈ Y))) b
  let err := fun x : ChenGroupDraw n => E x.2 (focalCoordinates U x.1).2 (focalCoordinates U x.1).1
  have each (s : (Fin n → Fin 18 → Bool) × Bool) (o : {e // e ∉ U} → ChenDCSeed) :
      uniformAverage (E s o) ≤ ((alpha : ℝ) * U.card + (bY : ℝ) * Y.card + 7) / (d : ℝ) := by
    dsimp only [E]
    generalize hbase : masks (chenFocalSeed (groupDrawTop H s) U o b₀) = base
    rw [← focal_card hY]
    exact chen_fixed_family_mean M hE fallback _ _ (groupLabel U) (groupLabel_inj U)
      (Finset.univ.filter (fun a => groupLabel U a ∈ Y))
  have htail : uniformAverage err ≤ ((alpha : ℝ) * U.card + (bY : ℝ) * Y.card + 7) / (d : ℝ) := by
    let rhs := ((alpha : ℝ) * U.card + (bY : ℝ) * Y.card + 7) / (d : ℝ)
    have h := uniformAverage_adaptive_focal_bound (fun _ : (Fin n → Fin 18 → Bool) × Bool => U)
      (fun x s => E s (focalCoordinates U x).2 (focalCoordinates U x).1) (fun _ => rhs) (by
        intro s o
        simp only [Equiv.apply_symm_apply]
        exact each s o)
    rwa [uniformAverage_const] at h
  have hresource (x : ChenGroupDraw n) : σ x + j₀ x / 4 ≤
      (K : ℝ) * z x + (mGen : ℝ) * (draw x / kappa) + err x := by
    let b := (focalCoordinates U x.1).1
    let o := (focalCoordinates U x.1).2
    have hb : masks (chenFocalSeed (groupDrawTop H x.2) U o b) = md x := by
      change masks ((recordDCLayoutEquiv n).symm ((focalCoordinates U).symm (b,o), _)) = _
      rw [show (b,o) = focalCoordinates U x.1 from rfl, Equiv.symm_apply_apply]
    have hb₀ : masks (chenFocalSeed (groupDrawTop H x.2) U o b₀) =
        md ((focalCoordinates U).symm (b₀,o), x.2) := rfl
    have hbase : trueGroup M (masks (chenFocalSeed (groupDrawTop H x.2) U o b₀)) w i = U := by
      rw [hb₀, show md ((focalCoordinates U).symm (b₀,o), x.2) = _ from
        groupDraw_masks H ((focalCoordinates U).symm (b₀,o), x.2)]
      rfl
    dsimp only [σ, j₀, z, draw, err, E]
    refine soft_squeeze M hE (md x) w i U b _ _ _ ?_
    intro W J hJ
    have h := chen_listed_resource M hE w i (groupDrawTop H x.2) U Y hY o b b₀ hbase W J hJ
    dsimp only at h
    have hp := (chen_focal_masks_fixed (groupDrawTop H x.2) U o b b₀).2.2
    rw [hb] at hp
    rwa [hb, ← hp] at h
  have hmean (f : MainMasks n → ℝ) : uniformAverage (fun x => f (md x)) =
      ED (fun D => ET (fun C => ET (fun T => fairParityExpectation (fun p => f ⟨observedMask H,D,C \ D,T \ D,p⟩)))) := by
    simp only [md, groupDraw_masks]
    exact record_group_draw_average (fun D C T p => f ⟨observedMask H,D,C \ D,T \ D,p⟩)
  have hdraw : uniformAverage draw = (rho : ℝ) * U.card := by
    rw [show draw = (fun x => (((md x).D ∩ U).card : ℝ)) from rfl, hmean (fun m => ((m.D ∩ U).card : ℝ))]
    dsimp only [ED, ET, fairParityExpectation]
    have he (D : Finset (Fin n)) : (((D ∩ U).card : ℝ) + (D ∩ U).card) / 2 = (D ∩ U).card := by ring
    simp only [he, bitsExpectation_const]
    exact rho_mask_inter U
  have hs : (rho : ℝ) * Y.card / 4 - uniformAverage j₀ / 4 ≤ uniformAverage σ := by
    rw [hmean (fun m => (listedActivationRank M hE m w i : ℝ)), hmean (fun m =>
      (listedSafeStatistic M hE kappa m w i (Y : Set (Fin n)) (boolParity m.odd) : ℝ))]
    have ha (D C T : Finset (Fin n)) (p : Bool) :
        listedActivationRank M hE ⟨observedMask H,D,C \ D,T \ D,p⟩ w i =
          listedActivationRank M hE (withMasks d₀ D ∅ ∅) w i := by
      simp only [listedActivationRank, nominalPath_baseline]
      rfl
    have hp (D C T : Finset (Fin n)) (p : Bool) :
        listedSafeStatistic M hE kappa ⟨observedMask H,D,C \ D,T \ D,p⟩ w i (Y : Set (Fin n)) (boolParity p) =
          listedSafeStatistic M hE kappa (withMasks d₀ D (C \ D) (T \ D)) w i (Y : Set (Fin n)) (boolParity p) := by
      rfl
    simp only [ED, ET, ha, hp, fairParityExpectation, add_self_div_two, bitsExpectation_const]
    simpa only [Set.ncard_coe_finset, fairParityExpectation] using
      chen_group_safety_mean M hE d₀ w i (Y : Set (Fin n)) (coe_subset.mpr hY) hI
  have h := chen_projected_rank_mean Y.card U.card σ j₀ z z draw err hs hresource hdraw htail (fun _ => le_rfl)
  exact h.trans_eq (hmean (fun m => trueSoft M hE m w i))

end TightCorner.ChenPolicy
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
