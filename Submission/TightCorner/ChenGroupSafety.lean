/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import Submission.TightCorner.ChenListedResource
import Submission.TightCorner.ChenSafetyMean
import Submission.TightCorner.ChenHazard
import Submission.OAI.Probability.MatroidProphet.GroupSafety

namespace TightCorner.ChenPolicy
open OAI.MatroidProphet OAI.MatroidProphet.MainAlgorithm Set

/-- Chen (14) on the policy's actual true group, conditional on H and D. Empty
intersections never have to be conditioned away. -/
theorem chen_group_safety_fixed_density {n : ℕ} (M : Matroid (Fin n)) (hE : M.E = univ)
    (d : MainMasks n) (w : Fin n → Option ℤ) (i : ℤ) (Y : Set (Fin n))
    (hY : Y ⊆ (trueGroup M d w i : Set (Fin n))) (hI : M.Indep Y)
    (q : Fin n → ℝ) (hq0 : ∀ e, 0 ≤ q e) (hq1 : ∀ e, q e ≤ 1) :
    (((d.D : Set (Fin n)) ∩ Y).ncard - (listedActivationRank M hE d w i : ℝ)) / 4 ≤
      bitsExpectation q Finset.univ (fun C => bitsExpectation q Finset.univ (fun T =>
        fairParityExpectation (fun p =>
          (listedSafeStatistic M hE kappa (withMasks d d.D C T) w i Y (boolParity p) : ℝ)))) := by
  classical
  by_cases hi : i ∈ groups M d w
  · let j := (groups M d w).idxOf i
    let I := ((d.D : Set (Fin n)) ∩ Y).toFinset
    have hset : (I : Set (Fin n)) = (d.D : Set (Fin n)) ∩ Y := by simp [I]
    have hIU : (I : Set (Fin n)) ⊆ (trueGroup M d w i : Set (Fin n)) :=
      hset.symm ▸ (Set.inter_subset_right.trans hY)
    have hInd : M.Indep (I : Set (Fin n)) := hset.symm ▸ hI.subset Set.inter_subset_right
    have hmean := chen_safeLayer_mean_of_half M hE kappa (groupMask M d w d.D)
      (groupGround M d w) (groupGround_disjoint M d w) q hq0 hq1 j _ I hIU hInd
      (fun e he _ => path_squared_exit_mass_half M hE kappa (groupMask M d w d.D)
        (groupGround M d w) (groupGround_disjoint M d w) q hq0 hq1 e
        (indep_not_loop M I hInd he) j)
    have hAct : listedActivationRank M hE d w i = natRank M
        (densityExpansion M hE kappa (groupMask M d w d.D j) (M.closure ∅)) := by
      rw [listedActivationRank, if_pos hi]
      dsimp only
      rw [nominalPath_baseline]
    have hcard : I.card = ((d.D : Set (Fin n)) ∩ Y).ncard := by
      rw [← Set.ncard_coe_finset, hset]
    rw [← hAct, hcard] at hmean
    refine hmean.trans_eq ?_
    apply bitsExpectation_congr
    intro C _
    apply bitsExpectation_congr
    intro T _
    apply congrArg fairParityExpectation
    funext p
    rw [listedSafeStatistic_guards M hE kappa d w i Y (boolParity p) C T hi, hset]
  · have hempty := unlisted_density_inter_empty M d w i hi Y hY
    have hzero (C T : Finset (Fin n)) (p : Bool) :
        listedSafeStatistic M hE kappa (withMasks d d.D C T) w i Y (boolParity p) = 0 := by
      change (if i ∈ groups M d w then _ else 0) = 0
      rw [if_neg hi]
    simp only [listedActivationRank, if_neg hi, hempty, Set.ncard_empty, Nat.cast_zero,
      sub_zero, zero_div, hzero, fairParityExpectation, add_zero, bitsExpectation_const, le_refl]

/-- Suppressing a fixed set of raw bits is exactly a product draw with
zero probabilities there. This equality applies even to adaptive path statistics. -/
theorem bitsExpectation_drop {n : ℕ} (D V : Finset (Fin n)) (a : ℝ)
    (f : Finset (Fin n) → ℝ) :
    bitsExpectation (fun e => if e ∈ D then 0 else a) V f =
      bitsExpectation (fun _ => a) V (fun S => f (S \ D)) := by
  induction V using Finset.induction_on generalizing f with
  | empty => simp [bitsExpectation, bitsWeight]
  | @insert e V he ih =>
    rw [bitsExpectation_insert _ _ _ he, bitsExpectation_insert _ _ _ he]
    by_cases hd : e ∈ D
    · have h (S : Finset (Fin n)) : insert e S \ D = S \ D := by
        ext i
        by_cases hi : i = e <;> simp [hi, hd]
      simp only [if_pos hd, h, ih f]
      ring
    · have h (S : Finset (Fin n)) : insert e S \ D = insert e (S \ D) := by
        ext i
        by_cases hi : i = e <;> simp [hi, hd]
      simp only [if_neg hd, h, ih f, ih (fun S => f (insert e S))]

/-- The activation charge is retained at fixed H, rather than being bounded
by the full number of draws. The charge will cancel in rank accounting. -/
theorem chen_group_safety_mean {n : ℕ} (M : Matroid (Fin n)) (hE : M.E = univ)
    (d : MainMasks n) (w : Fin n → Option ℤ) (i : ℤ) (Y : Set (Fin n))
    (hY : Y ⊆ (trueGroup M d w i : Set (Fin n))) (hI : M.Indep Y) :
    let ED := bitsExpectation (fun _ : Fin n => (rho : ℝ)) Finset.univ
    let ET := bitsExpectation (fun _ : Fin n => (tau : ℝ)) Finset.univ
    (rho : ℝ) * Y.ncard / 4 -
      ED (fun D => (listedActivationRank M hE (withMasks d D ∅ ∅) w i : ℝ)) / 4 ≤
    ED (fun D => ET (fun C => ET (fun T => fairParityExpectation (fun p =>
      (listedSafeStatistic M hE kappa (withMasks d D (C \ D) (T \ D)) w i Y (boolParity p) : ℝ))))) := by
  classical
  intro ED ET
  have hρ₀ : 0 ≤ (rho : ℝ) := by norm_num [rho]
  have hρ₁ : (rho : ℝ) ≤ 1 := by norm_num [rho]
  have ht₀ : 0 ≤ (tau : ℝ) := by norm_num [tau]
  have ht₁ : (tau : ℝ) ≤ 1 := by norm_num [tau]
  let q := fun (D : Finset (Fin n)) (e : Fin n) => if e ∈ D then 0 else (tau : ℝ)
  have hq₀ (D : Finset (Fin n)) (e : Fin n) : 0 ≤ q D e := by
    unfold q; split <;> [exact le_rfl; exact ht₀]
  have hq₁ (D : Finset (Fin n)) (e : Fin n) : q D e ≤ 1 := by
    unfold q; split <;> [exact zero_le_one; exact ht₁]
  let N := fun D : Finset (Fin n) => (((D : Set (Fin n)) ∩ Y).ncard : ℝ)
  let A := fun D : Finset (Fin n) => (listedActivationRank M hE (withMasks d D ∅ ∅) w i : ℝ)
  have hh := bitsExpectation_mono (fun _ : Fin n => (rho : ℝ)) (fun _ => hρ₀)
    (fun _ => hρ₁) Finset.univ (fun D _ =>
      chen_group_safety_fixed_density M hE (withMasks d D ∅ ∅) w i Y
        (by simpa only [trueGroup_withMasks] using hY) hI (q D) (hq₀ D) (hq₁ D))
  change ED (fun D => (N D - A D) / 4) ≤ _ at hh
  have hn : ED N = (rho : ℝ) * Y.ncard := by
    have hset (D : Finset (Fin n)) : (D : Set (Fin n)) ∩ Y =
        ((Y.toFinset ∩ D : Finset (Fin n)) : Set (Fin n)) := by
      ext e
      simp [and_comm]
    dsimp only [ED, N]
    simp only [hset, Set.ncard_coe_finset]
    rw [bitsExpectation_card_inter _ _ _ (Finset.subset_univ _)]
    simp only [Finset.sum_const, nsmul_eq_mul, ← Set.ncard_eq_toFinset_card', mul_comm]
  have hleft : ED (fun D => (N D - A D) / 4) = (rho : ℝ) * Y.ncard / 4 - ED A / 4 := by
    calc
      _ = ED (fun D => N D * (4 : ℝ)⁻¹ + (-(4 : ℝ)⁻¹) * A D) := by
        apply congrArg ED
        funext D
        rw [sub_div, div_eq_mul_inv, div_eq_mul_inv]
        ring
      _ = _ := by
        dsimp only [ED] at hn ⊢
        rw [bitsExpectation_add, bitsExpectation_mul_right, bitsExpectation_mul_left, hn]
        simp only [div_eq_mul_inv]
        ring
  rw [hleft] at hh
  simpa only [q, bitsExpectation_drop, ED, ET, A, withMasks] using hh

end TightCorner.ChenPolicy
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
