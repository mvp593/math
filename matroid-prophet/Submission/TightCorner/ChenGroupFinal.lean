/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import Submission.TightCorner.ChenGroupRank
import Submission.TightCorner.GuardedGroup
import Submission.OAI.Probability.MatroidProphet.Algorithm.WeightedPayoff

namespace TightCorner.ChenPolicy
open Finset OAI.MatroidProphet OAI.MatroidProphet.MainAlgorithm

noncomputable def chenMainAverage {n : ℕ} (H : Finset (Fin n))
    (f : MainMasks n → ℝ) : ℝ :=
  bitsExpectation (fun _ => (rho : ℝ)) univ (fun D =>
    bitsExpectation (fun _ => (tau : ℝ)) univ (fun C =>
      bitsExpectation (fun _ => (tau : ℝ)) univ (fun T =>
        fairParityExpectation (fun p => f ⟨H,D,C \ D,T \ D,p⟩))))

theorem chenMainAverage_mono {n : ℕ} (H : Finset (Fin n)) {f g : MainMasks n → ℝ}
    (hf : ∀ m, m.H = H → f m ≤ g m) : chenMainAverage H f ≤ chenMainAverage H g := by
  unfold chenMainAverage
  have hr₀ : 0 ≤ (rho : ℝ) := by norm_num [rho]
  have hr₁ : (rho : ℝ) ≤ 1 := by norm_num [rho]
  have ht₀ : 0 ≤ (tau : ℝ) := by norm_num [tau]
  have ht₁ : (tau : ℝ) ≤ 1 := by norm_num [tau]
  apply bitsExpectation_mono _ (fun _ => hr₀) (fun _ => hr₁)
  intro D _
  apply bitsExpectation_mono _ (fun _ => ht₀) (fun _ => ht₁)
  intro C _
  apply bitsExpectation_mono _ (fun _ => ht₀) (fun _ => ht₁)
  intro T _
  exact div_le_div_of_nonneg_right (add_le_add (hf _ rfl) (hf _ rfl)) (by norm_num)

private theorem mask_inter_mean {n : ℕ} (q : ℝ) (U : Finset (Fin n)) :
    bitsExpectation (fun _ : Fin n => q) univ (fun D => ((D ∩ U).card : ℝ)) = q * U.card := by
  simp only [inter_comm]
  rw [bitsExpectation_card_inter _ _ _ (subset_univ _)]
  simp [nsmul_eq_mul, mul_comm]

/-- With density labels suppressed the expected number of guards is reduced
by an exact factor `1 - rho`, for any fixed own or higher set. -/
theorem guard_inter_mean {n : ℕ} (U : Finset (Fin n)) :
    bitsExpectation (fun _ : Fin n => (rho : ℝ)) univ (fun D =>
      bitsExpectation (fun _ : Fin n => (tau : ℝ)) univ (fun C => (((C \ D) ∩ U).card : ℝ))) =
      (1 - (rho : ℝ)) * (tau : ℝ) * U.card := by
  have h (D C : Finset (Fin n)) : (C \ D) ∩ U = C ∩ (U \ D) := by
    ext e
    simp only [mem_inter, mem_sdiff]
    tauto
  have hd (D : Finset (Fin n)) : ((U \ D).card : ℝ) = U.card - ((D ∩ U).card : ℝ) := by
    rw [inter_comm D, eq_sub_iff_add_eq]
    exact_mod_cast card_sdiff_add_card_inter U D
  simp only [h, mask_inter_mean, hd, bitsExpectation_mul_left, bitsExpectation_sub, bitsExpectation_const]
  ring

private theorem expectation_parity {n : ℕ} (q : ℝ) (f : Finset (Fin n) → Bool → ℝ) :
    bitsExpectation (fun _ => q) univ (fun S => fairParityExpectation (f S)) =
      fairParityExpectation (fun p => bitsExpectation (fun _ => q) univ (fun S => f S p)) := by
  simp only [fairParityExpectation, div_eq_mul_inv, bitsExpectation_mul_right, bitsExpectation_add]

/-- The conditional final-rank estimate, including all unlisted outcomes. -/
theorem chen_group_final_mean {n : ℕ} (hn : Nonempty (Fin n))
    (M : Matroid (Fin n)) (hE : M.E = Set.univ) (H : Fin n → Fin 8 → Bool)
    (w : Fin n → Option ℤ) (i : ℤ) (Y : Finset (Fin n))
    (hY : Y ⊆ trueGroup M ⟨observedMask H, ∅, ∅, ∅, false⟩ w i) (hI : M.Indep (Y : Set (Fin n))) :
    let d₀ : MainMasks n := ⟨observedMask H, ∅, ∅, ∅, false⟩
    let U := trueGroup M d₀ w i
    let high := higherTrueGroups M d₀ w i
    (boost : ℝ) / (K : ℝ) * ((gamma : ℝ) * (Y.card : ℝ) -
      ((epsilon : ℝ) + (K : ℝ) * (1 - (rho : ℝ)) * (tau : ℝ) / 2) * (U.card : ℝ) -
      ((K : ℝ) * (1 - (rho : ℝ)) * (tau : ℝ) / 2 + (K : ℝ) * (rho : ℝ) / (kappa : ℝ)) * (high.card : ℝ) - (a0 : ℝ)) ≤
      chenMainAverage (observedMask H) (fun m => (trueLambda M hE m w i : ℝ)) := by
  intro d₀ U high
  let qD := fun _ : Fin n => (rho : ℝ)
  let qT := fun _ : Fin n => (tau : ℝ)
  let ED := bitsExpectation qD univ
  let ET := bitsExpectation qT univ
  let Z := fun m => trueSoft M hE m w i
  let R := fun m => (trueLambda M hE m w i : ℝ)
  let c := fun (D C : Finset (Fin n)) => (((C \ D) ∩ U).card : ℝ) / 2 + (((C \ D) ∩ high).card : ℝ) / 2 +
    ((D ∩ high).card : ℝ) / kappa
  have hρ₀ : 0 ≤ (rho : ℝ) := by norm_num [rho]
  have hρ₁ : (rho : ℝ) ≤ 1 := by norm_num [rho]
  have ht₀ : 0 ≤ (tau : ℝ) := by norm_num [tau]
  have ht₁ : (tau : ℝ) ≤ 1 := by norm_num [tau]
  have hPC (D C : Finset (Fin n)) :
      (boost : ℝ) * (ET (fun T => fairParityExpectation (fun p => Z ⟨observedMask H,D,C \ D,T \ D,p⟩)) - c D C) ≤
      ET (fun T => fairParityExpectation (fun p => R ⟨observedMask H,D,C \ D,T \ D,p⟩)) := by
    exact chen_true_expected_by_parity M hE ⟨observedMask H,D,C \ D,∅,false⟩ w i
  have h26 := bitsExpectation_mono qD (fun _ => hρ₀) (fun _ => hρ₁) univ (fun D _ =>
    bitsExpectation_mono qT (fun _ => ht₀) (fun _ => ht₁) univ (fun C _ => hPC D C))
  let cost := ED (fun D => ET (c D))
  have hc : cost = ((1 - (rho : ℝ)) * (tau : ℝ) / 2) * U.card + ((1 - (rho : ℝ)) * (tau : ℝ) / 2 + (rho : ℝ) / kappa) * high.card := by
    dsimp only [cost, ED, ET, c]
    simp only [bitsExpectation_add, div_eq_mul_inv, bitsExpectation_mul_right, bitsExpectation_const,
      qD, qT, guard_inter_mean, mask_inter_mean]
    ring
  have hf : (boost : ℝ) * (chenMainAverage (observedMask H) Z - cost) ≤
      chenMainAverage (observedMask H) R := by
    simpa only [chenMainAverage, cost, ED, ET, bitsExpectation_mul_left, bitsExpectation_sub] using h26
  exact chen_group_final_lower Y.card U.card high.card _ _ cost
    (chen_group_nominal_mean hn M hE H w i Y hY hI) hf hc.le

end TightCorner.ChenPolicy
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
