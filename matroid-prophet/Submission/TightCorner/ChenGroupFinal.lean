/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import Submission.TightCorner.ChenGroupRank
import Submission.TightCorner.ChenCost
import Submission.OAI.Probability.MatroidProphet.Algorithm.WeightedPayoff

namespace TightCorner.ChenPolicy
open Finset OAI.MatroidProphet OAI.MatroidProphet.MainAlgorithm

noncomputable def chenMainAverage {n : ℕ} (H : Finset (Fin n))
    (f : MainMasks n → ℝ) : ℝ :=
  bitsExpectation (fun _ => (rho : ℝ)) univ (fun D =>
    bitsExpectation (fun _ => (t : ℝ)) univ (fun C =>
      bitsExpectation (fun _ => (t : ℝ)) univ (fun T =>
        fairParityExpectation (fun p => f ⟨H,D,C,T,p⟩))))

theorem chenMainAverage_mono {n : ℕ} (H : Finset (Fin n)) {f g : MainMasks n → ℝ}
    (hf : ∀ m, m.H = H → f m ≤ g m) : chenMainAverage H f ≤ chenMainAverage H g := by
  unfold chenMainAverage
  have hr₀ : 0 ≤ (rho : ℝ) := by norm_num [rho]
  have hr₁ : (rho : ℝ) ≤ 1 := by norm_num [rho]
  have ht₀ : 0 ≤ (t : ℝ) := by norm_num [t]
  have ht₁ : (t : ℝ) ≤ 1 := by norm_num [t]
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

private theorem expectation_parity {n : ℕ} (q : ℝ) (f : Finset (Fin n) → Bool → ℝ) :
    bitsExpectation (fun _ => q) univ (fun S => fairParityExpectation (f S)) =
      fairParityExpectation (fun p => bitsExpectation (fun _ => q) univ (fun S => f S p)) := by
  simp only [fairParityExpectation, div_eq_mul_inv, bitsExpectation_mul_right, bitsExpectation_add]

/-- The conditional final-rank estimate, including all unlisted outcomes. -/
theorem chen_group_final_mean {n : ℕ} (hn : Nonempty (Fin n))
    (M : Matroid (Fin n)) (hE : M.E = Set.univ) (H : Fin n → Fin 2 → Bool)
    (w : Fin n → Option ℤ) (i : ℤ) (Y : Finset (Fin n))
    (hY : Y ⊆ trueGroup M ⟨observedMask H, ∅, ∅, ∅, false⟩ w i) (hI : M.Indep (Y : Set (Fin n))) :
    let d₀ : MainMasks n := ⟨observedMask H, ∅, ∅, ∅, false⟩
    let U := trueGroup M d₀ w i
    let high := higherTrueGroups M d₀ w i
    (t : ℝ) / (K : ℝ) * ((gamma : ℝ) * (Y.card : ℝ) -
      ((epsilon : ℝ) + (K : ℝ) * (t : ℝ) / 2) * (U.card : ℝ) -
      ((K : ℝ) * (t : ℝ) + (K : ℝ) * (rho : ℝ) / (kappa : ℝ)) * (high.card : ℝ) - (a0 : ℝ)) ≤
      chenMainAverage (observedMask H) (fun m => (trueLambda M hE m w i : ℝ)) := by
  intro d₀ U high
  let qD := fun _ : Fin n => (rho : ℝ)
  let qT := fun _ : Fin n => (t : ℝ)
  let ED := bitsExpectation qD univ
  let ET := bitsExpectation qT univ
  let Z := fun m => (trueZ M hE m w i : ℝ)
  let R := fun m => (trueLambda M hE m w i : ℝ)
  let c := fun (D C : Finset (Fin n)) (p : Bool) =>
    (chenTrueOwn M hE ⟨observedMask H,D,C,∅,p⟩ w i : ℝ) + (C ∩ high).card +
    ((D ∩ high).card : ℝ) / kappa
  let cbar := fun (D C : Finset (Fin n)) => fairParityExpectation (c D C)
  have hρ₀ : 0 ≤ (rho : ℝ) := by norm_num [rho]
  have hρ₁ : (rho : ℝ) ≤ 1 := by norm_num [rho]
  have ht₀ : 0 ≤ (t : ℝ) := by norm_num [t]
  have ht₁ : (t : ℝ) ≤ 1 := by norm_num [t]
  have hT (D C : Finset (Fin n)) (p : Bool) :
      (t : ℝ) * (ET (fun T => Z ⟨observedMask H,D,C,T,p⟩) - c D C p) ≤
        ET (fun T => R ⟨observedMask H,D,C,T,p⟩) :=
    chen_true_expected_nominal_to_final M hE ⟨observedMask H,D,C,∅,p⟩ w i
  have hPC (D C : Finset (Fin n)) :
      (t : ℝ) * (ET (fun T => fairParityExpectation (fun p => Z ⟨observedMask H,D,C,T,p⟩)) - cbar D C) ≤
      ET (fun T => fairParityExpectation (fun p => R ⟨observedMask H,D,C,T,p⟩)) := by
    have hF := hT D C false
    have hTr := hT D C true
    have hcostp : cbar D C = (c D C false + c D C true) / 2 := by
      simp [fairParityExpectation, cbar]
    rw [hcostp]
    dsimp only [ET] at hF hTr ⊢
    rw [expectation_parity, expectation_parity]
    simp only [fairParityExpectation]
    linarith only [hF, hTr]
  have h26 := bitsExpectation_mono qD (fun _ => hρ₀) (fun _ => hρ₁) univ (fun D _ =>
    bitsExpectation_mono qT (fun _ => ht₀) (fun _ => ht₁) univ (fun C _ => hPC D C))
  let cost := ED (fun D => ET (cbar D))
  have hownle : ED (fun D => ET (fun C => fairParityExpectation
        (fun p => (chenTrueOwn M hE ⟨observedMask H,D,C,∅,p⟩ w i : ℝ)))) ≤
      (t : ℝ) * U.card / 2 := by
    have hpt (D C : Finset (Fin n)) :
        fairParityExpectation (fun p => (chenTrueOwn M hE ⟨observedMask H,D,C,∅,p⟩ w i : ℝ)) ≤
          ((C ∩ U).card : ℝ) / 2 :=
      chenTrueOwn_parity M hE ⟨observedMask H,D,C,∅,false⟩ w i
    have hbound := bitsExpectation_mono qD (fun _ => hρ₀) (fun _ => hρ₁) univ (fun D _ =>
      bitsExpectation_mono qT (fun _ => ht₀) (fun _ => ht₁) univ (fun C _ => hpt D C))
    refine hbound.trans_eq ?_
    show ED (fun D => ET (fun C => ((C ∩ U).card : ℝ) / 2)) = (t : ℝ) * U.card / 2
    dsimp only [ED, ET, qD, qT]
    simp only [div_eq_mul_inv, bitsExpectation_mul_right, bitsExpectation_const, mask_inter_mean]
  have hcrest : ED (fun D => ET (fun C => (((C ∩ high).card : ℝ) +
        ((D ∩ high).card : ℝ) / kappa))) =
      ((t : ℝ) + (rho : ℝ) / kappa) * high.card := by
    dsimp only [ED, ET, qD, qT]
    simp only [bitsExpectation_add, div_eq_mul_inv, bitsExpectation_mul_right, bitsExpectation_const,
      mask_inter_mean]
    ring
  have hc : cost ≤ (t : ℝ) * U.card / 2 +
      ((t : ℝ) + (rho : ℝ) / kappa) * high.card := by
    have hsplit : cost = ED (fun D => ET (fun C => fairParityExpectation
          (fun p => (chenTrueOwn M hE ⟨observedMask H,D,C,∅,p⟩ w i : ℝ)))) +
        ED (fun D => ET (fun C => (((C ∩ high).card : ℝ) +
          ((D ∩ high).card : ℝ) / kappa))) := by
      dsimp only [cost, ED, ET, cbar, c]
      simp only [bitsExpectation_add, fairParityExpectation, div_eq_mul_inv]
      rw [← bitsExpectation_add, ← bitsExpectation_add]
      apply bitsExpectation_congr
      intro D _
      rw [← bitsExpectation_add, ← bitsExpectation_add]
      apply bitsExpectation_congr
      intro C _
      ring
    rw [hsplit, hcrest]
    exact add_le_add hownle le_rfl
  have hf : (t : ℝ) * (chenMainAverage (observedMask H) Z - cost) ≤
      chenMainAverage (observedMask H) R := by
    simpa only [chenMainAverage, cost, ED, ET, bitsExpectation_mul_left, bitsExpectation_sub] using h26
  exact chen_group_final_lower Y.card U.card high.card _ _ cost
    (chen_group_nominal_mean hn M hE H w i Y hY hI) hf hc

end TightCorner.ChenPolicy
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
