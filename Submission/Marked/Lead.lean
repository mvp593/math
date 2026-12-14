/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import Submission.Marked.Diag
set_option maxHeartbeats 4000000
section Src_MarkedMainT2Lead

open MeasureTheory Polynomial
open scoped BigOperators ArithmeticFunction ArithmeticFunction.Moebius Nat Real
noncomputable section
set_option Elab.async false
namespace Distinct67.MarkedGram
open BHB BHB.MT BHB.M2
def DeltaPoly (P : Polynomial ℝ) (j : ℕ) (u v : ℝ) : ℝ :=
  -(P.derivative.eval (1 - u)) * v ^ j + (j : ℝ) * P.eval (1 - u) * v ^ (j - 1)
def HDelta (q kh : Polynomial ℝ) (j : ℕ) (u : ℝ) : ℝ :=
  ∫ v in (0 : ℝ)..(1 - u), kh.eval v * DeltaPoly q j (u + v) v
def kapUU (P₁ P₂ : Polynomial ℝ) (i j : ℕ) : ℝ :=
  ∫ w in (0 : ℝ)..1, DeltaPoly P₁ j w 0 * DeltaPoly P₂ i w 0
def kapMU (t₁ : MarkTerm) (P₂ : Polynomial ℝ) (i j : ℕ) : ℝ :=
  (∫ w in (0 : ℝ)..1, HDelta t₁.q t₁.kh j w * DeltaPoly P₂ i w 0)
    - (∫ v in (0 : ℝ)..1, t₁.kh.eval v
        * ∫ w in (0 : ℝ)..(1 - v), DeltaPoly t₁.q j (v + w) 0 * DeltaPoly P₂ i (v + w) 0)
def kapMM (t₁ t₂ : MarkTerm) (i j : ℕ) : ℝ :=
  (∫ w in (0 : ℝ)..1, HDelta t₁.q t₁.kh j w * HDelta t₂.q t₂.kh i w)
    - (∫ v in (0 : ℝ)..1, t₁.kh.eval v
        * ∫ w in (0 : ℝ)..(1 - v), DeltaPoly t₁.q j (v + w) 0 * HDelta t₂.q t₂.kh i (v + w))
    - (∫ w' in (0 : ℝ)..1, t₂.kh.eval w'
        * ∫ w in (0 : ℝ)..(1 - w'), HDelta t₁.q t₁.kh j (w' + w) * DeltaPoly t₂.q i (w' + w) 0)
    + (∫ v in (0 : ℝ)..1, v * t₁.kh.eval v * t₂.kh.eval v
        * ∫ w in (0 : ℝ)..(1 - v), DeltaPoly t₁.q j (v + w) 0 * DeltaPoly t₂.q i (v + w) 0)
    + (∫ v in (0 : ℝ)..1, t₁.kh.eval v
        * ∫ w' in (0 : ℝ)..(1 - v), t₂.kh.eval w'
            * ∫ w in (0 : ℝ)..(1 - v - w'),
                DeltaPoly t₁.q j (v + w' + w) 0 * DeltaPoly t₂.q i (v + w' + w) 0)
def kapMarked (g : MarkedTap) (i j : ℕ) : ℝ :=
  kapUU g.f g.f i j
    + (g.marks.map fun t₁ => kapMU t₁ g.f i j).sum
    + (g.marks.map fun t₂ => kapMU t₂ g.f j i).sum
    + (g.marks.map fun t₁ => (g.marks.map fun t₂ => kapMM t₁ t₂ i j).sum).sum
def cMMarked (g : MarkedTap) (θ : ℝ) : ℝ :=
  kapMarked g 0 0 / (3 * θ)
    - (kapMarked g 1 0 + kapMarked g 0 1) / 2
    + θ * kapMarked g 1 1
    + θ ^ 2 * ((kapMarked g 3 0 + kapMarked g 0 3) / 6
        - (kapMarked g 2 1 + kapMarked g 1 2) / 2)
def brLeadMarked (g : MarkedTap) (ly l : ℝ) : ℝ :=
  l ^ 3 * kapMarked g 0 0 / (3 * ly)
    - l ^ 2 * ((kapMarked g 1 0 + kapMarked g 0 1) / 2)
    + l * ly * kapMarked g 1 1
    + ly ^ 2 * ((kapMarked g 3 0 + kapMarked g 0 3) / 6
        - (kapMarked g 2 1 + kapMarked g 1 2) / 2)
theorem cMMarked_std_eq (g : MarkedTap) (hmarks : g.marks = []) (θ : ℝ) :
    cMMarked g θ
      = (∫ u in (0 : ℝ)..1, g.f.derivative.eval u ^ 2) / (3 * θ)
        + g.f.eval 1 ^ 2 / 2
        + θ * ∫ u in (0 : ℝ)..1, g.f.eval u ^ 2 := by
  have hkap : ∀ i j, kapMarked g i j = kapUU g.f g.f i j := fun i j => by
    simp [kapMarked, hmarks]
  have h00 : kapUU g.f g.f 0 0 = ∫ u in (0 : ℝ)..1, g.f.derivative.eval u ^ 2 := by
    unfold kapUU DeltaPoly
    have hcomp := intervalIntegral.integral_comp_sub_left
      (f := fun u : ℝ => g.f.derivative.eval u ^ 2) (a := (0 : ℝ)) (b := 1) (1 : ℝ)
    simp only [sub_zero, sub_self] at hcomp
    rw [← hcomp]
    refine intervalIntegral.integral_congr fun w _ => ?_
    ring
  have h10 : kapUU g.f g.f 1 0 = -(g.f.eval 1 ^ 2 / 2) := by
    have hd : ∀ w ∈ Set.uIcc (0 : ℝ) 1,
        HasDerivAt (fun w : ℝ => g.f.eval (1 - w) ^ 2 / 2)
          (-(g.f.derivative.eval (1 - w)) * g.f.eval (1 - w)) w := by
      intro w _
      have hsub : HasDerivAt (fun w : ℝ => (1 : ℝ) - w) (-1) w :=
        (hasDerivAt_id' w).const_sub (1 : ℝ)
      have hf : HasDerivAt (fun w : ℝ => g.f.eval (1 - w))
          (g.f.derivative.eval (1 - w) * (-1)) w :=
        (Polynomial.hasDerivAt g.f (1 - w)).comp w hsub
      have hsq : HasDerivAt (fun w : ℝ => g.f.eval (1 - w) ^ 2 / 2)
          ((2 : ℝ) * g.f.eval (1 - w) ^ (2 - 1) * (g.f.derivative.eval (1 - w) * (-1)) / 2) w :=
        (hf.pow 2).div_const 2
      refine hsq.congr_deriv ?_
      ring
    have heq : kapUU g.f g.f 1 0
        = ∫ w in (0 : ℝ)..1, -(g.f.derivative.eval (1 - w)) * g.f.eval (1 - w) := by
      unfold kapUU DeltaPoly
      refine intervalIntegral.integral_congr fun w _ => ?_
      simp
    rw [heq, intervalIntegral.integral_eq_sub_of_hasDerivAt hd]
    · simp [g.f_zero]
    · have hcont : Continuous (fun w : ℝ => -(g.f.derivative.eval (1 - w)) * g.f.eval (1 - w)) :=
        ((g.f.derivative.continuous.comp (continuous_const.sub continuous_id)).neg).mul
          (g.f.continuous.comp (continuous_const.sub continuous_id))
      exact hcont.intervalIntegrable 0 1
  have h01 : kapUU g.f g.f 0 1 = kapUU g.f g.f 1 0 := by
    unfold kapUU
    exact intervalIntegral.integral_congr fun w _ => mul_comm _ _
  have h11 : kapUU g.f g.f 1 1 = ∫ u in (0 : ℝ)..1, g.f.eval u ^ 2 := by
    unfold kapUU DeltaPoly
    have hcomp := intervalIntegral.integral_comp_sub_left
      (f := fun u : ℝ => g.f.eval u ^ 2) (a := (0 : ℝ)) (b := 1) (1 : ℝ)
    simp only [sub_zero, sub_self] at hcomp
    rw [← hcomp]
    refine intervalIntegral.integral_congr fun w _ => ?_
    simp [sq]
  have hzero_ge2 : ∀ i j : ℕ, 2 ≤ i ∨ 2 ≤ j → kapUU g.f g.f i j = 0 := by
    intro i j h
    unfold kapUU
    have hpt : ∀ w : ℝ, DeltaPoly g.f j w 0 * DeltaPoly g.f i w 0 = 0 := fun w => by
      rcases h with hi | hj
      · have : DeltaPoly g.f i w 0 = 0 := by
          unfold DeltaPoly
          rw [zero_pow (by omega), zero_pow (by omega)]
          ring
        rw [this, mul_zero]
      · have : DeltaPoly g.f j w 0 = 0 := by
          unfold DeltaPoly
          rw [zero_pow (by omega), zero_pow (by omega)]
          ring
        rw [this, zero_mul]
    simp [hpt]
  unfold cMMarked
  rw [hkap, hkap, hkap, hkap, hkap, hkap, hkap, hkap,
    h00, h01, h10, h11,
    hzero_ge2 3 0 (Or.inl (by norm_num)), hzero_ge2 0 3 (Or.inr (by norm_num)),
    hzero_ge2 2 1 (Or.inl (by norm_num)), hzero_ge2 1 2 (Or.inr (by norm_num))]
  ring
namespace T2L
theorem sum_choose_dFPoly (P : Polynomial ℝ) (j : ℕ) (hj : j ≤ 3) (w v : ℝ) :
    ∑ r ∈ Finset.range (j + 1), (j.choose r : ℝ) * (-w) ^ (j - r) * dFPoly P r (w + v)
      = DeltaPoly P j (w + v) v := by
  interval_cases j
  · simp [dFPoly, DeltaPoly]
  · simp [Finset.sum_range_succ, dFPoly, DeltaPoly]
    ring
  · simp [Finset.sum_range_succ, dFPoly, DeltaPoly, Nat.choose]
    ring
  · simp [Finset.sum_range_succ, dFPoly, DeltaPoly, Nat.choose]
    ring
theorem sum_choose_dFPoly_zero (P : Polynomial ℝ) (j : ℕ) (hj : j ≤ 3) (u : ℝ) :
    ∑ r ∈ Finset.range (j + 1), (j.choose r : ℝ) * (-u) ^ (j - r) * dFPoly P r u
      = DeltaPoly P j u 0 := by
  simpa [add_zero] using sum_choose_dFPoly P j hj u 0
theorem sum_choose_Hmk (q kh : Polynomial ℝ) (j : ℕ) (hj : j ≤ 3) (u : ℝ) :
    ∑ r ∈ Finset.range (j + 1), (j.choose r : ℝ) * (-u) ^ (j - r) * Hmk q kh r u
      = HDelta q kh j u := by
  unfold Hmk HDelta
  have h1 : ∀ r : ℕ, (j.choose r : ℝ) * (-u) ^ (j - r)
        * ∫ v in (0 : ℝ)..(1 - u), kh.eval v * dFPoly q r (u + v)
      = ∫ v in (0 : ℝ)..(1 - u),
          ((j.choose r : ℝ) * (-u) ^ (j - r)) * (kh.eval v * dFPoly q r (u + v)) :=
    fun r => (intervalIntegral.integral_const_mul _ _).symm
  simp_rw [h1]
  rw [← intervalIntegral.integral_finsetSum]
  · refine intervalIntegral.integral_congr fun v _ => ?_
    rw [← sum_choose_dFPoly q j hj u v, Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ => by ring
  · intro r _
    have hc : Continuous (fun v : ℝ =>
        ((j.choose r : ℝ) * (-u) ^ (j - r)) * (kh.eval v * dFPoly q r (u + v))) :=
      continuous_const.mul (kh.continuous.mul
        ((T2D.contDiff_dFPoly q r).continuous.comp (continuous_const.add continuous_id)))
    exact hc.intervalIntegrable _ _
theorem continuous_shift_int (G : ℝ → ℝ) (hG : Continuous G) :
    Continuous (fun v : ℝ => ∫ w in (0 : ℝ)..(1 - v), G (v + w)) := by
  have h := (T2D.contDiff_one_integral_poly_shift (1 : Polynomial ℝ) G hG).continuous
  simpa only [Polynomial.eval_one, one_mul] using h
theorem continuous_shift_int2 (kh₂ : Polynomial ℝ) (G : ℝ → ℝ) (hG : Continuous G) :
    Continuous (fun v : ℝ =>
      ∫ w' in (0 : ℝ)..(1 - v), kh₂.eval w' * ∫ w in (0 : ℝ)..(1 - v - w'), G (v + w' + w)) := by
  set Φ : ℝ → ℝ := fun s => ∫ w in (0 : ℝ)..(1 - s), G (s + w)
  have hΦ : Continuous Φ := continuous_shift_int G hG
  have heq : (fun v : ℝ =>
        ∫ w' in (0 : ℝ)..(1 - v), kh₂.eval w' * ∫ w in (0 : ℝ)..(1 - v - w'), G (v + w' + w))
      = fun v : ℝ => ∫ w' in (0 : ℝ)..(1 - v), kh₂.eval w' * Φ (v + w') := by
    ext v
    refine intervalIntegral.integral_congr fun w' _ => ?_
    congr 1
    dsimp only [Φ]
    rw [show (1 : ℝ) - v - w' = 1 - (v + w') by ring]
  rw [heq]
  exact (T2D.contDiff_one_integral_poly_shift kh₂ Φ hΦ).continuous
theorem sum2_integral1 (i j : ℕ) (a b : ℝ) (ψ : ℝ → ℝ) (hψ : Continuous ψ)
    (F₁ F₂ : ℕ → ℝ → ℝ) (hF₁ : ∀ r, Continuous (F₁ r)) (hF₂ : ∀ r, Continuous (F₂ r)) :
    ∑ r₂ ∈ Finset.range (i + 1), ∑ r₁ ∈ Finset.range (j + 1),
        ((i.choose r₂ : ℝ) * (j.choose r₁ : ℝ) * (-1) ^ (i - r₂ + (j - r₁)))
          * ∫ w in a..b, F₁ r₁ (ψ w) * F₂ r₂ (ψ w) * (ψ w) ^ (i - r₂ + (j - r₁))
      = ∫ w in a..b,
          (∑ r₁ ∈ Finset.range (j + 1), (j.choose r₁ : ℝ) * (-(ψ w)) ^ (j - r₁) * F₁ r₁ (ψ w))
            * (∑ r₂ ∈ Finset.range (i + 1), (i.choose r₂ : ℝ) * (-(ψ w)) ^ (i - r₂) * F₂ r₂ (ψ w)) := by
  have hc : ∀ r₂ r₁ : ℕ, Continuous (fun w : ℝ =>
      ((i.choose r₂ : ℝ) * (j.choose r₁ : ℝ) * (-1) ^ (i - r₂ + (j - r₁)))
        * (F₁ r₁ (ψ w) * F₂ r₂ (ψ w) * (ψ w) ^ (i - r₂ + (j - r₁)))) := fun r₂ r₁ =>
    continuous_const.mul
      ((((hF₁ r₁).comp hψ).mul ((hF₂ r₂).comp hψ)).mul (hψ.pow _))
  have h1 : ∀ r₂ r₁ : ℕ,
      ((i.choose r₂ : ℝ) * (j.choose r₁ : ℝ) * (-1) ^ (i - r₂ + (j - r₁)))
        * ∫ w in a..b, F₁ r₁ (ψ w) * F₂ r₂ (ψ w) * (ψ w) ^ (i - r₂ + (j - r₁))
      = ∫ w in a..b, ((i.choose r₂ : ℝ) * (j.choose r₁ : ℝ) * (-1) ^ (i - r₂ + (j - r₁)))
          * (F₁ r₁ (ψ w) * F₂ r₂ (ψ w) * (ψ w) ^ (i - r₂ + (j - r₁))) :=
    fun r₂ r₁ => (intervalIntegral.integral_const_mul _ _).symm
  simp_rw [h1]
  have h_in : ∀ r₂ : ℕ,
      ∑ r₁ ∈ Finset.range (j + 1), ∫ w in a..b,
        ((i.choose r₂ : ℝ) * (j.choose r₁ : ℝ) * (-1) ^ (i - r₂ + (j - r₁)))
          * (F₁ r₁ (ψ w) * F₂ r₂ (ψ w) * (ψ w) ^ (i - r₂ + (j - r₁)))
      = ∫ w in a..b, ∑ r₁ ∈ Finset.range (j + 1),
        ((i.choose r₂ : ℝ) * (j.choose r₁ : ℝ) * (-1) ^ (i - r₂ + (j - r₁)))
          * (F₁ r₁ (ψ w) * F₂ r₂ (ψ w) * (ψ w) ^ (i - r₂ + (j - r₁))) := fun r₂ =>
    (intervalIntegral.integral_finsetSum fun r₁ _ => (hc r₂ r₁).intervalIntegrable a b).symm
  simp_rw [h_in]
  rw [← intervalIntegral.integral_finsetSum]
  · refine intervalIntegral.integral_congr fun w _ => ?_
    rw [Finset.sum_mul_sum, Finset.sum_comm]
    refine Finset.sum_congr rfl fun r₂ _ => Finset.sum_congr rfl fun r₁ _ => ?_
    simp only [neg_pow (ψ w), pow_add]
    ring
  · intro r₂ _
    exact (continuous_finsetSum _ fun r₁ _ => hc r₂ r₁).intervalIntegrable a b
theorem sum2_integral2 (i j : ℕ) (W : ℝ → ℝ) (hW : Continuous W)
    (F₁ F₂ : ℕ → ℝ → ℝ) (hF₁ : ∀ r, Continuous (F₁ r)) (hF₂ : ∀ r, Continuous (F₂ r)) :
    ∑ r₂ ∈ Finset.range (i + 1), ∑ r₁ ∈ Finset.range (j + 1),
        ((i.choose r₂ : ℝ) * (j.choose r₁ : ℝ) * (-1) ^ (i - r₂ + (j - r₁)))
          * ∫ v in (0 : ℝ)..1, W v * ∫ w in (0 : ℝ)..(1 - v),
              F₁ r₁ (v + w) * F₂ r₂ (v + w) * (v + w) ^ (i - r₂ + (j - r₁))
      = ∫ v in (0 : ℝ)..1, W v * ∫ w in (0 : ℝ)..(1 - v),
          (∑ r₁ ∈ Finset.range (j + 1), (j.choose r₁ : ℝ) * (-(v + w)) ^ (j - r₁) * F₁ r₁ (v + w))
            * (∑ r₂ ∈ Finset.range (i + 1), (i.choose r₂ : ℝ) * (-(v + w)) ^ (i - r₂) * F₂ r₂ (v + w)) := by
  have hc_in : ∀ r₂ r₁ : ℕ, Continuous (fun v : ℝ =>
      W v * ∫ w in (0 : ℝ)..(1 - v),
        F₁ r₁ (v + w) * F₂ r₂ (v + w) * (v + w) ^ (i - r₂ + (j - r₁))) := fun r₂ r₁ =>
    hW.mul (continuous_shift_int
      (fun u => F₁ r₁ u * F₂ r₂ u * u ^ (i - r₂ + (j - r₁)))
      (((hF₁ r₁).mul (hF₂ r₂)).mul (continuous_pow _)))
  have h1 : ∀ r₂ r₁ : ℕ,
      ((i.choose r₂ : ℝ) * (j.choose r₁ : ℝ) * (-1) ^ (i - r₂ + (j - r₁)))
        * ∫ v in (0 : ℝ)..1, W v * ∫ w in (0 : ℝ)..(1 - v),
            F₁ r₁ (v + w) * F₂ r₂ (v + w) * (v + w) ^ (i - r₂ + (j - r₁))
      = ∫ v in (0 : ℝ)..1,
          ((i.choose r₂ : ℝ) * (j.choose r₁ : ℝ) * (-1) ^ (i - r₂ + (j - r₁)))
            * (W v * ∫ w in (0 : ℝ)..(1 - v),
                F₁ r₁ (v + w) * F₂ r₂ (v + w) * (v + w) ^ (i - r₂ + (j - r₁))) :=
    fun r₂ r₁ => (intervalIntegral.integral_const_mul _ _).symm
  simp_rw [h1]
  have h_in : ∀ r₂ : ℕ,
      ∑ r₁ ∈ Finset.range (j + 1), ∫ v in (0 : ℝ)..1,
        ((i.choose r₂ : ℝ) * (j.choose r₁ : ℝ) * (-1) ^ (i - r₂ + (j - r₁)))
          * (W v * ∫ w in (0 : ℝ)..(1 - v),
              F₁ r₁ (v + w) * F₂ r₂ (v + w) * (v + w) ^ (i - r₂ + (j - r₁)))
      = ∫ v in (0 : ℝ)..1, ∑ r₁ ∈ Finset.range (j + 1),
        ((i.choose r₂ : ℝ) * (j.choose r₁ : ℝ) * (-1) ^ (i - r₂ + (j - r₁)))
          * (W v * ∫ w in (0 : ℝ)..(1 - v),
              F₁ r₁ (v + w) * F₂ r₂ (v + w) * (v + w) ^ (i - r₂ + (j - r₁))) := fun r₂ =>
    (intervalIntegral.integral_finsetSum fun r₁ _ =>
      (continuous_const.mul (hc_in r₂ r₁)).intervalIntegrable 0 1).symm
  simp_rw [h_in]
  rw [← intervalIntegral.integral_finsetSum]
  · refine intervalIntegral.integral_congr fun v _ => ?_
    have hpull : ∑ r₂ ∈ Finset.range (i + 1), ∑ r₁ ∈ Finset.range (j + 1),
          ((i.choose r₂ : ℝ) * (j.choose r₁ : ℝ) * (-1) ^ (i - r₂ + (j - r₁)))
            * (W v * ∫ w in (0 : ℝ)..(1 - v),
                F₁ r₁ (v + w) * F₂ r₂ (v + w) * (v + w) ^ (i - r₂ + (j - r₁)))
        = W v * ∑ r₂ ∈ Finset.range (i + 1), ∑ r₁ ∈ Finset.range (j + 1),
            ((i.choose r₂ : ℝ) * (j.choose r₁ : ℝ) * (-1) ^ (i - r₂ + (j - r₁)))
              * ∫ w in (0 : ℝ)..(1 - v),
                  F₁ r₁ (v + w) * F₂ r₂ (v + w) * (v + w) ^ (i - r₂ + (j - r₁)) := by
      simp only [Finset.mul_sum]
      exact Finset.sum_congr rfl fun r₂ _ => Finset.sum_congr rfl fun r₁ _ => by ring
    rw [hpull, sum2_integral1 i j 0 (1 - v) (fun w => v + w)
      (continuous_const.add continuous_id) F₁ F₂ hF₁ hF₂]
  · intro r₂ _
    exact (continuous_finsetSum _ fun r₁ _ =>
      continuous_const.mul (hc_in r₂ r₁)).intervalIntegrable 0 1
theorem sum2_integral3 (i j : ℕ) (kh₁ kh₂ : Polynomial ℝ)
    (F₁ F₂ : ℕ → ℝ → ℝ) (hF₁ : ∀ r, Continuous (F₁ r)) (hF₂ : ∀ r, Continuous (F₂ r)) :
    ∑ r₂ ∈ Finset.range (i + 1), ∑ r₁ ∈ Finset.range (j + 1),
        ((i.choose r₂ : ℝ) * (j.choose r₁ : ℝ) * (-1) ^ (i - r₂ + (j - r₁)))
          * ∫ v in (0 : ℝ)..1, kh₁.eval v
              * ∫ w' in (0 : ℝ)..(1 - v), kh₂.eval w'
                  * ∫ w in (0 : ℝ)..(1 - v - w'),
                      F₁ r₁ (v + w' + w) * F₂ r₂ (v + w' + w) * (v + w' + w) ^ (i - r₂ + (j - r₁))
      = ∫ v in (0 : ℝ)..1, kh₁.eval v
          * ∫ w' in (0 : ℝ)..(1 - v), kh₂.eval w'
              * ∫ w in (0 : ℝ)..(1 - v - w'),
                  (∑ r₁ ∈ Finset.range (j + 1),
                      (j.choose r₁ : ℝ) * (-(v + w' + w)) ^ (j - r₁) * F₁ r₁ (v + w' + w))
                    * (∑ r₂ ∈ Finset.range (i + 1),
                        (i.choose r₂ : ℝ) * (-(v + w' + w)) ^ (i - r₂) * F₂ r₂ (v + w' + w)) := by
  have hc_v : ∀ r₂ r₁ : ℕ, Continuous (fun v : ℝ =>
      kh₁.eval v * ∫ w' in (0 : ℝ)..(1 - v), kh₂.eval w'
        * ∫ w in (0 : ℝ)..(1 - v - w'),
            F₁ r₁ (v + w' + w) * F₂ r₂ (v + w' + w) * (v + w' + w) ^ (i - r₂ + (j - r₁))) :=
    fun r₂ r₁ => kh₁.continuous.mul (continuous_shift_int2 kh₂
      (fun u => F₁ r₁ u * F₂ r₂ u * u ^ (i - r₂ + (j - r₁)))
      (((hF₁ r₁).mul (hF₂ r₂)).mul (continuous_pow _)))
  have hc_w' : ∀ (v : ℝ) (r₂ r₁ : ℕ), Continuous (fun w' : ℝ =>
      kh₂.eval w' * ∫ w in (0 : ℝ)..(1 - v - w'),
        F₁ r₁ (v + w' + w) * F₂ r₂ (v + w' + w) * (v + w' + w) ^ (i - r₂ + (j - r₁))) := by
    intro v r₂ r₁
    have hG : Continuous (fun u => F₁ r₁ u * F₂ r₂ u * u ^ (i - r₂ + (j - r₁))) :=
      ((hF₁ r₁).mul (hF₂ r₂)).mul (continuous_pow _)
    have hΦ : Continuous (fun s : ℝ => ∫ w in (0 : ℝ)..(1 - s),
        F₁ r₁ (s + w) * F₂ r₂ (s + w) * (s + w) ^ (i - r₂ + (j - r₁))) :=
      continuous_shift_int _ hG
    have hcont_in : Continuous (fun w' : ℝ => ∫ w in (0 : ℝ)..(1 - v - w'),
          F₁ r₁ (v + w' + w) * F₂ r₂ (v + w' + w) * (v + w' + w) ^ (i - r₂ + (j - r₁))) := by
      have heq : (fun w' : ℝ => ∫ w in (0 : ℝ)..(1 - v - w'),
            F₁ r₁ (v + w' + w) * F₂ r₂ (v + w' + w) * (v + w' + w) ^ (i - r₂ + (j - r₁)))
          = fun w' : ℝ => ∫ w in (0 : ℝ)..(1 - (v + w')),
              F₁ r₁ ((v + w') + w) * F₂ r₂ ((v + w') + w) * ((v + w') + w) ^ (i - r₂ + (j - r₁)) := by
        ext w'
        rw [show (1 : ℝ) - v - w' = 1 - (v + w') by ring]
      rw [heq]
      exact hΦ.comp (continuous_const.add continuous_id)
    exact kh₂.continuous.mul hcont_in
  have h1 : ∀ r₂ r₁ : ℕ,
      ((i.choose r₂ : ℝ) * (j.choose r₁ : ℝ) * (-1) ^ (i - r₂ + (j - r₁)))
        * ∫ v in (0 : ℝ)..1, kh₁.eval v
            * ∫ w' in (0 : ℝ)..(1 - v), kh₂.eval w'
                * ∫ w in (0 : ℝ)..(1 - v - w'),
                    F₁ r₁ (v + w' + w) * F₂ r₂ (v + w' + w) * (v + w' + w) ^ (i - r₂ + (j - r₁))
      = ∫ v in (0 : ℝ)..1,
          ((i.choose r₂ : ℝ) * (j.choose r₁ : ℝ) * (-1) ^ (i - r₂ + (j - r₁)))
            * (kh₁.eval v * ∫ w' in (0 : ℝ)..(1 - v), kh₂.eval w'
                * ∫ w in (0 : ℝ)..(1 - v - w'),
                    F₁ r₁ (v + w' + w) * F₂ r₂ (v + w' + w) * (v + w' + w) ^ (i - r₂ + (j - r₁))) :=
    fun r₂ r₁ => (intervalIntegral.integral_const_mul _ _).symm
  simp_rw [h1]
  have h_in1 : ∀ r₂ : ℕ,
      ∑ r₁ ∈ Finset.range (j + 1), ∫ v in (0 : ℝ)..1,
        ((i.choose r₂ : ℝ) * (j.choose r₁ : ℝ) * (-1) ^ (i - r₂ + (j - r₁)))
          * (kh₁.eval v * ∫ w' in (0 : ℝ)..(1 - v), kh₂.eval w'
              * ∫ w in (0 : ℝ)..(1 - v - w'),
                  F₁ r₁ (v + w' + w) * F₂ r₂ (v + w' + w) * (v + w' + w) ^ (i - r₂ + (j - r₁)))
      = ∫ v in (0 : ℝ)..1, ∑ r₁ ∈ Finset.range (j + 1),
        ((i.choose r₂ : ℝ) * (j.choose r₁ : ℝ) * (-1) ^ (i - r₂ + (j - r₁)))
          * (kh₁.eval v * ∫ w' in (0 : ℝ)..(1 - v), kh₂.eval w'
              * ∫ w in (0 : ℝ)..(1 - v - w'),
                  F₁ r₁ (v + w' + w) * F₂ r₂ (v + w' + w) * (v + w' + w) ^ (i - r₂ + (j - r₁))) :=
    fun r₂ => (intervalIntegral.integral_finsetSum fun r₁ _ =>
      (continuous_const.mul (hc_v r₂ r₁)).intervalIntegrable 0 1).symm
  simp_rw [h_in1]
  rw [← intervalIntegral.integral_finsetSum]
  · refine intervalIntegral.integral_congr fun v _ => ?_
    have hpull1 : ∑ r₂ ∈ Finset.range (i + 1), ∑ r₁ ∈ Finset.range (j + 1),
          ((i.choose r₂ : ℝ) * (j.choose r₁ : ℝ) * (-1) ^ (i - r₂ + (j - r₁)))
            * (kh₁.eval v * ∫ w' in (0 : ℝ)..(1 - v), kh₂.eval w'
                * ∫ w in (0 : ℝ)..(1 - v - w'),
                    F₁ r₁ (v + w' + w) * F₂ r₂ (v + w' + w) * (v + w' + w) ^ (i - r₂ + (j - r₁)))
        = kh₁.eval v * ∑ r₂ ∈ Finset.range (i + 1), ∑ r₁ ∈ Finset.range (j + 1),
            ∫ w' in (0 : ℝ)..(1 - v),
              ((i.choose r₂ : ℝ) * (j.choose r₁ : ℝ) * (-1) ^ (i - r₂ + (j - r₁)))
                * (kh₂.eval w' * ∫ w in (0 : ℝ)..(1 - v - w'),
                    F₁ r₁ (v + w' + w) * F₂ r₂ (v + w' + w) * (v + w' + w) ^ (i - r₂ + (j - r₁))) := by
      simp only [Finset.mul_sum]
      refine Finset.sum_congr rfl fun r₂ _ => Finset.sum_congr rfl fun r₁ _ => ?_
      rw [intervalIntegral.integral_const_mul]
      ring
    rw [hpull1]
    congr 1
    have h_in2 : ∀ r₂ : ℕ,
        ∑ r₁ ∈ Finset.range (j + 1), ∫ w' in (0 : ℝ)..(1 - v),
          ((i.choose r₂ : ℝ) * (j.choose r₁ : ℝ) * (-1) ^ (i - r₂ + (j - r₁)))
            * (kh₂.eval w' * ∫ w in (0 : ℝ)..(1 - v - w'),
                F₁ r₁ (v + w' + w) * F₂ r₂ (v + w' + w) * (v + w' + w) ^ (i - r₂ + (j - r₁)))
        = ∫ w' in (0 : ℝ)..(1 - v), ∑ r₁ ∈ Finset.range (j + 1),
          ((i.choose r₂ : ℝ) * (j.choose r₁ : ℝ) * (-1) ^ (i - r₂ + (j - r₁)))
            * (kh₂.eval w' * ∫ w in (0 : ℝ)..(1 - v - w'),
                F₁ r₁ (v + w' + w) * F₂ r₂ (v + w' + w) * (v + w' + w) ^ (i - r₂ + (j - r₁))) :=
      fun r₂ => (intervalIntegral.integral_finsetSum fun r₁ _ =>
        (continuous_const.mul (hc_w' v r₂ r₁)).intervalIntegrable 0 (1 - v)).symm
    simp_rw [h_in2]
    rw [← intervalIntegral.integral_finsetSum]
    · refine intervalIntegral.integral_congr fun w' _ => ?_
      have hpull2 : ∑ r₂ ∈ Finset.range (i + 1), ∑ r₁ ∈ Finset.range (j + 1),
            ((i.choose r₂ : ℝ) * (j.choose r₁ : ℝ) * (-1) ^ (i - r₂ + (j - r₁)))
              * (kh₂.eval w' * ∫ w in (0 : ℝ)..(1 - v - w'),
                  F₁ r₁ (v + w' + w) * F₂ r₂ (v + w' + w) * (v + w' + w) ^ (i - r₂ + (j - r₁)))
          = kh₂.eval w' * ∑ r₂ ∈ Finset.range (i + 1), ∑ r₁ ∈ Finset.range (j + 1),
              ((i.choose r₂ : ℝ) * (j.choose r₁ : ℝ) * (-1) ^ (i - r₂ + (j - r₁)))
                * ∫ w in (0 : ℝ)..(1 - v - w'),
                    F₁ r₁ (v + w' + w) * F₂ r₂ (v + w' + w) * (v + w' + w) ^ (i - r₂ + (j - r₁)) := by
        simp only [Finset.mul_sum]
        exact Finset.sum_congr rfl fun r₂ _ => Finset.sum_congr rfl fun r₁ _ => by ring
      rw [hpull2, sum2_integral1 i j 0 (1 - v - w') (fun w => v + w' + w)
        (continuous_const.add continuous_id) F₁ F₂ hF₁ hF₂]
    · intro r₂ _
      exact (continuous_finsetSum _ fun r₁ _ =>
        continuous_const.mul (hc_w' v r₂ r₁)).intervalIntegrable 0 (1 - v)
  · intro r₂ _
    exact (continuous_finsetSum _ fun r₁ _ =>
      continuous_const.mul (hc_v r₂ r₁)).intervalIntegrable 0 1
theorem sum_I_UU (P₁ P₂ : Polynomial ℝ) (i j : ℕ) (hi : i ≤ 3) (hj : j ≤ 3) :
    ∑ r₂ ∈ Finset.range (i + 1), ∑ r₁ ∈ Finset.range (j + 1),
        ((i.choose r₂ : ℝ) * (j.choose r₁ : ℝ) * (-1) ^ (i - r₂ + (j - r₁)))
          * I_UU P₁ P₂ r₁ r₂ (i - r₂ + (j - r₁))
      = kapUU P₁ P₂ i j := by
  unfold I_UU kapUU
  rw [sum2_integral1 i j 0 1 (fun w : ℝ => w) continuous_id (dFPoly P₁) (dFPoly P₂)
    (fun r => (T2D.contDiff_dFPoly P₁ r).continuous)
    (fun r => (T2D.contDiff_dFPoly P₂ r).continuous)]
  refine intervalIntegral.integral_congr fun w _ => ?_
  simp only [sum_choose_dFPoly_zero P₁ j hj w, sum_choose_dFPoly_zero P₂ i hi w]
theorem sum_I_MU (t₁ : MarkTerm) (P₂ : Polynomial ℝ) (i j : ℕ) (hi : i ≤ 3) (hj : j ≤ 3) :
    ∑ r₂ ∈ Finset.range (i + 1), ∑ r₁ ∈ Finset.range (j + 1),
        ((i.choose r₂ : ℝ) * (j.choose r₁ : ℝ) * (-1) ^ (i - r₂ + (j - r₁)))
          * I_MU t₁ P₂ r₁ r₂ (i - r₂ + (j - r₁))
      = kapMU t₁ P₂ i j := by
  unfold I_MU kapMU
  simp only [mul_sub, Finset.sum_sub_distrib]
  congr 1
  · rw [sum2_integral1 i j 0 1 (fun w : ℝ => w) continuous_id (Hmk t₁.q t₁.kh) (dFPoly P₂)
      (fun r => (T2D.contDiff_Hmk t₁.q t₁.kh r).continuous)
      (fun r => (T2D.contDiff_dFPoly P₂ r).continuous)]
    refine intervalIntegral.integral_congr fun w _ => ?_
    simp only [sum_choose_Hmk t₁.q t₁.kh j hj w, sum_choose_dFPoly_zero P₂ i hi w]
  · rw [sum2_integral2 i j (fun v => t₁.kh.eval v) t₁.kh.continuous (dFPoly t₁.q) (dFPoly P₂)
      (fun r => (T2D.contDiff_dFPoly t₁.q r).continuous)
      (fun r => (T2D.contDiff_dFPoly P₂ r).continuous)]
    refine intervalIntegral.integral_congr fun v _ => ?_
    congr 1
    refine intervalIntegral.integral_congr fun w _ => ?_
    simp only [sum_choose_dFPoly_zero t₁.q j hj (v + w), sum_choose_dFPoly_zero P₂ i hi (v + w)]
theorem sum_I_UM (t₂ : MarkTerm) (P₁ : Polynomial ℝ) (i j : ℕ) (hi : i ≤ 3) (hj : j ≤ 3) :
    ∑ r₂ ∈ Finset.range (i + 1), ∑ r₁ ∈ Finset.range (j + 1),
        ((i.choose r₂ : ℝ) * (j.choose r₁ : ℝ) * (-1) ^ (i - r₂ + (j - r₁)))
          * I_MU t₂ P₁ r₂ r₁ (i - r₂ + (j - r₁))
      = kapMU t₂ P₁ j i := by
  rw [Finset.sum_comm]
  have heq : ∑ r₁ ∈ Finset.range (j + 1), ∑ r₂ ∈ Finset.range (i + 1),
        ((i.choose r₂ : ℝ) * (j.choose r₁ : ℝ) * (-1) ^ (i - r₂ + (j - r₁)))
          * I_MU t₂ P₁ r₂ r₁ (i - r₂ + (j - r₁))
      = ∑ r₁ ∈ Finset.range (j + 1), ∑ r₂ ∈ Finset.range (i + 1),
          ((j.choose r₁ : ℝ) * (i.choose r₂ : ℝ) * (-1) ^ (j - r₁ + (i - r₂)))
            * I_MU t₂ P₁ r₂ r₁ (j - r₁ + (i - r₂)) := by
    refine Finset.sum_congr rfl fun r₁ _ => Finset.sum_congr rfl fun r₂ _ => ?_
    rw [Nat.add_comm (i - r₂) (j - r₁)]
    ring
  rw [heq]
  exact sum_I_MU t₂ P₁ j i hj hi
theorem sum_I_MM (t₁ t₂ : MarkTerm) (i j : ℕ) (hi : i ≤ 3) (hj : j ≤ 3) :
    ∑ r₂ ∈ Finset.range (i + 1), ∑ r₁ ∈ Finset.range (j + 1),
        ((i.choose r₂ : ℝ) * (j.choose r₁ : ℝ) * (-1) ^ (i - r₂ + (j - r₁)))
          * I_MM t₁ t₂ r₁ r₂ (i - r₂ + (j - r₁))
      = kapMM t₁ t₂ i j := by
  unfold I_MM kapMM
  simp only [mul_add, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  have h1 := sum2_integral1 i j 0 1 (fun w : ℝ => w) continuous_id (Hmk t₁.q t₁.kh) (Hmk t₂.q t₂.kh)
    (fun r => (T2D.contDiff_Hmk t₁.q t₁.kh r).continuous)
    (fun r => (T2D.contDiff_Hmk t₂.q t₂.kh r).continuous)
  have h2 := sum2_integral2 i j (fun v => t₁.kh.eval v) t₁.kh.continuous
    (dFPoly t₁.q) (Hmk t₂.q t₂.kh)
    (fun r => (T2D.contDiff_dFPoly t₁.q r).continuous)
    (fun r => (T2D.contDiff_Hmk t₂.q t₂.kh r).continuous)
  have h3 := sum2_integral2 i j (fun w' => t₂.kh.eval w') t₂.kh.continuous
    (Hmk t₁.q t₁.kh) (dFPoly t₂.q)
    (fun r => (T2D.contDiff_Hmk t₁.q t₁.kh r).continuous)
    (fun r => (T2D.contDiff_dFPoly t₂.q r).continuous)
  have h4 := sum2_integral2 i j (fun v => v * t₁.kh.eval v * t₂.kh.eval v)
    ((continuous_id.mul t₁.kh.continuous).mul t₂.kh.continuous)
    (dFPoly t₁.q) (dFPoly t₂.q)
    (fun r => (T2D.contDiff_dFPoly t₁.q r).continuous)
    (fun r => (T2D.contDiff_dFPoly t₂.q r).continuous)
  have h5 := sum2_integral3 i j t₁.kh t₂.kh (dFPoly t₁.q) (dFPoly t₂.q)
    (fun r => (T2D.contDiff_dFPoly t₁.q r).continuous)
    (fun r => (T2D.contDiff_dFPoly t₂.q r).continuous)
  rw [h1, h2, h3, h4, h5]
  congr 1; congr 1; congr 1; congr 1
  · refine intervalIntegral.integral_congr fun w _ => ?_
    simp only [sum_choose_Hmk t₁.q t₁.kh j hj w, sum_choose_Hmk t₂.q t₂.kh i hi w]
  · refine intervalIntegral.integral_congr fun v _ => ?_
    congr 1; refine intervalIntegral.integral_congr fun w _ => ?_
    simp only [sum_choose_dFPoly_zero t₁.q j hj (v + w), sum_choose_Hmk t₂.q t₂.kh i hi (v + w)]
  · refine intervalIntegral.integral_congr fun w' _ => ?_
    congr 1; refine intervalIntegral.integral_congr fun w _ => ?_
    simp only [sum_choose_Hmk t₁.q t₁.kh j hj (w' + w), sum_choose_dFPoly_zero t₂.q i hi (w' + w)]
  · refine intervalIntegral.integral_congr fun v _ => ?_
    congr 1; refine intervalIntegral.integral_congr fun w _ => ?_
    simp only [sum_choose_dFPoly_zero t₁.q j hj (v + w), sum_choose_dFPoly_zero t₂.q i hi (v + w)]
  · refine intervalIntegral.integral_congr fun v _ => ?_
    congr 1; refine intervalIntegral.integral_congr fun w' _ => ?_
    congr 1; refine intervalIntegral.integral_congr fun w _ => ?_
    simp only [sum_choose_dFPoly_zero t₁.q j hj (v + w' + w),
      sum_choose_dFPoly_zero t₂.q i hi (v + w' + w)]
theorem sum_I_marked_eq_kap (g : MarkedTap) (i j : ℕ) (hij : i + j ≤ 3) :
    ∑ r₂ ∈ Finset.range (i + 1), ∑ r₁ ∈ Finset.range (j + 1),
        ((i.choose r₂ : ℝ) * (j.choose r₁ : ℝ) * (-1) ^ (i - r₂ + (j - r₁)))
          * I_marked g r₁ r₂ (i - r₂ + (j - r₁))
      = kapMarked g i j := by
  have hi : i ≤ 3 := by omega
  have hj : j ≤ 3 := by omega
  unfold I_marked kapMarked
  simp only [mul_add, Finset.sum_add_distrib]
  have hUU : ∑ r₂ ∈ Finset.range (i + 1), ∑ r₁ ∈ Finset.range (j + 1),
        ((i.choose r₂ : ℝ) * (j.choose r₁ : ℝ) * (-1) ^ (i - r₂ + (j - r₁)))
          * I_UU g.f g.f r₁ r₂ (i - r₂ + (j - r₁))
      = kapUU g.f g.f i j := sum_I_UU g.f g.f i j hi hj
  have hMU : ∑ r₂ ∈ Finset.range (i + 1), ∑ r₁ ∈ Finset.range (j + 1),
        ((i.choose r₂ : ℝ) * (j.choose r₁ : ℝ) * (-1) ^ (i - r₂ + (j - r₁)))
          * (g.marks.map fun t₁ => I_MU t₁ g.f r₁ r₂ (i - r₂ + (j - r₁))).sum
      = (g.marks.map fun t₁ => kapMU t₁ g.f i j).sum := by
    simp only [← list_sum_map_const_mul]
    rw [T2D.list_sum_finset_sum2 (F := fun t₁ r₂ r₁ =>
      ((i.choose r₂ : ℝ) * (j.choose r₁ : ℝ) * (-1) ^ (i - r₂ + (j - r₁)))
        * I_MU t₁ g.f r₁ r₂ (i - r₂ + (j - r₁)))]
    congr 1
    exact List.map_congr_left fun t₁ _ => sum_I_MU t₁ g.f i j hi hj
  have hUM : ∑ r₂ ∈ Finset.range (i + 1), ∑ r₁ ∈ Finset.range (j + 1),
        ((i.choose r₂ : ℝ) * (j.choose r₁ : ℝ) * (-1) ^ (i - r₂ + (j - r₁)))
          * (g.marks.map fun t₂ => I_MU t₂ g.f r₂ r₁ (i - r₂ + (j - r₁))).sum
      = (g.marks.map fun t₂ => kapMU t₂ g.f j i).sum := by
    simp only [← list_sum_map_const_mul]
    rw [T2D.list_sum_finset_sum2 (F := fun t₂ r₂ r₁ =>
      ((i.choose r₂ : ℝ) * (j.choose r₁ : ℝ) * (-1) ^ (i - r₂ + (j - r₁)))
        * I_MU t₂ g.f r₂ r₁ (i - r₂ + (j - r₁)))]
    congr 1
    exact List.map_congr_left fun t₂ _ => sum_I_UM t₂ g.f i j hi hj
  have hMM : ∑ r₂ ∈ Finset.range (i + 1), ∑ r₁ ∈ Finset.range (j + 1),
        ((i.choose r₂ : ℝ) * (j.choose r₁ : ℝ) * (-1) ^ (i - r₂ + (j - r₁)))
          * (g.marks.map fun t₁ =>
              (g.marks.map fun t₂ => I_MM t₁ t₂ r₁ r₂ (i - r₂ + (j - r₁))).sum).sum
      = (g.marks.map fun t₁ => (g.marks.map fun t₂ => kapMM t₁ t₂ i j).sum).sum := by
    simp only [← list_sum_map_const_mul]
    rw [T2D.list_sum_finset_sum2 (F := fun t₁ r₂ r₁ =>
      (g.marks.map fun t₂ =>
        ((i.choose r₂ : ℝ) * (j.choose r₁ : ℝ) * (-1) ^ (i - r₂ + (j - r₁)))
          * I_MM t₁ t₂ r₁ r₂ (i - r₂ + (j - r₁))).sum)]
    congr 1
    refine List.map_congr_left fun t₁ _ => ?_
    rw [T2D.list_sum_finset_sum2 (F := fun t₂ r₂ r₁ =>
      ((i.choose r₂ : ℝ) * (j.choose r₁ : ℝ) * (-1) ^ (i - r₂ + (j - r₁)))
        * I_MM t₁ t₂ r₁ r₂ (i - r₂ + (j - r₁)))]
    congr 1
    exact List.map_congr_left fun t₂ _ => sum_I_MM t₁ t₂ i j hi hj
  rw [hUU, hMU, hUM, hMM]
end T2L
theorem DsumMarked_asymp (g : MarkedTap) {C₀ : ℝ} (hM : BHB.MT.MobiusHyp C₀) {θ : ℝ} (hθ : 0 < θ) :
    ∃ C T₀ : ℝ, ∀ T : ℝ, T₀ ≤ T → ∀ i j : ℕ, i + j ≤ 3 →
      |MK.BHB.M2.Dsum g θ T i j
          - kapMarked g i j * Real.log (BHB.ymol θ T) ^ (i + j) / Real.log (BHB.ymol θ T)|
        ≤ C * Real.log (BHB.ymol θ T) ^ (i + j) / Real.log (BHB.ymol θ T) ^ 2 := by
  obtain ⟨C, T₀, hC0, h⟩ := SmonoMarked_asymp g hM hθ
  refine ⟨8 * C, max T₀ 2, fun T hT i j hij => ?_⟩
  have hT0 : T₀ ≤ T := le_trans (le_max_left _ _) hT
  have hT1 : 1 < T := lt_of_lt_of_le (by norm_num) (le_trans (le_max_right _ _) hT)
  have hly : 0 < Real.log (BHB.ymol θ T) := BHB.M2.DL.ly_pos hθ hT1
  have hCly : 0 ≤ C / Real.log (BHB.ymol θ T) ^ 2 := div_nonneg hC0 (sq_nonneg _)
  rw [MK.BHB.M2.Dsum_eq_Smono g hθ hT1, ← T2L.sum_I_marked_eq_kap g i j hij]
  have hS := h T hT0
  generalize Real.log (BHB.ymol θ T) = ly at hly hCly hS ⊢
  have e : ly ^ (i + j) * ∑ r₂ ∈ Finset.range (i + 1), ∑ r₁ ∈ Finset.range (j + 1),
        ((i.choose r₂ : ℝ) * (j.choose r₁ : ℝ) * (-1) ^ (i - r₂ + (j - r₁)))
          * MK.BHB.M2.Smono g θ T r₁ r₂ (i - r₂ + (j - r₁))
      - (∑ r₂ ∈ Finset.range (i + 1), ∑ r₁ ∈ Finset.range (j + 1),
        ((i.choose r₂ : ℝ) * (j.choose r₁ : ℝ) * (-1) ^ (i - r₂ + (j - r₁)))
          * I_marked g r₁ r₂ (i - r₂ + (j - r₁))) * ly ^ (i + j) / ly
      = ly ^ (i + j) * ∑ r₂ ∈ Finset.range (i + 1), ∑ r₁ ∈ Finset.range (j + 1),
        ((i.choose r₂ : ℝ) * (j.choose r₁ : ℝ) * (-1) ^ (i - r₂ + (j - r₁)))
          * (MK.BHB.M2.Smono g θ T r₁ r₂ (i - r₂ + (j - r₁))
            - 1 / ly * I_marked g r₁ r₂ (i - r₂ + (j - r₁))) := by
    have e1 : ∀ c S I : ℝ, c * (S - 1 / ly * I) = c * S - c * I / ly := fun c S I => by ring
    simp only [e1, Finset.sum_sub_distrib, ← Finset.sum_div]
    ring
  rw [e, abs_mul, abs_of_nonneg (pow_nonneg hly.le _)]
  have hsum : |∑ r₂ ∈ Finset.range (i + 1), ∑ r₁ ∈ Finset.range (j + 1),
        ((i.choose r₂ : ℝ) * (j.choose r₁ : ℝ) * (-1) ^ (i - r₂ + (j - r₁)))
          * (MK.BHB.M2.Smono g θ T r₁ r₂ (i - r₂ + (j - r₁))
            - 1 / ly * I_marked g r₁ r₂ (i - r₂ + (j - r₁)))|
      ≤ ∑ r₂ ∈ Finset.range (i + 1), ∑ r₁ ∈ Finset.range (j + 1),
        (i.choose r₂ : ℝ) * (j.choose r₁ : ℝ) * (C / ly ^ 2) := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun r₂ hr₂ => ?_)
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun r₁ hr₁ => ?_)
    have h₂ : r₂ ≤ i := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr₂)
    have h₁ : r₁ ≤ j := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr₁)
    rw [abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow, mul_one, abs_mul, Nat.abs_cast,
      Nat.abs_cast]
    exact mul_le_mul_of_nonneg_left
      (hS r₁ r₂ (i - r₂ + (j - r₁)) (by omega) (by omega) (by omega)) (by positivity)
  have hcount : ∑ r₂ ∈ Finset.range (i + 1), ∑ r₁ ∈ Finset.range (j + 1),
        (i.choose r₂ : ℝ) * (j.choose r₁ : ℝ) * (C / ly ^ 2) ≤ 8 * (C / ly ^ 2) := by
    have e2 : ∑ r₂ ∈ Finset.range (i + 1), ∑ r₁ ∈ Finset.range (j + 1),
        (i.choose r₂ : ℝ) * (j.choose r₁ : ℝ) * (C / ly ^ 2)
        = (2 : ℝ) ^ (i + j) * (C / ly ^ 2) := by
      have s1 : ∑ r₂ ∈ Finset.range (i + 1), (i.choose r₂ : ℝ) = 2 ^ i := by
        exact_mod_cast Nat.sum_range_choose i
      have s2 : ∑ r₁ ∈ Finset.range (j + 1), (j.choose r₁ : ℝ) = 2 ^ j := by
        exact_mod_cast Nat.sum_range_choose j
      simp only [← Finset.sum_mul, ← Finset.mul_sum]
      rw [s1, s2, pow_add]
    rw [e2]
    refine mul_le_mul_of_nonneg_right ?_ hCly
    calc (2 : ℝ) ^ (i + j) ≤ 2 ^ 3 := pow_le_pow_right₀ (by norm_num) hij
      _ = 8 := by norm_num
  calc ly ^ (i + j) * |∑ r₂ ∈ Finset.range (i + 1), ∑ r₁ ∈ Finset.range (j + 1),
        ((i.choose r₂ : ℝ) * (j.choose r₁ : ℝ) * (-1) ^ (i - r₂ + (j - r₁)))
          * (MK.BHB.M2.Smono g θ T r₁ r₂ (i - r₂ + (j - r₁))
            - 1 / ly * I_marked g r₁ r₂ (i - r₂ + (j - r₁)))|
      ≤ ly ^ (i + j) * (8 * (C / ly ^ 2)) :=
        mul_le_mul_of_nonneg_left (hsum.trans hcount) (pow_nonneg hly.le _)
    _ = 8 * C * ly ^ (i + j) / ly ^ 2 := by ring
theorem BrSumMarked_asymp (g : MarkedTap) {C₀ : ℝ} (hM : BHB.MT.MobiusHyp C₀) {θ : ℝ}
    (hθ : 0 < θ) :
    ∃ C T₀ : ℝ, ∀ T : ℝ, T₀ ≤ T → ∀ l : ℝ,
      |MK.BHB.M2.BrSum g θ T l - brLeadMarked g (Real.log (BHB.ymol θ T)) l|
        ≤ C * (1 + |l| + Real.log (BHB.ymol θ T)) ^ 3 / Real.log (BHB.ymol θ T) ^ 2 := by
  obtain ⟨C, T₀, h⟩ := DsumMarked_asymp g hM hθ
  refine ⟨(|(1 / 3 : ℝ)| + |stj 0| + |-(2 * stj 1)| + |2 * stj 2|) * |C|
      + (|(1 / 2 : ℝ)| + |stj 0| + |-(2 * stj 1)|) * |C|
      + (|(1 / 2 : ℝ)| + |stj 0| + |-(2 * stj 1)|) * |C|
      + (|(1 : ℝ)| + |2 * stj 0|) * |C|
      + 1 / 6 * |C| + 1 / 6 * |C| + 1 / 2 * |C| + 1 / 2 * |C|
      + (|stj 0| + |-(2 * stj 1)| + |2 * stj 2|) * |kapMarked g 0 0|
      + (|stj 0| + |-(2 * stj 1)|) * |kapMarked g 1 0 + kapMarked g 0 1|
      + |2 * stj 0 * kapMarked g 1 1| * 1, max T₀ (Real.exp (1 / θ)), fun T hT l => ?_⟩
  have hT0 : T₀ ≤ T := le_trans (le_max_left _ _) hT
  have hTe : Real.exp (1 / θ) ≤ T := le_trans (le_max_right _ _) hT
  have hTpos : 0 < T := lt_of_lt_of_le (Real.exp_pos _) hTe
  have hly1 : 1 ≤ Real.log (BHB.ymol θ T) := by
    rw [BHB.MT.log_ymol hTpos θ]
    have h1 : 1 / θ ≤ Real.log T := (Real.le_log_iff_exp_le hTpos).mpr hTe
    calc (1 : ℝ) = θ * (1 / θ) := by field_simp
      _ ≤ θ * Real.log T := mul_le_mul_of_nonneg_left h1 hθ.le
  have hD := h T hT0
  rw [MK.BHB.M2.BrSum_eq]
  unfold brLeadMarked
  generalize Real.log (BHB.ymol θ T) = ly at hly1 hD ⊢
  have hly0 : 0 < ly := by linarith
  have hlyne : ly ≠ 0 := hly0.ne'
  have hlS : |l| ≤ 1 + |l| + ly := by linarith
  have hlyS : ly ≤ 1 + |l| + ly := by
    have := abs_nonneg l
    linarith
  have hS1 : 1 ≤ 1 + |l| + ly := hly1.trans hlyS
  generalize 1 + |l| + ly = S at hlS hlyS hS1 ⊢
  have hCabs : ∀ i j : ℕ, i + j ≤ 3 →
      |MK.BHB.M2.Dsum g θ T i j - kapMarked g i j * ly ^ (i + j) / ly|
        ≤ |C| * ly ^ (i + j) / ly ^ 2 := by
    intro i j hij
    refine (hD i j hij).trans ?_
    have h1 : 0 ≤ ly ^ (i + j) / ly ^ 2 := by positivity
    rw [mul_div_assoc, mul_div_assoc]
    exact mul_le_mul_of_nonneg_right (le_abs_self C) h1
  have d00 := hCabs 0 0 (by norm_num)
  have d10 := hCabs 1 0 (by norm_num)
  have d01 := hCabs 0 1 (by norm_num)
  have d11 := hCabs 1 1 (by norm_num)
  have d30 := hCabs 3 0 (by norm_num)
  have d03 := hCabs 0 3 (by norm_num)
  have d21 := hCabs 2 1 (by norm_num)
  have d12 := hCabs 1 2 (by norm_num)
  have hC0 : 0 ≤ |C| := abs_nonneg C
  have a3 : |l ^ 3 / 3 + stj 0 * l ^ 2 - 2 * stj 1 * l + 2 * stj 2|
      ≤ (|(1 / 3 : ℝ)| + |stj 0| + |-(2 * stj 1)| + |2 * stj 2|) * S ^ 3 := by
    have e : l ^ 3 / 3 + stj 0 * l ^ 2 - 2 * stj 1 * l + 2 * stj 2
        = 1 / 3 * l ^ 3 + stj 0 * l ^ 2 + -(2 * stj 1) * l + 2 * stj 2 := by ring
    rw [e]
    exact BHB.M2.DL.abs_cub_le hlS hS1 _ _ _ _
  have a2 : |l ^ 2 / 2 + stj 0 * l - 2 * stj 1|
      ≤ (|(1 / 2 : ℝ)| + |stj 0| + |-(2 * stj 1)|) * S ^ 2 := by
    have e : l ^ 2 / 2 + stj 0 * l - 2 * stj 1 = 1 / 2 * l ^ 2 + stj 0 * l + -(2 * stj 1) := by
      ring
    rw [e]
    exact BHB.M2.DL.abs_quad_le hlS hS1 _ _ _
  have a1 : |l + 2 * stj 0| ≤ (|(1 : ℝ)| + |2 * stj 0|) * S ^ 1 := by
    have e : l + 2 * stj 0 = 1 * l + 2 * stj 0 := by ring
    rw [e]
    exact BHB.M2.DL.abs_lin_le hlS hS1 _ _
  have r2 : |stj 0 * l ^ 2 - 2 * stj 1 * l + 2 * stj 2|
      ≤ (|stj 0| + |-(2 * stj 1)| + |2 * stj 2|) * S ^ 2 := by
    have e : stj 0 * l ^ 2 - 2 * stj 1 * l + 2 * stj 2
        = stj 0 * l ^ 2 + -(2 * stj 1) * l + 2 * stj 2 := by ring
    rw [e]
    exact BHB.M2.DL.abs_quad_le hlS hS1 _ _ _
  have r1 : |stj 0 * l - 2 * stj 1| ≤ (|stj 0| + |-(2 * stj 1)|) * S ^ 1 := by
    have e : stj 0 * l - 2 * stj 1 = stj 0 * l + -(2 * stj 1) := by ring
    rw [e]
    exact BHB.M2.DL.abs_lin_le hlS hS1 _ _
  have r0 : |2 * stj 0 * kapMarked g 1 1| ≤ |2 * stj 0 * kapMarked g 1 1| * S ^ 0 := by
    rw [pow_zero, mul_one]
  have c6 : |(1 / 6 : ℝ)| ≤ 1 / 6 * S ^ 0 := by
    rw [pow_zero, mul_one, abs_of_nonneg (by norm_num)]
  have c2 : |(1 / 2 : ℝ)| ≤ 1 / 2 * S ^ 0 := by
    rw [pow_zero, mul_one, abs_of_nonneg (by norm_num)]
  have e1 : |kapMarked g 0 0 * ly ^ 1 / ly ^ 2| ≤ |kapMarked g 0 0| * ly ^ 1 / ly ^ 2 := by
    rw [abs_div, abs_mul, abs_of_nonneg (pow_nonneg hly0.le 1), abs_of_nonneg (sq_nonneg ly)]
  have e2 : |-(kapMarked g 1 0 + kapMarked g 0 1) * ly ^ 2 / ly ^ 2|
      ≤ |kapMarked g 1 0 + kapMarked g 0 1| * ly ^ 2 / ly ^ 2 := by
    rw [abs_div, abs_mul, abs_neg, abs_of_nonneg (sq_nonneg ly)]
  have e3 : |1 * ly ^ 3 / ly ^ 2| ≤ 1 * ly ^ 3 / ly ^ 2 :=
    le_of_eq (abs_of_nonneg (by positivity))
  have b1 := BHB.M2.DL.prod_bound hly1 hlyS (by norm_num) (by positivity) hC0 a3 d00
  have b2 := BHB.M2.DL.prod_bound hly1 hlyS (by norm_num) (by positivity) hC0 a2 d10
  have b3 := BHB.M2.DL.prod_bound hly1 hlyS (by norm_num) (by positivity) hC0 a2 d01
  have b4 := BHB.M2.DL.prod_bound hly1 hlyS (by norm_num) (by positivity) hC0 a1 d11
  have b5 := BHB.M2.DL.prod_bound hly1 hlyS (by norm_num) (by norm_num) hC0 c6 d30
  have b6 := BHB.M2.DL.prod_bound hly1 hlyS (by norm_num) (by norm_num) hC0 c6 d03
  have b7 := BHB.M2.DL.prod_bound hly1 hlyS (by norm_num) (by norm_num) hC0 c2 d21
  have b8 := BHB.M2.DL.prod_bound hly1 hlyS (by norm_num) (by norm_num) hC0 c2 d12
  have b9 := BHB.M2.DL.prod_bound hly1 hlyS (by norm_num) (by positivity) (abs_nonneg _) r2 e1
  have b10 := BHB.M2.DL.prod_bound hly1 hlyS (by norm_num) (by positivity) (abs_nonneg _) r1 e2
  have b11 := BHB.M2.DL.prod_bound hly1 hlyS (by norm_num) (by positivity) (by norm_num) r0 e3
  have hid : (l ^ 3 / 3 + stj 0 * l ^ 2 - 2 * stj 1 * l + 2 * stj 2) * MK.BHB.M2.Dsum g θ T 0 0
        - (l ^ 2 / 2 + stj 0 * l - 2 * stj 1) * (MK.BHB.M2.Dsum g θ T 1 0 + MK.BHB.M2.Dsum g θ T 0 1)
        + (l + 2 * stj 0) * MK.BHB.M2.Dsum g θ T 1 1
        + (MK.BHB.M2.Dsum g θ T 3 0 + MK.BHB.M2.Dsum g θ T 0 3) / 6
        - (MK.BHB.M2.Dsum g θ T 2 1 + MK.BHB.M2.Dsum g θ T 1 2) / 2
        - (l ^ 3 * kapMarked g 0 0 / (3 * ly)
            - l ^ 2 * ((kapMarked g 1 0 + kapMarked g 0 1) / 2)
            + l * ly * kapMarked g 1 1
            + ly ^ 2 * ((kapMarked g 3 0 + kapMarked g 0 3) / 6
                - (kapMarked g 2 1 + kapMarked g 1 2) / 2))
      = (l ^ 3 / 3 + stj 0 * l ^ 2 - 2 * stj 1 * l + 2 * stj 2)
            * (MK.BHB.M2.Dsum g θ T 0 0 - kapMarked g 0 0 * ly ^ (0 + 0) / ly)
        - (l ^ 2 / 2 + stj 0 * l - 2 * stj 1)
            * (MK.BHB.M2.Dsum g θ T 1 0 - kapMarked g 1 0 * ly ^ (1 + 0) / ly)
        - (l ^ 2 / 2 + stj 0 * l - 2 * stj 1)
            * (MK.BHB.M2.Dsum g θ T 0 1 - kapMarked g 0 1 * ly ^ (0 + 1) / ly)
        + (l + 2 * stj 0) * (MK.BHB.M2.Dsum g θ T 1 1 - kapMarked g 1 1 * ly ^ (1 + 1) / ly)
        + 1 / 6 * (MK.BHB.M2.Dsum g θ T 3 0 - kapMarked g 3 0 * ly ^ (3 + 0) / ly)
        + 1 / 6 * (MK.BHB.M2.Dsum g θ T 0 3 - kapMarked g 0 3 * ly ^ (0 + 3) / ly)
        - 1 / 2 * (MK.BHB.M2.Dsum g θ T 2 1 - kapMarked g 2 1 * ly ^ (2 + 1) / ly)
        - 1 / 2 * (MK.BHB.M2.Dsum g θ T 1 2 - kapMarked g 1 2 * ly ^ (1 + 2) / ly)
        + (stj 0 * l ^ 2 - 2 * stj 1 * l + 2 * stj 2) * (kapMarked g 0 0 * ly ^ 1 / ly ^ 2)
        + (stj 0 * l - 2 * stj 1) * (-(kapMarked g 1 0 + kapMarked g 0 1) * ly ^ 2 / ly ^ 2)
        + 2 * stj 0 * kapMarked g 1 1 * (1 * ly ^ 3 / ly ^ 2) := by
    field_simp
    ring
  rw [hid]
  refine (BHB.M2.DL.abs_sum11_le b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11).trans (le_of_eq ?_)
  ring
theorem integral_main_marked (g : MarkedTap) (w : BHB.Weight) {θ : ℝ} (hθ : 0 < θ) :
    ∃ C T₀ : ℝ, ∀ T : ℝ, T₀ ≤ T →
      |(∫ t : ℝ, BHB.M2.H0 w T t * brLeadMarked g (Real.log (BHB.ymol θ T)) (Real.log (|t| / (2 * π))))
          - cMMarked g θ * w.kap1 * T * Real.log T ^ 3 / (2 * π)|
        ≤ C * T * Real.log T ^ 2 := by
  obtain ⟨C, T₁, h⟩ := mk_H0_moment w
  set a3 : ℝ := kapMarked g 0 0
  set a2 : ℝ := -((kapMarked g 1 0 + kapMarked g 0 1) / 2)
  set a1 : ℝ := kapMarked g 1 1
  set a0 : ℝ := (kapMarked g 3 0 + kapMarked g 0 3) / 6 - (kapMarked g 2 1 + kapMarked g 1 2) / 2
  refine ⟨|C| * (|a3| / (3 * θ) + |a2| + θ * |a1| + θ ^ 2 * |a0|), max T₁ 3, fun T hT => ?_⟩
  have hT1 : T₁ ≤ T := le_trans (le_max_left _ _) hT
  have hT3 : (3 : ℝ) ≤ T := le_trans (le_max_right _ _) hT
  have hT0 : 0 < T := by linarith
  have hL : 1 ≤ Real.log T := BHB.M2.one_le_log hT3
  have hL0 : 0 < Real.log T := lt_of_lt_of_le zero_lt_one hL
  have hly : Real.log (BHB.ymol θ T) = θ * Real.log T := BHB.MT.log_ymol hT0 θ
  rw [hly]
  have m3 := h T hT1 3 (by norm_num)
  have m2 := h T hT1 2 (by norm_num)
  have m1 := h T hT1 1 (by norm_num)
  have m0 := h T hT1 0 (by norm_num)
  set c3 : ℝ := a3 / (3 * (θ * Real.log T))
  set c2 : ℝ := a2
  set c1 : ℝ := θ * Real.log T * a1
  set c0 : ℝ := (θ * Real.log T) ^ 2 * a0
  have i3 := (BHB.M2.integrable_H0_log w hT0 3).const_mul c3
  have i2 := (BHB.M2.integrable_H0_log w hT0 2).const_mul c2
  have i1 := (BHB.M2.integrable_H0_log w hT0 1).const_mul c1
  have i0 := (BHB.M2.integrable_H0_log w hT0 0).const_mul c0
  have e : (∫ t : ℝ, BHB.M2.H0 w T t * brLeadMarked g (θ * Real.log T) (Real.log (|t| / (2 * π))))
      = c3 * (∫ t : ℝ, BHB.M2.H0 w T t * Real.log (|t| / (2 * π)) ^ 3)
        + c2 * (∫ t : ℝ, BHB.M2.H0 w T t * Real.log (|t| / (2 * π)) ^ 2)
        + c1 * (∫ t : ℝ, BHB.M2.H0 w T t * Real.log (|t| / (2 * π)) ^ 1)
        + c0 * (∫ t : ℝ, BHB.M2.H0 w T t * Real.log (|t| / (2 * π)) ^ 0) := by
    have s32 := integral_add i3 i2
    have s321 := integral_add (i3.add i2) i1
    have s3210 := integral_add ((i3.add i2).add i1) i0
    simp only [Pi.add_apply] at s321 s3210
    rw [← integral_const_mul, ← integral_const_mul, ← integral_const_mul, ← integral_const_mul,
      ← s32, ← s321, ← s3210]
    refine integral_congr_ae (Filter.Eventually.of_forall fun t => ?_)
    show BHB.M2.H0 w T t * brLeadMarked g (θ * Real.log T) (Real.log (|t| / (2 * π)))
      = c3 * (BHB.M2.H0 w T t * Real.log (|t| / (2 * π)) ^ 3)
        + c2 * (BHB.M2.H0 w T t * Real.log (|t| / (2 * π)) ^ 2)
        + c1 * (BHB.M2.H0 w T t * Real.log (|t| / (2 * π)) ^ 1)
        + c0 * (BHB.M2.H0 w T t * Real.log (|t| / (2 * π)) ^ 0)
    unfold brLeadMarked
    simp only [c3, c2, c1, c0, a3, a2, a1, a0]
    ring
  rw [e]
  have hθ0 : θ ≠ 0 := hθ.ne'
  have hLne : Real.log T ≠ 0 := hL0.ne'
  have hπ : (2 * π : ℝ) ≠ 0 := by positivity
  have key : c3 * (∫ t : ℝ, BHB.M2.H0 w T t * Real.log (|t| / (2 * π)) ^ 3)
        + c2 * (∫ t : ℝ, BHB.M2.H0 w T t * Real.log (|t| / (2 * π)) ^ 2)
        + c1 * (∫ t : ℝ, BHB.M2.H0 w T t * Real.log (|t| / (2 * π)) ^ 1)
        + c0 * (∫ t : ℝ, BHB.M2.H0 w T t * Real.log (|t| / (2 * π)) ^ 0)
        - cMMarked g θ * w.kap1 * T * Real.log T ^ 3 / (2 * π)
      = c3 * ((∫ t : ℝ, BHB.M2.H0 w T t * Real.log (|t| / (2 * π)) ^ 3)
            - w.kap1 / (2 * π) * T * Real.log T ^ (3 + 1))
        + c2 * ((∫ t : ℝ, BHB.M2.H0 w T t * Real.log (|t| / (2 * π)) ^ 2)
            - w.kap1 / (2 * π) * T * Real.log T ^ (2 + 1))
        + c1 * ((∫ t : ℝ, BHB.M2.H0 w T t * Real.log (|t| / (2 * π)) ^ 1)
            - w.kap1 / (2 * π) * T * Real.log T ^ (1 + 1))
        + c0 * ((∫ t : ℝ, BHB.M2.H0 w T t * Real.log (|t| / (2 * π)) ^ 0)
            - w.kap1 / (2 * π) * T * Real.log T ^ (0 + 1)) := by
    unfold cMMarked
    simp only [c3, c2, c1, c0, a3, a2, a1, a0]
    field_simp
    ring
  rw [key]
  have hTL : 0 ≤ T * Real.log T ^ 2 := by positivity
  have b3 : |c3 * ((∫ t : ℝ, BHB.M2.H0 w T t * Real.log (|t| / (2 * π)) ^ 3)
          - w.kap1 / (2 * π) * T * Real.log T ^ (3 + 1))|
      ≤ |C| * (|a3| / (3 * θ)) * (T * Real.log T ^ 2) := by
    rw [abs_mul]
    have hc3 : |c3| = |a3| / (3 * (θ * Real.log T)) := by
      dsimp only [c3]
      rw [abs_div, abs_of_pos (show 0 < 3 * (θ * Real.log T) by positivity)]
    rw [hc3]
    calc |a3| / (3 * (θ * Real.log T))
          * |(∫ t : ℝ, BHB.M2.H0 w T t * Real.log (|t| / (2 * π)) ^ 3)
            - w.kap1 / (2 * π) * T * Real.log T ^ (3 + 1)|
        ≤ |a3| / (3 * (θ * Real.log T)) * (C * T * Real.log T ^ 3) :=
          mul_le_mul_of_nonneg_left m3 (by positivity)
      _ = C * (|a3| / (3 * θ) * (T * Real.log T ^ 2)) := by field_simp
      _ ≤ |C| * (|a3| / (3 * θ) * (T * Real.log T ^ 2)) :=
          mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity)
      _ = |C| * (|a3| / (3 * θ)) * (T * Real.log T ^ 2) := by ring
  have b2 : |c2 * ((∫ t : ℝ, BHB.M2.H0 w T t * Real.log (|t| / (2 * π)) ^ 2)
          - w.kap1 / (2 * π) * T * Real.log T ^ (2 + 1))|
      ≤ |C| * |a2| * (T * Real.log T ^ 2) := by
    rw [abs_mul]
    calc |c2| * |(∫ t : ℝ, BHB.M2.H0 w T t * Real.log (|t| / (2 * π)) ^ 2)
            - w.kap1 / (2 * π) * T * Real.log T ^ (2 + 1)|
        ≤ |a2| * (C * T * Real.log T ^ 2) := mul_le_mul_of_nonneg_left m2 (abs_nonneg _)
      _ = C * (|a2| * (T * Real.log T ^ 2)) := by ring
      _ ≤ |C| * (|a2| * (T * Real.log T ^ 2)) :=
          mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity)
      _ = |C| * |a2| * (T * Real.log T ^ 2) := by ring
  have b1 : |c1 * ((∫ t : ℝ, BHB.M2.H0 w T t * Real.log (|t| / (2 * π)) ^ 1)
          - w.kap1 / (2 * π) * T * Real.log T ^ (1 + 1))|
      ≤ |C| * (θ * |a1|) * (T * Real.log T ^ 2) := by
    rw [abs_mul]
    have hc1 : |c1| = θ * Real.log T * |a1| := by
      dsimp only [c1]
      rw [abs_mul, abs_of_pos (mul_pos hθ hL0)]
    rw [hc1]
    calc θ * Real.log T * |a1|
          * |(∫ t : ℝ, BHB.M2.H0 w T t * Real.log (|t| / (2 * π)) ^ 1)
            - w.kap1 / (2 * π) * T * Real.log T ^ (1 + 1)|
        ≤ θ * Real.log T * |a1| * (C * T * Real.log T ^ 1) :=
          mul_le_mul_of_nonneg_left m1 (by positivity)
      _ = C * (θ * |a1| * (T * Real.log T ^ 2)) := by ring
      _ ≤ |C| * (θ * |a1| * (T * Real.log T ^ 2)) :=
          mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity)
      _ = |C| * (θ * |a1|) * (T * Real.log T ^ 2) := by ring
  have b0 : |c0 * ((∫ t : ℝ, BHB.M2.H0 w T t * Real.log (|t| / (2 * π)) ^ 0)
          - w.kap1 / (2 * π) * T * Real.log T ^ (0 + 1))|
      ≤ |C| * (θ ^ 2 * |a0|) * (T * Real.log T ^ 2) := by
    rw [abs_mul]
    have hc0 : |c0| = (θ * Real.log T) ^ 2 * |a0| := by
      dsimp only [c0]
      rw [abs_mul, abs_of_nonneg (sq_nonneg _)]
    rw [hc0]
    calc (θ * Real.log T) ^ 2 * |a0|
          * |(∫ t : ℝ, BHB.M2.H0 w T t * Real.log (|t| / (2 * π)) ^ 0)
            - w.kap1 / (2 * π) * T * Real.log T ^ (0 + 1)|
        ≤ (θ * Real.log T) ^ 2 * |a0| * (C * T * Real.log T ^ 0) :=
          mul_le_mul_of_nonneg_left m0 (by positivity)
      _ = C * (θ ^ 2 * |a0| * (T * Real.log T ^ 2)) := by ring
      _ ≤ |C| * (θ ^ 2 * |a0| * (T * Real.log T ^ 2)) :=
          mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity)
      _ = |C| * (θ ^ 2 * |a0|) * (T * Real.log T ^ 2) := by ring
  refine (abs_add_le _ _).trans ?_
  refine (add_le_add (abs_add_three _ _ _) le_rfl).trans ?_
  calc _ ≤ |C| * (|a3| / (3 * θ)) * (T * Real.log T ^ 2)
          + |C| * |a2| * (T * Real.log T ^ 2)
          + |C| * (θ * |a1|) * (T * Real.log T ^ 2)
          + |C| * (θ ^ 2 * |a0|) * (T * Real.log T ^ 2) :=
        add_le_add (add_le_add (add_le_add b3 b2) b1) b0
    _ = |C| * (|a3| / (3 * θ) + |a2| + θ * |a1| + θ ^ 2 * |a0|) * T * Real.log T ^ 2 := by ring
theorem M2predMarked_asymp (g : MarkedTap) (w : BHB.Weight) {θ : ℝ} (hθ : 0 < θ) (hθ1 : θ ≤ 1)
    {C₀ : ℝ} (hM : BHB.MT.MobiusHyp C₀) :
    ∃ C T₀ : ℝ, ∀ T : ℝ, T₀ ≤ T →
      |MK.BHB.M2.M2pred g w θ T - cMMarked g θ * w.kap1 * T * Real.log T ^ 3 / (2 * π)|
        ≤ C * T * Real.log T ^ 2 := by
  obtain ⟨C₁, T₁, h₁⟩ := BrSumMarked_asymp g hM hθ
  obtain ⟨C₂, T₂, h₂⟩ := integral_main_marked g w hθ
  obtain ⟨C₃, T₃, h₃⟩ := BHB.M2.integral_err_le w hθ hθ1
  refine ⟨|C₁| * |C₃| + |C₂|, max (max T₁ T₂) (max T₃ 3), fun T hT => ?_⟩
  have hT1 : T₁ ≤ T := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hT
  have hT2 : T₂ ≤ T := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hT
  have hT3 : T₃ ≤ T := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hT
  have hT4 : (3 : ℝ) ≤ T := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hT
  have hT0 : 0 < T := by linarith
  have hL0 : 0 ≤ Real.log T := le_trans zero_le_one (BHB.M2.one_le_log hT4)
  have hly0 : 0 ≤ Real.log (BHB.ymol θ T) :=
    Real.log_nonneg (Real.one_le_rpow (by linarith) hθ.le)
  have hTL : 0 ≤ T * Real.log T ^ 2 := by positivity
  have a2 := h₂ T hT2
  obtain ⟨i3, a3⟩ := h₃ T hT3
  have hI := MK.BHB.M2.integrable_H0_BrSum g w θ hT0
  have hm : Integrable (fun t : ℝ => BHB.M2.H0 w T t
      * brLeadMarked g (Real.log (BHB.ymol θ T)) (Real.log (|t| / (2 * π)))) := by
    have j3 := (BHB.M2.integrable_H0_log w hT0 3).const_mul
      (kapMarked g 0 0 / (3 * Real.log (BHB.ymol θ T)))
    have j2 := (BHB.M2.integrable_H0_log w hT0 2).const_mul
      (-((kapMarked g 1 0 + kapMarked g 0 1) / 2))
    have j1 := (BHB.M2.integrable_H0_log w hT0 1).const_mul
      (Real.log (BHB.ymol θ T) * kapMarked g 1 1)
    have j0 := (BHB.M2.integrable_H0_log w hT0 0).const_mul
      (Real.log (BHB.ymol θ T) ^ 2
        * ((kapMarked g 3 0 + kapMarked g 0 3) / 6 - (kapMarked g 2 1 + kapMarked g 1 2) / 2))
    refine (((j3.add j2).add j1).add j0).congr (Filter.Eventually.of_forall fun t => ?_)
    simp only [Pi.add_apply, brLeadMarked]
    ring
  rw [MK.BHB.M2.M2pred_eq_integral g w θ hT0]
  have e : (∫ t : ℝ, BHB.M2.H0 w T t * MK.BHB.M2.BrSum g θ T (Real.log (|t| / (2 * π))))
        - cMMarked g θ * w.kap1 * T * Real.log T ^ 3 / (2 * π)
      = ((∫ t : ℝ, BHB.M2.H0 w T t * MK.BHB.M2.BrSum g θ T (Real.log (|t| / (2 * π))))
          - ∫ t : ℝ, BHB.M2.H0 w T t
            * brLeadMarked g (Real.log (BHB.ymol θ T)) (Real.log (|t| / (2 * π))))
        + ((∫ t : ℝ, BHB.M2.H0 w T t
            * brLeadMarked g (Real.log (BHB.ymol θ T)) (Real.log (|t| / (2 * π))))
          - cMMarked g θ * w.kap1 * T * Real.log T ^ 3 / (2 * π)) := by ring
  rw [e]
  refine (abs_add_le _ _).trans ?_
  have d1 : |(∫ t : ℝ, BHB.M2.H0 w T t * MK.BHB.M2.BrSum g θ T (Real.log (|t| / (2 * π))))
        - ∫ t : ℝ, BHB.M2.H0 w T t
          * brLeadMarked g (Real.log (BHB.ymol θ T)) (Real.log (|t| / (2 * π)))|
      ≤ |C₁| * (C₃ * T * Real.log T ^ 2) := by
    rw [← integral_sub hI hm]
    have hb : ∀ t : ℝ, ‖BHB.M2.H0 w T t * MK.BHB.M2.BrSum g θ T (Real.log (|t| / (2 * π)))
          - BHB.M2.H0 w T t
            * brLeadMarked g (Real.log (BHB.ymol θ T)) (Real.log (|t| / (2 * π)))‖
        ≤ |C₁| * (|BHB.M2.H0 w T t| * ((1 + |Real.log (|t| / (2 * π))| + Real.log (BHB.ymol θ T)) ^ 3
          / Real.log (BHB.ymol θ T) ^ 2)) := by
      intro t
      rw [← mul_sub, Real.norm_eq_abs, abs_mul]
      have h := h₁ T hT1 (Real.log (|t| / (2 * π)))
      have hE : 0 ≤ (1 + |Real.log (|t| / (2 * π))| + Real.log (BHB.ymol θ T)) ^ 3
          / Real.log (BHB.ymol θ T) ^ 2 := by positivity
      have h' : |MK.BHB.M2.BrSum g θ T (Real.log (|t| / (2 * π)))
            - brLeadMarked g (Real.log (BHB.ymol θ T)) (Real.log (|t| / (2 * π)))|
          ≤ |C₁| * ((1 + |Real.log (|t| / (2 * π))| + Real.log (BHB.ymol θ T)) ^ 3
            / Real.log (BHB.ymol θ T) ^ 2) := by
        refine h.trans ?_
        rw [mul_div_assoc]
        exact mul_le_mul_of_nonneg_right (le_abs_self _) hE
      calc |BHB.M2.H0 w T t| * |MK.BHB.M2.BrSum g θ T (Real.log (|t| / (2 * π)))
            - brLeadMarked g (Real.log (BHB.ymol θ T)) (Real.log (|t| / (2 * π)))|
          ≤ |BHB.M2.H0 w T t| * (|C₁| * ((1 + |Real.log (|t| / (2 * π))| + Real.log (BHB.ymol θ T)) ^ 3
            / Real.log (BHB.ymol θ T) ^ 2)) := mul_le_mul_of_nonneg_left h' (abs_nonneg _)
        _ = |C₁| * (|BHB.M2.H0 w T t| * ((1 + |Real.log (|t| / (2 * π))| + Real.log (BHB.ymol θ T)) ^ 3
            / Real.log (BHB.ymol θ T) ^ 2)) := by ring
    calc |∫ t : ℝ, (BHB.M2.H0 w T t * MK.BHB.M2.BrSum g θ T (Real.log (|t| / (2 * π)))
            - BHB.M2.H0 w T t
              * brLeadMarked g (Real.log (BHB.ymol θ T)) (Real.log (|t| / (2 * π))))|
        ≤ ∫ t : ℝ, |C₁| * (|BHB.M2.H0 w T t|
            * ((1 + |Real.log (|t| / (2 * π))| + Real.log (BHB.ymol θ T)) ^ 3
              / Real.log (BHB.ymol θ T) ^ 2)) := by
          rw [← Real.norm_eq_abs]
          exact norm_integral_le_of_norm_le (i3.const_mul _) (Filter.Eventually.of_forall hb)
      _ = |C₁| * ∫ t : ℝ, |BHB.M2.H0 w T t|
            * ((1 + |Real.log (|t| / (2 * π))| + Real.log (BHB.ymol θ T)) ^ 3
              / Real.log (BHB.ymol θ T) ^ 2) := integral_const_mul _ _
      _ ≤ |C₁| * (C₃ * T * Real.log T ^ 2) := mul_le_mul_of_nonneg_left a3 (abs_nonneg _)
  have d2 : |C₁| * (C₃ * T * Real.log T ^ 2) ≤ |C₁| * |C₃| * (T * Real.log T ^ 2) := by
    have : C₃ * T * Real.log T ^ 2 ≤ |C₃| * (T * Real.log T ^ 2) := by
      calc C₃ * T * Real.log T ^ 2 = C₃ * (T * Real.log T ^ 2) := by ring
        _ ≤ |C₃| * (T * Real.log T ^ 2) := mul_le_mul_of_nonneg_right (le_abs_self _) hTL
    calc |C₁| * (C₃ * T * Real.log T ^ 2) ≤ |C₁| * (|C₃| * (T * Real.log T ^ 2)) :=
          mul_le_mul_of_nonneg_left this (abs_nonneg _)
      _ = |C₁| * |C₃| * (T * Real.log T ^ 2) := by ring
  have d3 : C₂ * T * Real.log T ^ 2 ≤ |C₂| * (T * Real.log T ^ 2) := by
    calc C₂ * T * Real.log T ^ 2 = C₂ * (T * Real.log T ^ 2) := by ring
      _ ≤ |C₂| * (T * Real.log T ^ 2) := mul_le_mul_of_nonneg_right (le_abs_self _) hTL
  calc _ ≤ |C₁| * |C₃| * (T * Real.log T ^ 2) + |C₂| * (T * Real.log T ^ 2) :=
        add_le_add (d1.trans d2) (a2.trans d3)
    _ = (|C₁| * |C₃| + |C₂|) * T * Real.log T ^ 2 := by ring
end Distinct67.MarkedGram
open Distinct67.MarkedGram
mk_def BHB.M2.kap := fun g i j => kapMarked g i j
mk_def BHB.cM := fun g θ => cMMarked g θ
mk_theorem BHB.M2.Dsum_asymp :=
  fun g _ hM _ hθ => DsumMarked_asymp g hM hθ
mk_theorem BHB.M2.M2pred_asymp :=
  fun g w _ hθ hθ1 _ hM => M2predMarked_asymp g w hθ hθ1 hM
#mk_transport BHB.M2inf_asymp
end
end Src_MarkedMainT2Lead
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
