/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import Submission.PublicKnausgard.Part41
section Src_ReflectedTaperDiagonal
noncomputable section
open MeasureTheory
open scoped BigOperators ArithmeticFunction ArithmeticFunction.Moebius Nat Real
namespace BHB.M2.Reflected78
open BHB.MT
def taper : GeneralDiagonal.Taper := ⟨LowBand.taper78,by unfold LowBand.taper78; fun_prop,by norm_num [LowBand.taper78]⟩
abbrev bcoef := LowBand.bcoefP LowBand.taper78
abbrev Smono := GeneralDiagonal.monomial taper
abbrev dF := GeneralDiagonal.differential taper
def dP (x : ℝ) := 1.78-1.56*x
theorem diff (x : ℝ) : deriv taper.val x=dP x := by
  have h := ((hasDerivAt_id' x).const_mul (1.78:ℝ)).sub ((hasDerivAt_pow 2 x).const_mul (0.78:ℝ))
  exact h.deriv.trans (by simp only [dP,Nat.cast_ofNat,Nat.reduceSub,pow_one]; ring)
def Dsum (θ T : ℝ) (i j : ℕ) : ℝ :=
  ∑ k₁ ∈ Krange θ T, ∑ k₂ ∈ Krange θ T,
    bcoef θ T k₁ * bcoef θ T k₂ * ((Nat.gcd k₁ k₂ : ℝ) / ((k₁ : ℝ) * k₂))
      * Real.log (qOf k₁ k₂) ^ i * Real.log (aOf k₁ k₂) ^ j
def kap (i j : ℕ) : ℝ :=
  if i = 0 ∧ j = 0 then 3007 / 2500
  else if (i = 1 ∧ j = 0) ∨ (i = 0 ∧ j = 1) then -1 / 2
  else if i = 1 ∧ j = 1 then 36271 / 75000
  else 0
theorem Dsum_eq_Smono {θ T : ℝ} (hθ : 0 < θ) (hT : 1 < T) (i j : ℕ) :
    Dsum θ T i j = Real.log (ymol θ T) ^ (i + j)
      * ∑ r₂ ∈ Finset.range (i + 1), ∑ r₁ ∈ Finset.range (j + 1),
        ((i.choose r₂ : ℝ) * (j.choose r₁ : ℝ) * (-1) ^ (i - r₂ + (j - r₁)))
          * Smono θ T r₁ r₂ (i - r₂ + (j - r₁)) := by
  have hly : Real.log (ymol θ T) ≠ 0 := (DL.ly_pos hθ hT).ne'
  have hL : Dsum θ T i j = ∑ k₁ ∈ Krange θ T, ∑ k₂ ∈ Krange θ T,
      ∑ r₂ ∈ Finset.range (i + 1), ∑ r₁ ∈ Finset.range (j + 1),
        Real.log (ymol θ T) ^ (i + j)
          * (((i.choose r₂ : ℝ) * (j.choose r₁ : ℝ) * (-1) ^ (i - r₂ + (j - r₁)))
            * (bcoef θ T k₁ * bcoef θ T k₂ * ((Nat.gcd k₁ k₂ : ℝ) / ((k₁ : ℝ) * k₂))
              * (Real.log k₁ / Real.log (ymol θ T)) ^ r₁
              * (Real.log k₂ / Real.log (ymol θ T)) ^ r₂
              * (Real.log (Nat.gcd k₁ k₂) / Real.log (ymol θ T)) ^ (i - r₂ + (j - r₁)))) := by
    unfold Dsum
    refine Finset.sum_congr rfl fun k₁ hk₁ => Finset.sum_congr rfl fun k₂ hk₂ => ?_
    obtain ⟨eq, ea⟩ := log_qOf (Finset.mem_Icc.mp hk₁).1 (Finset.mem_Icc.mp hk₂).1
    rw [eq, ea]
    exact DL.expand _ _ _ _ _ hly i j
  have hR : Real.log (ymol θ T) ^ (i + j)
      * ∑ r₂ ∈ Finset.range (i + 1), ∑ r₁ ∈ Finset.range (j + 1),
        ((i.choose r₂ : ℝ) * (j.choose r₁ : ℝ) * (-1) ^ (i - r₂ + (j - r₁)))
          * Smono θ T r₁ r₂ (i - r₂ + (j - r₁))
      = ∑ r₂ ∈ Finset.range (i + 1), ∑ r₁ ∈ Finset.range (j + 1),
        ∑ k₁ ∈ Krange θ T, ∑ k₂ ∈ Krange θ T,
          Real.log (ymol θ T) ^ (i + j)
            * (((i.choose r₂ : ℝ) * (j.choose r₁ : ℝ) * (-1) ^ (i - r₂ + (j - r₁)))
              * (bcoef θ T k₁ * bcoef θ T k₂ * ((Nat.gcd k₁ k₂ : ℝ) / ((k₁ : ℝ) * k₂))
                * (Real.log k₁ / Real.log (ymol θ T)) ^ r₁
                * (Real.log k₂ / Real.log (ymol θ T)) ^ r₂
                * (Real.log (Nat.gcd k₁ k₂) / Real.log (ymol θ T)) ^ (i - r₂ + (j - r₁)))) := by
    unfold Smono GeneralDiagonal.monomial
    simp only [Finset.mul_sum,taper,bcoef]
  rw [hL, hR]
  exact DL.sum_comm4 _ _ _ _ _
theorem sum_choose_dF (j : ℕ) (hj : j ≤ 3) (u : ℝ) :
    ∑ r ∈ Finset.range (j + 1), (j.choose r : ℝ) * (-u) ^ (j - r) * dF r u
      = if j = 0 then -dP (1 - u) else if j = 1 then LowBand.taper78 (1 - u) else 0 := by
  interval_cases j
  · simp [dF,GeneralDiagonal.differential,diff]
  · simp [Finset.sum_range_succ, dF, GeneralDiagonal.differential, diff]
    dsimp only [taper]
    ring
  · simp [Finset.sum_range_succ, dF, GeneralDiagonal.differential, diff, Nat.choose]
    dsimp only [taper]
    ring
  · simp [Finset.sum_range_succ, dF, GeneralDiagonal.differential, diff, Nat.choose]
    dsimp only [taper]
    ring
theorem integral_dP_sq : (∫ u in (0:ℝ)..1, (-dP (1-u))*(-dP (1-u))) = 3007/2500 := by
  have he (u : ℝ) : (-dP (1-u))*(-dP (1-u))=(121/2500) + (429/625)*u + (1521/625)*u^2 + (0)*u^3 + (0)*u^4 := by dsimp only [dP,LowBand.taper78]; ring
  simp only [he]
  rw [BHB.M2.DL.integral_poly4]; norm_num
theorem integral_dP_P : (∫ u in (0:ℝ)..1, (-dP (1-u))*(LowBand.taper78 (1-u))) = -1/2 := by
  have he (u : ℝ) : (-dP (1-u))*(LowBand.taper78 (1-u))=(-11/50) + (-3779/2500)*u + (1287/2500)*u^2 + (1521/1250)*u^3 + (0)*u^4 := by dsimp only [dP,LowBand.taper78]; ring
  simp only [he]
  rw [BHB.M2.DL.integral_poly4]; norm_num
theorem integral_P_sq : (∫ u in (0:ℝ)..1, (LowBand.taper78 (1-u))*(LowBand.taper78 (1-u))) = 36271/75000 := by
  have he (u : ℝ) : (LowBand.taper78 (1-u))*(LowBand.taper78 (1-u))=(1) + (-11/25)*u + (-3779/2500)*u^2 + (429/1250)*u^3 + (1521/2500)*u^4 := by dsimp only [dP,LowBand.taper78]; ring
  simp only [he]
  rw [BHB.M2.DL.integral_poly4]; norm_num
theorem sum_integral_eq (i j : ℕ) :
    ∑ r₂ ∈ Finset.range (i + 1), ∑ r₁ ∈ Finset.range (j + 1),
        ((i.choose r₂ : ℝ) * (j.choose r₁ : ℝ) * (-1) ^ (i - r₂ + (j - r₁)))
          * ∫ u in (0 : ℝ)..1, dF r₁ u * dF r₂ u * u ^ (i - r₂ + (j - r₁))
      = ∫ u in (0 : ℝ)..1,
          (∑ r₂ ∈ Finset.range (i + 1), (i.choose r₂ : ℝ) * (-u) ^ (i - r₂) * dF r₂ u)
            * ∑ r₁ ∈ Finset.range (j + 1), (j.choose r₁ : ℝ) * (-u) ^ (j - r₁) * dF r₁ u := by
  have hc : ∀ r : ℕ, Continuous (dF r) := fun r => (GeneralDiagonal.c1_differential taper r).continuous
  simp only [Finset.sum_mul_sum]
  rw [intervalIntegral.integral_finsetSum]
  · refine Finset.sum_congr rfl fun r₂ _ => ?_
    rw [intervalIntegral.integral_finsetSum]
    · refine Finset.sum_congr rfl fun r₁ _ => ?_
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun u _ => ?_
      simp only [neg_pow u, pow_add]
      ring
    · intro r₁ _
      exact Continuous.intervalIntegrable (by have := hc r₁; have := hc r₂; fun_prop) _ _
  · intro r₂ _
    refine Continuous.intervalIntegrable ?_ _ _
    refine continuous_finsetSum _ fun r₁ _ => ?_
    have := hc r₁
    have := hc r₂
    fun_prop
theorem sum_integral_dF (i j : ℕ) (hij : i + j ≤ 3) :
    ∑ r₂ ∈ Finset.range (i + 1), ∑ r₁ ∈ Finset.range (j + 1),
        ((i.choose r₂ : ℝ) * (j.choose r₁ : ℝ) * (-1) ^ (i - r₂ + (j - r₁)))
          * ∫ u in (0 : ℝ)..1, dF r₁ u * dF r₂ u * u ^ (i - r₂ + (j - r₁))
      = kap i j := by
  have hi : i ≤ 3 := by omega
  have hj : j ≤ 3 := by omega
  rw [sum_integral_eq]
  simp only [sum_choose_dF i hi, sum_choose_dF j hj]
  interval_cases i <;> interval_cases j <;> first
    | omega
    | (simp (config := {decide := true}) only [kap, ↓reduceIte, mul_zero, zero_mul,
        intervalIntegral.integral_zero]; done)
    | (simp (config := {decide := true}) only [kap, ↓reduceIte]; first
        | exact integral_dP_sq
        | exact integral_dP_P
        | exact integral_P_sq
        | (simp only [mul_comm (LowBand.taper78 _)]; exact integral_dP_P))
theorem Dsum_asymp {C₀ : ℝ} (hM : MobiusHyp C₀) {θ : ℝ} (hθ : 0 < θ) : ∃ C T₀ : ℝ,
    ∀ T : ℝ, T₀ ≤ T → ∀ i j : ℕ, i + j ≤ 3 →
      |Dsum θ T i j - kap i j * Real.log (ymol θ T) ^ (i + j) / Real.log (ymol θ T)|
        ≤ C * Real.log (ymol θ T) ^ (i + j) / Real.log (ymol θ T) ^ 2 := by
  obtain ⟨C, T₀, h⟩ := GeneralDiagonal.Smono_asymp taper hM hθ
  refine ⟨8 * C, max T₀ 2, fun T hT i j hij => ?_⟩
  have hT0 : T₀ ≤ T := le_trans (le_max_left _ _) hT
  have hT1 : 1 < T := lt_of_lt_of_le (by norm_num) (le_trans (le_max_right _ _) hT)
  have hly : 0 < Real.log (ymol θ T) := DL.ly_pos hθ hT1
  have hCly : 0 ≤ C / Real.log (ymol θ T) ^ 2 :=
    (abs_nonneg _).trans (h T hT0 0 0 0 (by norm_num) (by norm_num) (by norm_num))
  rw [Dsum_eq_Smono hθ hT1, ← sum_integral_dF i j hij]
  have hS := h T hT0
  generalize Real.log (ymol θ T) = ly at hly hCly hS ⊢
  have e : ly ^ (i + j) * ∑ r₂ ∈ Finset.range (i + 1), ∑ r₁ ∈ Finset.range (j + 1),
        ((i.choose r₂ : ℝ) * (j.choose r₁ : ℝ) * (-1) ^ (i - r₂ + (j - r₁)))
          * Smono θ T r₁ r₂ (i - r₂ + (j - r₁))
      - (∑ r₂ ∈ Finset.range (i + 1), ∑ r₁ ∈ Finset.range (j + 1),
        ((i.choose r₂ : ℝ) * (j.choose r₁ : ℝ) * (-1) ^ (i - r₂ + (j - r₁)))
          * ∫ u in (0 : ℝ)..1, dF r₁ u * dF r₂ u * u ^ (i - r₂ + (j - r₁))) * ly ^ (i + j) / ly
      = ly ^ (i + j) * ∑ r₂ ∈ Finset.range (i + 1), ∑ r₁ ∈ Finset.range (j + 1),
        ((i.choose r₂ : ℝ) * (j.choose r₁ : ℝ) * (-1) ^ (i - r₂ + (j - r₁)))
          * (Smono θ T r₁ r₂ (i - r₂ + (j - r₁))
            - 1 / ly * ∫ u in (0 : ℝ)..1, dF r₁ u * dF r₂ u * u ^ (i - r₂ + (j - r₁))) := by
    have e1 : ∀ c S I : ℝ, c * (S - 1 / ly * I) = c * S - c * I / ly := by
      intro c S I
      ring
    simp only [e1, Finset.sum_sub_distrib, ← Finset.sum_div]
    ring
  rw [e, abs_mul, abs_of_nonneg (pow_nonneg hly.le _)]
  have hsum : |∑ r₂ ∈ Finset.range (i + 1), ∑ r₁ ∈ Finset.range (j + 1),
        ((i.choose r₂ : ℝ) * (j.choose r₁ : ℝ) * (-1) ^ (i - r₂ + (j - r₁)))
          * (Smono θ T r₁ r₂ (i - r₂ + (j - r₁))
            - 1 / ly * ∫ u in (0 : ℝ)..1, dF r₁ u * dF r₂ u * u ^ (i - r₂ + (j - r₁)))|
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
          * (Smono θ T r₁ r₂ (i - r₂ + (j - r₁))
            - 1 / ly * ∫ u in (0 : ℝ)..1, dF r₁ u * dF r₂ u * u ^ (i - r₂ + (j - r₁)))|
      ≤ ly ^ (i + j) * (8 * (C / ly ^ 2)) :=
        mul_le_mul_of_nonneg_left (hsum.trans hcount) (pow_nonneg hly.le _)
    _ = 8 * C * ly ^ (i + j) / ly ^ 2 := by ring
def BrSum (θ T l : ℝ) : ℝ :=
  ∑ k₁ ∈ Krange θ T, ∑ k₂ ∈ Krange θ T,
    bcoef θ T k₁ * bcoef θ T k₂ * ((Nat.gcd k₁ k₂ : ℝ) / ((k₁ : ℝ) * k₂))
      * Br l (Real.log (qOf k₁ k₂)) (Real.log (aOf k₁ k₂))
theorem BrSum_eq (θ T l : ℝ) :
    BrSum θ T l
      = (l ^ 3 / 3 + stj 0 * l ^ 2 - 2 * stj 1 * l + 2 * stj 2) * Dsum θ T 0 0
        - (l ^ 2 / 2 + stj 0 * l - 2 * stj 1) * (Dsum θ T 1 0 + Dsum θ T 0 1)
        + (l + 2 * stj 0) * Dsum θ T 1 1
        + (Dsum θ T 3 0 + Dsum θ T 0 3) / 6 - (Dsum θ T 2 1 + Dsum θ T 1 2) / 2 := by
  unfold BrSum Dsum
  simp only [Finset.mul_sum, Finset.sum_div, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun k₁ _ => Finset.sum_congr rfl fun k₂ _ => ?_
  rw [Br_expand]
  ring
theorem kap_00 : kap 0 0 = 3007 / 2500 := by simp [kap]
theorem kap_10 : kap 1 0 = -1 / 2 := by simp [kap]
theorem kap_01 : kap 0 1 = -1 / 2 := by simp [kap]
theorem kap_11 : kap 1 1 = 36271 / 75000 := by simp [kap]
theorem kap_30 : kap 3 0 = 0 := by simp [kap]
theorem kap_03 : kap 0 3 = 0 := by simp [kap]
theorem kap_21 : kap 2 1 = 0 := by simp [kap]
theorem kap_12 : kap 1 2 = 0 := by simp [kap]
theorem BrSum_asymp {C₀ : ℝ} (hM : MobiusHyp C₀) {θ : ℝ} (hθ : 0 < θ) : ∃ C T₀ : ℝ,
    ∀ T : ℝ, T₀ ≤ T → ∀ l : ℝ,
      |BrSum θ T l - (l ^ 3 * (3007 / 2500) / (3 * Real.log (ymol θ T)) + l ^ 2 / 2
          + l * Real.log (ymol θ T) * (36271 / 75000))|
        ≤ C * (1 + |l| + Real.log (ymol θ T)) ^ 3 / Real.log (ymol θ T) ^ 2 := by
  obtain ⟨C, T₀, h⟩ := Dsum_asymp hM hθ
  refine ⟨(|(1 / 3 : ℝ)| + |stj 0| + |-(2 * stj 1)| + |2 * stj 2|) * |C|
      + (|(1 / 2 : ℝ)| + |stj 0| + |-(2 * stj 1)|) * |C|
      + (|(1 / 2 : ℝ)| + |stj 0| + |-(2 * stj 1)|) * |C|
      + (|(1 : ℝ)| + |2 * stj 0|) * |C|
      + 1 / 6 * |C| + 1 / 6 * |C| + 1 / 2 * |C| + 1 / 2 * |C|
      + (|stj 0| + |-(2 * stj 1)| + |2 * stj 2|) * (3007 / 2500)
      + (|stj 0| + |-(2 * stj 1)|) * 1
      + |2 * stj 0 * (36271 / 75000)| * 1, max T₀ (Real.exp (1 / θ)), fun T hT l => ?_⟩
  have hT0 : T₀ ≤ T := le_trans (le_max_left _ _) hT
  have hTe : Real.exp (1 / θ) ≤ T := le_trans (le_max_right _ _) hT
  have hTpos : 0 < T := lt_of_lt_of_le (Real.exp_pos _) hTe
  have hly1 : 1 ≤ Real.log (ymol θ T) := by
    rw [BHB.MT.log_ymol hTpos θ]
    have h1 : 1 / θ ≤ Real.log T := (Real.le_log_iff_exp_le hTpos).mpr hTe
    calc (1 : ℝ) = θ * (1 / θ) := by field_simp
      _ ≤ θ * Real.log T := mul_le_mul_of_nonneg_left h1 hθ.le
  have hD := h T hT0
  rw [BrSum_eq]
  generalize Real.log (ymol θ T) = ly at hly1 hD ⊢
  have hly0 : 0 < ly := by linarith
  have hlyne : ly ≠ 0 := hly0.ne'
  have hlS : |l| ≤ 1 + |l| + ly := by linarith
  have hlyS : ly ≤ 1 + |l| + ly := by
    have := abs_nonneg l
    linarith
  have hS1 : 1 ≤ 1 + |l| + ly := hly1.trans hlyS
  generalize 1 + |l| + ly = S at hlS hlyS hS1 ⊢
  have hCabs : ∀ i j : ℕ, i + j ≤ 3 →
      |Dsum θ T i j - kap i j * ly ^ (i + j) / ly| ≤ |C| * ly ^ (i + j) / ly ^ 2 := by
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
  rw [kap_00] at d00
  rw [kap_10] at d10
  rw [kap_01] at d01
  rw [kap_11] at d11
  rw [kap_30] at d30
  rw [kap_03] at d03
  rw [kap_21] at d21
  rw [kap_12] at d12
  have hC0 : 0 ≤ |C| := abs_nonneg C
  have a3 : |l ^ 3 / 3 + stj 0 * l ^ 2 - 2 * stj 1 * l + 2 * stj 2|
      ≤ (|(1 / 3 : ℝ)| + |stj 0| + |-(2 * stj 1)| + |2 * stj 2|) * S ^ 3 := by
    have e : l ^ 3 / 3 + stj 0 * l ^ 2 - 2 * stj 1 * l + 2 * stj 2
        = 1 / 3 * l ^ 3 + stj 0 * l ^ 2 + -(2 * stj 1) * l + 2 * stj 2 := by ring
    rw [e]
    exact DL.abs_cub_le hlS hS1 _ _ _ _
  have a2 : |l ^ 2 / 2 + stj 0 * l - 2 * stj 1|
      ≤ (|(1 / 2 : ℝ)| + |stj 0| + |-(2 * stj 1)|) * S ^ 2 := by
    have e : l ^ 2 / 2 + stj 0 * l - 2 * stj 1 = 1 / 2 * l ^ 2 + stj 0 * l + -(2 * stj 1) := by
      ring
    rw [e]
    exact DL.abs_quad_le hlS hS1 _ _ _
  have a1 : |l + 2 * stj 0| ≤ (|(1 : ℝ)| + |2 * stj 0|) * S ^ 1 := by
    have e : l + 2 * stj 0 = 1 * l + 2 * stj 0 := by ring
    rw [e]
    exact DL.abs_lin_le hlS hS1 _ _
  have r2 : |stj 0 * l ^ 2 - 2 * stj 1 * l + 2 * stj 2|
      ≤ (|stj 0| + |-(2 * stj 1)| + |2 * stj 2|) * S ^ 2 := by
    have e : stj 0 * l ^ 2 - 2 * stj 1 * l + 2 * stj 2
        = stj 0 * l ^ 2 + -(2 * stj 1) * l + 2 * stj 2 := by ring
    rw [e]
    exact DL.abs_quad_le hlS hS1 _ _ _
  have r1 : |stj 0 * l - 2 * stj 1| ≤ (|stj 0| + |-(2 * stj 1)|) * S ^ 1 := by
    have e : stj 0 * l - 2 * stj 1 = stj 0 * l + -(2 * stj 1) := by ring
    rw [e]
    exact DL.abs_lin_le hlS hS1 _ _
  have r0 : |2 * stj 0 * (36271 / 75000)| ≤ |2 * stj 0 * (36271 / 75000)| * S ^ 0 := by
    rw [pow_zero, mul_one]
  have c6 : |(1 / 6 : ℝ)| ≤ 1 / 6 * S ^ 0 := by
    rw [pow_zero, mul_one, abs_of_nonneg (by norm_num)]
  have c2 : |(1 / 2 : ℝ)| ≤ 1 / 2 * S ^ 0 := by
    rw [pow_zero, mul_one, abs_of_nonneg (by norm_num)]
  have e1 : |3007 / 2500 * ly ^ 1 / ly ^ 2| ≤ 3007 / 2500 * ly ^ 1 / ly ^ 2 :=
    le_of_eq (abs_of_nonneg (by positivity))
  have e2 : |1 * ly ^ 2 / ly ^ 2| ≤ 1 * ly ^ 2 / ly ^ 2 :=
    le_of_eq (abs_of_nonneg (by positivity))
  have e3 : |1 * ly ^ 3 / ly ^ 2| ≤ 1 * ly ^ 3 / ly ^ 2 :=
    le_of_eq (abs_of_nonneg (by positivity))
  have b1 := DL.prod_bound hly1 hlyS (by norm_num) (by positivity) hC0 a3 d00
  have b2 := DL.prod_bound hly1 hlyS (by norm_num) (by positivity) hC0 a2 d10
  have b3 := DL.prod_bound hly1 hlyS (by norm_num) (by positivity) hC0 a2 d01
  have b4 := DL.prod_bound hly1 hlyS (by norm_num) (by positivity) hC0 a1 d11
  have b5 := DL.prod_bound hly1 hlyS (by norm_num) (by norm_num) hC0 c6 d30
  have b6 := DL.prod_bound hly1 hlyS (by norm_num) (by norm_num) hC0 c6 d03
  have b7 := DL.prod_bound hly1 hlyS (by norm_num) (by norm_num) hC0 c2 d21
  have b8 := DL.prod_bound hly1 hlyS (by norm_num) (by norm_num) hC0 c2 d12
  have b9 := DL.prod_bound hly1 hlyS (by norm_num) (by positivity) (by norm_num) r2 e1
  have b10 := DL.prod_bound hly1 hlyS (by norm_num) (by positivity) (by norm_num) r1 e2
  have b11 := DL.prod_bound hly1 hlyS (by norm_num) (by positivity) (by norm_num) r0 e3
  have hid : (l ^ 3 / 3 + stj 0 * l ^ 2 - 2 * stj 1 * l + 2 * stj 2) * Dsum θ T 0 0
        - (l ^ 2 / 2 + stj 0 * l - 2 * stj 1) * (Dsum θ T 1 0 + Dsum θ T 0 1)
        + (l + 2 * stj 0) * Dsum θ T 1 1
        + (Dsum θ T 3 0 + Dsum θ T 0 3) / 6 - (Dsum θ T 2 1 + Dsum θ T 1 2) / 2
        - (l ^ 3 * (3007 / 2500) / (3 * ly) + l ^ 2 / 2 + l * ly * (36271 / 75000))
      = (l ^ 3 / 3 + stj 0 * l ^ 2 - 2 * stj 1 * l + 2 * stj 2)
            * (Dsum θ T 0 0 - 3007 / 2500 * ly ^ (0 + 0) / ly)
        - (l ^ 2 / 2 + stj 0 * l - 2 * stj 1) * (Dsum θ T 1 0 - -1 / 2 * ly ^ (1 + 0) / ly)
        - (l ^ 2 / 2 + stj 0 * l - 2 * stj 1) * (Dsum θ T 0 1 - -1 / 2 * ly ^ (0 + 1) / ly)
        + (l + 2 * stj 0) * (Dsum θ T 1 1 - 36271 / 75000 * ly ^ (1 + 1) / ly)
        + 1 / 6 * (Dsum θ T 3 0 - 0 * ly ^ (3 + 0) / ly)
        + 1 / 6 * (Dsum θ T 0 3 - 0 * ly ^ (0 + 3) / ly)
        - 1 / 2 * (Dsum θ T 2 1 - 0 * ly ^ (2 + 1) / ly)
        - 1 / 2 * (Dsum θ T 1 2 - 0 * ly ^ (1 + 2) / ly)
        + (stj 0 * l ^ 2 - 2 * stj 1 * l + 2 * stj 2) * (3007 / 2500 * ly ^ 1 / ly ^ 2)
        + (stj 0 * l - 2 * stj 1) * (1 * ly ^ 2 / ly ^ 2)
        + 2 * stj 0 * (36271 / 75000) * (1 * ly ^ 3 / ly ^ 2) := by
    field_simp
    ring
  rw [hid]
  refine (DL.abs_sum11_le b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11).trans (le_of_eq ?_)
  ring
end BHB.M2.Reflected78
end
end Src_ReflectedTaperDiagonal
section Src_Taper78Continuous
noncomputable section
set_option Elab.async false
def Taper78.BHB.cM (θ : ℝ) : ℝ := 1/2+36271*θ/75000+3007/(7500*θ)
#retaper
  BHB.M2.BrSum
  BHB.M2.M2pred
  BHB.M2.M2tr0
  BHB.M2.LD.H0_mul_BrSum
  BHB.M2.LD.integrable_term
  BHB.M2.M2pred_eq_integral
  BHB.M2.integrable_H0_BrSum
  BHB.M2.M2inf_sub_MM0_le
  BHB.M2.M2tr0_eq
  BHB.M2.M2tr0_integrand_eq
  BHB.M2.M2tr_eq
  BHB.M2.M2tr_sub_M2tr0_le
  BHB.M2.integrable_M2tr0
  BHB.M2.normSq_Ztr_le
  BHB.M2.M2inf_sub_M2pred_le
  BHB.M2.M2pred_eq_pairSum
  BHB.M2.norm_pairSum_le
  BHB.M2.pairSum
  BHB.M2.pairSum_sub
open MeasureTheory
open scoped BigOperators Real
namespace BHB.M2
open BHB.MT
theorem _root_.Taper78.BHB.M2.integral_main_le (w : Weight) {θ : ℝ} (hθ : 0 < θ) (hθ1 : θ ≤ 1) : ∃ C T₀ : ℝ,
    ∀ T : ℝ, T₀ ≤ T →
      |(∫ t : ℝ, H0 w T t * (Real.log (|t| / (2 * π)) ^ 3 * (3007 / 2500) / (3 * Real.log (ymol θ T))
            + Real.log (|t| / (2 * π)) ^ 2 / 2
            + Real.log (|t| / (2 * π)) * Real.log (ymol θ T) * (36271 / 75000)))
          - Taper78.BHB.cM θ * w.kap1 * T * Real.log T ^ 3 / (2 * π)|
        ≤ C * T * Real.log T ^ 2 := by
  obtain ⟨C, T₁, h⟩ := H0_moment w
  refine ⟨|C| * (3007 / (7500 * θ) + 1 / 2 + 36271 * θ / 75000), max T₁ 3, fun T hT => ?_⟩
  have hT1 : T₁ ≤ T := le_trans (le_max_left _ _) hT
  have hT3 : (3 : ℝ) ≤ T := le_trans (le_max_right _ _) hT
  have hT0 : 0 < T := by linarith
  have hL : 1 ≤ Real.log T := one_le_log hT3
  have hL0 : 0 < Real.log T := lt_of_lt_of_le zero_lt_one hL
  have hly : Real.log (ymol θ T) = θ * Real.log T := BHB.MT.log_ymol hT0 θ
  rw [hly]
  have m3 := h T hT1 3 (by norm_num)
  have m2 := h T hT1 2 (by norm_num)
  have m1 := h T hT1 1 (by norm_num)
  have i3 := (integrable_H0_log w hT0 3).const_mul ((3007 / 2500) / (3 * (θ * Real.log T)))
  have i2 := (integrable_H0_log w hT0 2).const_mul (1 / 2)
  have i1 := (integrable_H0_log w hT0 1).const_mul (θ * Real.log T * (36271 / 75000))
  have e : (∫ t : ℝ, H0 w T t * (Real.log (|t| / (2 * π)) ^ 3 * (3007 / 2500) / (3 * (θ * Real.log T))
        + Real.log (|t| / (2 * π)) ^ 2 / 2
        + Real.log (|t| / (2 * π)) * (θ * Real.log T) * (36271 / 75000)))
      = (3007 / 2500) / (3 * (θ * Real.log T)) * (∫ t : ℝ, H0 w T t * Real.log (|t| / (2 * π)) ^ 3)
        + 1 / 2 * (∫ t : ℝ, H0 w T t * Real.log (|t| / (2 * π)) ^ 2)
        + θ * Real.log T * (36271 / 75000) * (∫ t : ℝ, H0 w T t * Real.log (|t| / (2 * π)) ^ 1) := by
    have s2 : (∫ t : ℝ, (3007 / 2500) / (3 * (θ * Real.log T))
            * (H0 w T t * Real.log (|t| / (2 * π)) ^ 3)
          + 1 / 2 * (H0 w T t * Real.log (|t| / (2 * π)) ^ 2))
        = (∫ t : ℝ, (3007 / 2500) / (3 * (θ * Real.log T))
            * (H0 w T t * Real.log (|t| / (2 * π)) ^ 3))
          + ∫ t : ℝ, 1 / 2 * (H0 w T t * Real.log (|t| / (2 * π)) ^ 2) := integral_add i3 i2
    have s1 : (∫ t : ℝ, ((3007 / 2500) / (3 * (θ * Real.log T))
            * (H0 w T t * Real.log (|t| / (2 * π)) ^ 3)
          + 1 / 2 * (H0 w T t * Real.log (|t| / (2 * π)) ^ 2))
          + θ * Real.log T * (36271 / 75000) * (H0 w T t * Real.log (|t| / (2 * π)) ^ 1))
        = (∫ t : ℝ, (3007 / 2500) / (3 * (θ * Real.log T))
            * (H0 w T t * Real.log (|t| / (2 * π)) ^ 3)
          + 1 / 2 * (H0 w T t * Real.log (|t| / (2 * π)) ^ 2))
          + ∫ t : ℝ, θ * Real.log T * (36271 / 75000) * (H0 w T t * Real.log (|t| / (2 * π)) ^ 1) :=
      integral_add (i3.add i2) i1
    rw [← integral_const_mul, ← integral_const_mul, ← integral_const_mul, ← s2, ← s1]
    refine integral_congr_ae (Filter.Eventually.of_forall fun t => ?_)
    show H0 w T t * (Real.log (|t| / (2 * π)) ^ 3 * (3007 / 2500) / (3 * (θ * Real.log T))
        + Real.log (|t| / (2 * π)) ^ 2 / 2
        + Real.log (|t| / (2 * π)) * (θ * Real.log T) * (36271 / 75000))
      = (3007 / 2500) / (3 * (θ * Real.log T)) * (H0 w T t * Real.log (|t| / (2 * π)) ^ 3)
        + 1 / 2 * (H0 w T t * Real.log (|t| / (2 * π)) ^ 2)
        + θ * Real.log T * (36271 / 75000) * (H0 w T t * Real.log (|t| / (2 * π)) ^ 1)
    ring
  rw [e]
  have hθ0 : θ ≠ 0 := hθ.ne'
  have hLne : Real.log T ≠ 0 := hL0.ne'
  have hπ : (2 * π : ℝ) ≠ 0 := by positivity
  have key : (3007 / 2500) / (3 * (θ * Real.log T)) * (∫ t : ℝ, H0 w T t * Real.log (|t| / (2 * π)) ^ 3)
        + 1 / 2 * (∫ t : ℝ, H0 w T t * Real.log (|t| / (2 * π)) ^ 2)
        + θ * Real.log T * (36271 / 75000) * (∫ t : ℝ, H0 w T t * Real.log (|t| / (2 * π)) ^ 1)
        - Taper78.BHB.cM θ * w.kap1 * T * Real.log T ^ 3 / (2 * π)
      = (3007 / 2500) / (3 * (θ * Real.log T))
          * ((∫ t : ℝ, H0 w T t * Real.log (|t| / (2 * π)) ^ 3)
            - w.kap1 / (2 * π) * T * Real.log T ^ (3 + 1))
        + 1 / 2 * ((∫ t : ℝ, H0 w T t * Real.log (|t| / (2 * π)) ^ 2)
            - w.kap1 / (2 * π) * T * Real.log T ^ (2 + 1))
        + θ * Real.log T * (36271 / 75000) * ((∫ t : ℝ, H0 w T t * Real.log (|t| / (2 * π)) ^ 1)
            - w.kap1 / (2 * π) * T * Real.log T ^ (1 + 1)) := by
    unfold Taper78.BHB.cM
    field_simp
    ring
  rw [key]
  have c3 : 0 ≤ (3007 / 2500) / (3 * (θ * Real.log T)) := by positivity
  have c1 : 0 ≤ θ * Real.log T * (36271 / 75000) := by positivity
  have hTL : 0 ≤ T * Real.log T ^ 2 := by positivity
  have b3 : |(3007 / 2500) / (3 * (θ * Real.log T))
        * ((∫ t : ℝ, H0 w T t * Real.log (|t| / (2 * π)) ^ 3)
          - w.kap1 / (2 * π) * T * Real.log T ^ (3 + 1))|
      ≤ |C| * (3007 / (7500 * θ)) * (T * Real.log T ^ 2) := by
    rw [abs_mul, abs_of_nonneg c3]
    calc (3007 / 2500) / (3 * (θ * Real.log T))
          * |(∫ t : ℝ, H0 w T t * Real.log (|t| / (2 * π)) ^ 3)
            - w.kap1 / (2 * π) * T * Real.log T ^ (3 + 1)|
        ≤ (3007 / 2500) / (3 * (θ * Real.log T)) * (C * T * Real.log T ^ 3) :=
          mul_le_mul_of_nonneg_left m3 c3
      _ = C * (3007 / (7500 * θ) * (T * Real.log T ^ 2)) := by
          field_simp
          ring
      _ ≤ |C| * (3007 / (7500 * θ) * (T * Real.log T ^ 2)) :=
          mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity)
      _ = |C| * (3007 / (7500 * θ)) * (T * Real.log T ^ 2) := by ring
  have b2 : |1 / 2 * ((∫ t : ℝ, H0 w T t * Real.log (|t| / (2 * π)) ^ 2)
          - w.kap1 / (2 * π) * T * Real.log T ^ (2 + 1))|
      ≤ |C| * (1 / 2) * (T * Real.log T ^ 2) := by
    rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    calc 1 / 2 * |(∫ t : ℝ, H0 w T t * Real.log (|t| / (2 * π)) ^ 2)
            - w.kap1 / (2 * π) * T * Real.log T ^ (2 + 1)|
        ≤ 1 / 2 * (C * T * Real.log T ^ 2) := mul_le_mul_of_nonneg_left m2 (by norm_num)
      _ = C * (1 / 2 * (T * Real.log T ^ 2)) := by ring
      _ ≤ |C| * (1 / 2 * (T * Real.log T ^ 2)) :=
          mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity)
      _ = |C| * (1 / 2) * (T * Real.log T ^ 2) := by ring
  have b1 : |θ * Real.log T * (36271 / 75000) * ((∫ t : ℝ, H0 w T t * Real.log (|t| / (2 * π)) ^ 1)
          - w.kap1 / (2 * π) * T * Real.log T ^ (1 + 1))|
      ≤ |C| * (36271 * θ / 75000) * (T * Real.log T ^ 2) := by
    rw [abs_mul, abs_of_nonneg c1]
    calc θ * Real.log T * (36271 / 75000) * |(∫ t : ℝ, H0 w T t * Real.log (|t| / (2 * π)) ^ 1)
            - w.kap1 / (2 * π) * T * Real.log T ^ (1 + 1)|
        ≤ θ * Real.log T * (36271 / 75000) * (C * T * Real.log T ^ 1) :=
          mul_le_mul_of_nonneg_left m1 c1
      _ = C * (36271 * θ / 75000 * (T * Real.log T ^ 2)) := by ring
      _ ≤ |C| * (36271 * θ / 75000 * (T * Real.log T ^ 2)) :=
          mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity)
      _ = |C| * (36271 * θ / 75000) * (T * Real.log T ^ 2) := by ring
  refine (abs_add_le _ _).trans ?_
  refine (add_le_add (abs_add_le _ _) le_rfl).trans ?_
  calc _ ≤ |C| * (3007 / (7500 * θ)) * (T * Real.log T ^ 2) + |C| * (1 / 2) * (T * Real.log T ^ 2)
          + |C| * (36271 * θ / 75000) * (T * Real.log T ^ 2) := add_le_add (add_le_add b3 b2) b1
    _ = |C| * (3007 / (7500 * θ) + 1 / 2 + 36271 * θ / 75000) * T * Real.log T ^ 2 := by ring
theorem _root_.Taper78.BHB.M2.M2pred_asymp (w : Weight) {θ : ℝ} (hθ : 0 < θ) (hθ1 : θ ≤ 1) {C₀ : ℝ}
    (hM : MobiusHyp C₀) : ∃ C T₀ : ℝ, ∀ T : ℝ, T₀ ≤ T →
      |Taper78.BHB.M2.M2pred w θ T - Taper78.BHB.cM θ * w.kap1 * T * Real.log T ^ 3 / (2 * π)| ≤ C * T * Real.log T ^ 2 := by
  obtain ⟨C₁, T₁, h₁⟩ := BHB.M2.Reflected78.BrSum_asymp hM hθ
  obtain ⟨C₂, T₂, h₂⟩ := Taper78.BHB.M2.integral_main_le w hθ hθ1
  obtain ⟨C₃, T₃, h₃⟩ := integral_err_le w hθ hθ1
  refine ⟨|C₁| * |C₃| + |C₂|, max (max T₁ T₂) (max T₃ 3), fun T hT => ?_⟩
  have hT1 : T₁ ≤ T := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hT
  have hT2 : T₂ ≤ T := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hT
  have hT3 : T₃ ≤ T := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hT
  have hT4 : (3 : ℝ) ≤ T := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hT
  have hT0 : 0 < T := by linarith
  have hL0 : 0 ≤ Real.log T := le_trans zero_le_one (one_le_log hT4)
  have hly0 : 0 ≤ Real.log (ymol θ T) :=
    Real.log_nonneg (Real.one_le_rpow (by linarith) hθ.le)
  have hTL : 0 ≤ T * Real.log T ^ 2 := by positivity
  have a2 := h₂ T hT2
  obtain ⟨i3, a3⟩ := h₃ T hT3
  have hI := Taper78.BHB.M2.integrable_H0_BrSum w θ hT0
  have hm : Integrable (fun t : ℝ => H0 w T t
      * (Real.log (|t| / (2 * π)) ^ 3 * (3007 / 2500) / (3 * Real.log (ymol θ T))
        + Real.log (|t| / (2 * π)) ^ 2 / 2
        + Real.log (|t| / (2 * π)) * Real.log (ymol θ T) * (36271 / 75000))) := by
    have j1 := (integrable_H0_log w hT0 3).const_mul ((3007 / 2500) / (3 * Real.log (ymol θ T)))
    have j2 := (integrable_H0_log w hT0 2).const_mul (1 / 2)
    have j3 := (integrable_H0_log w hT0 1).const_mul (Real.log (ymol θ T) * (36271 / 75000))
    refine ((j1.add j2).add j3).congr (Filter.Eventually.of_forall fun t => ?_)
    simp only [Pi.add_apply]
    ring
  rw [Taper78.BHB.M2.M2pred_eq_integral w θ hT0]
  have e : (∫ t : ℝ, H0 w T t * Taper78.BHB.M2.BrSum θ T (Real.log (|t| / (2 * π))))
        - Taper78.BHB.cM θ * w.kap1 * T * Real.log T ^ 3 / (2 * π)
      = ((∫ t : ℝ, H0 w T t * Taper78.BHB.M2.BrSum θ T (Real.log (|t| / (2 * π))))
          - ∫ t : ℝ, H0 w T t
            * (Real.log (|t| / (2 * π)) ^ 3 * (3007 / 2500) / (3 * Real.log (ymol θ T))
              + Real.log (|t| / (2 * π)) ^ 2 / 2
              + Real.log (|t| / (2 * π)) * Real.log (ymol θ T) * (36271 / 75000)))
        + ((∫ t : ℝ, H0 w T t
            * (Real.log (|t| / (2 * π)) ^ 3 * (3007 / 2500) / (3 * Real.log (ymol θ T))
              + Real.log (|t| / (2 * π)) ^ 2 / 2
              + Real.log (|t| / (2 * π)) * Real.log (ymol θ T) * (36271 / 75000)))
          - Taper78.BHB.cM θ * w.kap1 * T * Real.log T ^ 3 / (2 * π)) := by ring
  rw [e]
  refine (abs_add_le _ _).trans ?_
  have d1 : |(∫ t : ℝ, H0 w T t * Taper78.BHB.M2.BrSum θ T (Real.log (|t| / (2 * π))))
        - ∫ t : ℝ, H0 w T t
          * (Real.log (|t| / (2 * π)) ^ 3 * (3007 / 2500) / (3 * Real.log (ymol θ T))
            + Real.log (|t| / (2 * π)) ^ 2 / 2
            + Real.log (|t| / (2 * π)) * Real.log (ymol θ T) * (36271 / 75000))|
      ≤ |C₁| * (C₃ * T * Real.log T ^ 2) := by
    rw [← integral_sub hI hm]
    have hb : ∀ t : ℝ, ‖H0 w T t * Taper78.BHB.M2.BrSum θ T (Real.log (|t| / (2 * π)))
          - H0 w T t * (Real.log (|t| / (2 * π)) ^ 3 * (3007 / 2500) / (3 * Real.log (ymol θ T))
            + Real.log (|t| / (2 * π)) ^ 2 / 2
            + Real.log (|t| / (2 * π)) * Real.log (ymol θ T) * (36271 / 75000))‖
        ≤ |C₁| * (|H0 w T t| * ((1 + |Real.log (|t| / (2 * π))| + Real.log (ymol θ T)) ^ 3
          / Real.log (ymol θ T) ^ 2)) := by
      intro t
      rw [← mul_sub, Real.norm_eq_abs, abs_mul]
      have h := h₁ T hT1 (Real.log (|t| / (2 * π)))
      have hE : 0 ≤ (1 + |Real.log (|t| / (2 * π))| + Real.log (ymol θ T)) ^ 3
          / Real.log (ymol θ T) ^ 2 := by positivity
      have h' : |Taper78.BHB.M2.BrSum θ T (Real.log (|t| / (2 * π)))
            - (Real.log (|t| / (2 * π)) ^ 3 * (3007 / 2500) / (3 * Real.log (ymol θ T))
              + Real.log (|t| / (2 * π)) ^ 2 / 2
              + Real.log (|t| / (2 * π)) * Real.log (ymol θ T) * (36271 / 75000))|
          ≤ |C₁| * ((1 + |Real.log (|t| / (2 * π))| + Real.log (ymol θ T)) ^ 3
            / Real.log (ymol θ T) ^ 2) := by
        refine h.trans ?_
        rw [mul_div_assoc]
        exact mul_le_mul_of_nonneg_right (le_abs_self _) hE
      calc |H0 w T t| * |Taper78.BHB.M2.BrSum θ T (Real.log (|t| / (2 * π)))
            - (Real.log (|t| / (2 * π)) ^ 3 * (3007 / 2500) / (3 * Real.log (ymol θ T))
              + Real.log (|t| / (2 * π)) ^ 2 / 2
              + Real.log (|t| / (2 * π)) * Real.log (ymol θ T) * (36271 / 75000))|
          ≤ |H0 w T t| * (|C₁| * ((1 + |Real.log (|t| / (2 * π))| + Real.log (ymol θ T)) ^ 3
            / Real.log (ymol θ T) ^ 2)) := mul_le_mul_of_nonneg_left h' (abs_nonneg _)
        _ = |C₁| * (|H0 w T t| * ((1 + |Real.log (|t| / (2 * π))| + Real.log (ymol θ T)) ^ 3
            / Real.log (ymol θ T) ^ 2)) := by ring
    calc |∫ t : ℝ, (H0 w T t * Taper78.BHB.M2.BrSum θ T (Real.log (|t| / (2 * π)))
            - H0 w T t * (Real.log (|t| / (2 * π)) ^ 3 * (3007 / 2500) / (3 * Real.log (ymol θ T))
              + Real.log (|t| / (2 * π)) ^ 2 / 2
              + Real.log (|t| / (2 * π)) * Real.log (ymol θ T) * (36271 / 75000)))|
        ≤ ∫ t : ℝ, |C₁| * (|H0 w T t|
            * ((1 + |Real.log (|t| / (2 * π))| + Real.log (ymol θ T)) ^ 3
              / Real.log (ymol θ T) ^ 2)) := by
          rw [← Real.norm_eq_abs]
          exact norm_integral_le_of_norm_le (i3.const_mul _) (Filter.Eventually.of_forall hb)
      _ = |C₁| * ∫ t : ℝ, |H0 w T t|
            * ((1 + |Real.log (|t| / (2 * π))| + Real.log (ymol θ T)) ^ 3
              / Real.log (ymol θ T) ^ 2) := integral_const_mul _ _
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
end BHB.M2
#retaper BHB.M2.M2inf_asymp_O BHB.M2inf_asymp
end
end Src_Taper78Continuous
section Src_Taper78PrimeTarget
noncomputable section
open Filter ShortProbe ShortProbe.RealResidual
namespace Taper78.BHB
def cP (θ : ℝ) := -(1/6-63*θ/100-3969*θ^2/10000+36271*θ/75000+3007/(10000*θ))
def c2 (θ : ℝ) := 1/3+63*θ/100+3969*θ^2/10000+3007/(30000*θ)
theorem cM_add_cP {θ : ℝ} (hθ : θ ≠ 0) : cM θ+cP θ=c2 θ := by
  unfold cM cP c2
  field_simp
  ring
end Taper78.BHB
namespace ReflectedMoments
end ReflectedMoments
end
end Src_Taper78PrimeTarget
section Src_Taper78Residue
noncomputable section
open MeasureTheory Complex
open scoped BigOperators ArithmeticFunction ArithmeticFunction.Moebius Nat Real
set_option Elab.async false
namespace Taper78.BHB.MTP
def Xi (ly : ℝ) (ε : ℂ) : ℂ :=
 (9021/2500:ℂ)/(ly*ε^5)+1/(2*ε^4)-(10979/75000:ℂ)*ly/ε^3-(3969/20000:ℂ)*ly^2/ε^2
def leadPoly (L ly : ℝ) : ℝ :=
 3007*L^4/(20000*ly)+L^3/12-10979*ly*L^2/150000-3969*ly^2*L/20000
def LR2.SPpoly (x : ℝ) : ℝ := (1.78^2/3)*x^3-(1.78*0.78/2)*x^4+(0.78^2/5)*x^5
end Taper78.BHB.MTP
namespace BHB.MTP
open BHB.MT
theorem _root_.Taper78.BHB.MTP.leadPoly_diag {θ L : ℝ} (hθ : θ ≠ 0) (hL : L ≠ 0) :
    Taper78.BHB.MTP.leadPoly L (θ * L) = -(Taper78.BHB.cP θ) / 2 * L ^ 3 := by
  unfold Taper78.BHB.MTP.leadPoly Taper78.BHB.cP
  field_simp
  ring
end BHB.MTP
namespace BHB.MTP
open BHB.MT
theorem _root_.Taper78.BHB.MTP.sqInt_exp_Xi {r : ℝ} (hr : 0 < r) {ly : ℝ} (hly : ly ≠ 0) (L₀ : ℝ) :
    (2 * π * I)⁻¹ * sqInt r (fun ε => exp (ε * (L₀ : ℂ)) * Taper78.BHB.MTP.Xi ly ε) = (Taper78.BHB.MTP.leadPoly L₀ ly : ℂ) := by
  have hc := fun n : ℕ => SQ.continuousOn_exp_div_pow_sqBdy hr (L₀ : ℂ) n
  have e : (fun ε : ℂ => exp (ε * (L₀ : ℂ)) * Taper78.BHB.MTP.Xi ly ε)
      = fun ε : ℂ => (9021 / 2500 : ℂ) / ly * (exp ((L₀ : ℂ) * ε) / ε ^ (4 + 1))
        + (1 / 2 : ℂ) * (exp ((L₀ : ℂ) * ε) / ε ^ (3 + 1))
        - (10979 / 75000 : ℂ) * ly * (exp ((L₀ : ℂ) * ε) / ε ^ (2 + 1))
        - (3969 / 20000 : ℂ) * ly ^ 2 * (exp ((L₀ : ℂ) * ε) / ε ^ (1 + 1)) := by
    funext ε
    unfold Taper78.BHB.MTP.Xi
    rw [mul_comm ε (L₀ : ℂ)]
    ring
  have h1 : ContinuousOn (fun ε : ℂ => (9021 / 2500 : ℂ) / ly * (exp ((L₀ : ℂ) * ε) / ε ^ (4 + 1)))
      (sqBdy r) := continuousOn_const.mul (hc (4 + 1))
  have h2 : ContinuousOn (fun ε : ℂ => (1 / 2 : ℂ) * (exp ((L₀ : ℂ) * ε) / ε ^ (3 + 1)))
      (sqBdy r) := continuousOn_const.mul (hc (3 + 1))
  have h3 : ContinuousOn (fun ε : ℂ => (10979 / 75000 : ℂ) * ly * (exp ((L₀ : ℂ) * ε) / ε ^ (2 + 1)))
      (sqBdy r) := continuousOn_const.mul (hc (2 + 1))
  have h4 : ContinuousOn (fun ε : ℂ => (3969 / 20000 : ℂ) * ly ^ 2 * (exp ((L₀ : ℂ) * ε) / ε ^ (1 + 1)))
      (sqBdy r) := continuousOn_const.mul (hc (1 + 1))
  have h12 : ContinuousOn (fun ε : ℂ => (9021 / 2500 : ℂ) / ly * (exp ((L₀ : ℂ) * ε) / ε ^ (4 + 1))
      + (1 / 2 : ℂ) * (exp ((L₀ : ℂ) * ε) / ε ^ (3 + 1))) (sqBdy r) := h1.add h2
  have h123 : ContinuousOn (fun ε : ℂ => (9021 / 2500 : ℂ) / ly * (exp ((L₀ : ℂ) * ε) / ε ^ (4 + 1))
      + (1 / 2 : ℂ) * (exp ((L₀ : ℂ) * ε) / ε ^ (3 + 1))
      - (10979 / 75000 : ℂ) * ly * (exp ((L₀ : ℂ) * ε) / ε ^ (2 + 1))) (sqBdy r) := h12.sub h3
  rw [e, sqInt_sub hr.le h123 h4, sqInt_sub hr.le h12 h3,
    sqInt_add hr.le h1 h2, sqInt_const_mul, sqInt_const_mul, sqInt_const_mul, sqInt_const_mul,
    sqInt_exp_div_pow hr, sqInt_exp_div_pow hr, sqInt_exp_div_pow hr, sqInt_exp_div_pow hr]
  have hπ : (2 * π * I : ℂ) ≠ 0 := Complex.two_pi_I_ne_zero
  have hly' : (ly : ℂ) ≠ 0 := by exact_mod_cast hly
  unfold Taper78.BHB.MTP.leadPoly
  simp only [Nat.factorial]
  push_cast
  field_simp
  ring
end BHB.MTP
namespace BHB.MTP
open BHB.MT
theorem _root_.Taper78.BHB.MTP.leadPoly_approx {θ : ℝ} (hθ : 0 < θ) (c : ℝ) : ∃ K : ℝ, 0 ≤ K ∧ ∀ L : ℝ, 1 ≤ L →
    |Taper78.BHB.MTP.leadPoly (L - c) (θ * L) - -(Taper78.BHB.cP θ) / 2 * L ^ 3| ≤ K * L ^ 2 := by
  set a2 : ℝ := -(4 * c * 3007 / (20000 * θ)) - 3 * c / 12 + 21958 * θ * c / 150000 + 3969 * θ ^ 2 * c / 20000
    with ha2
  set a1 : ℝ := 6 * c ^ 2 * 3007 / (20000 * θ) + 3 * c ^ 2 / 12 - 10979 * θ * c ^ 2 / 150000 with ha1
  set a0 : ℝ := -(4 * c ^ 3 * 3007 / (20000 * θ)) - c ^ 3 / 12 with ha0
  set am : ℝ := c ^ 4 * 3007 / (20000 * θ) with ham
  refine ⟨|a2| + |a1| + |a0| + |am|, by positivity, fun L hL => ?_⟩
  have hL0 : 0 < L := by linarith
  have e : Taper78.BHB.MTP.leadPoly (L - c) (θ * L) - -(Taper78.BHB.cP θ) / 2 * L ^ 3 = a2 * L ^ 2 + a1 * L + a0 + am / L := by
    rw [← Taper78.BHB.MTP.leadPoly_diag hθ.ne' hL0.ne']
    unfold Taper78.BHB.MTP.leadPoly
    rw [ha2, ha1, ha0, ham]
    field_simp
    ring
  rw [e]
  have hL2 : L ≤ L ^ 2 := by nlinarith
  have h1L2 : (1 : ℝ) ≤ L ^ 2 := by nlinarith
  have hinv : 1 / L ≤ L ^ 2 := by
    rw [div_le_iff₀ hL0]
    nlinarith
  have b2 : |a2 * L ^ 2| = |a2| * L ^ 2 := by
    rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ L ^ 2)]
  have b1 : |a1 * L| ≤ |a1| * L ^ 2 := by
    rw [abs_mul, abs_of_pos hL0]
    exact mul_le_mul_of_nonneg_left hL2 (abs_nonneg _)
  have b0 : |a0| ≤ |a0| * L ^ 2 := by
    have := mul_le_mul_of_nonneg_left h1L2 (abs_nonneg a0)
    linarith
  have bm : |am / L| ≤ |am| * L ^ 2 := by
    rw [abs_div, abs_of_pos hL0, div_eq_mul_one_div]
    exact mul_le_mul_of_nonneg_left hinv (abs_nonneg _)
  calc |a2 * L ^ 2 + a1 * L + a0 + am / L|
      ≤ |a2 * L ^ 2| + |a1 * L| + |a0| + |am / L| := by
        refine (abs_add_le _ _).trans ?_
        gcongr
        refine (abs_add_le _ _).trans ?_
        gcongr
        exact abs_add_le _ _
    _ ≤ |a2| * L ^ 2 + |a1| * L ^ 2 + |a0| * L ^ 2 + |am| * L ^ 2 := by
        rw [b2]
        linarith
    _ = (|a2| + |a1| + |a0| + |am|) * L ^ 2 := by ring
end BHB.MTP
end
end Src_Taper78Residue
section Src_Taper78PrimeDefs
noncomputable section
open MeasureTheory Complex
open scoped BigOperators ArithmeticFunction ArithmeticFunction.Moebius Nat Real
set_option Elab.async false
namespace BHB.MTP
open BHB.MT
def _root_.Taper78.BHB.MTP.MainPsh (h : ℝ → ℝ) (θ T : ℝ) (α ν β w : ℂ) : ℂ :=
  -2 * ∑ k₁ ∈ Krange θ T, ∑ k₂ ∈ Krange θ T, ((Taper78.BHB.bcoef θ T k₁ * Taper78.BHB.bcoef θ T k₂ / k₂ : ℝ) : ℂ) *
    (((k₂ : ℂ) / (k₁ : ℂ)) ^ w *
      ∑' M : ℕ, ash α ν β M *
        ((rmean k₂ (M * k₁) * Hsym h (2 * π * ((M : ℝ) * k₁ / k₂) / T) : ℝ) : ℂ))
end BHB.MTP
namespace BHB.MTP
open BHB.MT
def _root_.Taper78.BHB.MTP.Pm (y : ℝ) (k : ℕ) : ℝ := Taper78.BHB.Ppoly (Real.log (y / k) / Real.log y)
end BHB.MTP
namespace BHB.MTP
open BHB.MT
def _root_.Taper78.BHB.MTP.SS (y : ℝ) (ε α ν β w : ℂ) : ℂ :=
  ∑ k₁ ∈ Finset.Icc 1 ⌊y⌋₊, ∑ k₂ ∈ Finset.Icc 1 ⌊y⌋₊,
    (((μ k₁ : ℝ) * Taper78.BHB.MTP.Pm y k₁ * ((μ k₂ : ℝ) * Taper78.BHB.MTP.Pm y k₂) : ℝ) : ℂ) *
      ((k₁ : ℂ) ^ (-1 - (ε + w)) * (k₂ : ℂ) ^ (ε + w) * Thq α ν β (k₂ / Nat.gcd k₁ k₂) (1 + ε))
end BHB.MTP
namespace BHB.MTP
open BHB.MT
def _root_.Taper78.BHB.MTP.AAn (y : ℝ) (lam : ℂ) (n : ℕ) : ℂ :=
  ∑ a ∈ (Finset.Icc 1 ⌊y / n⌋₊).filter (fun a => Nat.Coprime a n),
    (μ a : ℂ) * (a : ℂ) ^ (-1 - lam) * (Taper78.BHB.MTP.Pm y (n * a) : ℂ)
end BHB.MTP
namespace BHB.MTP
open BHB.MT
def _root_.Taper78.BHB.MTP.QQn (y : ℝ) (ε α ν β w : ℂ) (n : ℕ) : ℂ :=
  ∑ q ∈ (Finset.Icc 1 ⌊y / n⌋₊).filter (fun q => Nat.Coprime q n),
    (μ q : ℂ) * (∏ p ∈ q.primeFactors, taup ε α ν β w p) / (q : ℂ) * (Taper78.BHB.MTP.Pm y (n * q) : ℂ)
end BHB.MTP
namespace BHB.MTP
open BHB.MT
def _root_.Taper78.BHB.MTP.AAm (ly : ℝ) (lam : ℂ) (V : ℝ) : ℂ := (Taper78.BHB.MT.dPpoly (V / ly) / ly : ℝ) + lam * (Taper78.BHB.Ppoly (V / ly) : ℝ)
end BHB.MTP
namespace BHB.MTP
open BHB.MT
def _root_.Taper78.BHB.MTP.QQm (ly : ℝ) (ε α ν β w : ℂ) (V : ℝ) : ℂ :=
  (1 / ly : ℝ) * ((Taper78.BHB.MT.dPpoly (V / ly) : ℝ)
    + ∫ v in (0 : ℝ)..V, (Taper78.BHB.MT.dPpoly ((V - v) / ly) : ℝ) * Dker ε α ν β w v)
end BHB.MTP
namespace BHB.MTP
open BHB.MT
def _root_.Taper78.BHB.MTP.SSlead (ly : ℝ) (ε α ν β w : ℂ) : ℂ :=
  ∫ V in (0 : ℝ)..ly, Taper78.BHB.MTP.AAm ly (ε + w) V * Taper78.BHB.MTP.QQm ly ε α ν β w V
end BHB.MTP
namespace BHB.MTP
open BHB.MT
def _root_.Taper78.BHB.MTP.JJ (h : ℝ → ℝ) (θ T : ℝ) (α ν β w : ℂ) : ℂ :=
  (2 * π * I)⁻¹ * sqInt (4 * rhoT T) (fun ε =>
    Ht h (1 + ε) * ((T / (2 * π) : ℝ) : ℂ) ^ ε * Zsh α ν β (1 + ε) * Taper78.BHB.MTP.SS (ymol θ T) ε α ν β w)
end BHB.MTP
namespace BHB.MTP
open BHB.MT
def _root_.Taper78.BHB.MTP.JJlead (κ θ T : ℝ) (α ν β w : ℂ) : ℂ :=
  (κ : ℂ) * ((2 * π * I)⁻¹ * sqInt (4 * rhoT T) (fun ε =>
    exp (ε * (L0 T : ℝ)) * (Zl ε α ν β * Taper78.BHB.MTP.SSlead (Real.log (ymol θ T)) ε α ν β w)))
end BHB.MTP
end
end Src_Taper78PrimeDefs
section Src_Taper78PrimeMobius
noncomputable section
open MeasureTheory Complex
open scoped BigOperators ArithmeticFunction ArithmeticFunction.Moebius Nat Real
set_option Elab.async false
namespace BHB.MTP
open AQ
open BHB.MT
def _root_.Taper78.BHB.MTP.GA (ly : ℝ) (lam : ℂ) (V v : ℝ) : ℂ := exp (-lam * v) * ((Taper78.BHB.Ppoly ((V - v) / ly) : ℝ) : ℂ)
end BHB.MTP
namespace BHB.MTP.AQ
open BHB.MT
theorem _root_.Taper78.BHB.MTP.AQ.hasDerivAt_PolyC (ly V v : ℝ) :
    HasDerivAt (fun v : ℝ => ((Taper78.BHB.Ppoly ((V - v) / ly) : ℝ) : ℂ))
      ((-(Taper78.BHB.MT.dPpoly ((V - v) / ly) / ly) : ℝ) : ℂ) v := by
  have h1 : HasDerivAt (fun v : ℝ => (V - v) / ly) (-1 / ly) v := by
    have := ((hasDerivAt_id' v).const_sub V).div_const ly
    simpa using this
  have h2 := (Taper78.BHB.MT.hasDerivAt_Ppoly ((V - v) / ly)).comp v h1
  have h3 := h2.ofReal_comp
  refine h3.congr_deriv ?_
  push_cast
  ring
end BHB.MTP.AQ
namespace BHB.MTP.AQ
open BHB.MT
theorem _root_.Taper78.BHB.MTP.AQ.hasDerivAt_dPolyC (ly V v : ℝ) :
    HasDerivAt (fun v : ℝ => ((-(Taper78.BHB.MT.dPpoly ((V - v) / ly) / ly) : ℝ) : ℂ))
      ((-(1.56 / ly ^ 2) : ℝ) : ℂ) v := by
  have h1 : HasDerivAt (fun v : ℝ => (V - v) / ly) (-1 / ly) v := by
    have := ((hasDerivAt_id' v).const_sub V).div_const ly
    simpa using this
  have h2 := (Taper78.BHB.MT.hasDerivAt_dPpoly ((V - v) / ly)).comp v h1
  have h3 := ((h2.div_const ly).neg).ofReal_comp
  refine h3.congr_deriv ?_
  push_cast
  ring
end BHB.MTP.AQ
namespace BHB.MTP.AQ
open BHB.MT
def _root_.Taper78.BHB.MTP.AQ.GA1 (ly : ℝ) (lam : ℂ) (V v : ℝ) : ℂ :=
  -lam * exp (-lam * (v : ℂ)) * ((Taper78.BHB.Ppoly ((V - v) / ly) : ℝ) : ℂ)
    + exp (-lam * (v : ℂ)) * ((-(Taper78.BHB.MT.dPpoly ((V - v) / ly) / ly) : ℝ) : ℂ)
end BHB.MTP.AQ
namespace BHB.MTP.AQ
open BHB.MT
def _root_.Taper78.BHB.MTP.AQ.GA2 (ly : ℝ) (lam : ℂ) (V v : ℝ) : ℂ :=
  exp (-lam * (v : ℂ)) * (lam ^ 2 * ((Taper78.BHB.Ppoly ((V - v) / ly) : ℝ) : ℂ)
    + 2 * lam * ((Taper78.BHB.MT.dPpoly ((V - v) / ly) / ly : ℝ) : ℂ) - ((1.56 / ly ^ 2 : ℝ) : ℂ))
end BHB.MTP.AQ
namespace BHB.MTP.AQ
open BHB.MT
theorem _root_.Taper78.BHB.MTP.AQ.hasDerivAt_GA (ly : ℝ) (lam : ℂ) (V v : ℝ) :
    HasDerivAt (Taper78.BHB.MTP.GA ly lam V) (Taper78.BHB.MTP.AQ.GA1 ly lam V v) v := by
  have h := (hasDerivAt_expNeg lam v).mul (Taper78.BHB.MTP.AQ.hasDerivAt_PolyC ly V v)
  exact h
end BHB.MTP.AQ
namespace BHB.MTP.AQ
open BHB.MT
theorem _root_.Taper78.BHB.MTP.AQ.hasDerivAt_GA1 (ly : ℝ) (lam : ℂ) (V v : ℝ) :
    HasDerivAt (Taper78.BHB.MTP.AQ.GA1 ly lam V) (Taper78.BHB.MTP.AQ.GA2 ly lam V v) v := by
  have h1 := ((hasDerivAt_expNeg lam v).const_mul (-lam)).mul (Taper78.BHB.MTP.AQ.hasDerivAt_PolyC ly V v)
  have h2 := (hasDerivAt_expNeg lam v).mul (Taper78.BHB.MTP.AQ.hasDerivAt_dPolyC ly V v)
  have h := h1.add h2
  have e : Taper78.BHB.MTP.AQ.GA1 ly lam V = (fun v : ℝ => -lam * exp (-lam * (v : ℂ)) * ((Taper78.BHB.Ppoly ((V - v) / ly) : ℝ) : ℂ)
    + exp (-lam * (v : ℂ)) * ((-(Taper78.BHB.MT.dPpoly ((V - v) / ly) / ly) : ℝ) : ℂ)) := rfl
  rw [e]
  refine h.congr_deriv ?_
  unfold Taper78.BHB.MTP.AQ.GA2
  push_cast
  ring
end BHB.MTP.AQ
namespace BHB.MTP.AQ
open BHB.MT
theorem _root_.Taper78.BHB.MTP.AQ.deriv_GA (ly : ℝ) (lam : ℂ) (V : ℝ) : deriv (Taper78.BHB.MTP.GA ly lam V) = Taper78.BHB.MTP.AQ.GA1 ly lam V :=
  funext fun v => (Taper78.BHB.MTP.AQ.hasDerivAt_GA ly lam V v).deriv
end BHB.MTP.AQ
namespace BHB.MTP.AQ
open BHB.MT
theorem _root_.Taper78.BHB.MTP.AQ.deriv_GA1 (ly : ℝ) (lam : ℂ) (V : ℝ) : deriv (Taper78.BHB.MTP.AQ.GA1 ly lam V) = Taper78.BHB.MTP.AQ.GA2 ly lam V :=
  funext fun v => (Taper78.BHB.MTP.AQ.hasDerivAt_GA1 ly lam V v).deriv
end BHB.MTP.AQ
namespace BHB.MTP.AQ
open BHB.MT
theorem _root_.Taper78.BHB.MTP.AQ.contDiff_GA (ly : ℝ) (lam : ℂ) (V : ℝ) : ContDiff ℝ 2 (Taper78.BHB.MTP.GA ly lam V) := by
  have h1 : ContDiff ℝ 2 (fun v : ℝ => (v : ℂ)) := Complex.ofRealCLM.contDiff
  have h2 : ContDiff ℝ 2 (fun v : ℝ => exp (-lam * (v : ℂ))) :=
    Complex.contDiff_exp.comp (contDiff_const.mul h1)
  have h3 : ContDiff ℝ 2 (fun v : ℝ => ((Taper78.BHB.Ppoly ((V - v) / ly) : ℝ) : ℂ)) :=
    h1.comp (Taper78.BHB.MT.contDiff_Ppoly.comp ((contDiff_const.sub contDiff_id).div_const ly))
  exact h2.mul h3
end BHB.MTP.AQ
namespace BHB.MTP
open AQ
open BHB.MT
theorem _root_.Taper78.BHB.MTP.AAn_eq {y : ℝ} (hy : 1 < y) (lam : ℂ) {n : ℕ} (hn : 1 ≤ n) (hny : (n : ℝ) ≤ y) :
    Taper78.BHB.MTP.AAn y lam n
      = ∑ a ∈ (Finset.Icc 1 ⌊y / n⌋₊).filter (fun a => Nat.Coprime a n),
          (((μ a : ℝ) / a : ℝ) : ℂ) * Taper78.BHB.MTP.GA (Real.log y) lam (Real.log (y / n)) (Real.log a) := by
  have _ := hny
  unfold Taper78.BHB.MTP.AAn
  refine Finset.sum_congr rfl fun a ha => ?_
  have ha1 : 1 ≤ a := (Finset.mem_Icc.mp (Finset.mem_filter.mp ha).1).1
  have ha0 : (0 : ℝ) < a := by exact_mod_cast ha1
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hy0 : 0 < y := by linarith
  have haC : (a : ℂ) ≠ 0 := by exact_mod_cast ha0.ne'
  have e1 : (a : ℂ) ^ (-1 - lam) = (a : ℂ)⁻¹ * exp (-lam * ((Real.log a : ℝ) : ℂ)) := by
    rw [show (-1 - lam : ℂ) = -1 + -lam by ring, Complex.cpow_add _ _ haC, Complex.cpow_neg_one,
      Complex.cpow_def_of_ne_zero haC, Complex.natCast_log]
    congr 2
    ring
  have e2 : Taper78.BHB.MTP.Pm y (n * a) = Taper78.BHB.Ppoly ((Real.log (y / n) - Real.log a) / Real.log y) := by
    unfold Taper78.BHB.MTP.Pm
    congr 2
    rw [Nat.cast_mul, ← div_div, Real.log_div (div_pos hy0 hn0).ne' ha0.ne']
  unfold Taper78.BHB.MTP.GA
  rw [e1, e2]
  push_cast
  ring
end BHB.MTP
namespace BHB.MTP
open AQ
open BHB.MT
theorem _root_.Taper78.BHB.MTP.GA_facts {ly : ℝ} (hly : 0 < ly) {lam : ℂ} (hlam : ‖lam‖ * ly ≤ 1 / 10) {V : ℝ}
    (hV : V ∈ Set.Icc 0 ly) :
    ContDiff ℝ 2 (Taper78.BHB.MTP.GA ly lam V) ∧ Taper78.BHB.MTP.GA ly lam V V = 0 ∧ -(deriv (Taper78.BHB.MTP.GA ly lam V) 0) = Taper78.BHB.MTP.AAm ly lam V ∧
    ‖deriv (Taper78.BHB.MTP.GA ly lam V) 0‖ ≤ 3 / ly ∧
    ∀ v ∈ Set.Icc 0 V, ‖deriv (deriv (Taper78.BHB.MTP.GA ly lam V)) v‖ ≤ 3 / ly ^ 2 := by
  have hlamn : ‖lam‖ ≤ (1 / 10) / ly := by
    rw [le_div_iff₀ hly]
    exact hlam
  have hx : ∀ v ∈ Set.Icc 0 V, 0 ≤ (V - v) / ly ∧ (V - v) / ly ≤ 1 := by
    intro v hv
    refine ⟨div_nonneg (by linarith [hv.2]) hly.le, ?_⟩
    rw [div_le_one hly]
    linarith [hv.1, hV.2]
  have e0 : Taper78.BHB.MTP.AQ.GA1 ly lam V 0 = -(Taper78.BHB.MTP.AAm ly lam V) := by
    unfold Taper78.BHB.MTP.AQ.GA1 Taper78.BHB.MTP.AAm
    simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero, sub_zero]
    push_cast
    ring
  refine ⟨Taper78.BHB.MTP.AQ.contDiff_GA ly lam V, ?_, ?_, ?_, ?_⟩
  · unfold Taper78.BHB.MTP.GA
    rw [sub_self, zero_div, Taper78.BHB.MT.Ppoly_zero]
    simp
  · rw [Taper78.BHB.MTP.AQ.deriv_GA, e0, neg_neg]
  · rw [Taper78.BHB.MTP.AQ.deriv_GA, e0, norm_neg]
    obtain ⟨hx0, hx1⟩ := hx 0 ⟨le_rfl, hV.1⟩
    rw [sub_zero] at hx0 hx1
    obtain ⟨hP0, hP1⟩ := Taper78.BHB.MT.Ppoly_mem hx0 hx1
    obtain ⟨hd0, hd1⟩ := Taper78.BHB.MT.dPpoly_mem hx0 hx1
    unfold Taper78.BHB.MTP.AAm
    have h1 : ‖((Taper78.BHB.MT.dPpoly (V / ly) / ly : ℝ) : ℂ)‖ ≤ (2) / ly := by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (div_nonneg hd0 hly.le)]
      exact div_le_div_of_nonneg_right hd1 hly.le
    have h2 : ‖lam * ((Taper78.BHB.Ppoly (V / ly) : ℝ) : ℂ)‖ ≤ (1 / 10) / ly := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hP0]
      calc ‖lam‖ * Taper78.BHB.Ppoly (V / ly) ≤ ‖lam‖ * 1 := mul_le_mul_of_nonneg_left hP1 (norm_nonneg _)
        _ ≤ (1 / 10) / ly := by rw [mul_one]; exact hlamn
    refine (norm_add_le _ _).trans ?_
    have : (2) / ly + (1 / 10) / ly ≤ 3 / ly := by
      rw [← add_div]
      exact div_le_div_of_nonneg_right (by norm_num) hly.le
    linarith
  · intro v hv
    rw [Taper78.BHB.MTP.AQ.deriv_GA, Taper78.BHB.MTP.AQ.deriv_GA1]
    obtain ⟨hx0, hx1⟩ := hx v hv
    obtain ⟨hP0, hP1⟩ := Taper78.BHB.MT.Ppoly_mem hx0 hx1
    obtain ⟨hd0, hd1⟩ := Taper78.BHB.MT.dPpoly_mem hx0 hx1
    unfold Taper78.BHB.MTP.AQ.GA2
    have hE := norm_expNeg_le hlam hv.1 (hv.2.trans hV.2)
    have hly2 : 0 < ly ^ 2 := by positivity
    have h1 : ‖lam ^ 2 * ((Taper78.BHB.Ppoly ((V - v) / ly) : ℝ) : ℂ)‖ ≤ (1 / 100) / ly ^ 2 := by
      rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hP0]
      have : ‖lam‖ ^ 2 ≤ ((1 / 10) / ly) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hlamn 2
      calc ‖lam‖ ^ 2 * Taper78.BHB.Ppoly ((V - v) / ly) ≤ ((1 / 10) / ly) ^ 2 * 1 :=
            mul_le_mul this hP1 hP0 (by positivity)
        _ = (1 / 100) / ly ^ 2 := by rw [mul_one, div_pow]; norm_num
    have h2 : ‖2 * lam * ((Taper78.BHB.MT.dPpoly ((V - v) / ly) / ly : ℝ) : ℂ)‖ ≤ (4 / 10) / ly ^ 2 := by
      rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (div_nonneg hd0 hly.le)]
      have h3 : Taper78.BHB.MT.dPpoly ((V - v) / ly) / ly ≤ (2) / ly :=
        div_le_div_of_nonneg_right hd1 hly.le
      have h4 : ‖(2 : ℂ)‖ * ‖lam‖ ≤ 2 * ((1 / 10) / ly) := by
        rw [Complex.norm_ofNat]
        linarith
      calc ‖(2 : ℂ)‖ * ‖lam‖ * (Taper78.BHB.MT.dPpoly ((V - v) / ly) / ly)
          ≤ 2 * ((1 / 10) / ly) * ((2) / ly) :=
            mul_le_mul h4 h3 (div_nonneg hd0 hly.le) (by positivity)
        _ = (4 / 10) / ly ^ 2 := by ring
    have h3 : ‖((1.56 / ly ^ 2 : ℝ) : ℂ)‖ = 1.56 / ly ^ 2 := by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
    have h4 : ‖lam ^ 2 * ((Taper78.BHB.Ppoly ((V - v) / ly) : ℝ) : ℂ)
        + 2 * lam * ((Taper78.BHB.MT.dPpoly ((V - v) / ly) / ly : ℝ) : ℂ) - ((1.56 / ly ^ 2 : ℝ) : ℂ)‖
        ≤ (197 / 100) / ly ^ 2 := by
      refine (norm_sub_le _ _).trans ?_
      refine (add_le_add (norm_add_le _ _) le_rfl).trans ?_
      rw [h3]
      have : (1 / 100) / ly ^ 2 + (4 / 10) / ly ^ 2 + 1.56 / ly ^ 2 = (197 / 100) / ly ^ 2 := by
        ring
      linarith
    rw [norm_mul]
    calc ‖exp (-lam * (v : ℂ))‖ * ‖lam ^ 2 * ((Taper78.BHB.Ppoly ((V - v) / ly) : ℝ) : ℂ)
        + 2 * lam * ((Taper78.BHB.MT.dPpoly ((V - v) / ly) / ly : ℝ) : ℂ) - ((1.56 / ly ^ 2 : ℝ) : ℂ)‖
        ≤ (10 / 9) * ((197 / 100) / ly ^ 2) :=
          mul_le_mul hE h4 (norm_nonneg _) (by norm_num)
      _ ≤ 3 / ly ^ 2 := by
          rw [← mul_div_assoc]
          exact div_le_div_of_nonneg_right (by norm_num) hly2.le
end BHB.MTP
namespace BHB.MTP
open AQ
open BHB.MT
theorem _root_.Taper78.BHB.MTP.AAn_asymp {C₀ : ℝ} (hM : MobiusHyp C₀) : ∃ C : ℝ, 0 ≤ C ∧ ∀ y : ℝ, 2 ≤ y →
    ∀ lam : ℂ, ‖lam‖ * Real.log y ≤ 1 / 10 → ∀ n : ℕ, 1 ≤ n → (n : ℝ) ≤ y →
    ‖Taper78.BHB.MTP.AAn y lam n - (((n : ℝ) / φ n : ℝ) : ℂ) * Taper78.BHB.MTP.AAm (Real.log y) lam (Real.log (y / n))‖
      ≤ C * mobiusF (1 / 32) n
          * (((n : ℝ) / y) ^ (1 / 32 : ℝ) / Real.log y + 1 / Real.log y ^ 2) := by
  obtain ⟨A, hA0, hA⟩ := mobius_moment_cplx hM
  refine ⟨3 * A, by positivity, ?_⟩
  intro y hy lam hlam n hn hny
  have hy0 : 0 < y := by linarith
  have hly : 0 < Real.log y := Real.log_pos (by linarith)
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hz : 1 ≤ y / n := (one_le_div hn0).mpr hny
  have hV : Real.log (y / n) ∈ Set.Icc 0 (Real.log y) :=
    ⟨Real.log_nonneg hz, Real.log_le_log (by positivity)
      (div_le_self hy0.le (by exact_mod_cast hn))⟩
  obtain ⟨hG, hGV, hG0, hG0n, hG2⟩ := Taper78.BHB.MTP.GA_facts hly hlam hV
  have key := hA n hn (y / n) hz (Taper78.BHB.MTP.GA (Real.log y) lam (Real.log (y / n))) hG
    (3 / Real.log y ^ 2) hG2
  rw [← Taper78.BHB.MTP.AAn_eq (by linarith) lam hn hny, hGV, zero_mul, add_zero, hG0] at key
  have hF : 0 < mobiusF (1 / 32) n := mobiusF_pos (by norm_num) n
  have hzr : (y / n) ^ (-(1 / 32) : ℝ) = ((n : ℝ) / y) ^ (1 / 32 : ℝ) := by
    rw [Real.rpow_neg (by positivity), ← Real.inv_rpow (by positivity), inv_div]
  rw [hzr, mul_comm (Taper78.BHB.MTP.AAm _ _ _)] at key
  refine key.trans ?_
  have hr : 0 ≤ ((n : ℝ) / y) ^ (1 / 32 : ℝ) := Real.rpow_nonneg (by positivity) _
  have h1 : ‖deriv (Taper78.BHB.MTP.GA (Real.log y) lam (Real.log (y / n))) 0‖ * ((n : ℝ) / y) ^ (1 / 32 : ℝ)
      ≤ 3 / Real.log y * ((n : ℝ) / y) ^ (1 / 32 : ℝ) := mul_le_mul_of_nonneg_right hG0n hr
  calc A * mobiusF (1 / 32) n
        * (‖deriv (Taper78.BHB.MTP.GA (Real.log y) lam (Real.log (y / n))) 0‖ * ((n : ℝ) / y) ^ (1 / 32 : ℝ)
          + 3 / Real.log y ^ 2)
      ≤ A * mobiusF (1 / 32) n
        * (3 / Real.log y * ((n : ℝ) / y) ^ (1 / 32 : ℝ) + 3 / Real.log y ^ 2) :=
        mul_le_mul_of_nonneg_left (by linarith) (mul_nonneg hA0 hF.le)
    _ = 3 * A * mobiusF (1 / 32) n
          * (((n : ℝ) / y) ^ (1 / 32 : ℝ) / Real.log y + 1 / Real.log y ^ 2) := by ring
end BHB.MTP
namespace BHB.MTP
open AQ
open BHB.MT
theorem _root_.Taper78.BHB.MTP.QQn_eq_sum_LL {y : ℝ} (hy : 1 < y) (ε α ν β w : ℂ) {n : ℕ} (hn : 1 ≤ n) :
    Taper78.BHB.MTP.QQn y ε α ν β w n
      = ∑ q₁ ∈ (Finset.Icc 1 ⌊y / n⌋₊).filter (fun q => Squarefree q ∧ Nat.Coprime q n),
          (∏ p ∈ q₁.primeFactors, (1 - taup ε α ν β w p)) / (q₁ : ℂ)
            * ((LLsum Taper78.BHB.Ppoly y ((n : ℝ) * q₁) (n * q₁) 0 : ℝ) : ℂ) := by
  classical
  have _ := hy
  have _ := hn
  set N := ⌊y / n⌋₊ with hN
  obtain ⟨Fq, hFq⟩ : ∃ Fq : ℕ → ℕ → ℂ, ∀ q₁ l, Fq q₁ l =
      if Squarefree q₁ ∧ Nat.Coprime q₁ n ∧ Nat.Coprime l (n * q₁) then
        (∏ p ∈ q₁.primeFactors, (1 - taup ε α ν β w p)) / (q₁ : ℂ)
          * ((μ l : ℂ) / (l : ℂ) * (Taper78.BHB.MTP.Pm y (n * q₁ * l) : ℂ)) else 0 :=
    ⟨_, fun _ _ => rfl⟩
  have hR : ∑ q₁ ∈ (Finset.Icc 1 N).filter (fun q => Squarefree q ∧ Nat.Coprime q n),
          (∏ p ∈ q₁.primeFactors, (1 - taup ε α ν β w p)) / (q₁ : ℂ)
            * ((LLsum Taper78.BHB.Ppoly y ((n : ℝ) * q₁) (n * q₁) 0 : ℝ) : ℂ)
      = ∑ q₁ ∈ Finset.Icc 1 N, ∑ l ∈ Finset.Icc 1 (N / q₁), Fq q₁ l := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun q₁ _ => ?_
    have hfl : ⌊y / ((n : ℝ) * q₁)⌋₊ = N / q₁ := by
      rw [← div_div, Nat.floor_div_natCast]
    split_ifs with hc
    · unfold LLsum
      rw [hfl, Complex.ofReal_sum, Finset.mul_sum, Finset.sum_filter]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [hFq]
      by_cases hcl : Nat.Coprime l (n * q₁)
      · rw [if_pos hcl, if_pos ⟨hc.1, hc.2, hcl⟩]
        unfold Taper78.BHB.MTP.Pm
        simp only [pow_zero, mul_one]
        push_cast
        ring
      · rw [if_neg hcl, if_neg (fun h => hcl h.2.2)]
    · refine (Finset.sum_eq_zero fun l _ => ?_).symm
      rw [hFq, if_neg (fun h => hc ⟨h.1, h.2.1⟩)]
  have hL : Taper78.BHB.MTP.QQn y ε α ν β w n = ∑ k ∈ Finset.Icc 1 N, ∑ d ∈ k.divisors, Fq d (k / d) := by
    unfold Taper78.BHB.MTP.QQn
    rw [← hN, Finset.sum_filter]
    refine Finset.sum_congr rfl fun k _ => ?_
    by_cases hc : Nat.Coprime k n
    · rw [if_pos hc]
      by_cases hs : Squarefree k
      · rw [moebius_mul_prod_tau (taup ε α ν β w) hs, Finset.sum_div, Finset.sum_mul]
        refine Finset.sum_congr rfl fun d hd => ?_
        have hdk : d ∣ k := Nat.dvd_of_mem_divisors hd
        have hk0 : k ≠ 0 := (Nat.mem_divisors.mp hd).2
        have hdk' : d * (k / d) = k := Nat.mul_div_cancel' hdk
        have hsq' : Squarefree (d * (k / d)) := by rw [hdk']; exact hs
        obtain ⟨hcop, hsd, -⟩ := Nat.squarefree_mul_iff.mp hsq'
        have hdn : Nat.Coprime d n := Nat.Coprime.coprime_dvd_left hdk hc
        have hen : Nat.Coprime (k / d) n :=
          Nat.Coprime.coprime_dvd_left (Nat.div_dvd_of_dvd hdk) hc
        rw [hFq, if_pos ⟨hsd, hdn, Nat.Coprime.mul_right hen hcop.symm⟩]
        have hnk : n * d * (k / d) = n * k := by rw [mul_assoc, hdk']
        rw [hnk]
        have hkC : (k : ℂ) = (d : ℂ) * ((k / d : ℕ) : ℂ) := by rw [← Nat.cast_mul, hdk']
        have hd0 : (d : ℂ) ≠ 0 := by
          have : d ≠ 0 := fun h => hk0 (by rw [h] at hdk; exact Nat.eq_zero_of_zero_dvd hdk)
          exact_mod_cast this
        have he0 : ((k / d : ℕ) : ℂ) ≠ 0 := by
          have : k / d ≠ 0 := fun h => hk0 (by rw [← hdk', h, mul_zero])
          exact_mod_cast this
        rw [hkC]
        field_simp
      · rw [ArithmeticFunction.moebius_eq_zero_of_not_squarefree hs, Int.cast_zero, zero_mul,
          zero_div, zero_mul]
        refine (Finset.sum_eq_zero fun d hd => ?_).symm
        rw [hFq]
        split_ifs with hcond
        · have hdk' : d * (k / d) = k := Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors hd)
          have hmu0 : μ (k / d) = 0 := by
            apply ArithmeticFunction.moebius_eq_zero_of_not_squarefree
            intro hse
            apply hs
            rw [← hdk']
            exact Nat.squarefree_mul_iff.mpr
              ⟨(Nat.Coprime.coprime_mul_left_right hcond.2.2).symm, hcond.1, hse⟩
          rw [hmu0, Int.cast_zero, zero_div, zero_mul, mul_zero]
        · rfl
    · rw [if_neg hc]
      refine (Finset.sum_eq_zero fun d hd => ?_).symm
      rw [hFq, if_neg]
      intro hcond
      apply hc
      have hdk' : d * (k / d) = k := Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors hd)
      rw [← hdk']
      exact Nat.Coprime.mul_left hcond.2.1 (Nat.Coprime.coprime_mul_right_right hcond.2.2)
  rw [hL, hR]
  exact AQ.sum_Icc_sum_divisors N Fq
end BHB.MTP
namespace BHB.MTP
open AQ
open BHB.MT
theorem _root_.Taper78.BHB.MTP.QQn_main_eq {y : ℝ} (hy : 1 < y) (ε α ν β w : ℂ) {n : ℕ} (hn : 1 ≤ n) :
    ∑ q₁ ∈ (Finset.Icc 1 ⌊y / n⌋₊).filter (fun q => Squarefree q ∧ Nat.Coprime q n),
        (∏ p ∈ q₁.primeFactors, (1 - taup ε α ν β w p)) / (q₁ : ℂ)
          * ((((n * q₁ : ℕ) : ℝ) / φ (n * q₁)
              * Taper78.BHB.MT.dPpoly (Real.log (y / ((n : ℝ) * q₁)) / Real.log y) / Real.log y : ℝ) : ℂ)
      = (((n : ℝ) / φ n : ℝ) : ℂ) * ((1 / Real.log y : ℝ) : ℂ)
          * ∑ q₁ ∈ (Finset.Icc 1 ⌊y / n⌋₊).filter (fun q => Squarefree q ∧ Nat.Coprime q n),
              (∏ p ∈ q₁.primeFactors, (1 - taup ε α ν β w p) / ((p : ℂ) - 1))
                * ((Taper78.BHB.MT.dPpoly ((Real.log (y / n) - Real.log q₁) / Real.log y) : ℝ) : ℂ) := by
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun q₁ hq₁ => ?_
  rw [Finset.mem_filter, Finset.mem_Icc] at hq₁
  obtain ⟨⟨hq1, -⟩, hsq, hcop⟩ := hq₁
  have hy0 : 0 < y := by linarith
  have hly : 0 < Real.log y := Real.log_pos hy
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hq0 : (0 : ℝ) < q₁ := by exact_mod_cast hq1
  have hφn : (0 : ℝ) < φ n := by exact_mod_cast Nat.totient_pos.mpr hn
  have hφq : (0 : ℝ) < φ q₁ := by exact_mod_cast Nat.totient_pos.mpr hq1
  have htot : ((φ (n * q₁) : ℕ) : ℝ) = (φ n : ℝ) * φ q₁ := by
    rw [Nat.totient_mul hcop.symm, Nat.cast_mul]
  have hprod : ∏ p ∈ q₁.primeFactors, ((p : ℂ) - 1) = ((φ q₁ : ℝ) : ℂ) := by
    rw [TA.totient_cast_of_squarefree hsq, Complex.ofReal_prod]
    exact Finset.prod_congr rfl fun p _ => by push_cast; ring
  have hlog : Real.log (y / ((n : ℝ) * q₁)) = Real.log (y / n) - Real.log q₁ := by
    rw [← div_div, Real.log_div (div_pos hy0 hn0).ne' hq0.ne']
  rw [Finset.prod_div_distrib, hprod, hlog, htot]
  have hφnC : ((φ n : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hφn.ne'
  have hφqC : ((φ q₁ : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hφq.ne'
  have hqC : (q₁ : ℂ) ≠ 0 := by exact_mod_cast hq0.ne'
  have hlyC : ((Real.log y : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hly.ne'
  push_cast
  field_simp
end BHB.MTP
namespace BHB.MTP.AQ
open BHB.MT
theorem _root_.Taper78.BHB.MTP.AQ.Ppoly_C2_bound : ∀ x ∈ Set.Icc (0 : ℝ) 1,
    |Taper78.BHB.Ppoly x| + |deriv Taper78.BHB.Ppoly x| + |deriv (deriv Taper78.BHB.Ppoly) x| ≤ 4 := by
  intro x hx
  obtain ⟨hP,_⟩ := Taper78.BHB.MT.Ppoly_mem hx.1 hx.2
  obtain ⟨hd,_⟩ := Taper78.BHB.MT.dPpoly_mem hx.1 hx.2
  rw [Taper78.BHB.MT.deriv_Ppoly,Taper78.BHB.MT.deriv_dPpoly,abs_of_nonneg hP,abs_of_nonneg hd]
  norm_num [Taper78.BHB.Ppoly,LowBand.taper78,Taper78.BHB.MT.dPpoly]
  nlinarith [hx.2, sq_nonneg x]
end BHB.MTP.AQ
namespace BHB.MTP.AQ
open BHB.MT
theorem _root_.Taper78.BHB.MTP.AQ.hasDerivAt_dPolyF (ly V v : ℝ) :
    HasDerivAt (fun v : ℝ => ((Taper78.BHB.MT.dPpoly ((V - v) / ly) : ℝ) : ℂ)) ((1.56 / ly : ℝ) : ℂ) v := by
  have h1 : HasDerivAt (fun v : ℝ => (V - v) / ly) (-1 / ly) v := by
    have := ((hasDerivAt_id' v).const_sub V).div_const ly
    simpa using this
  have h2 := ((Taper78.BHB.MT.hasDerivAt_dPpoly ((V - v) / ly)).comp v h1).ofReal_comp
  refine h2.congr_deriv ?_
  push_cast
  ring
end BHB.MTP.AQ
namespace BHB.MTP.AQ
open BHB.MT
theorem _root_.Taper78.BHB.MTP.AQ.contDiff_dPolyF (ly V : ℝ) :
    ContDiff ℝ 1 (fun v : ℝ => ((Taper78.BHB.MT.dPpoly ((V - v) / ly) : ℝ) : ℂ)) := by
  have h : ContDiff ℝ 1 (fun v : ℝ => (1.78:ℝ)-1.56*((V-v)/ly)) := by fun_prop
  exact Complex.ofRealCLM.contDiff.comp h
end BHB.MTP.AQ
namespace BHB.MTP.AQ
open BHB.MT
theorem _root_.Taper78.BHB.MTP.AQ.err2_le {c l B V : ℝ} {X : ℂ} (hc : 0 ≤ c) (hl : 0 ≤ l) (hB : 0 ≤ B)
    (hVl : V * l ≤ 1) (hX : ‖X‖ ≤ B * (2 + V * (1.56*l))) :
    ‖(c : ℂ) * (l : ℂ) * X‖ ≤ 4 * B * (c * l) := by
  rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
    Real.norm_eq_abs, abs_of_nonneg hc, abs_of_nonneg hl]
  have hcl : 0 ≤ c * l := mul_nonneg hc hl
  calc c * l * ‖X‖ ≤ c * l * (B * (2 + V * (1.56*l))) := mul_le_mul_of_nonneg_left hX hcl
    _ ≤ c * l * (B * (4)) := by
        apply mul_le_mul_of_nonneg_left _ hcl
        apply mul_le_mul_of_nonneg_left _ hB
        nlinarith
    _ = 4 * B * (c * l) := by ring
end BHB.MTP.AQ
namespace BHB.MTP
open AQ
open BHB.MT
theorem _root_.Taper78.BHB.MTP.QQn_asymp {C₀ : ℝ} (hM : MobiusHyp C₀) : ∃ C y₀ : ℝ, 0 ≤ C ∧ ∀ y ≥ y₀, ∀ ρ : ℝ, 0 < ρ →
    ρ * Real.log y ≤ 1 / 100 → ∀ ε α ν β w : ℂ, ‖ε‖ ≤ 6 * ρ → ‖α‖ ≤ ρ → ‖ν‖ ≤ ρ → ‖β‖ ≤ ρ →
    ‖w‖ ≤ ρ → ∀ n : ℕ, 1 ≤ n → (n : ℝ) ≤ y →
    ‖Taper78.BHB.MTP.QQn y ε α ν β w n
        - (((n : ℝ) / φ n : ℝ) : ℂ) * Taper78.BHB.MTP.QQm (Real.log y) ε α ν β w (Real.log (y / n))‖
      ≤ C * (mobiusF (1 / 32) n
            * (((n : ℝ) / y) ^ (1 / 32 : ℝ) / Real.log y + 1 / Real.log y ^ 2)
          + (n : ℝ) / φ n * (1 + varpi n) * ρ / Real.log y) := by
  obtain ⟨A, hA⟩ := LLsum_asymp hM
  obtain ⟨Kd, hKd⟩ := norm_delta_le
  obtain ⟨Cd, hCd0, hCd⟩ := sum_delta_le Kd
  obtain ⟨Cp, hCp0, hCp⟩ := pert_sum
  have hA0 : 0 ≤ |A| := abs_nonneg A
  refine ⟨4 * |A| * (1 + 2 * Cd) + 4 * Cp, 3, by positivity, ?_⟩
  intro y hy ρ hρ hρly ε α ν β w hε hα hν hβ hw n hn hny
  have hy0 : 0 < y := by linarith
  have hy1 : (1 : ℝ) < y := by linarith
  have hy2 : (2 : ℝ) ≤ y := by linarith
  have hly1 : 1 ≤ Real.log y := by
    have h := Real.exp_one_lt_d9
    have h' : Real.exp 1 ≤ y := by linarith
    calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
      _ ≤ Real.log y := Real.log_le_log (Real.exp_pos 1) h'
  have hly : 0 < Real.log y := by linarith
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hz : 1 ≤ y / n := (one_le_div hn0).mpr hny
  have hz0 : 0 < y / n := by linarith
  have hV0 : 0 ≤ Real.log (y / n) := Real.log_nonneg hz
  have hVly : Real.log (y / n) ≤ Real.log y :=
    Real.log_le_log hz0 (div_le_self hy0.le (by exact_mod_cast hn))
  have hN1 : 1 ≤ ⌊y / n⌋₊ := Nat.le_floor (by exact_mod_cast hz)
  have hρl : ρ / Real.log y ≤ 1 / Real.log y ^ 2 := by
    rw [div_le_div_iff₀ hly (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_right hρly hly.le]
  have hFn0 : 0 < mobiusF (1 / 32) n := mobiusF_pos (by norm_num) n
  have hr0 : 0 ≤ ((n : ℝ) / y) ^ (1 / 32 : ℝ) := Real.rpow_nonneg (div_nonneg hn0.le hy0.le) _
  have hrz : ((n : ℝ) / y) ^ (1 / 32 : ℝ) * (y / n) ^ (1 / 32 : ℝ) = 1 := by
    rw [← Real.mul_rpow (div_nonneg hn0.le hy0.le) hz0.le, div_mul_div_comm, mul_comm (n : ℝ) y,
      div_self (by positivity), Real.one_rpow]
  have hly2 : 0 ≤ 1 / Real.log y ^ 2 := div_nonneg zero_le_one (pow_nonneg hly.le 2)
  have hrl : 0 ≤ ((n : ℝ) / y) ^ (1 / 32 : ℝ) / Real.log y := div_nonneg hr0 hly.le
  have hc0 : 0 ≤ (n : ℝ) / φ n := div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  have hl0 : 0 ≤ 1 / Real.log y := div_nonneg zero_le_one hly.le
  have hvar := AQ.varpi_nonneg n
  have hdl : ∀ p : ℕ, p.Prime → Real.log p ≤ Real.log y →
      0 ≤ ‖1 - taup ε α ν β w p‖ ∧ ‖1 - taup ε α ν β w p‖ ≤ Kd * ρ * Real.log p := by
    intro p hp hpl
    exact ⟨norm_nonneg _, hKd ρ p hp hρ ((mul_le_mul_of_nonneg_left hpl hρ.le).trans hρly)
      ε α ν β w hε hα hν hβ hw⟩
  obtain ⟨hT0, hT1⟩ := hCd (Real.log y) ρ (y / n) hly1 hρ hρly hz hVly
    (fun p => ‖1 - taup ε α ν β w p‖) hdl
  have hsub : (Finset.Icc 1 ⌊y / n⌋₊).filter (fun q => Squarefree q ∧ Nat.Coprime q n)
      ⊆ (Finset.Icc 1 ⌊y / n⌋₊).filter Squarefree := by
    intro q hq
    rw [Finset.mem_filter] at hq ⊢
    exact ⟨hq.1, hq.2.1⟩
  have hS0 : ∑ q ∈ (Finset.Icc 1 ⌊y / n⌋₊).filter (fun q => Squarefree q ∧ Nat.Coprime q n),
      (∏ p ∈ q.primeFactors, ‖1 - taup ε α ν β w p‖) * mobiusF (1 / 32) q / (q : ℝ) ≤ Cd := by
    refine (Finset.sum_le_sum_of_subset_of_nonneg hsub fun q _ _ => ?_).trans hT0
    exact div_nonneg (mul_nonneg (Finset.prod_nonneg fun p _ => norm_nonneg _)
      (mobiusF_pos (by norm_num) q).le) (Nat.cast_nonneg q)
  have hS1 : ∑ q ∈ (Finset.Icc 1 ⌊y / n⌋₊).filter (fun q => Squarefree q ∧ Nat.Coprime q n),
      (∏ p ∈ q.primeFactors, ‖1 - taup ε α ν β w p‖) * mobiusF (1 / 32) q
        * (q : ℝ) ^ ((1 / 32 : ℝ) - 1) ≤ 1 + Cd * ρ * (y / n) ^ (1 / 32 : ℝ) := by
    refine (Finset.sum_le_sum_of_subset_of_nonneg hsub fun q _ _ => ?_).trans ?_
    · exact mul_nonneg (mul_nonneg (Finset.prod_nonneg fun p _ => norm_nonneg _)
        (mobiusF_pos (by norm_num) q).le) (Real.rpow_nonneg (Nat.cast_nonneg q) _)
    · rw [AQ.sum_sqfree_Icc_one _ hN1]
      simp only [Nat.primeFactors_one, Finset.prod_empty, mobiusF_one, Nat.cast_one,
        Real.one_rpow, mul_one]
      linarith
  have hterm : ∀ q₁ ∈ (Finset.Icc 1 ⌊y / n⌋₊).filter (fun q => Squarefree q ∧ Nat.Coprime q n),
      ‖(∏ p ∈ q₁.primeFactors, (1 - taup ε α ν β w p)) / (q₁ : ℂ)
            * ((LLsum Taper78.BHB.Ppoly y ((n : ℝ) * q₁) (n * q₁) 0 : ℝ) : ℂ)
          - (∏ p ∈ q₁.primeFactors, (1 - taup ε α ν β w p)) / (q₁ : ℂ)
            * ((((n * q₁ : ℕ) : ℝ) / φ (n * q₁)
              * Taper78.BHB.MT.dPpoly (Real.log (y / ((n : ℝ) * q₁)) / Real.log y) / Real.log y : ℝ) : ℂ)‖
        ≤ 4 * |A| * mobiusF (1 / 32) n
          * (((n : ℝ) / y) ^ (1 / 32 : ℝ) / Real.log y
              * ((∏ p ∈ q₁.primeFactors, ‖1 - taup ε α ν β w p‖) * mobiusF (1 / 32) q₁
                  * (q₁ : ℝ) ^ ((1 / 32 : ℝ) - 1))
            + 1 / Real.log y ^ 2
              * ((∏ p ∈ q₁.primeFactors, ‖1 - taup ε α ν β w p‖) * mobiusF (1 / 32) q₁
                  / (q₁ : ℝ))) := by
    intro q₁ hq₁
    rw [Finset.mem_filter, Finset.mem_Icc] at hq₁
    obtain ⟨⟨hq1, hqN⟩, -, hcop⟩ := hq₁
    have hq1' : (1 : ℝ) ≤ q₁ := by exact_mod_cast hq1
    have hn1' : (1 : ℝ) ≤ n := by exact_mod_cast hn
    have hkk1 : (1 : ℝ) ≤ (n : ℝ) * q₁ := by nlinarith
    have hkky : (n : ℝ) * q₁ ≤ y := by
      have h1 : (q₁ : ℝ) ≤ y / n := (Nat.cast_le.mpr hqN).trans (Nat.floor_le hz0.le)
      rw [le_div_iff₀ hn0] at h1
      linarith
    have hLL := (hA Taper78.BHB.Ppoly 4 Taper78.BHB.MT.contDiff_Ppoly Taper78.BHB.MT.Ppoly_zero Taper78.BHB.MTP.AQ.Ppoly_C2_bound y hy2 ((n : ℝ) * q₁)
      hkk1 hkky (n * q₁) (Nat.mul_pos hn hq1)).1
    rw [Taper78.BHB.MT.deriv_Ppoly] at hLL
    exact AQ.term_le _ _ (norm_prod _ _) hy0 hly hn hq1 hcop hLL
  have hE1 := AQ.err1_sum_le hterm hS1 hS0 hrz hρl (mul_nonneg (by positivity) hFn0.le) hCd0 hrl hly2
  rw [Finset.sum_sub_distrib] at hE1
  have hP := hCp (Real.log y) ρ hly1 hρ hρly ε α ν β w hε hα hν hβ hw n hn (Real.log (y / n))
    ⟨hV0, hVly⟩ (fun v : ℝ => ((Taper78.BHB.MT.dPpoly ((Real.log (y / n) - v) / Real.log y) : ℝ) : ℂ))
    (Taper78.BHB.MTP.AQ.contDiff_dPolyF _ _) (2) (1.56 / Real.log y)
    (by
      intro v hv
      have hx0 : 0 ≤ (Real.log (y / n) - v) / Real.log y := div_nonneg (by linarith [hv.2]) hly.le
      have hx1 : (Real.log (y / n) - v) / Real.log y ≤ 1 := by
        rw [div_le_one hly]
        linarith [hv.1]
      obtain ⟨h0, h1⟩ := Taper78.BHB.MT.dPpoly_mem hx0 hx1
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg h0]
      exact h1)
    (by
      intro v _
      rw [(Taper78.BHB.MTP.AQ.hasDerivAt_dPolyF _ _ v).deriv, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (by positivity)])
  rw [Real.exp_log hz0] at hP
  simp only [sub_zero] at hP
  have hVl : Real.log (y / n) * (1 / Real.log y) ≤ 1 := by
    rw [mul_one_div, div_le_one hly]
    exact hVly
  rw [show (1.56:ℝ)/Real.log y = 1.56*(1/Real.log y) by ring] at hP
  have hE2 := Taper78.BHB.MTP.AQ.err2_le hc0 hl0 (mul_nonneg (mul_nonneg hCp0 hρ.le) (by linarith)) hVl hP
  have hE1' := hE1.trans_eq (show 4 * |A| * mobiusF (1 / 32) n * (1 + 2 * Cd)
      * (((n : ℝ) / y) ^ (1 / 32 : ℝ) / Real.log y + 1 / Real.log y ^ 2)
      = 4 * |A| * (1 + 2 * Cd) * (mobiusF (1 / 32) n
        * (((n : ℝ) / y) ^ (1 / 32 : ℝ) / Real.log y + 1 / Real.log y ^ 2)) by ring)
  have hE2' := hE2.trans_eq (show 4 * (Cp * ρ * (1 + varpi n)) * ((n : ℝ) / φ n * (1 / Real.log y))
      = 4 * Cp * ((n : ℝ) / φ n * (1 + varpi n) * ρ / Real.log y) by ring)
  exact AQ.final_le (Qm := Taper78.BHB.MTP.QQm (Real.log y) ε α ν β w (Real.log (y / n)))
    (Taper78.BHB.MTP.QQn_eq_sum_LL hy1 ε α ν β w hn) (Taper78.BHB.MTP.QQn_main_eq hy1 ε α ν β w hn) rfl
    hE1' hE2' (by positivity) (by positivity) (mul_nonneg hFn0.le (add_nonneg hrl hly2))
    (div_nonneg (mul_nonneg (mul_nonneg hc0 (by linarith)) hρ.le) hly.le)
end BHB.MTP
end
end Src_Taper78PrimeMobius
section Src_Taper78PrimeIntegrals
noncomputable section
open MeasureTheory Complex
open scoped BigOperators ArithmeticFunction ArithmeticFunction.Moebius Nat Real
set_option Elab.async false
namespace BHB.MTP
open BHB.MT
def _root_.Taper78.BHB.MTP.L0c (ly : ℝ) (lam : ℂ) : ℂ :=
  ∫ V in (0 : ℝ)..ly, Taper78.BHB.MTP.AAm ly lam V * (((1 / ly : ℝ) : ℂ) * ((Taper78.BHB.MT.dPpoly (V / ly) : ℝ) : ℂ))
end BHB.MTP
namespace BHB.MTP
open BHB.MT
def _root_.Taper78.BHB.MTP.Lfun (ly : ℝ) (lam : ℂ) (D : ℝ → ℂ) : ℂ :=
  ∫ V in (0 : ℝ)..ly, Taper78.BHB.MTP.AAm ly lam V *
    (((1 / ly : ℝ) : ℂ) * ∫ v in (0 : ℝ)..V, ((Taper78.BHB.MT.dPpoly ((V - v) / ly) : ℝ) : ℂ) * D v)
end BHB.MTP
namespace BHB.MTP
open BHB.MT
def _root_.Taper78.BHB.MTP.G1 (ly : ℝ) (ε α ν w : ℂ) : ℂ :=
  (Taper78.BHB.MTP.L0c ly (ε + w) + Taper78.BHB.MTP.Lfun ly (ε + w) (Yker α ν w)) / (ε * (ε + α) * (ε + ν))
end BHB.MTP
namespace BHB.MTP
open BHB.MT
def _root_.Taper78.BHB.MTP.PhiN (ly : ℝ) (ε ν : ℂ) : ℂ := Taper78.BHB.MTP.Lfun ly ε (fun v => exp (-ν * v))
end BHB.MTP
namespace Taper78.BHB.MTP.LR2
theorem hasDerivAt_SPpoly (x : ℝ) : HasDerivAt SPpoly (BHB.Ppoly x ^ 2) x := by
  have h := (((hasDerivAt_pow 3 x).const_mul (1.78^2/3:ℝ)).sub
    ((hasDerivAt_pow 4 x).const_mul (1.78*0.78/2:ℝ))).add
    ((hasDerivAt_pow 5 x).const_mul (0.78^2/5:ℝ))
  exact h.congr_deriv (by norm_num [BHB.Ppoly,LowBand.taper78]; ring)
theorem SPpoly_zero : SPpoly 0=0 := by norm_num [SPpoly]
theorem SPpoly_one : SPpoly 1=36271/75000 := by norm_num [SPpoly]
end Taper78.BHB.MTP.LR2
namespace BHB.MTP.LR2
open BHB.MT
theorem _root_.Taper78.BHB.MTP.LR2.inner_one {ly : ℝ} (hly : ly ≠ 0) (V : ℝ) :
    (∫ v in (0 : ℝ)..V, ((Taper78.BHB.MT.dPpoly ((V - v) / ly) : ℝ) : ℂ) * 1)
      = ((ly * Taper78.BHB.Ppoly (V / ly) : ℝ) : ℂ) := by
  simp only [mul_one]
  rw [integral_ofReal_eq (F := fun v => -ly * Taper78.BHB.Ppoly ((V - v) / ly))
    (f := fun v => Taper78.BHB.MT.dPpoly ((V - v) / ly))
    (fun v => ((hasDerivAt_comp_sub_div ly V v (Taper78.BHB.MT.hasDerivAt_Ppoly _)).const_mul (-ly)).congr_deriv
      (by field_simp))
    (by unfold Taper78.BHB.MT.dPpoly; fun_prop)]
  congr 1
  rw [sub_self, sub_zero, zero_div, Taper78.BHB.MT.Ppoly_zero]
  ring
end BHB.MTP.LR2
namespace BHB.MTP.LR2
open BHB.MT
theorem _root_.Taper78.BHB.MTP.LR2.inner_id {ly : ℝ} (hly : ly ≠ 0) (V : ℝ) :
    (∫ v in (0 : ℝ)..V, ((Taper78.BHB.MT.dPpoly ((V - v) / ly) : ℝ) : ℂ) * (v : ℂ))
      = ((ly ^ 2 * Taper78.BHB.MT.PPpoly (V / ly) : ℝ) : ℂ) := by
  simp only [← Complex.ofReal_mul]
  have hd : ∀ v : ℝ, HasDerivAt
      (fun v => -ly * v * Taper78.BHB.Ppoly ((V - v) / ly) - ly ^ 2 * Taper78.BHB.MT.PPpoly ((V - v) / ly))
      (Taper78.BHB.MT.dPpoly ((V - v) / ly) * v) v := by
    intro v
    have h1 := ((hasDerivAt_id' v).const_mul (-ly)).mul
      (hasDerivAt_comp_sub_div ly V v (Taper78.BHB.MT.hasDerivAt_Ppoly ((V - v) / ly)))
    have h2 := (hasDerivAt_comp_sub_div ly V v (Taper78.BHB.MT.hasDerivAt_PPpoly ((V - v) / ly))).const_mul (ly ^ 2)
    refine (h1.sub h2).congr_deriv ?_
    field_simp
    ring
  rw [integral_ofReal_eq hd (by unfold Taper78.BHB.MT.dPpoly; fun_prop)]
  congr 1
  rw [sub_self, sub_zero, zero_div, Taper78.BHB.MT.Ppoly_zero, Taper78.BHB.MT.PPpoly_zero]
  ring
end BHB.MTP.LR2
namespace BHB.MTP
open BHB.MT
theorem _root_.Taper78.BHB.MTP.L0c_eq {ly : ℝ} (hly : 0 < ly) (lam : ℂ) : Taper78.BHB.MTP.L0c ly lam = (3007 / 2500 : ℂ) / ly + lam / 2 := by
  have hly0 : ly ≠ 0 := hly.ne'
  have e : Taper78.BHB.MTP.L0c ly lam = ∫ V in (0 : ℝ)..ly,
      (((Taper78.BHB.MT.dPpoly (V / ly) ^ 2 / ly ^ 2 : ℝ) : ℂ)
        + lam * ((Taper78.BHB.Ppoly (V / ly) * Taper78.BHB.MT.dPpoly (V / ly) / ly : ℝ) : ℂ)) := by
    unfold Taper78.BHB.MTP.L0c
    refine intervalIntegral.integral_congr fun V _ => ?_
    simp only [Taper78.BHB.MTP.AAm]
    push_cast
    ring
  have h₁ : ∀ V : ℝ, HasDerivAt (fun V => -Taper78.BHB.MT.dPpoly (V / ly) ^ 3 / (3 * 1.56 * ly))
      (Taper78.BHB.MT.dPpoly (V / ly) ^ 2 / ly ^ 2) V := by
    intro V
    refine (((LR2.hasDerivAt_comp_div ly V (Taper78.BHB.MT.hasDerivAt_dPpoly (V / ly))).pow 3).neg.div_const
      (3 * 1.56 * ly)).congr_deriv ?_
    norm_num
    field_simp <;> ring
  have h₂ : ∀ V : ℝ, HasDerivAt (fun V => Taper78.BHB.Ppoly (V / ly) ^ 2 / 2)
      (Taper78.BHB.Ppoly (V / ly) * Taper78.BHB.MT.dPpoly (V / ly) / ly) V := by
    intro V
    refine (((LR2.hasDerivAt_comp_div ly V (Taper78.BHB.MT.hasDerivAt_Ppoly (V / ly))).pow 2).div_const
      2).congr_deriv ?_
    norm_num
    ring
  rw [e, LR2.integral_ofReal_add_mul lam h₁ h₂ (by unfold Taper78.BHB.MT.dPpoly; fun_prop)
    (by unfold Taper78.BHB.Ppoly Taper78.BHB.MT.dPpoly LowBand.taper78; fun_prop)]
  rw [div_self hly0, zero_div, Taper78.BHB.MT.Ppoly_one, Taper78.BHB.MT.Ppoly_zero]
  unfold Taper78.BHB.MT.dPpoly
  push_cast
  field_simp
  ring
end BHB.MTP
namespace BHB.MTP
open BHB.MT
theorem _root_.Taper78.BHB.MTP.Lfun_one {ly : ℝ} (hly : 0 < ly) (lam : ℂ) :
    Taper78.BHB.MTP.Lfun ly lam (fun _ => 1) = 1 / 2 + lam * ly * (36271 / 75000 : ℂ) := by
  have hly0 : ly ≠ 0 := hly.ne'
  have hlyc : (ly : ℂ) ≠ 0 := by exact_mod_cast hly0
  have e : Taper78.BHB.MTP.Lfun ly lam (fun _ => 1) = ∫ V in (0 : ℝ)..ly,
      (((Taper78.BHB.MT.dPpoly (V / ly) * Taper78.BHB.Ppoly (V / ly) / ly : ℝ) : ℂ)
        + lam * ((Taper78.BHB.Ppoly (V / ly) ^ 2 : ℝ) : ℂ)) := by
    unfold Taper78.BHB.MTP.Lfun
    refine intervalIntegral.integral_congr fun V _ => ?_
    simp only
    rw [Taper78.BHB.MTP.LR2.inner_one hly0 V]
    simp only [Taper78.BHB.MTP.AAm]
    push_cast
    field_simp
  have h₁ : ∀ V : ℝ, HasDerivAt (fun V => Taper78.BHB.Ppoly (V / ly) ^ 2 / 2)
      (Taper78.BHB.MT.dPpoly (V / ly) * Taper78.BHB.Ppoly (V / ly) / ly) V := by
    intro V
    refine (((LR2.hasDerivAt_comp_div ly V (Taper78.BHB.MT.hasDerivAt_Ppoly (V / ly))).pow 2).div_const
      2).congr_deriv ?_
    norm_num
    ring
  have h₂ : ∀ V : ℝ, HasDerivAt (fun V => ly * Taper78.BHB.MTP.LR2.SPpoly (V / ly)) (Taper78.BHB.Ppoly (V / ly) ^ 2) V := by
    intro V
    refine ((LR2.hasDerivAt_comp_div ly V (Taper78.BHB.MTP.LR2.hasDerivAt_SPpoly (V / ly))).const_mul
      ly).congr_deriv ?_
    field_simp
  rw [e, LR2.integral_ofReal_add_mul lam h₁ h₂ (by unfold Taper78.BHB.Ppoly Taper78.BHB.MT.dPpoly LowBand.taper78; fun_prop)
    (by unfold Taper78.BHB.Ppoly LowBand.taper78; fun_prop)]
  rw [div_self hly0, zero_div, Taper78.BHB.MT.Ppoly_one, Taper78.BHB.MT.Ppoly_zero, Taper78.BHB.MTP.LR2.SPpoly_one, Taper78.BHB.MTP.LR2.SPpoly_zero]
  push_cast
  ring
end BHB.MTP
namespace BHB.MTP
open BHB.MT
theorem _root_.Taper78.BHB.MTP.Lfun_id {ly : ℝ} (hly : 0 < ly) (lam : ℂ) :
    Taper78.BHB.MTP.Lfun ly lam (fun v => (v : ℂ)) = ly * (10979 / 75000 : ℂ) + lam * ly ^ 2 * (3969 / 20000 : ℂ) := by
  have hly0 : ly ≠ 0 := hly.ne'
  have hlyc : (ly : ℂ) ≠ 0 := by exact_mod_cast hly0
  have e : Taper78.BHB.MTP.Lfun ly lam (fun v => (v : ℂ)) = ∫ V in (0 : ℝ)..ly,
      (((Taper78.BHB.MT.dPpoly (V / ly) * Taper78.BHB.MT.PPpoly (V / ly) : ℝ) : ℂ)
        + lam * ((ly * Taper78.BHB.Ppoly (V / ly) * Taper78.BHB.MT.PPpoly (V / ly) : ℝ) : ℂ)) := by
    unfold Taper78.BHB.MTP.Lfun
    refine intervalIntegral.integral_congr fun V _ => ?_
    simp only
    rw [Taper78.BHB.MTP.LR2.inner_id hly0 V]
    simp only [Taper78.BHB.MTP.AAm]
    push_cast
    field_simp
  have h₁ : ∀ V : ℝ, HasDerivAt
      (fun V => ly * (Taper78.BHB.Ppoly (V / ly) * Taper78.BHB.MT.PPpoly (V / ly) - Taper78.BHB.MTP.LR2.SPpoly (V / ly)))
      (Taper78.BHB.MT.dPpoly (V / ly) * Taper78.BHB.MT.PPpoly (V / ly)) V := by
    intro V
    refine ((((LR2.hasDerivAt_comp_div ly V (Taper78.BHB.MT.hasDerivAt_Ppoly (V / ly))).mul
      (LR2.hasDerivAt_comp_div ly V (Taper78.BHB.MT.hasDerivAt_PPpoly (V / ly)))).sub
      (LR2.hasDerivAt_comp_div ly V (Taper78.BHB.MTP.LR2.hasDerivAt_SPpoly (V / ly)))).const_mul ly).congr_deriv ?_
    field_simp
    ring
  have h₂ : ∀ V : ℝ, HasDerivAt (fun V => ly ^ 2 * Taper78.BHB.MT.PPpoly (V / ly) ^ 2 / 2)
      (ly * Taper78.BHB.Ppoly (V / ly) * Taper78.BHB.MT.PPpoly (V / ly)) V := by
    intro V
    refine ((((LR2.hasDerivAt_comp_div ly V (Taper78.BHB.MT.hasDerivAt_PPpoly (V / ly))).pow 2).const_mul
      (ly ^ 2)).div_const 2).congr_deriv ?_
    norm_num
    field_simp
  rw [e, LR2.integral_ofReal_add_mul lam h₁ h₂ (by unfold Taper78.BHB.MT.PPpoly Taper78.BHB.MT.dPpoly; fun_prop)
    (by unfold Taper78.BHB.Ppoly Taper78.BHB.MT.PPpoly LowBand.taper78; fun_prop)]
  rw [div_self hly0, zero_div, Taper78.BHB.MT.Ppoly_one, Taper78.BHB.MT.Ppoly_zero, Taper78.BHB.MT.PPpoly_one, Taper78.BHB.MT.PPpoly_zero, Taper78.BHB.MTP.LR2.SPpoly_one,
    Taper78.BHB.MTP.LR2.SPpoly_zero]
  push_cast
  ring
end BHB.MTP
namespace BHB.MTP
open BHB.MT
theorem _root_.Taper78.BHB.MTP.PhiN_zero {ly : ℝ} (hly : 0 < ly) (ε : ℂ) :
    Taper78.BHB.MTP.PhiN ly ε 0 = 1 / 2 + ε * ly * (36271 / 75000 : ℂ) := by
  have e : Taper78.BHB.MTP.PhiN ly ε 0 = Taper78.BHB.MTP.Lfun ly ε (fun _ => 1) := by
    unfold Taper78.BHB.MTP.PhiN
    congr 1
    funext v
    simp
  rw [e, Taper78.BHB.MTP.Lfun_one hly]
end BHB.MTP
end
end Src_Taper78PrimeIntegrals
section Src_Taper78PrimeLeading
noncomputable section
open MeasureTheory Complex
open scoped BigOperators ArithmeticFunction ArithmeticFunction.Moebius Nat Real
set_option Elab.async false
namespace Taper78.BHB.MTP
theorem contDiff_AAm (ly : ℝ) (lam : ℂ) : ContDiff ℝ 1 (AAm ly lam) := by
  have h₁ : ContDiff ℝ 1 (fun V : ℝ => MT.dPpoly (V/ly)/ly) := by unfold MT.dPpoly; fun_prop
  have h₂ : ContDiff ℝ 1 (fun V : ℝ => BHB.Ppoly (V/ly)) := by unfold BHB.Ppoly LowBand.taper78; fun_prop
  exact (Complex.ofRealCLM.contDiff.comp h₁).add (contDiff_const.mul (Complex.ofRealCLM.contDiff.comp h₂))
end Taper78.BHB.MTP
namespace BHB.MTP.LR1
open BHB.MT
theorem _root_.Taper78.BHB.MTP.LR1.continuous_dPpoly : Continuous Taper78.BHB.MT.dPpoly := by
  unfold Taper78.BHB.MT.dPpoly
  fun_prop
end BHB.MTP.LR1
namespace BHB.MTP.LR1
open BHB.MT
theorem _root_.Taper78.BHB.MTP.LR1.continuous_dP_mul (ly V : ℝ) {D : ℝ → ℂ} (hD : Continuous D) :
    Continuous (fun v : ℝ => ((Taper78.BHB.MT.dPpoly ((V - v) / ly) : ℝ) : ℂ) * D v) := by
  have h1 : Continuous (fun v : ℝ => ((Taper78.BHB.MT.dPpoly ((V - v) / ly) : ℝ) : ℂ)) :=
    Complex.continuous_ofReal.comp (Taper78.BHB.MTP.LR1.continuous_dPpoly.comp (by fun_prop))
  exact h1.mul hD
end BHB.MTP.LR1
namespace BHB.MTP.LR1
open BHB.MT
theorem _root_.Taper78.BHB.MTP.LR1.continuous_inner (ly : ℝ) {D : ℝ → ℂ} (hD : Continuous D) :
    Continuous (fun V : ℝ => ∫ v in (0 : ℝ)..V, ((Taper78.BHB.MT.dPpoly ((V - v) / ly) : ℝ) : ℂ) * D v) := by
  have hf : Continuous (Function.uncurry (fun (V : ℝ) (v : ℝ) =>
      ((Taper78.BHB.MT.dPpoly ((V - v) / ly) : ℝ) : ℂ) * D v)) := by
    have h1 : Continuous (fun p : ℝ × ℝ => ((Taper78.BHB.MT.dPpoly ((p.1 - p.2) / ly) : ℝ) : ℂ)) :=
      Complex.continuous_ofReal.comp (Taper78.BHB.MTP.LR1.continuous_dPpoly.comp (by fun_prop))
    exact h1.mul (hD.comp continuous_snd)
  exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous hf continuous_id
end BHB.MTP.LR1
namespace BHB.MTP.LR1
open BHB.MT
theorem _root_.Taper78.BHB.MTP.LR1.continuous_Lfun_integrand (ly : ℝ) (lam : ℂ) {D : ℝ → ℂ} (hD : Continuous D) :
    Continuous (fun V : ℝ => Taper78.BHB.MTP.AAm ly lam V *
      (((1 / ly : ℝ) : ℂ) * ∫ v in (0 : ℝ)..V, ((Taper78.BHB.MT.dPpoly ((V - v) / ly) : ℝ) : ℂ) * D v)) :=
  (Taper78.BHB.MTP.contDiff_AAm ly lam).continuous.mul (continuous_const.mul (Taper78.BHB.MTP.LR1.continuous_inner ly hD))
end BHB.MTP.LR1
namespace BHB.MTP.LR1
open BHB.MT
theorem _root_.Taper78.BHB.MTP.LR1.continuous_L0c_integrand (ly : ℝ) (lam : ℂ) :
    Continuous (fun V : ℝ => Taper78.BHB.MTP.AAm ly lam V *
      (((1 / ly : ℝ) : ℂ) * ((Taper78.BHB.MT.dPpoly (V / ly) : ℝ) : ℂ))) := by
  refine (Taper78.BHB.MTP.contDiff_AAm ly lam).continuous.mul (continuous_const.mul
    (Complex.continuous_ofReal.comp ?_))
  exact Taper78.BHB.MTP.LR1.continuous_dPpoly.comp (continuous_id.div_const ly)
end BHB.MTP.LR1
namespace BHB.MTP
open BHB.MT
theorem _root_.Taper78.BHB.MTP.SSlead_eq_Lfun (ly : ℝ) (ε α ν β w : ℂ) :
    Taper78.BHB.MTP.SSlead ly ε α ν β w = Taper78.BHB.MTP.L0c ly (ε + w) + Taper78.BHB.MTP.Lfun ly (ε + w) (Dker ε α ν β w) := by
  have h1 := Taper78.BHB.MTP.LR1.continuous_L0c_integrand ly (ε + w)
  have h2 := Taper78.BHB.MTP.LR1.continuous_Lfun_integrand ly (ε + w) (continuous_Dker ε α ν β w)
  unfold Taper78.BHB.MTP.SSlead Taper78.BHB.MTP.L0c Taper78.BHB.MTP.Lfun
  rw [← intervalIntegral.integral_add (h1.intervalIntegrable _ _) (h2.intervalIntegrable _ _)]
  refine intervalIntegral.integral_congr fun V _ => ?_
  simp only [Taper78.BHB.MTP.QQm]
  ring
end BHB.MTP
namespace BHB.MTP
open BHB.MT
theorem _root_.Taper78.BHB.MTP.Lfun_add (ly : ℝ) (lam : ℂ) {D₁ D₂ : ℝ → ℂ} (h1 : Continuous D₁) (h2 : Continuous D₂) :
    Taper78.BHB.MTP.Lfun ly lam (fun v => D₁ v + D₂ v) = Taper78.BHB.MTP.Lfun ly lam D₁ + Taper78.BHB.MTP.Lfun ly lam D₂ := by
  have c1 := Taper78.BHB.MTP.LR1.continuous_Lfun_integrand ly lam h1
  have c2 := Taper78.BHB.MTP.LR1.continuous_Lfun_integrand ly lam h2
  unfold Taper78.BHB.MTP.Lfun
  rw [← intervalIntegral.integral_add (c1.intervalIntegrable _ _) (c2.intervalIntegrable _ _)]
  refine intervalIntegral.integral_congr fun V _ => ?_
  have hi : (∫ v in (0 : ℝ)..V, ((Taper78.BHB.MT.dPpoly ((V - v) / ly) : ℝ) : ℂ) * (D₁ v + D₂ v))
      = (∫ v in (0 : ℝ)..V, ((Taper78.BHB.MT.dPpoly ((V - v) / ly) : ℝ) : ℂ) * D₁ v)
        + ∫ v in (0 : ℝ)..V, ((Taper78.BHB.MT.dPpoly ((V - v) / ly) : ℝ) : ℂ) * D₂ v := by
    rw [← intervalIntegral.integral_add
      ((Taper78.BHB.MTP.LR1.continuous_dP_mul ly V h1).intervalIntegrable _ _)
      ((Taper78.BHB.MTP.LR1.continuous_dP_mul ly V h2).intervalIntegrable _ _)]
    refine intervalIntegral.integral_congr fun v _ => ?_
    ring
  simp only
  rw [hi]
  ring
end BHB.MTP
namespace BHB.MTP
open BHB.MT
theorem _root_.Taper78.BHB.MTP.Lfun_const_mul (ly : ℝ) (lam c : ℂ) (D : ℝ → ℂ) :
    Taper78.BHB.MTP.Lfun ly lam (fun v => c * D v) = c * Taper78.BHB.MTP.Lfun ly lam D := by
  unfold Taper78.BHB.MTP.Lfun
  rw [← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun V _ => ?_
  have hi : (∫ v in (0 : ℝ)..V, ((Taper78.BHB.MT.dPpoly ((V - v) / ly) : ℝ) : ℂ) * (c * D v))
      = c * ∫ v in (0 : ℝ)..V, ((Taper78.BHB.MT.dPpoly ((V - v) / ly) : ℝ) : ℂ) * D v := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun v _ => ?_
    ring
  simp only
  rw [hi]
  ring
end BHB.MTP
namespace BHB.MTP
open BHB.MT
theorem _root_.Taper78.BHB.MTP.Lfun_congr {ly : ℝ} (hly : 0 ≤ ly) (lam : ℂ) {D₁ D₂ : ℝ → ℂ}
    (h : ∀ v ∈ Set.Icc 0 ly, D₁ v = D₂ v) : Taper78.BHB.MTP.Lfun ly lam D₁ = Taper78.BHB.MTP.Lfun ly lam D₂ := by
  unfold Taper78.BHB.MTP.Lfun
  refine intervalIntegral.integral_congr fun V hV => ?_
  rw [Set.uIcc_of_le hly] at hV
  have hi : (∫ v in (0 : ℝ)..V, ((Taper78.BHB.MT.dPpoly ((V - v) / ly) : ℝ) : ℂ) * D₁ v)
      = ∫ v in (0 : ℝ)..V, ((Taper78.BHB.MT.dPpoly ((V - v) / ly) : ℝ) : ℂ) * D₂ v := by
    refine intervalIntegral.integral_congr fun v hv => ?_
    rw [Set.uIcc_of_le hV.1] at hv
    rw [h v ⟨hv.1, hv.2.trans hV.2⟩]
  rw [hi]
end BHB.MTP
namespace BHB.MTP
open BHB.MT
theorem _root_.Taper78.BHB.MTP.SSlead_affine (ly : ℝ) (ε α ν β w : ℂ) :
    Taper78.BHB.MTP.SSlead ly ε α ν β w
      = (Taper78.BHB.MTP.L0c ly (ε + w) + Taper78.BHB.MTP.Lfun ly (ε + w) (DkerA ε α w)) + β * Taper78.BHB.MTP.Lfun ly (ε + w) (DkerB ε α ν w) := by
  have hD : Dker ε α ν β w = fun v => DkerA ε α w v + β * DkerB ε α ν w v :=
    funext fun v => Dker_affine ε α ν β w v
  have hB : Continuous (fun v => β * DkerB ε α ν w v) :=
    continuous_const.mul (LR1.continuous_DkerB ε α ν w)
  rw [Taper78.BHB.MTP.SSlead_eq_Lfun, hD, Taper78.BHB.MTP.Lfun_add ly (ε + w) (LR1.continuous_DkerA ε α w) hB, Taper78.BHB.MTP.Lfun_const_mul]
  ring
end BHB.MTP
namespace BHB.MTP
open BHB.MT
theorem _root_.Taper78.BHB.MTP.cc_beta_Glead {ly ρ : ℝ} (hly : 0 < ly) (hρ : 0 < ρ) {ε : ℂ} (hε : 3 * ρ ≤ ‖ε‖)
    {α ν w : ℂ} (hα : ‖α‖ ≤ ρ) (hν : ‖ν‖ ≤ ρ) (hw : ‖w‖ ≤ ρ) :
    cc ρ 1 (fun β => Zl ε α ν β * Taper78.BHB.MTP.SSlead ly ε α ν β w) = -Taper78.BHB.MTP.G1 ly ε α ν w := by
  have hε0 : ε ≠ 0 := by
    intro h
    rw [h, norm_zero] at hε
    linarith
  have hεα : ε + α ≠ 0 := by
    intro h
    have h' : ε = -α := eq_neg_of_add_eq_zero_left h
    rw [h', norm_neg] at hε
    linarith
  have hεν_norm : ρ < ‖ε + ν‖ := by
    have h1 : ‖ε‖ ≤ ‖ε + ν‖ + ‖ν‖ := by
      calc ‖ε‖ = ‖(ε + ν) - ν‖ := by rw [add_sub_cancel_right]
        _ ≤ ‖ε + ν‖ + ‖ν‖ := norm_sub_le _ _
    linarith
  have hεν : ε + ν ≠ 0 := by
    intro h
    rw [h, norm_zero] at hεν_norm
    linarith
  obtain ⟨A, hA⟩ : ∃ A : ℂ, A = Taper78.BHB.MTP.L0c ly (ε + w) + Taper78.BHB.MTP.Lfun ly (ε + w) (DkerA ε α w) := ⟨_, rfl⟩
  obtain ⟨B, hB⟩ : ∃ B : ℂ, B = Taper78.BHB.MTP.Lfun ly (ε + w) (DkerB ε α ν w) := ⟨_, rfl⟩
  have e1 : (fun β => Zl ε α ν β * Taper78.BHB.MTP.SSlead ly ε α ν β w)
      = fun β => ((ε + ν) / (ε * (ε + α))) * ((A + β * B) / (ε + ν + β)) := by
    funext β
    rw [Taper78.BHB.MTP.SSlead_affine, ← hA, ← hB]
    unfold Zl
    simp only [div_eq_mul_inv, mul_inv]
    ring
  have e2 : A - (ε + ν) * B = Taper78.BHB.MTP.L0c ly (ε + w) + Taper78.BHB.MTP.Lfun ly (ε + w) (Yker α ν w) := by
    have hBc : Continuous (fun v => (-(ε + ν)) * DkerB ε α ν w v) :=
      continuous_const.mul (LR1.continuous_DkerB ε α ν w)
    have h := Taper78.BHB.MTP.Lfun_add ly (ε + w) (LR1.continuous_DkerA ε α w) hBc
    rw [Taper78.BHB.MTP.Lfun_const_mul] at h
    have h2 : Taper78.BHB.MTP.Lfun ly (ε + w) (fun v => DkerA ε α w v + -(ε + ν) * DkerB ε α ν w v)
        = Taper78.BHB.MTP.Lfun ly (ε + w) (Yker α ν w) :=
      Taper78.BHB.MTP.Lfun_congr hly.le (ε + w) fun v hv => by
        rw [← DkerA_sub_DkerB ε α ν w hεν hv.1]
        ring
    rw [← h2, h, hA, hB]
    ring
  rw [e1, cc_one_affine_div hρ hεν_norm]
  unfold Taper78.BHB.MTP.G1
  rw [← e2]
  field_simp
  ring
end BHB.MTP
namespace BHB.MTP.LR2
open BHB.MT
theorem _root_.Taper78.BHB.MTP.LR2.Lfun_smul (ly : ℝ) (lam c : ℂ) (D : ℝ → ℂ) :
    Taper78.BHB.MTP.Lfun ly lam (fun v => c * D v) = c * Taper78.BHB.MTP.Lfun ly lam D := by
  unfold Taper78.BHB.MTP.Lfun
  rw [← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun V _ => ?_
  have hi : (∫ v in (0 : ℝ)..V, ((Taper78.BHB.MT.dPpoly ((V - v) / ly) : ℝ) : ℂ) * (c * D v))
      = c * ∫ v in (0 : ℝ)..V, ((Taper78.BHB.MT.dPpoly ((V - v) / ly) : ℝ) : ℂ) * D v := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun v _ => ?_
    ring
  simp only
  rw [hi]
  ring
end BHB.MTP.LR2
namespace BHB.MTP.LR2
open BHB.MT
theorem _root_.Taper78.BHB.MTP.LR2.Lfun_congr' {ly : ℝ} (hly : 0 ≤ ly) (lam : ℂ) {D₁ D₂ : ℝ → ℂ}
    (h : ∀ v ∈ Set.Icc 0 ly, D₁ v = D₂ v) : Taper78.BHB.MTP.Lfun ly lam D₁ = Taper78.BHB.MTP.Lfun ly lam D₂ := by
  unfold Taper78.BHB.MTP.Lfun
  refine intervalIntegral.integral_congr fun V hV => ?_
  rw [Set.uIcc_of_le hly] at hV
  have hi : (∫ v in (0 : ℝ)..V, ((Taper78.BHB.MT.dPpoly ((V - v) / ly) : ℝ) : ℂ) * D₁ v)
      = ∫ v in (0 : ℝ)..V, ((Taper78.BHB.MT.dPpoly ((V - v) / ly) : ℝ) : ℂ) * D₂ v := by
    refine intervalIntegral.integral_congr fun v hv => ?_
    rw [Set.uIcc_of_le hV.1] at hv
    rw [h v ⟨hv.1, hv.2.trans hV.2⟩]
  rw [hi]
end BHB.MTP.LR2
namespace BHB.MTP
open BHB.MT
theorem _root_.Taper78.BHB.MTP.G1_nu_zero {ly : ℝ} (hly : 0 < ly) (ε α w : ℂ) :
    Taper78.BHB.MTP.G1 ly ε α 0 w
      = ((3007 / 2500 : ℂ) / ly + (ε + w) / 2 + (α - w) * (1 / 2 + (ε + w) * ly * (36271 / 75000 : ℂ)))
          / (ε * (ε + α) * ε) := by
  have hY : Yker α 0 w = fun _ => (α - w) * 1 :=
    funext fun v => by rw [Yker_nu_zero]; ring
  unfold Taper78.BHB.MTP.G1
  rw [hY, Taper78.BHB.MTP.LR2.Lfun_smul, Taper78.BHB.MTP.Lfun_one hly, Taper78.BHB.MTP.L0c_eq hly, add_zero]
end BHB.MTP
namespace BHB.MTP
open BHB.MT
theorem _root_.Taper78.BHB.MTP.G1_w_zero {ly : ℝ} (hly : 0 < ly) (ε α ν : ℂ) :
    Taper78.BHB.MTP.G1 ly ε α ν 0
      = ((3007 / 2500 : ℂ) / ly + ε / 2 + (α - ν) * Taper78.BHB.MTP.PhiN ly ε ν) / (ε * (ε + α) * (ε + ν)) := by
  have hY : Taper78.BHB.MTP.Lfun ly (ε + 0) (Yker α ν 0) = (α - ν) * Taper78.BHB.MTP.PhiN ly ε ν := by
    rw [Taper78.BHB.MTP.LR2.Lfun_congr' hly.le (ε + 0) (D₂ := fun v => (α - ν) * exp (-ν * v))
      (fun v hv => Yker_w_zero α ν hv.1), Taper78.BHB.MTP.LR2.Lfun_smul, add_zero]
    rfl
  unfold Taper78.BHB.MTP.G1
  rw [hY, Taper78.BHB.MTP.L0c_eq hly, add_zero]
end BHB.MTP
namespace BHB.MTP.LR2
open BHB.MT
theorem _root_.Taper78.BHB.MTP.LR2.continuous_dP_param (ly : ℝ) :
    Continuous (fun p : (ℂ × ℝ) × ℝ =>
      ((Taper78.BHB.MT.dPpoly ((p.1.2 - p.2) / ly) : ℝ) : ℂ) * exp (-p.1.1 * p.2)) := by
  unfold Taper78.BHB.MT.dPpoly
  fun_prop
end BHB.MTP.LR2
namespace BHB.MTP.LR2
open BHB.MT
theorem _root_.Taper78.BHB.MTP.LR2.continuous_dP_param' (ly : ℝ) :
    Continuous (fun p : (ℂ × ℝ) × ℝ =>
      ((Taper78.BHB.MT.dPpoly ((p.1.2 - p.2) / ly) : ℝ) : ℂ) * (-(p.2 : ℂ) * exp (-p.1.1 * p.2))) := by
  unfold Taper78.BHB.MT.dPpoly
  fun_prop
end BHB.MTP.LR2
namespace BHB.MTP.LR2
open BHB.MT
theorem _root_.Taper78.BHB.MTP.LR2.continuous_AAm' (ly : ℝ) (lam : ℂ) : Continuous (Taper78.BHB.MTP.AAm ly lam) := by
  unfold Taper78.BHB.MTP.AAm Taper78.BHB.Ppoly Taper78.BHB.MT.dPpoly LowBand.taper78
  fun_prop
end BHB.MTP.LR2
namespace BHB.MTP.LR2
open BHB.MT
theorem _root_.Taper78.BHB.MTP.LR2.hasDerivAt_inner (ly V : ℝ) (z : ℂ) :
    HasDerivAt (fun z : ℂ => ∫ v in (0 : ℝ)..V, ((Taper78.BHB.MT.dPpoly ((V - v) / ly) : ℝ) : ℂ) * exp (-z * v))
      (∫ v in (0 : ℝ)..V, ((Taper78.BHB.MT.dPpoly ((V - v) / ly) : ℝ) : ℂ) * (-(v : ℂ) * exp (-z * v))) z := by
  refine hasDerivAt_integral_param
    (f := fun z v => ((Taper78.BHB.MT.dPpoly ((V - v) / ly) : ℝ) : ℂ) * exp (-z * v))
    (f' := fun z v => ((Taper78.BHB.MT.dPpoly ((V - v) / ly) : ℝ) : ℂ) * (-(v : ℂ) * exp (-z * v)))
    ?_ ?_ ?_ 0 V z
  · show Continuous (fun p : ℂ × ℝ => ((Taper78.BHB.MT.dPpoly ((V - p.2) / ly) : ℝ) : ℂ) * exp (-p.1 * p.2))
    unfold Taper78.BHB.MT.dPpoly
    fun_prop
  · show Continuous (fun p : ℂ × ℝ =>
      ((Taper78.BHB.MT.dPpoly ((V - p.2) / ly) : ℝ) : ℂ) * (-(p.2 : ℂ) * exp (-p.1 * p.2)))
    unfold Taper78.BHB.MT.dPpoly
    fun_prop
  · intro z v
    have h1 : HasDerivAt (fun z : ℂ => -z * (v : ℂ)) (-1 * (v : ℂ)) z :=
      ((hasDerivAt_id' z).neg).mul_const (v : ℂ)
    have h := (h1.cexp).const_mul (((Taper78.BHB.MT.dPpoly ((V - v) / ly) : ℝ) : ℂ))
    exact h.congr_deriv (by ring)
end BHB.MTP.LR2
namespace BHB.MTP.LR2
open BHB.MT
theorem _root_.Taper78.BHB.MTP.LR2.hasDerivAt_PhiN (ly : ℝ) (ε z : ℂ) :
    HasDerivAt (Taper78.BHB.MTP.PhiN ly ε) (∫ V in (0 : ℝ)..ly, Taper78.BHB.MTP.AAm ly ε V * (((1 / ly : ℝ) : ℂ) *
      ∫ v in (0 : ℝ)..V, ((Taper78.BHB.MT.dPpoly ((V - v) / ly) : ℝ) : ℂ) * (-(v : ℂ) * exp (-z * v)))) z := by
  have hJ : Continuous (fun p : ℂ × ℝ =>
      ∫ v in (0 : ℝ)..p.2, ((Taper78.BHB.MT.dPpoly ((p.2 - v) / ly) : ℝ) : ℂ) * exp (-p.1 * v)) :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous
      (f := fun (p : ℂ × ℝ) (v : ℝ) => ((Taper78.BHB.MT.dPpoly ((p.2 - v) / ly) : ℝ) : ℂ) * exp (-p.1 * v))
      (Taper78.BHB.MTP.LR2.continuous_dP_param ly) continuous_snd
  have hJ' : Continuous (fun p : ℂ × ℝ =>
      ∫ v in (0 : ℝ)..p.2, ((Taper78.BHB.MT.dPpoly ((p.2 - v) / ly) : ℝ) : ℂ) * (-(v : ℂ) * exp (-p.1 * v))) :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous
      (f := fun (p : ℂ × ℝ) (v : ℝ) =>
        ((Taper78.BHB.MT.dPpoly ((p.2 - v) / ly) : ℝ) : ℂ) * (-(v : ℂ) * exp (-p.1 * v)))
      (Taper78.BHB.MTP.LR2.continuous_dP_param' ly) continuous_snd
  have e : Taper78.BHB.MTP.PhiN ly ε = fun z => ∫ V in (0 : ℝ)..ly, Taper78.BHB.MTP.AAm ly ε V * (((1 / ly : ℝ) : ℂ) *
      ∫ v in (0 : ℝ)..V, ((Taper78.BHB.MT.dPpoly ((V - v) / ly) : ℝ) : ℂ) * exp (-z * v)) := rfl
  rw [e]
  refine hasDerivAt_integral_param
    (f := fun z V => Taper78.BHB.MTP.AAm ly ε V * (((1 / ly : ℝ) : ℂ) *
      ∫ v in (0 : ℝ)..V, ((Taper78.BHB.MT.dPpoly ((V - v) / ly) : ℝ) : ℂ) * exp (-z * v)))
    (f' := fun z V => Taper78.BHB.MTP.AAm ly ε V * (((1 / ly : ℝ) : ℂ) *
      ∫ v in (0 : ℝ)..V, ((Taper78.BHB.MT.dPpoly ((V - v) / ly) : ℝ) : ℂ) * (-(v : ℂ) * exp (-z * v))))
    ?_ ?_ ?_ 0 ly z
  · exact ((Taper78.BHB.MTP.LR2.continuous_AAm' ly ε).comp continuous_snd).mul (continuous_const.mul hJ)
  · exact ((Taper78.BHB.MTP.LR2.continuous_AAm' ly ε).comp continuous_snd).mul (continuous_const.mul hJ')
  · intro z V
    exact ((Taper78.BHB.MTP.LR2.hasDerivAt_inner ly V z).const_mul _).const_mul _
end BHB.MTP.LR2
namespace BHB.MTP
open BHB.MT
theorem _root_.Taper78.BHB.MTP.differentiable_PhiN (ly : ℝ) (ε : ℂ) : Differentiable ℂ (Taper78.BHB.MTP.PhiN ly ε) :=
  fun z => (Taper78.BHB.MTP.LR2.hasDerivAt_PhiN ly ε z).differentiableAt
end BHB.MTP
namespace BHB.MTP
open BHB.MT
theorem _root_.Taper78.BHB.MTP.deriv_PhiN_zero {ly : ℝ} (hly : 0 < ly) (ε : ℂ) :
    deriv (Taper78.BHB.MTP.PhiN ly ε) 0 = -(ly * (10979 / 75000 : ℂ) + ε * ly ^ 2 * (3969 / 20000 : ℂ)) := by
  rw [(Taper78.BHB.MTP.LR2.hasDerivAt_PhiN ly ε 0).deriv]
  have e : (∫ V in (0 : ℝ)..ly, Taper78.BHB.MTP.AAm ly ε V * (((1 / ly : ℝ) : ℂ) *
      ∫ v in (0 : ℝ)..V, ((Taper78.BHB.MT.dPpoly ((V - v) / ly) : ℝ) : ℂ) * (-(v : ℂ) * exp (-0 * v))))
      = Taper78.BHB.MTP.Lfun ly ε (fun v => (-1) * (v : ℂ)) := by
    unfold Taper78.BHB.MTP.Lfun
    have h : ∀ v : ℝ, -(v : ℂ) * exp (-0 * v) = (-1) * (v : ℂ) := by
      intro v
      simp
    simp only [h]
  rw [e, Taper78.BHB.MTP.LR2.Lfun_smul, Taper78.BHB.MTP.Lfun_id hly]
  ring
end BHB.MTP
namespace BHB.MTP
open BHB.MT
theorem _root_.Taper78.BHB.MTP.cc_G1_alpha_sq {ly ρ : ℝ} (hly : 0 < ly) (hρ : 0 < ρ) {ε : ℂ} (hε : 3 * ρ ≤ ‖ε‖) :
    cc ρ 2 (fun α => Taper78.BHB.MTP.G1 ly ε α 0 0)
      = (((3007 / 2500 : ℂ) / ly + ε / 2) / ε ^ 2 - (1 / 2 + ε * ly * (36271 / 75000 : ℂ)) / ε) / ε ^ 3 := by
  have hε' : ρ < ‖ε‖ := by linarith
  have e : (fun α => Taper78.BHB.MTP.G1 ly ε α 0 0) = fun α =>
      (((3007 / 2500 : ℂ) / ly + ε / 2) + α * (1 / 2 + ε * ly * (36271 / 75000 : ℂ))) / (ε * (ε + α) * ε) := by
    funext α
    rw [Taper78.BHB.MTP.G1_nu_zero hly]
    simp only [add_zero, sub_zero]
  rw [e, cc_two_slice hρ hε']
end BHB.MTP
namespace BHB.MTP
open BHB.MT
theorem _root_.Taper78.BHB.MTP.cc_G1_alpha_nu {ly ρ : ℝ} (hly : 0 < ly) (hρ : 0 < ρ) {ε : ℂ} (hε : 3 * ρ ≤ ‖ε‖) :
    cc ρ 1 (fun α => cc ρ 1 (fun ν => Taper78.BHB.MTP.G1 ly ε α ν 0))
      = (((3007 / 2500 : ℂ) / ly + ε / 2) / ε ^ 2
          - (ly * (10979 / 75000 : ℂ) + ε * ly ^ 2 * (3969 / 20000 : ℂ))) / ε ^ 3 := by
  have hε' : ρ < ‖ε‖ := by linarith
  have hε0 : ε ≠ 0 := LR2.ne_zero_of_lt_norm hρ.le hε'
  obtain ⟨b₀, hb₀⟩ : ∃ b : ℂ, b = (3007 / 2500 : ℂ) / ly + ε / 2 := ⟨_, rfl⟩
  obtain ⟨Φ₀, hΦ₀⟩ : ∃ b : ℂ, b = Taper78.BHB.MTP.PhiN ly ε 0 := ⟨_, rfl⟩
  obtain ⟨Φ₁, hΦ₁⟩ : ∃ b : ℂ, b = deriv (Taper78.BHB.MTP.PhiN ly ε) 0 := ⟨_, rfl⟩
  have hd : HasDerivAt (Taper78.BHB.MTP.PhiN ly ε) Φ₁ 0 := hΦ₁ ▸ (Taper78.BHB.MTP.differentiable_PhiN ly ε 0).hasDerivAt
  have inner : ∀ α : ℂ, ‖α‖ = ρ → cc ρ 1 (fun ν => Taper78.BHB.MTP.G1 ly ε α ν 0)
      = (ε ^ 3)⁻¹ * (((-b₀ - ε * Φ₀) + α * (ε * Φ₁ - Φ₀)) / (ε + α)) := by
    intro α hα
    have hεα : ε + α ≠ 0 := LR2.add_ne_zero_of_norm_le hε' hα.le
    have e : (fun ν => Taper78.BHB.MTP.G1 ly ε α ν 0)
        = fun ν => (b₀ + (α - ν) * Taper78.BHB.MTP.PhiN ly ε ν) / (ε * (ε + α) * (ε + ν)) :=
      funext fun ν => by rw [hb₀]; exact Taper78.BHB.MTP.G1_w_zero hly ε α ν
    have hu : HasDerivAt (fun ν => b₀ + (α - ν) * Taper78.BHB.MTP.PhiN ly ε ν)
        (-1 * Taper78.BHB.MTP.PhiN ly ε 0 + (α - 0) * Φ₁) 0 :=
      (((hasDerivAt_id' (0 : ℂ)).const_sub α).mul hd).const_add b₀
    have hden : HasDerivAt (fun ν => ε * (ε + α) * (ε + ν)) (ε * (ε + α) * 1) 0 :=
      ((hasDerivAt_id' (0 : ℂ)).const_add ε).const_mul (ε * (ε + α))
    have hden0 : ε * (ε + α) * (ε + 0) ≠ 0 := by
      rw [add_zero]
      exact mul_ne_zero (mul_ne_zero hε0 hεα) hε0
    have hq : HasDerivAt (fun ν => (b₀ + (α - ν) * Taper78.BHB.MTP.PhiN ly ε ν) / (ε * (ε + α) * (ε + ν)))
        (((-1 * Taper78.BHB.MTP.PhiN ly ε 0 + (α - 0) * Φ₁) * (ε * (ε + α) * (ε + 0))
          - (b₀ + (α - 0) * Taper78.BHB.MTP.PhiN ly ε 0) * (ε * (ε + α) * 1)) / (ε * (ε + α) * (ε + 0)) ^ 2) 0 :=
      hu.div hden hden0
    have hdiff : DifferentiableOn ℂ
        (fun ν => (b₀ + (α - ν) * Taper78.BHB.MTP.PhiN ly ε ν) / (ε * (ε + α) * (ε + ν)))
        (Metric.closedBall 0 ρ) := by
      intro ν hν
      have hν' : ‖ν‖ ≤ ρ := by simpa using hν
      have h1 : ε + ν ≠ 0 := LR2.add_ne_zero_of_norm_le hε' hν'
      apply DifferentiableAt.differentiableWithinAt
      apply DifferentiableAt.div
      · exact (differentiableAt_const _).add
          (((differentiableAt_const _).sub differentiableAt_id).mul (Taper78.BHB.MTP.differentiable_PhiN ly ε ν))
      · fun_prop
      · exact mul_ne_zero (mul_ne_zero hε0 hεα) h1
    rw [e, cc_one_eq_deriv hρ hdiff, hq.deriv, ← hΦ₀]
    simp only [sub_zero, add_zero, mul_one]
    field_simp
    ring
  have hΦ₀v : Φ₀ = 1 / 2 + ε * ly * (36271 / 75000 : ℂ) := by rw [hΦ₀, Taper78.BHB.MTP.PhiN_zero hly]
  have hΦ₁v : Φ₁ = -(ly * (10979 / 75000 : ℂ) + ε * ly ^ 2 * (3969 / 20000 : ℂ)) := by
    rw [hΦ₁, Taper78.BHB.MTP.deriv_PhiN_zero hly]
  rw [cc_congr hρ.le 1 inner, LR2.cc_one_affine hρ hε', hΦ₁v, hb₀]
  field_simp
  ring
end BHB.MTP
namespace BHB.MTP
open BHB.MT
theorem _root_.Taper78.BHB.MTP.cc_G1_alpha_w {ly ρ : ℝ} (hly : 0 < ly) (hρ : 0 < ρ) {ε : ℂ} (hε : 3 * ρ ≤ ‖ε‖) :
    cc ρ 1 (fun α => cc ρ 1 (fun w => Taper78.BHB.MTP.G1 ly ε α 0 w)) = 2 * ly * (36271 / 75000 : ℂ) / ε ^ 3 := by
  have hε' : ρ < ‖ε‖ := by linarith
  have hε0 : ε ≠ 0 := LR2.ne_zero_of_lt_norm hρ.le hε'
  have inner : ∀ α : ℂ, ‖α‖ = ρ → cc ρ 1 (fun w => Taper78.BHB.MTP.G1 ly ε α 0 w)
      = (ly * (36271 / 75000 : ℂ) / ε ^ 2) * ((-ε + α * 1) / (ε + α)) := by
    intro α hα
    have hεα : ε + α ≠ 0 := LR2.add_ne_zero_of_norm_le hε' hα.le
    have e : (fun w => Taper78.BHB.MTP.G1 ly ε α 0 w) = fun w =>
        ((3007 / 2500 : ℂ) / ly + ε / 2 + α * (1 / 2 + ε * ly * (36271 / 75000 : ℂ))) / (ε * (ε + α) * ε)
          + w * (ly * (36271 / 75000 : ℂ) * (α - ε) / (ε * (ε + α) * ε)
            + w * (-(ly * (36271 / 75000 : ℂ)) / (ε * (ε + α) * ε))) := by
      funext w
      rw [Taper78.BHB.MTP.G1_nu_zero hly]
      ring
    rw [e, LR2.cc_one_quad hρ]
    field_simp
    ring
  rw [cc_congr hρ.le 1 inner, LR2.cc_one_affine hρ hε']
  field_simp
  ring
end BHB.MTP
namespace BHB.MTP
open BHB.MT
theorem _root_.Taper78.BHB.MTP.DDc_Glead {ly ρ : ℝ} (hly : 0 < ly) (hρ : 0 < ρ) {ε : ℂ} (hε : 3 * ρ ≤ ‖ε‖) :
    DDc ρ (fun α ν β w => Zl ε α ν β * Taper78.BHB.MTP.SSlead ly ε α ν β w) = Taper78.BHB.MTP.Xi ly ε := by
  have h0 : ‖(0 : ℂ)‖ ≤ ρ := by simpa using hρ.le
  have hε0 : ε ≠ 0 := by
    intro h
    rw [h, norm_zero] at hε
    linarith
  have e1 : cc ρ 2 (fun α => cc ρ 1 (fun β => Zl ε α 0 β * Taper78.BHB.MTP.SSlead ly ε α 0 β 0))
      = cc ρ 2 (fun α => -1 * Taper78.BHB.MTP.G1 ly ε α 0 0) :=
    cc_congr hρ.le 2 fun α hα => by
      rw [Taper78.BHB.MTP.cc_beta_Glead hly hρ hε hα.le h0 h0]
      ring
  have e2 : cc ρ 1 (fun α => cc ρ 1 (fun ν => cc ρ 1 (fun β => Zl ε α ν β * Taper78.BHB.MTP.SSlead ly ε α ν β 0)))
      = cc ρ 1 (fun α => -1 * cc ρ 1 (fun ν => Taper78.BHB.MTP.G1 ly ε α ν 0)) :=
    cc_congr hρ.le 1 fun α hα => by
      rw [← cc_const_mul]
      exact cc_congr hρ.le 1 fun ν hν => by
        rw [Taper78.BHB.MTP.cc_beta_Glead hly hρ hε hα.le hν.le h0]
        ring
  have e3 : cc ρ 1 (fun α => cc ρ 1 (fun w => cc ρ 1 (fun β => Zl ε α 0 β * Taper78.BHB.MTP.SSlead ly ε α 0 β w)))
      = cc ρ 1 (fun α => -1 * cc ρ 1 (fun w => Taper78.BHB.MTP.G1 ly ε α 0 w)) :=
    cc_congr hρ.le 1 fun α hα => by
      rw [← cc_const_mul]
      exact cc_congr hρ.le 1 fun w hw => by
        rw [Taper78.BHB.MTP.cc_beta_Glead hly hρ hε hα.le h0 hw.le]
        ring
  unfold DDc
  rw [e1, e2, e3, cc_const_mul, cc_const_mul, cc_const_mul, Taper78.BHB.MTP.cc_G1_alpha_sq hly hρ hε,
    Taper78.BHB.MTP.cc_G1_alpha_nu hly hρ hε, Taper78.BHB.MTP.cc_G1_alpha_w hly hρ hε]
  unfold Taper78.BHB.MTP.Xi
  have hly0 : (ly : ℂ) ≠ 0 := by exact_mod_cast hly.ne'
  field_simp
  ring
end BHB.MTP
end
end Src_Taper78PrimeLeading
section Src_Taper78PrimeContour
noncomputable section
open MeasureTheory Complex
open scoped BigOperators ArithmeticFunction ArithmeticFunction.Moebius Nat Real
set_option Elab.async false
namespace BHB.MTP.LB
open BHB.MT
theorem _root_.Taper78.BHB.MTP.LB.continuous_Ppoly : Continuous Taper78.BHB.Ppoly := by
  unfold Taper78.BHB.Ppoly LowBand.taper78
  fun_prop
end BHB.MTP.LB
namespace BHB.MTP.LB
open BHB.MT
theorem _root_.Taper78.BHB.MTP.LB.continuous_dPpoly : Continuous Taper78.BHB.MT.dPpoly := by
  unfold Taper78.BHB.MT.dPpoly
  fun_prop
end BHB.MTP.LB
namespace BHB.MTP
open BHB.MT
theorem _root_.Taper78.BHB.MTP.continuous_QQm_joint (ly : ℝ) :
    Continuous (fun x : (ℂ × ℂ × ℂ × ℂ × ℂ) × ℝ =>
      Taper78.BHB.MTP.QQm ly x.1.1 x.1.2.1 x.1.2.2.1 x.1.2.2.2.1 x.1.2.2.2.2 x.2) := by
  have hf : Continuous (Function.uncurry (fun (x : (ℂ × ℂ × ℂ × ℂ × ℂ) × ℝ) (v : ℝ) =>
      ((Taper78.BHB.MT.dPpoly ((x.2 - v) / ly) : ℝ) : ℂ)
        * Dker x.1.1 x.1.2.1 x.1.2.2.1 x.1.2.2.2.1 x.1.2.2.2.2 v)) := by
    have hg1 : Continuous (fun p : ((ℂ × ℂ × ℂ × ℂ × ℂ) × ℝ) × ℝ => (p.1.2 - p.2) / ly) := by
      fun_prop
    have h1 : Continuous (fun p : ((ℂ × ℂ × ℂ × ℂ × ℂ) × ℝ) × ℝ =>
        ((Taper78.BHB.MT.dPpoly ((p.1.2 - p.2) / ly) : ℝ) : ℂ)) :=
      Complex.continuous_ofReal.comp (Taper78.BHB.MTP.LB.continuous_dPpoly.comp hg1)
    have hg : Continuous (fun p : ((ℂ × ℂ × ℂ × ℂ × ℂ) × ℝ) × ℝ =>
        ((p.1.1, p.2) : (ℂ × ℂ × ℂ × ℂ × ℂ) × ℝ)) := by
      fun_prop
    have h2 := continuous_Dker_joint.comp hg
    exact h1.mul h2
  have hI : Continuous (fun x : (ℂ × ℂ × ℂ × ℂ × ℂ) × ℝ =>
      ∫ v in (0 : ℝ)..x.2, ((Taper78.BHB.MT.dPpoly ((x.2 - v) / ly) : ℝ) : ℂ)
        * Dker x.1.1 x.1.2.1 x.1.2.2.1 x.1.2.2.2.1 x.1.2.2.2.2 v) :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous hf continuous_snd
  have hg0 : Continuous (fun x : (ℂ × ℂ × ℂ × ℂ × ℂ) × ℝ => x.2 / ly) := by fun_prop
  have h0 : Continuous (fun x : (ℂ × ℂ × ℂ × ℂ × ℂ) × ℝ => ((Taper78.BHB.MT.dPpoly (x.2 / ly) : ℝ) : ℂ)) :=
    Complex.continuous_ofReal.comp (Taper78.BHB.MTP.LB.continuous_dPpoly.comp hg0)
  exact continuous_const.mul (h0.add hI)
end BHB.MTP
namespace BHB.MTP
open BHB.MT
theorem _root_.Taper78.BHB.MTP.continuous_SSlead (ly : ℝ) :
    Continuous (fun x : ℂ × ℂ × ℂ × ℂ × ℂ => Taper78.BHB.MTP.SSlead ly x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2) := by
  have hA : Continuous (fun p : (ℂ × ℂ × ℂ × ℂ × ℂ) × ℝ =>
      Taper78.BHB.MTP.AAm ly (p.1.1 + p.1.2.2.2.2) p.2) := by
    have hg : Continuous (fun p : (ℂ × ℂ × ℂ × ℂ × ℂ) × ℝ => p.2 / ly) := by fun_prop
    have h1 : Continuous (fun p : (ℂ × ℂ × ℂ × ℂ × ℂ) × ℝ =>
        ((Taper78.BHB.MT.dPpoly (p.2 / ly) / ly : ℝ) : ℂ)) :=
      Complex.continuous_ofReal.comp ((Taper78.BHB.MTP.LB.continuous_dPpoly.comp hg).div_const ly)
    have h2 : Continuous (fun p : (ℂ × ℂ × ℂ × ℂ × ℂ) × ℝ => ((Taper78.BHB.Ppoly (p.2 / ly) : ℝ) : ℂ)) :=
      Complex.continuous_ofReal.comp (Taper78.BHB.MTP.LB.continuous_Ppoly.comp hg)
    have h3 : Continuous (fun p : (ℂ × ℂ × ℂ × ℂ × ℂ) × ℝ => p.1.1 + p.1.2.2.2.2) := by
      fun_prop
    exact h1.add (h3.mul h2)
  have hf : Continuous (Function.uncurry (fun (x : ℂ × ℂ × ℂ × ℂ × ℂ) (V : ℝ) =>
      Taper78.BHB.MTP.AAm ly (x.1 + x.2.2.2.2) V * Taper78.BHB.MTP.QQm ly x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2 V)) :=
    hA.mul (Taper78.BHB.MTP.continuous_QQm_joint ly)
  exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hf 0 ly
end BHB.MTP
namespace BHB.MTP
open BHB.MT
theorem _root_.Taper78.BHB.MTP.continuousOn_Glead_kernel {ρ : ℝ} (hρ : 0 < ρ) (ly L₀ : ℝ) :
    ContinuousOn (fun x : ℂ × ℂ × ℂ × ℂ × ℂ =>
        exp (x.1 * (L₀ : ℂ)) * (Zl x.1 x.2.1 x.2.2.1 x.2.2.2.1
          * Taper78.BHB.MTP.SSlead ly x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2))
      (sqBdy (4 * ρ) ×ˢ polyD ρ) := by
  have hS : Continuous (fun x : ℂ × ℂ × ℂ × ℂ × ℂ =>
      Taper78.BHB.MTP.SSlead ly x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2) := Taper78.BHB.MTP.continuous_SSlead ly
  have hE : Continuous (fun x : ℂ × ℂ × ℂ × ℂ × ℂ => exp (x.1 * (L₀ : ℂ))) := by fun_prop
  have hZ : ContinuousOn (fun x : ℂ × ℂ × ℂ × ℂ × ℂ => Zl x.1 x.2.1 x.2.2.1 x.2.2.2.1)
      (sqBdy (4 * ρ) ×ˢ polyD ρ) := by
    unfold Zl
    apply ContinuousOn.div (by fun_prop) (by fun_prop)
    intro x hx
    obtain ⟨hε, hp⟩ := hx
    obtain ⟨hα, hν, hβ, -⟩ := hp
    have h4 : 4 * ρ ≤ ‖x.1‖ := norm_ge_of_mem_sqBdy hε
    have hνβ : ‖x.2.2.1 + x.2.2.2.1‖ < ‖x.1‖ :=
      lt_of_le_of_lt (norm_add_le _ _) (by linarith)
    have n1 : x.1 ≠ 0 := by
      intro h0
      rw [h0, norm_zero] at h4
      linarith
    have n2 : x.1 + x.2.1 ≠ 0 := LI.add_ne_zero_of_norm_lt (by linarith)
    have n3 : x.1 + x.2.2.1 + x.2.2.2.1 ≠ 0 := by
      rw [add_assoc]
      exact LI.add_ne_zero_of_norm_lt hνβ
    exact mul_ne_zero (mul_ne_zero n1 n2) n3
  exact hE.continuousOn.mul (hZ.mul hS.continuousOn)
end BHB.MTP
namespace BHB.MTP
open BHB.MT
theorem _root_.Taper78.BHB.MTP.JJlead_eq (κ θ T : ℝ) :
    Taper78.BHB.MTP.JJlead κ θ T = fun α ν β w => ((κ : ℂ) * (2 * π * I)⁻¹) * sqInt (4 * rhoT T) (fun ε =>
      exp (ε * (L0 T : ℝ)) * (Zl ε α ν β * Taper78.BHB.MTP.SSlead (Real.log (ymol θ T)) ε α ν β w)) := by
  funext α ν β w
  unfold Taper78.BHB.MTP.JJlead
  ring
end BHB.MTP
namespace BHB.MTP
open BHB.MT
theorem _root_.Taper78.BHB.MTP.polyCont_JJlead (κ θ : ℝ) {T : ℝ} (hT : 1 < T) : PolyCont (rhoT T) (Taper78.BHB.MTP.JJlead κ θ T) := by
  have hρ := rhoT_pos hT
  rw [Taper78.BHB.MTP.JJlead_eq]
  exact (polyCont_sqInt (by positivity)
    (Taper78.BHB.MTP.continuousOn_Glead_kernel hρ (Real.log (ymol θ T)) (L0 T))).const_mul _
end BHB.MTP
namespace BHB.MTP
open BHB.MT
theorem _root_.Taper78.BHB.MTP.DDc_JJlead (κ : ℝ) {θ : ℝ} (hθ : 0 < θ) {T : ℝ} (hT : 1 < T) :
    DDc (rhoT T) (Taper78.BHB.MTP.JJlead κ θ T) = (κ : ℂ) * (Taper78.BHB.MTP.leadPoly (L0 T) (Real.log (ymol θ T)) : ℂ) := by
  have hρ := rhoT_pos hT
  have hr : (0 : ℝ) < 4 * rhoT T := by positivity
  have hly : 0 < Real.log (ymol θ T) := by
    rw [log_ymol (by linarith) θ]
    exact mul_pos hθ (Real.log_pos hT)
  rw [Taper78.BHB.MTP.JJlead_eq, DDc_const_mul,
    DDc_sqInt hρ hr.le (Taper78.BHB.MTP.continuousOn_Glead_kernel hρ (Real.log (ymol θ T)) (L0 T))]
  have e : sqInt (4 * rhoT T) (fun ε => DDc (rhoT T) (fun α ν β w =>
        exp (ε * (L0 T : ℝ)) * (Zl ε α ν β * Taper78.BHB.MTP.SSlead (Real.log (ymol θ T)) ε α ν β w)))
      = sqInt (4 * rhoT T) (fun ε => exp (ε * (L0 T : ℝ)) * Taper78.BHB.MTP.Xi (Real.log (ymol θ T)) ε) := by
    apply sqInt_congr hr.le
    intro ε hε
    have h4 : 4 * rhoT T ≤ ‖ε‖ := norm_ge_of_mem_sqBdy hε
    rw [DDc_const_mul, Taper78.BHB.MTP.DDc_Glead hly hρ (by linarith)]
  rw [e, mul_assoc, Taper78.BHB.MTP.sqInt_exp_Xi hr hly.ne']
end BHB.MTP
end
end Src_Taper78PrimeContour
section Src_Taper78PrimeBounds
noncomputable section
open MeasureTheory Complex
open scoped BigOperators ArithmeticFunction ArithmeticFunction.Moebius Nat Real
set_option Elab.async false
namespace BHB.MTP.LB
open BHB.MT
theorem _root_.Taper78.BHB.MTP.LB.dPpoly_sub_div (ly V v : ℝ) : Taper78.BHB.MT.dPpoly ((V - v) / ly) = Taper78.BHB.MT.dPpoly (V / ly) + 1.56*v / ly := by
  unfold Taper78.BHB.MT.dPpoly
  ring
end BHB.MTP.LB
namespace BHB.MTP.LB
open BHB.MT
theorem _root_.Taper78.BHB.MTP.LB.dPpoly_add_div (ly V : ℝ) : Taper78.BHB.MT.dPpoly (V / ly) + 1.56*V / ly = 1.78 := by
  unfold Taper78.BHB.MT.dPpoly
  ring
end BHB.MTP.LB
namespace BHB.MTP.LB
open BHB.MT
theorem _root_.Taper78.BHB.MTP.LB.hasDerivAt_dPpoly_div (ly V : ℝ) :
    HasDerivAt (fun V : ℝ => Taper78.BHB.MT.dPpoly (V / ly)) (-(1.56 / ly)) V := by
  have h := (Taper78.BHB.MT.hasDerivAt_dPpoly (V / ly)).comp V ((hasDerivAt_id V).div_const ly)
  exact h.congr_deriv (by ring)
end BHB.MTP.LB
namespace BHB.MTP.LB
open BHB.MT
theorem _root_.Taper78.BHB.MTP.LB.hasDerivAt_Ppoly_div (ly V : ℝ) :
    HasDerivAt (fun V : ℝ => Taper78.BHB.Ppoly (V / ly)) (Taper78.BHB.MT.dPpoly (V / ly) / ly) V := by
  have h := (Taper78.BHB.MT.hasDerivAt_Ppoly (V / ly)).comp V ((hasDerivAt_id V).div_const ly)
  exact h.congr_deriv (by ring)
end BHB.MTP.LB
namespace BHB.MTP.LB
open BHB.MT
theorem _root_.Taper78.BHB.MTP.LB.hasDerivAt_AAm_aux (ly : ℝ) (lam : ℂ) (V : ℝ) :
    HasDerivAt (Taper78.BHB.MTP.AAm ly lam)
      (((-1.56 / ly ^ 2 : ℝ) : ℂ) + lam * ((Taper78.BHB.MT.dPpoly (V / ly) / ly : ℝ) : ℂ)) V := by
  have h1 : HasDerivAt (fun V : ℝ => Taper78.BHB.MT.dPpoly (V / ly) / ly) (-1.56 / ly ^ 2) V :=
    ((Taper78.BHB.MTP.LB.hasDerivAt_dPpoly_div ly V).div_const ly).congr_deriv (by ring)
  have h2 := Taper78.BHB.MTP.LB.hasDerivAt_Ppoly_div ly V
  have hfun : Taper78.BHB.MTP.AAm ly lam = fun V : ℝ =>
      ((Taper78.BHB.MT.dPpoly (V / ly) / ly : ℝ) : ℂ) + lam * ((Taper78.BHB.Ppoly (V / ly) : ℝ) : ℂ) := rfl
  rw [hfun]
  exact h1.ofReal_comp.fun_add (h2.ofReal_comp.const_mul lam)
end BHB.MTP.LB
namespace BHB.MTP
open BHB.MT
theorem _root_.Taper78.BHB.MTP.hasDerivAt_AAm (ly : ℝ) (lam : ℂ) (V : ℝ) :
    HasDerivAt (Taper78.BHB.MTP.AAm ly lam) (((-1.56 / ly ^ 2 : ℝ) : ℂ) + lam * ((Taper78.BHB.MT.dPpoly (V / ly) / ly : ℝ) : ℂ)) V :=
  Taper78.BHB.MTP.LB.hasDerivAt_AAm_aux ly lam V
end BHB.MTP
namespace BHB.MTP
open BHB.MT
theorem _root_.Taper78.BHB.MTP.norm_AAm_le {ly : ℝ} (hly : 1 ≤ ly) {lam : ℂ} (hlam : ‖lam‖ * ly ≤ 1) {V : ℝ}
    (hV : V ∈ Set.Icc 0 ly) : ‖Taper78.BHB.MTP.AAm ly lam V‖ ≤ 3 / ly := by
  have hly0 : 0 < ly := by linarith
  obtain ⟨hx0, hx1⟩ := LB.div_mem hly0 hV
  obtain ⟨hd0, hd1⟩ := Taper78.BHB.MT.dPpoly_mem hx0 hx1
  obtain ⟨hp0, hp1⟩ := Taper78.BHB.MT.Ppoly_mem hx0 hx1
  have hlam' : ‖lam‖ ≤ 1 / ly := by
    rw [le_div_iff₀ hly0]
    exact hlam
  have h1 : ‖((Taper78.BHB.MT.dPpoly (V / ly) / ly : ℝ) : ℂ)‖ ≤ 2 / ly := by
    rw [Complex.norm_of_nonneg (div_nonneg hd0 hly0.le)]
    exact div_le_div_of_nonneg_right hd1 hly0.le
  have h2 : ‖lam * ((Taper78.BHB.Ppoly (V / ly) : ℝ) : ℂ)‖ ≤ 1 / ly := by
    rw [norm_mul, Complex.norm_of_nonneg hp0]
    calc ‖lam‖ * Taper78.BHB.Ppoly (V / ly) ≤ 1 / ly * 1 :=
          mul_le_mul hlam' hp1 hp0 (by positivity)
      _ = 1 / ly := mul_one _
  have h3 : (2 : ℝ) / ly + 1 / ly ≤ 3 / ly := by
    rw [← add_div]
    exact div_le_div_of_nonneg_right (by norm_num) hly0.le
  unfold Taper78.BHB.MTP.AAm
  exact (norm_add_le _ _).trans ((add_le_add h1 h2).trans h3)
end BHB.MTP
namespace BHB.MTP
open BHB.MT
theorem _root_.Taper78.BHB.MTP.norm_deriv_AAm_le {ly : ℝ} (hly : 1 ≤ ly) {lam : ℂ} (hlam : ‖lam‖ * ly ≤ 1) {V : ℝ}
    (hV : V ∈ Set.Icc 0 ly) : ‖deriv (Taper78.BHB.MTP.AAm ly lam) V‖ ≤ 4 / ly ^ 2 := by
  have hly0 : 0 < ly := by linarith
  obtain ⟨hx0, hx1⟩ := LB.div_mem hly0 hV
  obtain ⟨hd0, hd1⟩ := Taper78.BHB.MT.dPpoly_mem hx0 hx1
  have hlam' : ‖lam‖ ≤ 1 / ly := by
    rw [le_div_iff₀ hly0]
    exact hlam
  rw [(Taper78.BHB.MTP.hasDerivAt_AAm ly lam V).deriv]
  have h1 : ‖((-1.56 / ly ^ 2 : ℝ) : ℂ)‖ ≤ 1.56 / ly ^ 2 := by
    rw [Complex.norm_real, Real.norm_eq_abs, neg_div, abs_neg,
      abs_of_nonneg (by positivity : (0 : ℝ) ≤ 1.56 / ly ^ 2)]
  have h2 : ‖lam * ((Taper78.BHB.MT.dPpoly (V / ly) / ly : ℝ) : ℂ)‖ ≤ 2 / ly ^ 2 := by
    rw [norm_mul, Complex.norm_of_nonneg (div_nonneg hd0 hly0.le)]
    calc ‖lam‖ * (Taper78.BHB.MT.dPpoly (V / ly) / ly) ≤ 1 / ly * (2 / ly) :=
          mul_le_mul hlam' (div_le_div_of_nonneg_right hd1 hly0.le)
            (div_nonneg hd0 hly0.le) (by positivity)
      _ = 2 / ly ^ 2 := by
          field_simp
  have h3 : (1.56 : ℝ) / ly ^ 2 + 2 / ly ^ 2 ≤ 4 / ly ^ 2 := by
    rw [← add_div]
    exact div_le_div_of_nonneg_right (by norm_num) (by positivity)
  exact (norm_add_le _ _).trans ((add_le_add h1 h2).trans h3)
end BHB.MTP
namespace BHB.MTP.LB
open BHB.MT
theorem _root_.Taper78.BHB.MTP.LB.QQm_eq (ly : ℝ) (ε α ν β w : ℂ) (V : ℝ) :
    Taper78.BHB.MTP.QQm ly ε α ν β w V = ((1 / ly : ℝ) : ℂ) * (((Taper78.BHB.MT.dPpoly (V / ly) : ℝ) : ℂ)
      + ((Taper78.BHB.MT.dPpoly (V / ly) : ℝ) : ℂ) * (∫ v in (0 : ℝ)..V, Dker ε α ν β w v)
      + ((1.56 / ly : ℝ) : ℂ) * ∫ v in (0 : ℝ)..V, (v : ℂ) * Dker ε α ν β w v) := by
  have hD := continuous_Dker ε α ν β w
  have hD1 : Continuous (fun v : ℝ => (v : ℂ) * Dker ε α ν β w v) :=
    Complex.continuous_ofReal.mul hD
  have hi1 : IntervalIntegrable
      (fun v : ℝ => ((Taper78.BHB.MT.dPpoly (V / ly) : ℝ) : ℂ) * Dker ε α ν β w v) volume 0 V :=
    (continuous_const.mul hD).intervalIntegrable _ _
  have hi2 : IntervalIntegrable
      (fun v : ℝ => ((1.56 / ly : ℝ) : ℂ) * ((v : ℂ) * Dker ε α ν β w v)) volume 0 V :=
    (continuous_const.mul hD1).intervalIntegrable _ _
  have hint : (∫ v in (0 : ℝ)..V, ((Taper78.BHB.MT.dPpoly ((V - v) / ly) : ℝ) : ℂ) * Dker ε α ν β w v)
      = ((Taper78.BHB.MT.dPpoly (V / ly) : ℝ) : ℂ) * (∫ v in (0 : ℝ)..V, Dker ε α ν β w v)
        + ((1.56 / ly : ℝ) : ℂ) * ∫ v in (0 : ℝ)..V, (v : ℂ) * Dker ε α ν β w v := by
    calc (∫ v in (0 : ℝ)..V, ((Taper78.BHB.MT.dPpoly ((V - v) / ly) : ℝ) : ℂ) * Dker ε α ν β w v)
        = ∫ v in (0 : ℝ)..V, (((Taper78.BHB.MT.dPpoly (V / ly) : ℝ) : ℂ) * Dker ε α ν β w v
            + ((1.56 / ly : ℝ) : ℂ) * ((v : ℂ) * Dker ε α ν β w v)) := by
          refine intervalIntegral.integral_congr fun v _ => ?_
          show ((Taper78.BHB.MT.dPpoly ((V - v) / ly) : ℝ) : ℂ) * Dker ε α ν β w v
            = ((Taper78.BHB.MT.dPpoly (V / ly) : ℝ) : ℂ) * Dker ε α ν β w v
              + ((1.56 / ly : ℝ) : ℂ) * ((v : ℂ) * Dker ε α ν β w v)
          rw [Taper78.BHB.MTP.LB.dPpoly_sub_div]
          push_cast
          ring
      _ = _ := by
          rw [intervalIntegral.integral_add hi1 hi2, intervalIntegral.integral_const_mul,
            intervalIntegral.integral_const_mul]
  unfold Taper78.BHB.MTP.QQm
  rw [hint]
  ring
end BHB.MTP.LB
namespace BHB.MTP.LB
open BHB.MT
theorem _root_.Taper78.BHB.MTP.LB.hasDerivAt_QQm_aux (ly : ℝ) (ε α ν β w : ℂ) (V : ℝ) :
    HasDerivAt (Taper78.BHB.MTP.QQm ly ε α ν β w)
      ((1 / ly : ℝ) * (((-1.56 / ly : ℝ) : ℂ) + (1.78 : ℂ) * Dker ε α ν β w V
        - ((1.56 / ly : ℝ) : ℂ) * ∫ v in (0 : ℝ)..V, Dker ε α ν β w v)) V := by
  have hD := continuous_Dker ε α ν β w
  have hI0 := hasDerivAt_primitive_Dker ε α ν β w V
  have hD1 : Continuous (fun v : ℝ => (v : ℂ) * Dker ε α ν β w v) :=
    Complex.continuous_ofReal.mul hD
  have hI1 : HasDerivAt (fun V : ℝ => ∫ v in (0 : ℝ)..V, (v : ℂ) * Dker ε α ν β w v)
      ((V : ℂ) * Dker ε α ν β w V) V :=
    (hD1.integral_hasStrictDerivAt 0 V).hasDerivAt
  have hP : HasDerivAt (fun V : ℝ => ((Taper78.BHB.MT.dPpoly (V / ly) : ℝ) : ℂ)) ((-(1.56 / ly) : ℝ) : ℂ) V :=
    (Taper78.BHB.MTP.LB.hasDerivAt_dPpoly_div ly V).ofReal_comp
  have hfun : Taper78.BHB.MTP.QQm ly ε α ν β w = fun V : ℝ => ((1 / ly : ℝ) : ℂ) * (((Taper78.BHB.MT.dPpoly (V / ly) : ℝ) : ℂ)
      + ((Taper78.BHB.MT.dPpoly (V / ly) : ℝ) : ℂ) * (∫ v in (0 : ℝ)..V, Dker ε α ν β w v)
      + ((1.56 / ly : ℝ) : ℂ) * ∫ v in (0 : ℝ)..V, (v : ℂ) * Dker ε α ν β w v) :=
    funext fun V => Taper78.BHB.MTP.LB.QQm_eq ly ε α ν β w V
  rw [hfun]
  have h := ((hP.fun_add (hP.fun_mul hI0)).fun_add
    (hI1.const_mul ((1.56 / ly : ℝ) : ℂ))).const_mul ((1 / ly : ℝ) : ℂ)
  refine h.congr_deriv ?_
  have h32 : ((Taper78.BHB.MT.dPpoly (V / ly) : ℝ) : ℂ) = 1.78 - ((1.56*V / ly : ℝ) : ℂ) := by
    have e : Taper78.BHB.MT.dPpoly (V / ly) = 1.78 - 1.56*V / ly := by linarith [Taper78.BHB.MTP.LB.dPpoly_add_div ly V]
    rw [e]
    push_cast
    ring
  rw [h32]
  push_cast
  ring
end BHB.MTP.LB
namespace BHB.MTP.LB
open BHB.MT
theorem _root_.Taper78.BHB.MTP.LB.norm_integral_dP_Dker_le {ρ ly : ℝ} (hly : 0 < ly) (hρ : 0 < ρ)
    (hρly : ρ * ly ≤ 1 / 100)
    {ε α ν β w : ℂ} (hε : ‖ε‖ ≤ 6 * ρ) (hα : ‖α‖ ≤ ρ) (hν : ‖ν‖ ≤ ρ) (hβ : ‖β‖ ≤ ρ)
    (hw : ‖w‖ ≤ ρ) {V : ℝ} (hV : V ∈ Set.Icc 0 ly) :
    ‖∫ v in (0 : ℝ)..V, ((Taper78.BHB.MT.dPpoly ((V - v) / ly) : ℝ) : ℂ) * Dker ε α ν β w v‖
      ≤ 40 * ρ * V := by
  have h : ‖∫ v in (0 : ℝ)..V, ((Taper78.BHB.MT.dPpoly ((V - v) / ly) : ℝ) : ℂ) * Dker ε α ν β w v‖
      ≤ 2 * (20 * ρ) * |V - 0| := by
    refine intervalIntegral.norm_integral_le_of_norm_le_const fun v hv => ?_
    rw [Set.uIoc_of_le hV.1] at hv
    have hy0 : 0 ≤ (V - v) / ly := div_nonneg (by linarith [hv.2]) hly.le
    have hy1 : (V - v) / ly ≤ 1 := (div_le_one hly).2 (by linarith [hv.1, hV.2])
    obtain ⟨he0, he1⟩ := Taper78.BHB.MT.dPpoly_mem hy0 hy1
    have hDv : ‖Dker ε α ν β w v‖ ≤ 20 * ρ :=
      norm_Dker_le hρ hρly hε hα hν hβ hw ⟨hv.1.le, hv.2.trans hV.2⟩
    rw [norm_mul, Complex.norm_of_nonneg he0]
    exact mul_le_mul he1 hDv (norm_nonneg _) (by norm_num)
  rw [sub_zero, abs_of_nonneg hV.1] at h
  linarith
end BHB.MTP.LB
namespace BHB.MTP
open BHB.MT
theorem _root_.Taper78.BHB.MTP.contDiff_QQm (ly : ℝ) (ε α ν β w : ℂ) : ContDiff ℝ 1 (Taper78.BHB.MTP.QQm ly ε α ν β w) := by
  refine contDiff_one_iff_deriv.2
    ⟨fun V => (Taper78.BHB.MTP.LB.hasDerivAt_QQm_aux ly ε α ν β w V).differentiableAt, ?_⟩
  have hd : deriv (Taper78.BHB.MTP.QQm ly ε α ν β w)
      = fun V : ℝ => ((1 / ly : ℝ) : ℂ) * (((-1.56 / ly : ℝ) : ℂ) + (1.78 : ℂ) * Dker ε α ν β w V
        - ((1.56 / ly : ℝ) : ℂ) * ∫ v in (0 : ℝ)..V, Dker ε α ν β w v) :=
    funext fun V => (Taper78.BHB.MTP.LB.hasDerivAt_QQm_aux ly ε α ν β w V).deriv
  rw [hd]
  exact continuous_const.mul ((continuous_const.add
    (continuous_const.mul (continuous_Dker ε α ν β w))).sub
    (continuous_const.mul (LB.continuous_primitive_Dker ε α ν β w)))
end BHB.MTP
namespace BHB.MTP
open BHB.MT
theorem _root_.Taper78.BHB.MTP.hasDerivAt_QQm (ly : ℝ) (ε α ν β w : ℂ) (V : ℝ) :
    HasDerivAt (Taper78.BHB.MTP.QQm ly ε α ν β w)
      ((1 / ly : ℝ) * (((-1.56 / ly : ℝ) : ℂ) + (1.78 : ℂ) * Dker ε α ν β w V
        - ((1.56 / ly : ℝ) : ℂ) * ∫ v in (0 : ℝ)..V, Dker ε α ν β w v)) V :=
  Taper78.BHB.MTP.LB.hasDerivAt_QQm_aux ly ε α ν β w V
end BHB.MTP
namespace BHB.MTP
open BHB.MT
theorem _root_.Taper78.BHB.MTP.norm_QQm_le {ρ ly : ℝ} (hly : 1 ≤ ly) (hρ : 0 < ρ) (hρly : ρ * ly ≤ 1 / 100)
    {ε α ν β w : ℂ} (hε : ‖ε‖ ≤ 6 * ρ) (hα : ‖α‖ ≤ ρ) (hν : ‖ν‖ ≤ ρ) (hβ : ‖β‖ ≤ ρ)
    (hw : ‖w‖ ≤ ρ) {V : ℝ} (hV : V ∈ Set.Icc 0 ly) : ‖Taper78.BHB.MTP.QQm ly ε α ν β w V‖ ≤ 2 / ly := by
  have hly0 : 0 < ly := by linarith
  obtain ⟨hx0, hx1⟩ := LB.div_mem hly0 hV
  obtain ⟨hd0, hd1⟩ := Taper78.BHB.MT.dPpoly_mem hx0 hx1
  have hint := Taper78.BHB.MTP.LB.norm_integral_dP_Dker_le hly0 hρ hρly hε hα hν hβ hw hV
  have hρV : ρ * V ≤ 1 / 100 := (mul_le_mul_of_nonneg_left hV.2 hρ.le).trans hρly
  have hsum : ‖((Taper78.BHB.MT.dPpoly (V / ly) : ℝ) : ℂ)
      + ∫ v in (0 : ℝ)..V, ((Taper78.BHB.MT.dPpoly ((V - v) / ly) : ℝ) : ℂ) * Dker ε α ν β w v‖ ≤ 2 := by
    refine (norm_add_le _ _).trans ?_
    rw [Complex.norm_of_nonneg hd0]
    have hx : ρ*V ≤ (1/100)*(V/ly) := by
      have hu := mul_le_mul_of_nonneg_right ((le_div_iff₀ hly0).mpr hρly) hV.1
      linarith only [hu,show (1/100:ℝ)/ly*V=(1/100)*(V/ly) by ring]
    unfold Taper78.BHB.MT.dPpoly at hint ⊢
    nlinarith only [hint,hx,hx0]
  unfold Taper78.BHB.MTP.QQm
  rw [norm_mul, Complex.norm_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / ly)]
  calc 1 / ly * ‖((Taper78.BHB.MT.dPpoly (V / ly) : ℝ) : ℂ)
        + ∫ v in (0 : ℝ)..V, ((Taper78.BHB.MT.dPpoly ((V - v) / ly) : ℝ) : ℂ) * Dker ε α ν β w v‖
      ≤ 1 / ly * 2 := mul_le_mul_of_nonneg_left hsum (by positivity)
    _ = 2 / ly := by ring
end BHB.MTP
namespace BHB.MTP
open BHB.MT
theorem _root_.Taper78.BHB.MTP.norm_deriv_QQm_le {ρ ly : ℝ} (hly : 1 ≤ ly) (hρ : 0 < ρ) (hρly : ρ * ly ≤ 1 / 100)
    {ε α ν β w : ℂ} (hε : ‖ε‖ ≤ 6 * ρ) (hα : ‖α‖ ≤ ρ) (hν : ‖ν‖ ≤ ρ) (hβ : ‖β‖ ≤ ρ)
    (hw : ‖w‖ ≤ ρ) {V : ℝ} (hV : V ∈ Set.Icc 0 ly) :
    ‖deriv (Taper78.BHB.MTP.QQm ly ε α ν β w) V‖ ≤ 3 / ly ^ 2 := by
  have hly0 : 0 < ly := by linarith
  have ht0 : (0 : ℝ) ≤ 1 / ly := by positivity
  have hI0 := LB.norm_primitive_Dker_le hρ hρly hε hα hν hβ hw hV
  have hDV : ‖Dker ε α ν β w V‖ ≤ 20 * ρ := norm_Dker_le hρ hρly hε hα hν hβ hw hV
  have hρV : ρ * V ≤ 1 / 100 := (mul_le_mul_of_nonneg_left hV.2 hρ.le).trans hρly
  have hρ' : ρ ≤ 1 / 100 * (1 / ly) := by
    rw [← div_eq_mul_one_div, le_div_iff₀ hly0]
    exact hρly
  rw [(Taper78.BHB.MTP.hasDerivAt_QQm ly ε α ν β w V).deriv]
  have h1 : ‖((-1.56 / ly : ℝ) : ℂ)‖ = 1.56 / ly := by
    rw [Complex.norm_real, Real.norm_eq_abs, neg_div, abs_neg, abs_of_nonneg (by positivity)]
  have h2 : ‖(1.78 : ℂ) * Dker ε α ν β w V‖ ≤ 1.78 * (20 * ρ) := by
    have e : ‖(1.78 : ℂ)‖ = 1.78 := by
      rw [show (1.78 : ℂ) = ((1.78 : ℝ) : ℂ) by push_cast; ring,
        Complex.norm_of_nonneg (by norm_num)]
    rw [norm_mul, e]
    exact mul_le_mul_of_nonneg_left hDV (by norm_num)
  have h3 : ‖((1.56 / ly : ℝ) : ℂ) * ∫ v in (0 : ℝ)..V, Dker ε α ν β w v‖
      ≤ 1.56 / ly * (20 * ρ * V) := by
    rw [norm_mul, Complex.norm_of_nonneg (by positivity)]
    exact mul_le_mul_of_nonneg_left hI0 (by positivity)
  have h4 : 1.56 / ly * (20 * ρ * V) ≤ 1.56 / ly * (20 / 100) :=
    mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have hsum : ‖((-1.56 / ly : ℝ) : ℂ) + (1.78 : ℂ) * Dker ε α ν β w V
      - ((1.56 / ly : ℝ) : ℂ) * ∫ v in (0 : ℝ)..V, Dker ε α ν β w v‖ ≤ 3 * (1 / ly) := by
    refine (norm_sub_le _ _).trans ?_
    have h12 := norm_add_le ((-1.56 / ly : ℝ) : ℂ) ((1.78 : ℂ) * Dker ε α ν β w V)
    refine (add_le_add (h12.trans (add_le_add h1.le h2)) (h3.trans h4)).trans ?_
    rw [show 1.56/ly = 1.56*(1/ly) by ring]
    linarith only [hρ',ht0]
  rw [norm_mul, Complex.norm_of_nonneg ht0]
  calc 1 / ly * ‖((-1.56 / ly : ℝ) : ℂ) + (1.78 : ℂ) * Dker ε α ν β w V
        - ((1.56 / ly : ℝ) : ℂ) * ∫ v in (0 : ℝ)..V, Dker ε α ν β w v‖
      ≤ 1 / ly * (3 * (1 / ly)) := mul_le_mul_of_nonneg_left hsum ht0
    _ = 3 / ly ^ 2 := by ring
end BHB.MTP
namespace BHB.MTP
open BHB.MT
theorem _root_.Taper78.BHB.MTP.SSlead_eq_integral_reflect (ly : ℝ) (ε α ν β w : ℂ) :
    Taper78.BHB.MTP.SSlead ly ε α ν β w
      = ∫ u in (0 : ℝ)..ly, Taper78.BHB.MTP.AAm ly (ε + w) (ly - u) * Taper78.BHB.MTP.QQm ly ε α ν β w (ly - u) := by
  have h := intervalIntegral.integral_comp_sub_left (a := (0 : ℝ)) (b := ly)
    (fun V : ℝ => Taper78.BHB.MTP.AAm ly (ε + w) V * Taper78.BHB.MTP.QQm ly ε α ν β w V) ly
  rw [sub_self, sub_zero] at h
  exact h.symm
end BHB.MTP
namespace BHB.MTP
open BHB.MT
theorem _root_.Taper78.BHB.MTP.norm_SSlead_le {ρ ly : ℝ} (hly : 1 ≤ ly) (hρ : 0 < ρ) (hρly : ρ * ly ≤ 1 / 100)
    {ε α ν β w : ℂ} (hε : ‖ε‖ ≤ 6 * ρ) (hα : ‖α‖ ≤ ρ) (hν : ‖ν‖ ≤ ρ) (hβ : ‖β‖ ≤ ρ)
    (hw : ‖w‖ ≤ ρ) : ‖Taper78.BHB.MTP.SSlead ly ε α ν β w‖ ≤ 6 / ly := by
  have hly0 : 0 < ly := by linarith
  have hlam : ‖ε + w‖ * ly ≤ 1 := by
    have h1 : ‖ε + w‖ ≤ 7 * ρ := (norm_add_le _ _).trans (by linarith)
    have h2 : ‖ε + w‖ * ly ≤ 7 * ρ * ly := mul_le_mul_of_nonneg_right h1 hly0.le
    linarith
  have h : ‖∫ V in (0 : ℝ)..ly, Taper78.BHB.MTP.AAm ly (ε + w) V * Taper78.BHB.MTP.QQm ly ε α ν β w V‖
      ≤ 3 / ly * (2 / ly) * |ly - 0| := by
    refine intervalIntegral.norm_integral_le_of_norm_le_const fun V hV => ?_
    rw [Set.uIoc_of_le hly0.le] at hV
    have hV' : V ∈ Set.Icc 0 ly := ⟨hV.1.le, hV.2⟩
    rw [norm_mul]
    exact mul_le_mul (Taper78.BHB.MTP.norm_AAm_le hly hlam hV') (Taper78.BHB.MTP.norm_QQm_le hly hρ hρly hε hα hν hβ hw hV')
      (norm_nonneg _) (by positivity)
  rw [sub_zero, abs_of_pos hly0] at h
  unfold Taper78.BHB.MTP.SSlead
  refine h.trans (le_of_eq ?_)
  field_simp
  norm_num
end BHB.MTP
end
end Src_Taper78PrimeBounds
section Src_Taper78PrimeMain
noncomputable section
open MeasureTheory Complex
open scoped BigOperators ArithmeticFunction ArithmeticFunction.Moebius Nat Real
set_option Elab.async false
#retaper
  BHB.MTP.AAn.eq_1
  BHB.MTP.DG.sum_A
  BHB.MTP.DG.sum_B
  BHB.MTP.QQn.eq_1
  BHB.MTP.SS_diag
  BHB.MTP.MainP_eq_DDc
  BHB.MTP.MainPsh_eq
  BHB.MTP.polyCont_MainPsh
  BHB.MTP.SK.Gk
  BHB.MTP.SK.abs_bcoef_le_one
  BHB.MTP.SK.continuousOn_Gk
  BHB.MTP.SK.sqInt_Gk
  BHB.MTP.SK.sum_Gk
  BHB.MTP.SN.Gm
  BHB.MTP.SN.contDiff_Gm
  BHB.MTP.SN.hasDerivAt_Gm
namespace BHB.MTP
open BHB.MT
theorem _root_.Taper78.BHB.MTP.sum_sqInt_eq_JJ (hRH : RiemannHypothesis) (w : Weight) {θ : ℝ} (hθ : 0 < θ)
    (hθ' : θ < 1 / 2) : ∃ T₀ : ℝ, ∀ T ≥ T₀, ∀ α ν β ww : ℂ, ‖α‖ ≤ rhoT T → ‖ν‖ ≤ rhoT T →
      ‖β‖ ≤ rhoT T → ‖ww‖ ≤ rhoT T →
      ∑ k₁ ∈ Krange θ T, ∑ k₂ ∈ Krange θ T, ((Taper78.BHB.bcoef θ T k₁ * Taper78.BHB.bcoef θ T k₂ / k₂ : ℝ) : ℂ) *
          (((k₂ : ℂ) / (k₁ : ℂ)) ^ ww * ((2 * π * I)⁻¹ * sqInt (4 * rhoT T) (fun ε =>
            PhiT w.h (k₂ / Nat.gcd k₁ k₂) ((k₂ : ℝ) * T / (2 * π * k₁)) α ν β (1 + ε))))
        = ((T / (2 * π) : ℝ) : ℂ) * Taper78.BHB.MTP.JJ w.h θ T α ν β ww := by
  refine ⟨3, ?_⟩
  intro T hT α ν β ww hα hν hβ _
  have hT1 : 1 < T := by linarith
  have hT0 : 0 < T := by linarith
  have hρ : 0 < rhoT T := rhoT_pos hT1
  have hρ32 : rhoT T ≤ 1 / 32 := by
    have hL : 1 ≤ Real.log T := by
      rw [Real.le_log_iff_exp_le hT0]
      have := Real.exp_one_lt_d9
      norm_num at this
      linarith
    unfold rhoT
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith
  have hr : (0 : ℝ) ≤ 4 * rhoT T := by positivity
  have hGc : ∀ k₁ ∈ Krange θ T, ∀ k₂ ∈ Krange θ T,
      ContinuousOn (Taper78.BHB.MTP.SK.Gk w.h θ T α ν β ww k₁ k₂) (sqBdy (4 * rhoT T)) := fun k₁ hk₁ k₂ hk₂ =>
    Taper78.BHB.MTP.SK.continuousOn_Gk hRH w hT0 hρ hρ32 hα hν hβ ww (SK.mem_Krange_real hk₁).1
      (SK.mem_Krange_real hk₂).1
  have hGc1 : ∀ k₁ ∈ Krange θ T, ContinuousOn
      (fun ε => ∑ k₂ ∈ Krange θ T, Taper78.BHB.MTP.SK.Gk w.h θ T α ν β ww k₁ k₂ ε) (sqBdy (4 * rhoT T)) :=
    fun k₁ hk₁ => continuousOn_finsetSum _ (hGc k₁ hk₁)
  have hs1 : sqInt (4 * rhoT T)
        (fun ε => ∑ k₁ ∈ Krange θ T, ∑ k₂ ∈ Krange θ T, Taper78.BHB.MTP.SK.Gk w.h θ T α ν β ww k₁ k₂ ε)
      = ∑ k₁ ∈ Krange θ T, ∑ k₂ ∈ Krange θ T, sqInt (4 * rhoT T) (Taper78.BHB.MTP.SK.Gk w.h θ T α ν β ww k₁ k₂) := by
    have a1 := sqInt_finset_sum hr (Krange θ T)
      (f := fun k₁ ε => ∑ k₂ ∈ Krange θ T, Taper78.BHB.MTP.SK.Gk w.h θ T α ν β ww k₁ k₂ ε) hGc1
    refine a1.trans (Finset.sum_congr rfl fun k₁ hk₁ => ?_)
    exact sqInt_finset_sum hr (Krange θ T) (f := fun k₂ => Taper78.BHB.MTP.SK.Gk w.h θ T α ν β ww k₁ k₂)
      (hGc k₁ hk₁)
  have hs2 : sqInt (4 * rhoT T)
        (fun ε => ∑ k₁ ∈ Krange θ T, ∑ k₂ ∈ Krange θ T, Taper78.BHB.MTP.SK.Gk w.h θ T α ν β ww k₁ k₂ ε)
      = ((T / (2 * π) : ℝ) : ℂ) * sqInt (4 * rhoT T) (fun ε => Ht w.h (1 + ε)
          * ((T / (2 * π) : ℝ) : ℂ) ^ ε * Zsh α ν β (1 + ε) * Taper78.BHB.MTP.SS (ymol θ T) ε α ν β ww) := by
    rw [← sqInt_const_mul]
    congr 1
    funext ε
    exact Taper78.BHB.MTP.SK.sum_Gk w.h θ hT0 α ν β ww ε
  calc ∑ k₁ ∈ Krange θ T, ∑ k₂ ∈ Krange θ T, ((Taper78.BHB.bcoef θ T k₁ * Taper78.BHB.bcoef θ T k₂ / k₂ : ℝ) : ℂ) *
          (((k₂ : ℂ) / (k₁ : ℂ)) ^ ww * ((2 * π * I)⁻¹ * sqInt (4 * rhoT T) (fun ε =>
            PhiT w.h (k₂ / Nat.gcd k₁ k₂) ((k₂ : ℝ) * T / (2 * π * k₁)) α ν β (1 + ε))))
      = ∑ k₁ ∈ Krange θ T, ∑ k₂ ∈ Krange θ T,
          (2 * π * I)⁻¹ * sqInt (4 * rhoT T) (Taper78.BHB.MTP.SK.Gk w.h θ T α ν β ww k₁ k₂) :=
        Finset.sum_congr rfl fun k₁ _ => Finset.sum_congr rfl fun k₂ _ =>
          Taper78.BHB.MTP.SK.sqInt_Gk w.h θ T α ν β ww k₁ k₂ (4 * rhoT T)
    _ = (2 * π * I)⁻¹ * ∑ k₁ ∈ Krange θ T, ∑ k₂ ∈ Krange θ T,
          sqInt (4 * rhoT T) (Taper78.BHB.MTP.SK.Gk w.h θ T α ν β ww k₁ k₂) := by
        simp only [Finset.mul_sum]
    _ = ((T / (2 * π) : ℝ) : ℂ) * Taper78.BHB.MTP.JJ w.h θ T α ν β ww := by
        rw [← hs1, hs2]
        unfold Taper78.BHB.MTP.JJ
        ring
end BHB.MTP
namespace BHB.MTP
open BHB.MT
theorem _root_.Taper78.BHB.MTP.main_sum : ∃ C y₀ : ℝ, 0 ≤ C ∧ ∀ y ≥ y₀, ∀ ρ : ℝ, 0 < ρ →
    ρ * Real.log y ≤ 1 / 100 → ∀ ε α ν β w : ℂ, ‖ε‖ ≤ 6 * ρ → ‖α‖ ≤ ρ → ‖ν‖ ≤ ρ → ‖β‖ ≤ ρ →
    ‖w‖ ≤ ρ →
    ‖∑ n ∈ Finset.Icc 1 ⌊y⌋₊, (((μ n : ℝ) ^ 2 / φ n : ℝ) : ℂ)
          * (∏ p ∈ n.primeFactors, tfac ε α ν β p)
          * (Taper78.BHB.MTP.AAm (Real.log y) (ε + w) (Real.log (y / n))
              * Taper78.BHB.MTP.QQm (Real.log y) ε α ν β w (Real.log (y / n)))
        - Taper78.BHB.MTP.SSlead (Real.log y) ε α ν β w‖ ≤ C / Real.log y ^ 2 := by
  obtain ⟨K₀, hK₀⟩ := norm_tfac_sub_one_le
  obtain ⟨C, hC0, hC⟩ := sum_sqfree_weight K₀
  refine ⟨C * 23, Real.exp 1, by positivity, fun y hy ρ hρ hρy ε α ν β w hε hα hν hβ hw => ?_⟩
  have hy0 : 0 < y := lt_of_lt_of_le (Real.exp_pos 1) hy
  have hly : 1 ≤ Real.log y := by
    rw [Real.le_log_iff_exp_le hy0]
    exact hy
  obtain ⟨ly, hlydef⟩ : ∃ ly : ℝ, ly = Real.log y := ⟨_, rfl⟩
  rw [← hlydef] at hly hρy ⊢
  have hly0 : 0 < ly := by linarith
  have hlam : ‖ε + w‖ * ly ≤ 1 := by
    have h1 : ‖ε + w‖ ≤ 7 * ρ := (norm_add_le _ _).trans (by linarith)
    calc ‖ε + w‖ * ly ≤ 7 * ρ * ly := mul_le_mul_of_nonneg_right h1 hly0.le
      _ = 7 * (ρ * ly) := by ring
      _ ≤ 1 := by linarith
  have ht : ∀ p : ℕ, p.Prime → Real.log p ≤ ly →
      ‖tfac ε α ν β p - 1‖ ≤ K₀ * ρ * Real.log p / p := by
    intro p hp hpl
    exact hK₀ ρ p hp hρ ((mul_le_mul_of_nonneg_left hpl hρ.le).trans hρy) ε α ν β hε hα hν hβ
  have hV : ly ∈ Set.Icc 0 ly := ⟨hly0.le, le_rfl⟩
  have hmem : ∀ v ∈ Set.Icc 0 ly, ly - v ∈ Set.Icc 0 ly := by
    intro v hv
    exact ⟨by linarith [hv.2], by linarith [hv.1]⟩
  have hG0 : ∀ v ∈ Set.Icc 0 ly, ‖Taper78.BHB.MTP.SN.Gm ly ε α ν β w v‖ ≤ 6 / ly ^ 2 := by
    intro v hv
    have h1 := Taper78.BHB.MTP.norm_AAm_le hly hlam (hmem v hv)
    have h2 := Taper78.BHB.MTP.norm_QQm_le hly hρ hρy hε hα hν hβ hw (hmem v hv)
    unfold Taper78.BHB.MTP.SN.Gm
    rw [norm_mul]
    calc ‖Taper78.BHB.MTP.AAm ly (ε + w) (ly - v)‖ * ‖Taper78.BHB.MTP.QQm ly ε α ν β w (ly - v)‖
        ≤ 3 / ly * (2 / ly) := mul_le_mul h1 h2 (norm_nonneg _) (by positivity)
      _ = 6 / ly ^ 2 := by
          field_simp
          norm_num
  have hG1 : ∀ v ∈ Set.Icc 0 ly, ‖deriv (Taper78.BHB.MTP.SN.Gm ly ε α ν β w) v‖ ≤ 17 / ly ^ 3 := by
    intro v hv
    have h1 := Taper78.BHB.MTP.norm_AAm_le hly hlam (hmem v hv)
    have h2 := Taper78.BHB.MTP.norm_QQm_le hly hρ hρy hε hα hν hβ hw (hmem v hv)
    have h3 := Taper78.BHB.MTP.norm_deriv_AAm_le hly hlam (hmem v hv)
    have h4 := Taper78.BHB.MTP.norm_deriv_QQm_le hly hρ hρy hε hα hν hβ hw (hmem v hv)
    rw [(Taper78.BHB.MTP.SN.hasDerivAt_Gm ly ε α ν β w v).deriv]
    calc ‖-(deriv (Taper78.BHB.MTP.AAm ly (ε + w)) (ly - v)) * Taper78.BHB.MTP.QQm ly ε α ν β w (ly - v)
          + Taper78.BHB.MTP.AAm ly (ε + w) (ly - v) * -(deriv (Taper78.BHB.MTP.QQm ly ε α ν β w) (ly - v))‖
        ≤ ‖deriv (Taper78.BHB.MTP.AAm ly (ε + w)) (ly - v)‖ * ‖Taper78.BHB.MTP.QQm ly ε α ν β w (ly - v)‖
          + ‖Taper78.BHB.MTP.AAm ly (ε + w) (ly - v)‖ * ‖deriv (Taper78.BHB.MTP.QQm ly ε α ν β w) (ly - v)‖ := by
          refine (norm_add_le _ _).trans ?_
          rw [norm_mul, norm_mul, norm_neg, norm_neg]
      _ ≤ 4 / ly ^ 2 * (2 / ly) + 3 / ly * (3 / ly ^ 2) :=
          add_le_add (mul_le_mul h3 h2 (norm_nonneg _) (by positivity))
            (mul_le_mul h1 h4 (norm_nonneg _) (by positivity))
      _ = 17 / ly ^ 3 := by
          field_simp
          norm_num
  have key := hC ly ρ hly hρ hρy (tfac ε α ν β) ht ly hV (Taper78.BHB.MTP.SN.Gm ly ε α ν β w)
    (Taper78.BHB.MTP.SN.contDiff_Gm ly ε α ν β w) (6 / ly ^ 2) (17 / ly ^ 3) hG0 hG1
  have hexp : Real.exp ly = y := by
    rw [hlydef, Real.exp_log hy0]
  have hint : ∫ v in (0 : ℝ)..ly, Taper78.BHB.MTP.SN.Gm ly ε α ν β w v = Taper78.BHB.MTP.SSlead ly ε α ν β w :=
    (Taper78.BHB.MTP.SSlead_eq_integral_reflect ly ε α ν β w).symm
  rw [hexp, hint] at key
  have hsum : ∑ n ∈ Finset.Icc 1 ⌊y⌋₊, (((μ n : ℝ) ^ 2 / φ n : ℝ) : ℂ)
        * (∏ p ∈ n.primeFactors, tfac ε α ν β p)
        * (Taper78.BHB.MTP.AAm ly (ε + w) (Real.log (y / n)) * Taper78.BHB.MTP.QQm ly ε α ν β w (Real.log (y / n)))
      = ∑ n ∈ Finset.Icc 1 ⌊y⌋₊, (((μ n : ℝ) ^ 2 / φ n : ℝ) : ℂ)
        * (∏ p ∈ n.primeFactors, tfac ε α ν β p) * Taper78.BHB.MTP.SN.Gm ly ε α ν β w (Real.log n) := by
    refine Finset.sum_congr rfl fun n hn => ?_
    have hn0 : (0 : ℝ) < n := by exact_mod_cast (Finset.mem_Icc.mp hn).1
    unfold Taper78.BHB.MTP.SN.Gm
    rw [Real.log_div hy0.ne' hn0.ne', ← hlydef]
  rw [hsum]
  refine key.trans (le_of_eq ?_)
  field_simp
  ring
end BHB.MTP
#retaper
  BHB.MTP.AAn.eq_1
  BHB.MTP.DG.sum_A
  BHB.MTP.DG.sum_B
  BHB.MTP.QQn.eq_1
  BHB.MTP.SS_diag
  BHB.MTP.MainP_eq_DDc
  BHB.MTP.MainPsh_eq
  BHB.MTP.polyCont_MainPsh
  BHB.MTP.MainPsh_approx
  BHB.MTP.SK.Gk
  BHB.MTP.SK.abs_bcoef_le_one
  BHB.MTP.SK.continuousOn_Gk
  BHB.MTP.SK.sqInt_Gk
  BHB.MTP.SK.sum_Gk
  BHB.MTP.sum_sqInt_eq_JJ
  BHB.MTP.SN.Gm
  BHB.MTP.SN.contDiff_Gm
  BHB.MTP.SN.hasDerivAt_Gm
  BHB.MTP.SS_approx
  BHB.MTP.main_sum
  BHB.MTP.ZN.continuous_SSlead_eps
  BHB.MTP.ZN.differentiableAt_SS
  BHB.MTP.continuousOn_JJ_integrand
  BHB.MTP.continuousOn_JJlead_integrand
  BHB.MTP.integrand_diff_le
namespace BHB.MTP
open BHB.MT
theorem _root_.Taper78.BHB.MTP.JJ_approx (hRH : RiemannHypothesis) (w : Weight) {θ : ℝ} (hθ : 0 < θ) (hθ' : θ < 1 / 2) :
    ∃ C T₀ : ℝ, 0 ≤ C ∧ ∀ T ≥ T₀, ∀ α ν β ww : ℂ, ‖α‖ ≤ rhoT T → ‖ν‖ ≤ rhoT T → ‖β‖ ≤ rhoT T →
      ‖ww‖ ≤ rhoT T →
      ‖Taper78.BHB.MTP.JJ w.h θ T α ν β ww - Taper78.BHB.MTP.JJlead w.kap1 θ T α ν β ww‖ ≤ C / Real.log T := by
  obtain ⟨K, T₁, hK, hdiff⟩ := Taper78.BHB.MTP.integrand_diff_le hRH w hθ hθ'
  obtain ⟨T₂, hcont⟩ := Taper78.BHB.MTP.continuousOn_JJ_integrand hRH w θ
  refine ⟨K, max (max T₁ T₂) 2, hK, ?_⟩
  intro T hT α ν β ww hα hν hβ hww
  have hT1 : T₁ ≤ T := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hT
  have hT2 : T₂ ≤ T := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hT
  have hT3 : (1 : ℝ) < T := lt_of_lt_of_le (by norm_num) (le_trans (le_max_right _ _) hT)
  have hL : 0 < Real.log T := Real.log_pos hT3
  have hρ := rhoT_pos hT3
  have hr : (0 : ℝ) ≤ 4 * rhoT T := by positivity
  set f : ℂ → ℂ := fun ε => Ht w.h (1 + ε) * ((T / (2 * π) : ℝ) : ℂ) ^ ε * Zsh α ν β (1 + ε)
    * Taper78.BHB.MTP.SS (ymol θ T) ε α ν β ww with hf
  set g : ℂ → ℂ := fun ε => exp (ε * (L0 T : ℝ))
    * (Zl ε α ν β * Taper78.BHB.MTP.SSlead (Real.log (ymol θ T)) ε α ν β ww) with hg
  have hfc : ContinuousOn f (sqBdy (4 * rhoT T)) := hcont T hT2 α ν β ww hα hν hβ hww
  have hgc : ContinuousOn g (sqBdy (4 * rhoT T)) := Taper78.BHB.MTP.continuousOn_JJlead_integrand θ hT3 hα hν hβ
  have hgc' : ContinuousOn (fun ε => (w.kap1 : ℂ) * g ε) (sqBdy (4 * rhoT T)) :=
    continuousOn_const.mul hgc
  have e : Taper78.BHB.MTP.JJ w.h θ T α ν β ww - Taper78.BHB.MTP.JJlead w.kap1 θ T α ν β ww
      = (2 * π * I)⁻¹ * sqInt (4 * rhoT T) (fun ε => f ε - (w.kap1 : ℂ) * g ε) := by
    rw [sqInt_sub hr hfc hgc', sqInt_const_mul]
    unfold Taper78.BHB.MTP.JJ Taper78.BHB.MTP.JJlead
    ring
  rw [e, norm_mul]
  have h2 : ‖(2 * π * I : ℂ)⁻¹‖ = (2 * π)⁻¹ := by
    rw [norm_inv, norm_mul, norm_mul, Complex.norm_I, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos Real.pi_pos]
    norm_num
  rw [h2]
  have hb : ‖sqInt (4 * rhoT T) (fun ε => f ε - (w.kap1 : ℂ) * g ε)‖ ≤ 8 * (4 * rhoT T) * K :=
    norm_sqInt_le hr fun ε hε => hdiff T hT1 α ν β ww hα hν hβ hww ε hε
  have hπ : (0 : ℝ) < 2 * π := by positivity
  have h3 : (3 : ℝ) < π := Real.pi_gt_three
  calc (2 * π)⁻¹ * ‖sqInt (4 * rhoT T) (fun ε => f ε - (w.kap1 : ℂ) * g ε)‖
      ≤ (2 * π)⁻¹ * (8 * (4 * rhoT T) * K) := mul_le_mul_of_nonneg_left hb (inv_nonneg.mpr hπ.le)
    _ = 16 / (50 * π) * (K / Real.log T) := by
        unfold rhoT
        field_simp
        ring
    _ ≤ 1 * (K / Real.log T) := by
        apply mul_le_mul_of_nonneg_right _ (div_nonneg hK hL.le)
        rw [div_le_one (by positivity)]
        nlinarith
    _ = K / Real.log T := one_mul _
end BHB.MTP
namespace BHB.MTP
open BHB.MT
theorem _root_.Taper78.BHB.MTP.MainP_near (hRH : RiemannHypothesis) (w : Weight) {θ : ℝ} (hθ : 0 < θ) (hθ' : θ < 1 / 2) :
    ∃ C₁ η C₂ T₀ : ℝ, 0 < η ∧ 0 ≤ C₂ ∧ ∀ T ≥ T₀, 1 < T ∧
      ‖Taper78.BHB.MainP w.h θ T - ((-2 : ℂ) * ((T / (2 * π) : ℝ) : ℂ))
          * ((w.kap1 : ℂ) * (Taper78.BHB.MTP.leadPoly (L0 T) (Real.log (ymol θ T)) : ℂ))‖
        ≤ 4 * (C₁ * T ^ (1 - η) + T / π * (C₂ / Real.log T)) / rhoT T ^ 3 := by
  obtain ⟨C₁, η, T₁, hη, h1⟩ := Taper78.BHB.MTP.MainPsh_approx hRH w hθ hθ'
  obtain ⟨C₂, T₂, hC₂, h2⟩ := Taper78.BHB.MTP.JJ_approx hRH w hθ hθ'
  refine ⟨C₁, η, C₂, max (max T₁ T₂) 2, hη, hC₂, ?_⟩
  intro T hT
  have hT1 : T₁ ≤ T := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hT
  have hT2 : T₂ ≤ T := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hT
  have hT3 : (1 : ℝ) < T := lt_of_lt_of_le (by norm_num) (le_trans (le_max_right _ _) hT)
  refine ⟨hT3, ?_⟩
  have hT0 : 0 < T := by linarith
  have hρ := rhoT_pos hT3
  have hL : 0 < Real.log T := Real.log_pos hT3
  set c : ℂ := (-2 : ℂ) * ((T / (2 * π) : ℝ) : ℂ) with hc
  set Lead : ℂ → ℂ → ℂ → ℂ → ℂ := fun α ν β ww => c * Taper78.BHB.MTP.JJlead w.kap1 θ T α ν β ww with hLead
  set Err : ℂ → ℂ → ℂ → ℂ → ℂ := fun α ν β ww => Taper78.BHB.MTP.MainPsh w.h θ T α ν β ww - Lead α ν β ww
    with hErr
  have hcn : ‖c‖ = T / π := by
    rw [hc, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
    have : ‖(-2 : ℂ)‖ = 2 := by norm_num
    rw [this]
    field_simp
  have hLeadc : PolyCont (rhoT T) Lead := (Taper78.BHB.MTP.polyCont_JJlead w.kap1 θ hT3).const_mul c
  have hMc : PolyCont (rhoT T) (Taper78.BHB.MTP.MainPsh w.h θ T) := Taper78.BHB.MTP.polyCont_MainPsh w θ hT0 (rhoT T)
  have hErrc : PolyCont (rhoT T) Err := hMc.sub hLeadc
  have hE : ∀ α ν β ww : ℂ, ‖α‖ ≤ rhoT T → ‖ν‖ ≤ rhoT T → ‖β‖ ≤ rhoT T → ‖ww‖ ≤ rhoT T →
      ‖Err α ν β ww‖ ≤ C₁ * T ^ (1 - η) + T / π * (C₂ / Real.log T) := by
    intro α ν β ww hα hν hβ hww
    have a1 := h1 T hT1 α ν β ww hα hν hβ hww
    have a2 := h2 T hT2 α ν β ww hα hν hβ hww
    have e : Err α ν β ww
        = (Taper78.BHB.MTP.MainPsh w.h θ T α ν β ww - (-2) * (((T / (2 * π) : ℝ) : ℂ) * Taper78.BHB.MTP.JJ w.h θ T α ν β ww))
          + c * (Taper78.BHB.MTP.JJ w.h θ T α ν β ww - Taper78.BHB.MTP.JJlead w.kap1 θ T α ν β ww) := by
      rw [hErr, hLead, hc]
      ring
    rw [e]
    refine (norm_add_le _ _).trans (add_le_add a1 ?_)
    rw [norm_mul, hcn]
    exact mul_le_mul_of_nonneg_left a2 (by positivity)
  have hsplit : Taper78.BHB.MTP.MainPsh w.h θ T = fun α ν β ww => Lead α ν β ww + Err α ν β ww := by
    funext α ν β ww
    rw [hErr]
    ring
  have hDD : Taper78.BHB.MainP w.h θ T = DDc (rhoT T) Lead + DDc (rhoT T) Err := by
    rw [Taper78.BHB.MTP.MainP_eq_DDc w θ hT0 hρ]
    conv_lhs => rw [hsplit]
    exact DDc_add hρ hLeadc hErrc
  have hLeadv : DDc (rhoT T) Lead
      = c * ((w.kap1 : ℂ) * (Taper78.BHB.MTP.leadPoly (L0 T) (Real.log (ymol θ T)) : ℂ)) := by
    rw [hLead, DDc_const_mul, Taper78.BHB.MTP.DDc_JJlead w.kap1 hθ hT3]
  rw [hDD, hLeadv, add_sub_cancel_left]
  exact norm_DDc_le hρ hE
end BHB.MTP
namespace BHB.MTP
open BHB.MT
theorem _root_.Taper78.BHB.MainP_asymp (hRH : RiemannHypothesis) (w : Weight) {θ : ℝ} (hθ : 0 < θ) (hθ' : θ < 1 / 2) :
    ∀ δ > 0, ∃ T₀ : ℝ, ∀ T ≥ T₀,
      |(Taper78.BHB.MainP w.h θ T).re - Taper78.BHB.cP θ * w.kap1 * T * Real.log T ^ 3 / (2 * π)| ≤ δ * T * Real.log T ^ 3 := by
  intro δ hδ
  obtain ⟨C₁, η, C₂, T₁, hη, hC₂, h1⟩ := Taper78.BHB.MTP.MainP_near hRH w hθ hθ'
  obtain ⟨K, hK, hKb⟩ := Taper78.BHB.MTP.leadPoly_approx hθ (Real.log (2 * π))
  have hπ : (0 : ℝ) < π := Real.pi_pos
  set A : ℝ := (|w.kap1| * K + 500000 * C₂) / π with hA
  have hA0 : 0 ≤ A := by positivity
  set B : ℝ := (1000000 * |C₁| + 1) / δ with hB
  have hB0 : 0 < B := by positivity
  refine ⟨max (max T₁ (Real.exp (2 * A / δ + 1))) (max (B ^ (1 / η)) 3), ?_⟩
  intro T hT
  have hT1 : T₁ ≤ T := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hT
  have hTe : Real.exp (2 * A / δ + 1) ≤ T :=
    le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hT
  have hTB : B ^ (1 / η) ≤ T := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hT
  have hT3 : (3 : ℝ) ≤ T := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hT
  have hT0 : 0 < T := by linarith
  obtain ⟨hT1', hmain⟩ := h1 T hT1
  set L : ℝ := Real.log T with hLdef
  have hL1 : 2 * A / δ + 1 ≤ L := by
    have := Real.log_le_log (Real.exp_pos _) hTe
    rwa [Real.log_exp] at this
  have hLpos : 1 ≤ L := by
    have : 0 ≤ 2 * A / δ := by positivity
    linarith
  have hL0 : 0 < L := by linarith
  have hAL : A / L ≤ δ / 2 := by
    rw [div_le_iff₀ hL0]
    have h2 : 2 * A / δ ≤ L := by linarith
    rw [div_le_iff₀ hδ] at h2
    linarith
  have hTη : B ≤ T ^ η := by
    have h := Real.rpow_le_rpow (Real.rpow_nonneg hB0.le _) hTB hη.le
    rwa [← Real.rpow_mul hB0.le, one_div, inv_mul_cancel₀ hη.ne', Real.rpow_one] at h
  have hTηpos : 0 < T ^ η := Real.rpow_pos_of_pos hT0 η
  have hpow : T ^ (1 - η) = T / T ^ η := by
    rw [Real.rpow_sub hT0, Real.rpow_one]
  have hC1T : 1000000 * |C₁| * T ^ (1 - η) ≤ δ * T := by
    rw [hpow, ← mul_div_assoc, div_le_iff₀ hTηpos]
    have h3 : 1000000 * |C₁| ≤ δ * B := by
      rw [hB]
      field_simp
      linarith [abs_nonneg C₁]
    calc 1000000 * |C₁| * T ≤ δ * B * T := mul_le_mul_of_nonneg_right h3 hT0.le
      _ ≤ δ * T ^ η * T := by
          apply mul_le_mul_of_nonneg_right _ hT0.le
          exact mul_le_mul_of_nonneg_left hTη hδ.le
      _ = δ * T * T ^ η := by ring
  set X : ℂ := ((-2 : ℂ) * ((T / (2 * π) : ℝ) : ℂ))
    * ((w.kap1 : ℂ) * (Taper78.BHB.MTP.leadPoly (L0 T) (Real.log (ymol θ T)) : ℂ)) with hX
  have hXre : X.re = -(T / π) * (w.kap1 * Taper78.BHB.MTP.leadPoly (L - Real.log (2 * π)) (θ * L)) := by
    have e : X = ((-2 * (T / (2 * π)) * (w.kap1 * Taper78.BHB.MTP.leadPoly (L0 T) (Real.log (ymol θ T))) : ℝ) : ℂ) := by
      rw [hX]
      push_cast
      ring
    have e2 : (-2 * (T / (2 * π)) : ℝ) = -(T / π) := by
      field_simp
    rw [e, Complex.ofReal_re, L0_eq hT0, log_ymol hT0 θ, e2]
  have hlead : |X.re - Taper78.BHB.cP θ * w.kap1 * T * L ^ 3 / (2 * π)| ≤ T / π * (|w.kap1| * (K * L ^ 2)) := by
    have e : X.re - Taper78.BHB.cP θ * w.kap1 * T * L ^ 3 / (2 * π)
        = -(T / π) * (w.kap1 * (Taper78.BHB.MTP.leadPoly (L - Real.log (2 * π)) (θ * L) - -(Taper78.BHB.cP θ) / 2 * L ^ 3)) := by
      rw [hXre]
      field_simp
      ring
    rw [e, abs_mul, abs_neg, abs_of_pos (by positivity : 0 < T / π), abs_mul]
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (hKb L hLpos) (abs_nonneg _)) (by positivity)
  have hρ3 : 4 * (C₁ * T ^ (1 - η) + T / π * (C₂ / L)) / rhoT T ^ 3
      = 500000 * C₁ * T ^ (1 - η) * L ^ 3 + T / π * (500000 * C₂ * L ^ 2) := by
    unfold rhoT
    rw [← hLdef]
    field_simp
    ring
  have hre : |(Taper78.BHB.MainP w.h θ T).re - X.re|
      ≤ 500000 * C₁ * T ^ (1 - η) * L ^ 3 + T / π * (500000 * C₂ * L ^ 2) := by
    rw [← hρ3, ← Complex.sub_re]
    exact (Complex.abs_re_le_norm _).trans hmain
  have hTpow : 0 ≤ T ^ (1 - η) := Real.rpow_nonneg hT0.le _
  have hL3 : 0 ≤ L ^ 3 := by positivity
  have h500 : 500000 * C₁ * T ^ (1 - η) * L ^ 3 ≤ δ / 2 * T * L ^ 3 := by
    have h4 : 500000 * C₁ * T ^ (1 - η) ≤ δ / 2 * T := by
      have : C₁ * T ^ (1 - η) ≤ |C₁| * T ^ (1 - η) :=
        mul_le_mul_of_nonneg_right (le_abs_self _) hTpow
      nlinarith
    exact mul_le_mul_of_nonneg_right h4 hL3
  have hTL2 : T / π * (|w.kap1| * (K * L ^ 2)) + T / π * (500000 * C₂ * L ^ 2)
      ≤ δ / 2 * T * L ^ 3 := by
    have e : T / π * (|w.kap1| * (K * L ^ 2)) + T / π * (500000 * C₂ * L ^ 2)
        = A / L * (T * L ^ 3) := by
      rw [hA]
      field_simp
    rw [e]
    calc A / L * (T * L ^ 3) ≤ δ / 2 * (T * L ^ 3) :=
          mul_le_mul_of_nonneg_right hAL (by positivity)
      _ = δ / 2 * T * L ^ 3 := by ring
  calc |(Taper78.BHB.MainP w.h θ T).re - Taper78.BHB.cP θ * w.kap1 * T * L ^ 3 / (2 * π)|
      ≤ |(Taper78.BHB.MainP w.h θ T).re - X.re| + |X.re - Taper78.BHB.cP θ * w.kap1 * T * L ^ 3 / (2 * π)| := by
        have e : (Taper78.BHB.MainP w.h θ T).re - Taper78.BHB.cP θ * w.kap1 * T * L ^ 3 / (2 * π)
            = ((Taper78.BHB.MainP w.h θ T).re - X.re) + (X.re - Taper78.BHB.cP θ * w.kap1 * T * L ^ 3 / (2 * π)) := by
          ring
        rw [e]
        exact abs_add_le _ _
    _ ≤ (500000 * C₁ * T ^ (1 - η) * L ^ 3 + T / π * (500000 * C₂ * L ^ 2))
          + T / π * (|w.kap1| * (K * L ^ 2)) := add_le_add hre hlead
    _ ≤ δ / 2 * T * L ^ 3 + δ / 2 * T * L ^ 3 := by linarith
    _ = δ * T * L ^ 3 := by ring
end BHB.MTP
end
end Src_Taper78PrimeMain
section Src_Kernel_PsiInput
noncomputable section
open LowBand ShortProbe.RealResidual
namespace Kernel
end Kernel
end
end Src_Kernel_PsiInput
section Src_Kernel_PsiPrincipal
noncomputable section
open Real ReflectedPrincipal PrincipalSmoothing PrimeLabelPrefix PrincipalBand
open scoped BigOperators ArithmeticFunction ArithmeticFunction.Moebius
namespace Kernel
def plabel (_h L : ℝ) (p : ℕ) := Real.log p/L*wpsi (Real.log p/L)
end Kernel
end
end Src_Kernel_PsiPrincipal
section Src_Kernel_PsiLogBand
noncomputable section
open Real MeasureTheory ReflectedPrincipal PrincipalBand ReflectedLog ReflectedLogBand
open scoped BigOperators
namespace Kernel
def logPacket (F H : ℝ → ℝ) (L y l h σ : ℝ) : ℂ :=
  ∑ k ∈ below (exp (L*y)), ∑ p ∈ band L l h,
    (-(mollifier F L k*plabel h L p*Real.log ((k:ℝ)/p)/k)) •
      twist H (k*heightScale L/p) (σ*((p:ℝ)/k))
def unitPacket (H : ℝ → ℝ) (L l h : ℝ) : ℝ :=
  ∑ p ∈ band L l h, plabel h L p*Real.log p*(∑' n : ℕ, H (n/(heightScale L/p))*Real.log n)
def remaining (F H : ℝ → ℝ) (L y l h σ : ℝ) :=
  nonunit H (heightScale L) σ ((below (exp (L*y))).erase 1) (band L l h) (mollifier F L) (plabel h L)
theorem unit_twist (H : ℝ → ℝ) (Y σ : ℝ) (hσ : σ=1 ∨ σ= -1) (p : ℕ) :
    twist H Y (σ*p) = ((∑' n : ℕ, H (n/Y)*Real.log n : ℝ) : ℂ) := by
  have he (n : ℕ) : BHB.e (n*(σ*p))=1 := by
    rcases hσ with rfl|rfl
    · simpa using BHB.e_natCast (n*p)
    · convert BHB.e_intCast (-(n*p:ℕ):ℤ) using 2
      push_cast
      ring
  unfold twist; simp_rw [he,Complex.real_smul,mul_one]
  exact (Complex.ofReal_tsum _).symm
theorem split (F H : ℝ → ℝ) {L y : ℝ} (hL : 0 ≤ L) (hy : 0 ≤ y) (l h σ : ℝ)
    (hσ : σ=1 ∨ σ= -1) : logPacket F H L y l h σ =
      (F 0*unitPacket H L l h : ℝ)-remaining F H L y l h σ := by
  classical
  have h₁ : 1 ∈ below (exp (L*y)) := by simp [below,Nat.le_floor_iff (exp_pos _).le,mul_nonneg hL hy]
  unfold logPacket
  rw [← Finset.add_sum_erase _ _ h₁]
  have he : ∑ p ∈ band L l h, (-(mollifier F L 1*plabel h L p*Real.log ((1:ℕ)/ (p:ℝ))/1)) •
      twist H ((1:ℕ)*heightScale L/p) (σ*((p:ℝ)/1)) = (F 0*unitPacket H L l h:ℝ) := by
    unfold unitPacket
    push_cast
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro p _
    simp [mollifier,unit_twist H _ σ hσ,one_div,Complex.real_smul,Real.log_inv]
    push_cast; ring
  simp only [Nat.cast_one] at he ⊢
  rw [he]
  simp only [neg_smul,Finset.sum_neg_distrib,sub_eq_add_neg,remaining,nonunit]
end Kernel
end
end Src_Kernel_PsiLogBand
section Src_Kernel_PsiGamma
noncomputable section
open MeasureTheory BHB BHB.Red PrincipalBand ReflectedPrincipal ReflectedLogBand ReflectedGamma
open scoped BigOperators Real
namespace Kernel
def root (d p : ℕ) := Real.sqrt ((d:ℝ)*p)
end Kernel
end
end Src_Kernel_PsiGamma
section Src_Kernel_PsiMain
noncomputable section
open MeasureTheory BHB BHB.Arith PrincipalBand ReflectedLogBand ReflectedGamma ReflectedMain
namespace Kernel
end Kernel
end
end Src_Kernel_PsiMain
section Src_Kernel_PsiExplicit
noncomputable section
open BHB BHB.Red PrincipalBand ReflectedGamma ReflectedExplicit
open scoped ArithmeticFunction BigOperators Real
namespace Kernel
def sumRows (F : ℝ → ℝ) (T y l h : ℝ) (row : ℕ → ℕ → ℂ) := ∑ k ∈ Krange y T,
  ∑ p ∈ band (Real.log T) l h, ((mollifier F (Real.log T) k*plabel h (Real.log T) p:ℝ):ℂ)*row k p
end Kernel
end
end Src_Kernel_PsiExplicit
section Src_Kernel_PsiPoles
noncomputable section
open BHB BHB.Red PrincipalBand ReflectedGamma ReflectedExplicit
open scoped BigOperators Real
namespace Kernel
end Kernel
end
end Src_Kernel_PsiPoles
section Src_Kernel_PsiRemainder
noncomputable section
open BHB BHB.Red PrincipalBand ReflectedGamma ReflectedMain ReflectedExplicit ReflectedLogBand ReflectedRemainder
open scoped ArithmeticFunction BigOperators Real
namespace Kernel
end Kernel
end
end Src_Kernel_PsiRemainder
section Src_Kernel_PsiLinear
noncomputable section
open BHB BHB.Red PrincipalBand ReflectedGamma ReflectedExplicit ReflectedRemainder ReflectedLinear
open scoped ArithmeticFunction BigOperators Real
namespace Kernel
end Kernel
end
end Src_Kernel_PsiLinear
section Src_Kernel_PsiArithmetic
noncomputable section
open BHB BHB.Red BHB.Arith PrincipalBand ReflectedExplicit ReflectedLinear ReflectedArithmetic
open scoped ArithmeticFunction BigOperators Real
namespace Kernel
def meanRow (H : ℝ → ℝ) (Y : ℝ) (k p : ℕ) :=
  ∑' m : ℕ, H (m/Y)*BHB.MT.kap2 m*rmean k (m*p)
def side (H : ℝ → ℝ) (Y : ℝ) (k p : ℕ) (s : ℤ) : ℂ :=
  (meanRow H Y k p:ℂ)+devRow H Y k p s-(Real.log ((k:ℝ)/p):ℂ)*
    ReflectedLog.twist H Y ((s:ℝ)*((p:ℝ)/k))
def nonprincipal (w : Weight) (F : ℝ → ℝ) (T y l h : ℝ) :=
  sumRows F T y l h (fun k p => ((1/(k:ℝ):ℝ):ℂ)*(devRow (hside w.h 1) (Y T k p) k p 1+
    devRow (hside w.h (-1)) (Y T k p) k p (-1)))
end Kernel
end
end Src_Kernel_PsiArithmetic
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
