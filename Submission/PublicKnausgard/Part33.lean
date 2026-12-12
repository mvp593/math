/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import Submission.PublicKnausgard.Part32
section Src_BHB_MainT2_DiagLead
open MeasureTheory
open scoped BigOperators ArithmeticFunction ArithmeticFunction.Moebius Nat Real
noncomputable section
namespace BHB.M2
open BHB.MT
def Dsum (θ T : ℝ) (i j : ℕ) : ℝ :=
  ∑ k₁ ∈ Krange θ T, ∑ k₂ ∈ Krange θ T,
    bcoef θ T k₁ * bcoef θ T k₂ * ((Nat.gcd k₁ k₂ : ℝ) / ((k₁ : ℝ) * k₂))
      * Real.log (qOf k₁ k₂) ^ i * Real.log (aOf k₁ k₂) ^ j
def kap (i j : ℕ) : ℝ :=
  if i = 0 ∧ j = 0 then 13 / 12
  else if (i = 1 ∧ j = 0) ∨ (i = 0 ∧ j = 1) then -1 / 2
  else if i = 1 ∧ j = 1 then 17 / 40
  else 0
namespace DL
theorem ly_pos {θ T : ℝ} (hθ : 0 < θ) (hT : 1 < T) : 0 < Real.log (ymol θ T) := by
  rw [BHB.MT.log_ymol (by linarith) θ]
  exact mul_pos hθ (Real.log_pos hT)
theorem mono_id (ly A B G c : ℝ) (hly : ly ≠ 0) {i j r₁ r₂ : ℕ} (h₂ : r₂ ≤ i) (h₁ : r₁ ≤ j) :
    c * ((A ^ r₂ * (-G) ^ (i - r₂) * (i.choose r₂ : ℝ)) * (B ^ r₁ * (-G) ^ (j - r₁) * (j.choose r₁ : ℝ)))
      = ly ^ (i + j) * (((i.choose r₂ : ℝ) * (j.choose r₁ : ℝ) * (-1) ^ (i - r₂ + (j - r₁)))
          * (c * (B / ly) ^ r₁ * (A / ly) ^ r₂ * (G / ly) ^ (i - r₂ + (j - r₁)))) := by
  obtain ⟨s₂, rfl⟩ := Nat.exists_eq_add_of_le h₂
  obtain ⟨s₁, rfl⟩ := Nat.exists_eq_add_of_le h₁
  simp only [Nat.add_sub_cancel_left]
  generalize ((r₂ + s₂).choose r₂ : ℝ) = ci
  generalize ((r₁ + s₁).choose r₁ : ℝ) = cj
  have e : ∀ (x : ℝ) (n : ℕ), (x / ly) ^ n = x ^ n / ly ^ n := fun x n => div_pow x ly n
  rw [e, e, e, neg_pow G s₂, neg_pow G s₁]
  have h := pow_ne_zero r₁ hly
  have h' := pow_ne_zero r₂ hly
  have h'' := pow_ne_zero (s₂ + s₁) hly
  field_simp
  ring
theorem expand (ly A B G c : ℝ) (hly : ly ≠ 0) (i j : ℕ) :
    c * (A - G) ^ i * (B - G) ^ j
      = ∑ r₂ ∈ Finset.range (i + 1), ∑ r₁ ∈ Finset.range (j + 1),
        ly ^ (i + j) * (((i.choose r₂ : ℝ) * (j.choose r₁ : ℝ) * (-1) ^ (i - r₂ + (j - r₁)))
          * (c * (B / ly) ^ r₁ * (A / ly) ^ r₂ * (G / ly) ^ (i - r₂ + (j - r₁)))) := by
  rw [sub_eq_add_neg A G, sub_eq_add_neg B G, add_pow, add_pow, mul_assoc c, Finset.sum_mul_sum,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun r₂ hr₂ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun r₁ hr₁ => ?_
  exact mono_id ly A B G c hly (Nat.lt_succ_iff.mp (Finset.mem_range.mp hr₂))
    (Nat.lt_succ_iff.mp (Finset.mem_range.mp hr₁))
theorem sum_comm4 {α β γ : Type*} (s : Finset α) (t : Finset β) (u v : Finset γ)
    (f : α → β → γ → γ → ℝ) :
    ∑ a ∈ s, ∑ b ∈ t, ∑ c ∈ u, ∑ d ∈ v, f a b c d
      = ∑ c ∈ u, ∑ d ∈ v, ∑ a ∈ s, ∑ b ∈ t, f a b c d := by
  calc ∑ a ∈ s, ∑ b ∈ t, ∑ c ∈ u, ∑ d ∈ v, f a b c d
      = ∑ a ∈ s, ∑ c ∈ u, ∑ b ∈ t, ∑ d ∈ v, f a b c d :=
        Finset.sum_congr rfl fun a _ => Finset.sum_comm
    _ = ∑ c ∈ u, ∑ a ∈ s, ∑ b ∈ t, ∑ d ∈ v, f a b c d := Finset.sum_comm
    _ = ∑ c ∈ u, ∑ a ∈ s, ∑ d ∈ v, ∑ b ∈ t, f a b c d :=
        Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun a _ => Finset.sum_comm
    _ = ∑ c ∈ u, ∑ d ∈ v, ∑ a ∈ s, ∑ b ∈ t, f a b c d :=
        Finset.sum_congr rfl fun c _ => Finset.sum_comm
end DL
theorem log_qOf {k₁ k₂ : ℕ} (h1 : 1 ≤ k₁) (h2 : 1 ≤ k₂) :
    Real.log (qOf k₁ k₂) = Real.log k₂ - Real.log (Nat.gcd k₁ k₂) ∧
    Real.log (aOf k₁ k₂) = Real.log k₁ - Real.log (Nat.gcd k₁ k₂) := by
  have hg : 0 < Nat.gcd k₁ k₂ := Nat.gcd_pos_of_pos_left _ h1
  have hg' : ((Nat.gcd k₁ k₂ : ℕ) : ℝ) ≠ 0 := by exact_mod_cast hg.ne'
  have hk1 : (k₁ : ℝ) ≠ 0 := by exact_mod_cast (by omega : k₁ ≠ 0)
  have hk2 : (k₂ : ℝ) ≠ 0 := by exact_mod_cast (by omega : k₂ ≠ 0)
  constructor
  · unfold qOf
    rw [Nat.cast_div (Nat.gcd_dvd_right k₁ k₂) hg', Real.log_div hk2 hg']
  · unfold aOf
    rw [Nat.cast_div (Nat.gcd_dvd_left k₁ k₂) hg', Real.log_div hk1 hg']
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
    unfold Smono
    simp only [Finset.mul_sum]
  rw [hL, hR]
  exact DL.sum_comm4 _ _ _ _ _
theorem sum_choose_dF (j : ℕ) (hj : j ≤ 3) (u : ℝ) :
    ∑ r ∈ Finset.range (j + 1), (j.choose r : ℝ) * (-u) ^ (j - r) * dF r u
      = if j = 0 then -dPpoly (1 - u) else if j = 1 then Ppoly (1 - u) else 0 := by
  interval_cases j
  · simp [dF]
  · simp [Finset.sum_range_succ, dF]
    ring
  · simp [Finset.sum_range_succ, dF, Nat.choose]
    ring
  · simp [Finset.sum_range_succ, dF, Nat.choose]
    ring
namespace DL
theorem integral_poly4 (c0 c1 c2 c3 c4 : ℝ) :
    ∫ u in (0 : ℝ)..1, (c0 + c1 * u + c2 * u ^ 2 + c3 * u ^ 3 + c4 * u ^ 4)
      = c0 + c1 / 2 + c2 / 3 + c3 / 4 + c4 / 5 := by
  have hd : ∀ u ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt (fun u : ℝ => c0 * u + c1 * u ^ 2 / 2 + c2 * u ^ 3 / 3 + c3 * u ^ 4 / 4
        + c4 * u ^ 5 / 5) (c0 + c1 * u + c2 * u ^ 2 + c3 * u ^ 3 + c4 * u ^ 4) u := by
    intro u _
    have h1 := (hasDerivAt_id u).const_mul c0
    have h2 := ((hasDerivAt_pow 2 u).const_mul c1).div_const 2
    have h3 := ((hasDerivAt_pow 3 u).const_mul c2).div_const 3
    have h4 := ((hasDerivAt_pow 4 u).const_mul c3).div_const 4
    have h5 := ((hasDerivAt_pow 5 u).const_mul c4).div_const 5
    have h := (((h1.add h2).add h3).add h4).add h5
    refine h.congr_deriv ?_
    simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one]
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    (Continuous.intervalIntegrable (by fun_prop) _ _)]
  norm_num
theorem continuous_dF (r : ℕ) : Continuous (dF r) := by
  unfold dF dPpoly Ppoly
  fun_prop
theorem integral_dP_sq :
    ∫ u in (0 : ℝ)..1, -dPpoly (1 - u) * -dPpoly (1 - u) = 13 / 12 := by
  have e : ∀ u : ℝ, -dPpoly (1 - u) * -dPpoly (1 - u)
      = 1 / 4 + 1 * u + 1 * u ^ 2 + 0 * u ^ 3 + 0 * u ^ 4 := by
    intro u
    unfold dPpoly
    ring
  simp only [e]
  rw [integral_poly4]
  norm_num
theorem integral_dP_P :
    ∫ u in (0 : ℝ)..1, -dPpoly (1 - u) * Ppoly (1 - u) = -1 / 2 := by
  have e : ∀ u : ℝ, -dPpoly (1 - u) * Ppoly (1 - u)
      = -1 / 2 + (-3 / 4) * u + (3 / 4) * u ^ 2 + (1 / 2) * u ^ 3 + 0 * u ^ 4 := by
    intro u
    unfold dPpoly Ppoly
    ring
  simp only [e]
  rw [integral_poly4]
  norm_num
theorem integral_P_sq :
    ∫ u in (0 : ℝ)..1, Ppoly (1 - u) * Ppoly (1 - u) = 17 / 40 := by
  have e : ∀ u : ℝ, Ppoly (1 - u) * Ppoly (1 - u)
      = 1 + (-1) * u + (-3 / 4) * u ^ 2 + (1 / 2) * u ^ 3 + (1 / 4) * u ^ 4 := by
    intro u
    unfold Ppoly
    ring
  simp only [e]
  rw [integral_poly4]
  norm_num
theorem sum_integral_eq (i j : ℕ) :
    ∑ r₂ ∈ Finset.range (i + 1), ∑ r₁ ∈ Finset.range (j + 1),
        ((i.choose r₂ : ℝ) * (j.choose r₁ : ℝ) * (-1) ^ (i - r₂ + (j - r₁)))
          * ∫ u in (0 : ℝ)..1, dF r₁ u * dF r₂ u * u ^ (i - r₂ + (j - r₁))
      = ∫ u in (0 : ℝ)..1,
          (∑ r₂ ∈ Finset.range (i + 1), (i.choose r₂ : ℝ) * (-u) ^ (i - r₂) * dF r₂ u)
            * ∑ r₁ ∈ Finset.range (j + 1), (j.choose r₁ : ℝ) * (-u) ^ (j - r₁) * dF r₁ u := by
  have hc : ∀ r : ℕ, Continuous (dF r) := continuous_dF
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
end DL
theorem sum_integral_dF (i j : ℕ) (hij : i + j ≤ 3) :
    ∑ r₂ ∈ Finset.range (i + 1), ∑ r₁ ∈ Finset.range (j + 1),
        ((i.choose r₂ : ℝ) * (j.choose r₁ : ℝ) * (-1) ^ (i - r₂ + (j - r₁)))
          * ∫ u in (0 : ℝ)..1, dF r₁ u * dF r₂ u * u ^ (i - r₂ + (j - r₁))
      = kap i j := by
  have hi : i ≤ 3 := by omega
  have hj : j ≤ 3 := by omega
  rw [DL.sum_integral_eq]
  simp only [sum_choose_dF i hi, sum_choose_dF j hj]
  interval_cases i <;> interval_cases j <;> first
    | omega
    | (simp (config := {decide := true}) only [kap, ↓reduceIte, mul_zero, zero_mul,
        intervalIntegral.integral_zero]; done)
    | (simp (config := {decide := true}) only [kap, ↓reduceIte]; first
        | exact DL.integral_dP_sq
        | exact DL.integral_dP_P
        | exact DL.integral_P_sq
        | (simp only [mul_comm (Ppoly _)]; exact DL.integral_dP_P))
theorem Dsum_asymp {C₀ : ℝ} (hM : MobiusHyp C₀) {θ : ℝ} (hθ : 0 < θ) : ∃ C T₀ : ℝ,
    ∀ T : ℝ, T₀ ≤ T → ∀ i j : ℕ, i + j ≤ 3 →
      |Dsum θ T i j - kap i j * Real.log (ymol θ T) ^ (i + j) / Real.log (ymol θ T)|
        ≤ C * Real.log (ymol θ T) ^ (i + j) / Real.log (ymol θ T) ^ 2 := by
  obtain ⟨C, T₀, h⟩ := Smono_asymp hM hθ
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
namespace DL
theorem prod_bound {S ly A δ c₁ c₂ : ℝ} {p q : ℕ} (hly : 1 ≤ ly) (hS : ly ≤ S) (hpq : p + q ≤ 3)
    (hc₁ : 0 ≤ c₁) (hc₂ : 0 ≤ c₂) (hA : |A| ≤ c₁ * S ^ p) (hδ : |δ| ≤ c₂ * ly ^ q / ly ^ 2) :
    |A * δ| ≤ c₁ * c₂ * (S ^ 3 / ly ^ 2) := by
  have hS1 : 1 ≤ S := hly.trans hS
  have hly0 : 0 < ly := by linarith
  have hS0 : 0 ≤ S := by linarith
  have h1 : ly ^ q ≤ S ^ q := pow_le_pow_left₀ hly0.le hS q
  have h2 : S ^ p * S ^ q ≤ S ^ 3 := by
    rw [← pow_add]
    exact pow_le_pow_right₀ hS1 hpq
  have h3 : S ^ p * ly ^ q ≤ S ^ 3 := (mul_le_mul_of_nonneg_left h1 (pow_nonneg hS0 p)).trans h2
  have hly2 : 0 < ly ^ 2 := by positivity
  rw [abs_mul]
  calc |A| * |δ| ≤ (c₁ * S ^ p) * (c₂ * ly ^ q / ly ^ 2) :=
        mul_le_mul hA hδ (abs_nonneg _) (mul_nonneg hc₁ (pow_nonneg hS0 p))
    _ = c₁ * c₂ * (S ^ p * ly ^ q / ly ^ 2) := by ring
    _ ≤ c₁ * c₂ * (S ^ 3 / ly ^ 2) :=
        mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right h3 hly2.le) (mul_nonneg hc₁ hc₂)
theorem abs_lin_le {l S : ℝ} (hl : |l| ≤ S) (hS : 1 ≤ S) (c d : ℝ) :
    |c * l + d| ≤ (|c| + |d|) * S ^ 1 := by
  rw [pow_one]
  calc |c * l + d| ≤ |c * l| + |d| := abs_add_le _ _
    _ = |c| * |l| + |d| := by rw [abs_mul]
    _ ≤ |c| * S + |d| * S :=
        add_le_add (mul_le_mul_of_nonneg_left hl (abs_nonneg _))
          (le_mul_of_one_le_right (abs_nonneg _) hS)
    _ = (|c| + |d|) * S := by ring
theorem abs_quad_le {l S : ℝ} (hl : |l| ≤ S) (hS : 1 ≤ S) (b c d : ℝ) :
    |b * l ^ 2 + c * l + d| ≤ (|b| + |c| + |d|) * S ^ 2 := by
  have h2 : |l| ^ 2 ≤ S ^ 2 := pow_le_pow_left₀ (abs_nonneg l) hl 2
  have hS2 : S ≤ S ^ 2 := by nlinarith
  calc |b * l ^ 2 + c * l + d| ≤ |b * l ^ 2| + |c * l| + |d| := abs_add_three _ _ _
    _ = |b| * |l| ^ 2 + |c| * |l| + |d| := by rw [abs_mul, abs_mul, abs_pow]
    _ ≤ |b| * S ^ 2 + |c| * S ^ 2 + |d| * S ^ 2 :=
        add_le_add (add_le_add (mul_le_mul_of_nonneg_left h2 (abs_nonneg _))
          (mul_le_mul_of_nonneg_left (hl.trans hS2) (abs_nonneg _)))
          (le_mul_of_one_le_right (abs_nonneg _) (hS.trans hS2))
    _ = (|b| + |c| + |d|) * S ^ 2 := by ring
theorem abs_cub_le {l S : ℝ} (hl : |l| ≤ S) (hS : 1 ≤ S) (a b c d : ℝ) :
    |a * l ^ 3 + b * l ^ 2 + c * l + d| ≤ (|a| + |b| + |c| + |d|) * S ^ 3 := by
  have h3 : |l| ^ 3 ≤ S ^ 3 := pow_le_pow_left₀ (abs_nonneg l) hl 3
  have h2 : |l| ^ 2 ≤ S ^ 2 := pow_le_pow_left₀ (abs_nonneg l) hl 2
  have hS2 : S ≤ S ^ 2 := by nlinarith
  have hS3 : S ^ 2 ≤ S ^ 3 := pow_le_pow_right₀ hS (by norm_num)
  calc |a * l ^ 3 + b * l ^ 2 + c * l + d| ≤ |a * l ^ 3 + b * l ^ 2 + c * l| + |d| :=
        abs_add_le _ _
    _ ≤ |a * l ^ 3| + |b * l ^ 2| + |c * l| + |d| := add_le_add (abs_add_three _ _ _) le_rfl
    _ = |a| * |l| ^ 3 + |b| * |l| ^ 2 + |c| * |l| + |d| := by
        rw [abs_mul, abs_mul, abs_mul, abs_pow, abs_pow]
    _ ≤ |a| * S ^ 3 + |b| * S ^ 3 + |c| * S ^ 3 + |d| * S ^ 3 :=
        add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left h3 (abs_nonneg _))
          (mul_le_mul_of_nonneg_left (h2.trans hS3) (abs_nonneg _)))
          (mul_le_mul_of_nonneg_left ((hl.trans hS2).trans hS3) (abs_nonneg _)))
          (le_mul_of_one_le_right (abs_nonneg _) ((hS.trans hS2).trans hS3))
    _ = (|a| + |b| + |c| + |d|) * S ^ 3 := by ring
theorem abs_sum11_le {t1 t2 t3 t4 t5 t6 t7 t8 t9 t10 t11 E c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 : ℝ}
    (h1 : |t1| ≤ c1 * E) (h2 : |t2| ≤ c2 * E) (h3 : |t3| ≤ c3 * E) (h4 : |t4| ≤ c4 * E)
    (h5 : |t5| ≤ c5 * E) (h6 : |t6| ≤ c6 * E) (h7 : |t7| ≤ c7 * E) (h8 : |t8| ≤ c8 * E)
    (h9 : |t9| ≤ c9 * E) (h10 : |t10| ≤ c10 * E) (h11 : |t11| ≤ c11 * E) :
    |t1 - t2 - t3 + t4 + t5 + t6 - t7 - t8 + t9 + t10 + t11|
      ≤ (c1 + c2 + c3 + c4 + c5 + c6 + c7 + c8 + c9 + c10 + c11) * E := by
  have q1 := abs_le.mp h1
  have q2 := abs_le.mp h2
  have q3 := abs_le.mp h3
  have q4 := abs_le.mp h4
  have q5 := abs_le.mp h5
  have q6 := abs_le.mp h6
  have q7 := abs_le.mp h7
  have q8 := abs_le.mp h8
  have q9 := abs_le.mp h9
  have q10 := abs_le.mp h10
  have q11 := abs_le.mp h11
  rw [abs_le]
  constructor <;> linarith [q1.1, q1.2, q2.1, q2.2, q3.1, q3.2, q4.1, q4.2, q5.1, q5.2, q6.1, q6.2,
    q7.1, q7.2, q8.1, q8.2, q9.1, q9.2, q10.1, q10.2, q11.1, q11.2]
theorem kap_00 : kap 0 0 = 13 / 12 := by simp [kap]
theorem kap_10 : kap 1 0 = -1 / 2 := by simp [kap]
theorem kap_01 : kap 0 1 = -1 / 2 := by simp [kap]
theorem kap_11 : kap 1 1 = 17 / 40 := by simp [kap]
theorem kap_30 : kap 3 0 = 0 := by simp [kap]
theorem kap_03 : kap 0 3 = 0 := by simp [kap]
theorem kap_21 : kap 2 1 = 0 := by simp [kap]
theorem kap_12 : kap 1 2 = 0 := by simp [kap]
end DL
theorem BrSum_asymp {C₀ : ℝ} (hM : MobiusHyp C₀) {θ : ℝ} (hθ : 0 < θ) : ∃ C T₀ : ℝ,
    ∀ T : ℝ, T₀ ≤ T → ∀ l : ℝ,
      |BrSum θ T l - (l ^ 3 * (13 / 12) / (3 * Real.log (ymol θ T)) + l ^ 2 / 2
          + l * Real.log (ymol θ T) * (17 / 40))|
        ≤ C * (1 + |l| + Real.log (ymol θ T)) ^ 3 / Real.log (ymol θ T) ^ 2 := by
  obtain ⟨C, T₀, h⟩ := Dsum_asymp hM hθ
  refine ⟨(|(1 / 3 : ℝ)| + |stj 0| + |-(2 * stj 1)| + |2 * stj 2|) * |C|
      + (|(1 / 2 : ℝ)| + |stj 0| + |-(2 * stj 1)|) * |C|
      + (|(1 / 2 : ℝ)| + |stj 0| + |-(2 * stj 1)|) * |C|
      + (|(1 : ℝ)| + |2 * stj 0|) * |C|
      + 1 / 6 * |C| + 1 / 6 * |C| + 1 / 2 * |C| + 1 / 2 * |C|
      + (|stj 0| + |-(2 * stj 1)| + |2 * stj 2|) * (13 / 12)
      + (|stj 0| + |-(2 * stj 1)|) * 1
      + |2 * stj 0 * (17 / 40)| * 1, max T₀ (Real.exp (1 / θ)), fun T hT l => ?_⟩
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
  rw [DL.kap_00] at d00
  rw [DL.kap_10] at d10
  rw [DL.kap_01] at d01
  rw [DL.kap_11] at d11
  rw [DL.kap_30] at d30
  rw [DL.kap_03] at d03
  rw [DL.kap_21] at d21
  rw [DL.kap_12] at d12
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
  have r0 : |2 * stj 0 * (17 / 40)| ≤ |2 * stj 0 * (17 / 40)| * S ^ 0 := by
    rw [pow_zero, mul_one]
  have c6 : |(1 / 6 : ℝ)| ≤ 1 / 6 * S ^ 0 := by
    rw [pow_zero, mul_one, abs_of_nonneg (by norm_num)]
  have c2 : |(1 / 2 : ℝ)| ≤ 1 / 2 * S ^ 0 := by
    rw [pow_zero, mul_one, abs_of_nonneg (by norm_num)]
  have e1 : |13 / 12 * ly ^ 1 / ly ^ 2| ≤ 13 / 12 * ly ^ 1 / ly ^ 2 :=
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
        - (l ^ 3 * (13 / 12) / (3 * ly) + l ^ 2 / 2 + l * ly * (17 / 40))
      = (l ^ 3 / 3 + stj 0 * l ^ 2 - 2 * stj 1 * l + 2 * stj 2)
            * (Dsum θ T 0 0 - 13 / 12 * ly ^ (0 + 0) / ly)
        - (l ^ 2 / 2 + stj 0 * l - 2 * stj 1) * (Dsum θ T 1 0 - -1 / 2 * ly ^ (1 + 0) / ly)
        - (l ^ 2 / 2 + stj 0 * l - 2 * stj 1) * (Dsum θ T 0 1 - -1 / 2 * ly ^ (0 + 1) / ly)
        + (l + 2 * stj 0) * (Dsum θ T 1 1 - 17 / 40 * ly ^ (1 + 1) / ly)
        + 1 / 6 * (Dsum θ T 3 0 - 0 * ly ^ (3 + 0) / ly)
        + 1 / 6 * (Dsum θ T 0 3 - 0 * ly ^ (0 + 3) / ly)
        - 1 / 2 * (Dsum θ T 2 1 - 0 * ly ^ (2 + 1) / ly)
        - 1 / 2 * (Dsum θ T 1 2 - 0 * ly ^ (1 + 2) / ly)
        + (stj 0 * l ^ 2 - 2 * stj 1 * l + 2 * stj 2) * (13 / 12 * ly ^ 1 / ly ^ 2)
        + (stj 0 * l - 2 * stj 1) * (1 * ly ^ 2 / ly ^ 2)
        + 2 * stj 0 * (17 / 40) * (1 * ly ^ 3 / ly ^ 2) := by
    field_simp
    ring
  rw [hid]
  refine (DL.abs_sum11_le b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11).trans (le_of_eq ?_)
  ring
end BHB.M2
end
end Src_BHB_MainT2_DiagLead
section Src_BHB_MainT2_Lead
open MeasureTheory
open scoped BigOperators Real
noncomputable section
namespace BHB.M2
open BHB.MT
namespace LD
theorem integrable_term (w : Weight) (θ : ℝ) {T : ℝ} (hT : 0 < T) (k₁ k₂ : ℕ) :
    Integrable (fun t : ℝ =>
      bcoef θ T k₁ * bcoef θ T k₂ * ((Nat.gcd k₁ k₂ : ℝ) / ((k₁ : ℝ) * k₂))
        * (H0 w T t * Br (Real.log (|t| / (2 * π))) (Real.log (qOf k₁ k₂))
          (Real.log (aOf k₁ k₂)))) :=
  (integrable_H0_Br w hT _ _).const_mul _
theorem H0_mul_BrSum (w : Weight) (θ T t : ℝ) :
    H0 w T t * BrSum θ T (Real.log (|t| / (2 * π)))
      = ∑ k₁ ∈ Krange θ T, ∑ k₂ ∈ Krange θ T,
        bcoef θ T k₁ * bcoef θ T k₂ * ((Nat.gcd k₁ k₂ : ℝ) / ((k₁ : ℝ) * k₂))
          * (H0 w T t * Br (Real.log (|t| / (2 * π))) (Real.log (qOf k₁ k₂))
            (Real.log (aOf k₁ k₂))) := by
  unfold BrSum
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun k₁ _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun k₂ _ => ?_
  ring
end LD
theorem M2pred_eq_integral (w : Weight) (θ : ℝ) {T : ℝ} (hT : 0 < T) :
    M2pred w θ T = ∫ t : ℝ, H0 w T t * BrSum θ T (Real.log (|t| / (2 * π))) := by
  simp only [LD.H0_mul_BrSum]
  rw [integral_finsetSum _ fun k₁ _ =>
    integrable_finsetSum _ fun k₂ _ => LD.integrable_term w θ hT k₁ k₂]
  unfold M2pred Jint
  refine Finset.sum_congr rfl fun k₁ _ => ?_
  rw [integral_finsetSum _ fun k₂ _ => LD.integrable_term w θ hT k₁ k₂]
  refine Finset.sum_congr rfl fun k₂ _ => ?_
  rw [integral_const_mul]
theorem integrable_H0_BrSum (w : Weight) (θ : ℝ) {T : ℝ} (hT : 0 < T) :
    Integrable (fun t : ℝ => H0 w T t * BrSum θ T (Real.log (|t| / (2 * π)))) := by
  simp only [LD.H0_mul_BrSum]
  exact integrable_finsetSum _ fun k₁ _ =>
    integrable_finsetSum _ fun k₂ _ => LD.integrable_term w θ hT k₁ k₂
theorem integral_main_le (w : Weight) {θ : ℝ} (hθ : 0 < θ) (hθ1 : θ ≤ 1) : ∃ C T₀ : ℝ,
    ∀ T : ℝ, T₀ ≤ T →
      |(∫ t : ℝ, H0 w T t * (Real.log (|t| / (2 * π)) ^ 3 * (13 / 12) / (3 * Real.log (ymol θ T))
            + Real.log (|t| / (2 * π)) ^ 2 / 2
            + Real.log (|t| / (2 * π)) * Real.log (ymol θ T) * (17 / 40)))
          - cM θ * w.kap1 * T * Real.log T ^ 3 / (2 * π)|
        ≤ C * T * Real.log T ^ 2 := by
  obtain ⟨C, T₁, h⟩ := H0_moment w
  refine ⟨|C| * (13 / (36 * θ) + 1 / 2 + 17 * θ / 40), max T₁ 3, fun T hT => ?_⟩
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
  have i3 := (integrable_H0_log w hT0 3).const_mul ((13 / 12) / (3 * (θ * Real.log T)))
  have i2 := (integrable_H0_log w hT0 2).const_mul (1 / 2)
  have i1 := (integrable_H0_log w hT0 1).const_mul (θ * Real.log T * (17 / 40))
  have e : (∫ t : ℝ, H0 w T t * (Real.log (|t| / (2 * π)) ^ 3 * (13 / 12) / (3 * (θ * Real.log T))
        + Real.log (|t| / (2 * π)) ^ 2 / 2
        + Real.log (|t| / (2 * π)) * (θ * Real.log T) * (17 / 40)))
      = (13 / 12) / (3 * (θ * Real.log T)) * (∫ t : ℝ, H0 w T t * Real.log (|t| / (2 * π)) ^ 3)
        + 1 / 2 * (∫ t : ℝ, H0 w T t * Real.log (|t| / (2 * π)) ^ 2)
        + θ * Real.log T * (17 / 40) * (∫ t : ℝ, H0 w T t * Real.log (|t| / (2 * π)) ^ 1) := by
    have s2 : (∫ t : ℝ, (13 / 12) / (3 * (θ * Real.log T))
            * (H0 w T t * Real.log (|t| / (2 * π)) ^ 3)
          + 1 / 2 * (H0 w T t * Real.log (|t| / (2 * π)) ^ 2))
        = (∫ t : ℝ, (13 / 12) / (3 * (θ * Real.log T))
            * (H0 w T t * Real.log (|t| / (2 * π)) ^ 3))
          + ∫ t : ℝ, 1 / 2 * (H0 w T t * Real.log (|t| / (2 * π)) ^ 2) := integral_add i3 i2
    have s1 : (∫ t : ℝ, ((13 / 12) / (3 * (θ * Real.log T))
            * (H0 w T t * Real.log (|t| / (2 * π)) ^ 3)
          + 1 / 2 * (H0 w T t * Real.log (|t| / (2 * π)) ^ 2))
          + θ * Real.log T * (17 / 40) * (H0 w T t * Real.log (|t| / (2 * π)) ^ 1))
        = (∫ t : ℝ, (13 / 12) / (3 * (θ * Real.log T))
            * (H0 w T t * Real.log (|t| / (2 * π)) ^ 3)
          + 1 / 2 * (H0 w T t * Real.log (|t| / (2 * π)) ^ 2))
          + ∫ t : ℝ, θ * Real.log T * (17 / 40) * (H0 w T t * Real.log (|t| / (2 * π)) ^ 1) :=
      integral_add (i3.add i2) i1
    rw [← integral_const_mul, ← integral_const_mul, ← integral_const_mul, ← s2, ← s1]
    refine integral_congr_ae (Filter.Eventually.of_forall fun t => ?_)
    show H0 w T t * (Real.log (|t| / (2 * π)) ^ 3 * (13 / 12) / (3 * (θ * Real.log T))
        + Real.log (|t| / (2 * π)) ^ 2 / 2
        + Real.log (|t| / (2 * π)) * (θ * Real.log T) * (17 / 40))
      = (13 / 12) / (3 * (θ * Real.log T)) * (H0 w T t * Real.log (|t| / (2 * π)) ^ 3)
        + 1 / 2 * (H0 w T t * Real.log (|t| / (2 * π)) ^ 2)
        + θ * Real.log T * (17 / 40) * (H0 w T t * Real.log (|t| / (2 * π)) ^ 1)
    ring
  rw [e]
  have hθ0 : θ ≠ 0 := hθ.ne'
  have hLne : Real.log T ≠ 0 := hL0.ne'
  have hπ : (2 * π : ℝ) ≠ 0 := by positivity
  have key : (13 / 12) / (3 * (θ * Real.log T)) * (∫ t : ℝ, H0 w T t * Real.log (|t| / (2 * π)) ^ 3)
        + 1 / 2 * (∫ t : ℝ, H0 w T t * Real.log (|t| / (2 * π)) ^ 2)
        + θ * Real.log T * (17 / 40) * (∫ t : ℝ, H0 w T t * Real.log (|t| / (2 * π)) ^ 1)
        - cM θ * w.kap1 * T * Real.log T ^ 3 / (2 * π)
      = (13 / 12) / (3 * (θ * Real.log T))
          * ((∫ t : ℝ, H0 w T t * Real.log (|t| / (2 * π)) ^ 3)
            - w.kap1 / (2 * π) * T * Real.log T ^ (3 + 1))
        + 1 / 2 * ((∫ t : ℝ, H0 w T t * Real.log (|t| / (2 * π)) ^ 2)
            - w.kap1 / (2 * π) * T * Real.log T ^ (2 + 1))
        + θ * Real.log T * (17 / 40) * ((∫ t : ℝ, H0 w T t * Real.log (|t| / (2 * π)) ^ 1)
            - w.kap1 / (2 * π) * T * Real.log T ^ (1 + 1)) := by
    unfold cM
    field_simp
    ring
  rw [key]
  have c3 : 0 ≤ (13 / 12) / (3 * (θ * Real.log T)) := by positivity
  have c1 : 0 ≤ θ * Real.log T * (17 / 40) := by positivity
  have hTL : 0 ≤ T * Real.log T ^ 2 := by positivity
  have b3 : |(13 / 12) / (3 * (θ * Real.log T))
        * ((∫ t : ℝ, H0 w T t * Real.log (|t| / (2 * π)) ^ 3)
          - w.kap1 / (2 * π) * T * Real.log T ^ (3 + 1))|
      ≤ |C| * (13 / (36 * θ)) * (T * Real.log T ^ 2) := by
    rw [abs_mul, abs_of_nonneg c3]
    calc (13 / 12) / (3 * (θ * Real.log T))
          * |(∫ t : ℝ, H0 w T t * Real.log (|t| / (2 * π)) ^ 3)
            - w.kap1 / (2 * π) * T * Real.log T ^ (3 + 1)|
        ≤ (13 / 12) / (3 * (θ * Real.log T)) * (C * T * Real.log T ^ 3) :=
          mul_le_mul_of_nonneg_left m3 c3
      _ = C * (13 / (36 * θ) * (T * Real.log T ^ 2)) := by
          field_simp
          ring
      _ ≤ |C| * (13 / (36 * θ) * (T * Real.log T ^ 2)) :=
          mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity)
      _ = |C| * (13 / (36 * θ)) * (T * Real.log T ^ 2) := by ring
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
  have b1 : |θ * Real.log T * (17 / 40) * ((∫ t : ℝ, H0 w T t * Real.log (|t| / (2 * π)) ^ 1)
          - w.kap1 / (2 * π) * T * Real.log T ^ (1 + 1))|
      ≤ |C| * (17 * θ / 40) * (T * Real.log T ^ 2) := by
    rw [abs_mul, abs_of_nonneg c1]
    calc θ * Real.log T * (17 / 40) * |(∫ t : ℝ, H0 w T t * Real.log (|t| / (2 * π)) ^ 1)
            - w.kap1 / (2 * π) * T * Real.log T ^ (1 + 1)|
        ≤ θ * Real.log T * (17 / 40) * (C * T * Real.log T ^ 1) :=
          mul_le_mul_of_nonneg_left m1 c1
      _ = C * (17 * θ / 40 * (T * Real.log T ^ 2)) := by ring
      _ ≤ |C| * (17 * θ / 40 * (T * Real.log T ^ 2)) :=
          mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity)
      _ = |C| * (17 * θ / 40) * (T * Real.log T ^ 2) := by ring
  refine (abs_add_le _ _).trans ?_
  refine (add_le_add (abs_add_le _ _) le_rfl).trans ?_
  calc _ ≤ |C| * (13 / (36 * θ)) * (T * Real.log T ^ 2) + |C| * (1 / 2) * (T * Real.log T ^ 2)
          + |C| * (17 * θ / 40) * (T * Real.log T ^ 2) := add_le_add (add_le_add b3 b2) b1
    _ = |C| * (13 / (36 * θ) + 1 / 2 + 17 * θ / 40) * T * Real.log T ^ 2 := by ring
theorem integral_err_le (w : Weight) {θ : ℝ} (hθ : 0 < θ) (hθ1 : θ ≤ 1) : ∃ C T₀ : ℝ,
    ∀ T : ℝ, T₀ ≤ T →
      Integrable (fun t : ℝ => |H0 w T t|
        * ((1 + |Real.log (|t| / (2 * π))| + Real.log (ymol θ T)) ^ 3
          / Real.log (ymol θ T) ^ 2)) ∧
      ∫ t : ℝ, |H0 w T t| * ((1 + |Real.log (|t| / (2 * π))| + Real.log (ymol θ T)) ^ 3
          / Real.log (ymol θ T) ^ 2) ≤ C * T * Real.log T ^ 2 := by
  obtain ⟨C, T₁, h⟩ := H0_abs_moment w
  refine ⟨C / θ ^ 2, max T₁ 3, fun T hT => ?_⟩
  have hT1 : T₁ ≤ T := le_trans (le_max_left _ _) hT
  have hT3 : (3 : ℝ) ≤ T := le_trans (le_max_right _ _) hT
  have hT0 : 0 < T := by linarith
  have hL : 1 ≤ Real.log T := one_le_log hT3
  have hL0 : 0 < Real.log T := lt_of_lt_of_le zero_lt_one hL
  have hly : Real.log (ymol θ T) = θ * Real.log T := BHB.MT.log_ymol hT0 θ
  obtain ⟨hint, hle⟩ := h T hT1
  rw [hly]
  have hly0 : 0 < θ * Real.log T := mul_pos hθ hL0
  have hlyL : θ * Real.log T ≤ Real.log T := by
    calc θ * Real.log T ≤ 1 * Real.log T := mul_le_mul_of_nonneg_right hθ1 hL0.le
      _ = Real.log T := one_mul _
  have hdom : ∀ t : ℝ, |H0 w T t| * ((1 + |Real.log (|t| / (2 * π))| + θ * Real.log T) ^ 3
        / (θ * Real.log T) ^ 2)
      ≤ 1 / (θ * Real.log T) ^ 2
        * (|H0 w T t| * (1 + |Real.log (|t| / (2 * π))| + Real.log T) ^ 3) := by
    intro t
    have h1 : (1 + |Real.log (|t| / (2 * π))| + θ * Real.log T) ^ 3
        ≤ (1 + |Real.log (|t| / (2 * π))| + Real.log T) ^ 3 := by
      refine pow_le_pow_left₀ ?_ (by linarith) 3
      have := abs_nonneg (Real.log (|t| / (2 * π)))
      linarith
    calc |H0 w T t| * ((1 + |Real.log (|t| / (2 * π))| + θ * Real.log T) ^ 3
          / (θ * Real.log T) ^ 2)
        = 1 / (θ * Real.log T) ^ 2
          * (|H0 w T t| * (1 + |Real.log (|t| / (2 * π))| + θ * Real.log T) ^ 3) := by ring
      _ ≤ 1 / (θ * Real.log T) ^ 2
          * (|H0 w T t| * (1 + |Real.log (|t| / (2 * π))| + Real.log T) ^ 3) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h1 (abs_nonneg _))
            (by positivity)
  have hnn : ∀ t : ℝ, 0 ≤ |H0 w T t| * ((1 + |Real.log (|t| / (2 * π))| + θ * Real.log T) ^ 3
        / (θ * Real.log T) ^ 2) := by
    intro t
    have := abs_nonneg (Real.log (|t| / (2 * π)))
    have h1 : 0 ≤ 1 + |Real.log (|t| / (2 * π))| + θ * Real.log T := by linarith
    exact mul_nonneg (abs_nonneg _) (div_nonneg (pow_nonneg h1 3) (by positivity))
  have hmeas : AEStronglyMeasurable (fun t : ℝ => |H0 w T t|
      * ((1 + |Real.log (|t| / (2 * π))| + θ * Real.log T) ^ 3 / (θ * Real.log T) ^ 2)) := by
    have hH : Measurable (H0 w T) := (continuous_H0 w T).measurable
    have hl : Measurable (fun t : ℝ => Real.log (|t| / (2 * π))) :=
      Real.measurable_log.comp ((continuous_abs.measurable).div_const _)
    exact ((continuous_abs.measurable.comp hH).mul
      ((((measurable_const.add (continuous_abs.measurable.comp hl)).add
        measurable_const).pow_const 3).div_const _)).aestronglyMeasurable
  have hdomI : Integrable (fun t : ℝ => 1 / (θ * Real.log T) ^ 2
      * (|H0 w T t| * (1 + |Real.log (|t| / (2 * π))| + Real.log T) ^ 3)) :=
    hint.const_mul _
  have hI : Integrable (fun t : ℝ => |H0 w T t|
      * ((1 + |Real.log (|t| / (2 * π))| + θ * Real.log T) ^ 3 / (θ * Real.log T) ^ 2)) := by
    refine hdomI.mono' hmeas (Filter.Eventually.of_forall fun t => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (hnn t)]
    exact hdom t
  refine ⟨hI, ?_⟩
  calc ∫ t : ℝ, |H0 w T t| * ((1 + |Real.log (|t| / (2 * π))| + θ * Real.log T) ^ 3
          / (θ * Real.log T) ^ 2)
      ≤ ∫ t : ℝ, 1 / (θ * Real.log T) ^ 2
          * (|H0 w T t| * (1 + |Real.log (|t| / (2 * π))| + Real.log T) ^ 3) :=
        integral_mono hI hdomI hdom
    _ = 1 / (θ * Real.log T) ^ 2
          * ∫ t : ℝ, |H0 w T t| * (1 + |Real.log (|t| / (2 * π))| + Real.log T) ^ 3 :=
        integral_const_mul _ _
    _ ≤ 1 / (θ * Real.log T) ^ 2 * (C * T * Real.log T ^ 4) :=
        mul_le_mul_of_nonneg_left hle (by positivity)
    _ = C / θ ^ 2 * T * Real.log T ^ 2 := by
        have hθ0 : θ ≠ 0 := hθ.ne'
        have hLne : Real.log T ≠ 0 := hL0.ne'
        field_simp
theorem M2pred_asymp (w : Weight) {θ : ℝ} (hθ : 0 < θ) (hθ1 : θ ≤ 1) {C₀ : ℝ}
    (hM : MobiusHyp C₀) : ∃ C T₀ : ℝ, ∀ T : ℝ, T₀ ≤ T →
      |M2pred w θ T - cM θ * w.kap1 * T * Real.log T ^ 3 / (2 * π)| ≤ C * T * Real.log T ^ 2 := by
  obtain ⟨C₁, T₁, h₁⟩ := BrSum_asymp hM hθ
  obtain ⟨C₂, T₂, h₂⟩ := integral_main_le w hθ hθ1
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
  have hI := integrable_H0_BrSum w θ hT0
  have hm : Integrable (fun t : ℝ => H0 w T t
      * (Real.log (|t| / (2 * π)) ^ 3 * (13 / 12) / (3 * Real.log (ymol θ T))
        + Real.log (|t| / (2 * π)) ^ 2 / 2
        + Real.log (|t| / (2 * π)) * Real.log (ymol θ T) * (17 / 40))) := by
    have j1 := (integrable_H0_log w hT0 3).const_mul ((13 / 12) / (3 * Real.log (ymol θ T)))
    have j2 := (integrable_H0_log w hT0 2).const_mul (1 / 2)
    have j3 := (integrable_H0_log w hT0 1).const_mul (Real.log (ymol θ T) * (17 / 40))
    refine ((j1.add j2).add j3).congr (Filter.Eventually.of_forall fun t => ?_)
    simp only [Pi.add_apply]
    ring
  rw [M2pred_eq_integral w θ hT0]
  have e : (∫ t : ℝ, H0 w T t * BrSum θ T (Real.log (|t| / (2 * π))))
        - cM θ * w.kap1 * T * Real.log T ^ 3 / (2 * π)
      = ((∫ t : ℝ, H0 w T t * BrSum θ T (Real.log (|t| / (2 * π))))
          - ∫ t : ℝ, H0 w T t
            * (Real.log (|t| / (2 * π)) ^ 3 * (13 / 12) / (3 * Real.log (ymol θ T))
              + Real.log (|t| / (2 * π)) ^ 2 / 2
              + Real.log (|t| / (2 * π)) * Real.log (ymol θ T) * (17 / 40)))
        + ((∫ t : ℝ, H0 w T t
            * (Real.log (|t| / (2 * π)) ^ 3 * (13 / 12) / (3 * Real.log (ymol θ T))
              + Real.log (|t| / (2 * π)) ^ 2 / 2
              + Real.log (|t| / (2 * π)) * Real.log (ymol θ T) * (17 / 40)))
          - cM θ * w.kap1 * T * Real.log T ^ 3 / (2 * π)) := by ring
  rw [e]
  refine (abs_add_le _ _).trans ?_
  have d1 : |(∫ t : ℝ, H0 w T t * BrSum θ T (Real.log (|t| / (2 * π))))
        - ∫ t : ℝ, H0 w T t
          * (Real.log (|t| / (2 * π)) ^ 3 * (13 / 12) / (3 * Real.log (ymol θ T))
            + Real.log (|t| / (2 * π)) ^ 2 / 2
            + Real.log (|t| / (2 * π)) * Real.log (ymol θ T) * (17 / 40))|
      ≤ |C₁| * (C₃ * T * Real.log T ^ 2) := by
    rw [← integral_sub hI hm]
    have hb : ∀ t : ℝ, ‖H0 w T t * BrSum θ T (Real.log (|t| / (2 * π)))
          - H0 w T t * (Real.log (|t| / (2 * π)) ^ 3 * (13 / 12) / (3 * Real.log (ymol θ T))
            + Real.log (|t| / (2 * π)) ^ 2 / 2
            + Real.log (|t| / (2 * π)) * Real.log (ymol θ T) * (17 / 40))‖
        ≤ |C₁| * (|H0 w T t| * ((1 + |Real.log (|t| / (2 * π))| + Real.log (ymol θ T)) ^ 3
          / Real.log (ymol θ T) ^ 2)) := by
      intro t
      rw [← mul_sub, Real.norm_eq_abs, abs_mul]
      have h := h₁ T hT1 (Real.log (|t| / (2 * π)))
      have hE : 0 ≤ (1 + |Real.log (|t| / (2 * π))| + Real.log (ymol θ T)) ^ 3
          / Real.log (ymol θ T) ^ 2 := by positivity
      have h' : |BrSum θ T (Real.log (|t| / (2 * π)))
            - (Real.log (|t| / (2 * π)) ^ 3 * (13 / 12) / (3 * Real.log (ymol θ T))
              + Real.log (|t| / (2 * π)) ^ 2 / 2
              + Real.log (|t| / (2 * π)) * Real.log (ymol θ T) * (17 / 40))|
          ≤ |C₁| * ((1 + |Real.log (|t| / (2 * π))| + Real.log (ymol θ T)) ^ 3
            / Real.log (ymol θ T) ^ 2) := by
        refine h.trans ?_
        rw [mul_div_assoc]
        exact mul_le_mul_of_nonneg_right (le_abs_self _) hE
      calc |H0 w T t| * |BrSum θ T (Real.log (|t| / (2 * π)))
            - (Real.log (|t| / (2 * π)) ^ 3 * (13 / 12) / (3 * Real.log (ymol θ T))
              + Real.log (|t| / (2 * π)) ^ 2 / 2
              + Real.log (|t| / (2 * π)) * Real.log (ymol θ T) * (17 / 40))|
          ≤ |H0 w T t| * (|C₁| * ((1 + |Real.log (|t| / (2 * π))| + Real.log (ymol θ T)) ^ 3
            / Real.log (ymol θ T) ^ 2)) := mul_le_mul_of_nonneg_left h' (abs_nonneg _)
        _ = |C₁| * (|H0 w T t| * ((1 + |Real.log (|t| / (2 * π))| + Real.log (ymol θ T)) ^ 3
            / Real.log (ymol θ T) ^ 2)) := by ring
    calc |∫ t : ℝ, (H0 w T t * BrSum θ T (Real.log (|t| / (2 * π)))
            - H0 w T t * (Real.log (|t| / (2 * π)) ^ 3 * (13 / 12) / (3 * Real.log (ymol θ T))
              + Real.log (|t| / (2 * π)) ^ 2 / 2
              + Real.log (|t| / (2 * π)) * Real.log (ymol θ T) * (17 / 40)))|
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
end
end Src_BHB_MainT2_Lead
section Src_BHB_MainT2_Main
open MeasureTheory Complex
open scoped BigOperators Real
noncomputable section
namespace BHB.M2
theorem M2inf_asymp_O (w : Weight) {θ : ℝ} (hθ : 0 < θ) (hθ' : θ < 1 / 2) {C₀ : ℝ}
    (hM : BHB.MT.MobiusHyp C₀) : ∃ CA CB T₀ : ℝ, ∀ T : ℝ, T₀ ≤ T →
      |M2inf w.h θ T - cM θ * w.kap1 * T * Real.log T ^ 3 / (2 * π)|
        ≤ CA * T ^ (1 / 2 + θ) * Real.log T ^ 5 + CB * T * Real.log T ^ 2 := by
  obtain ⟨CA, TA, hA⟩ := M2inf_sub_M2pred_le w hθ hθ'
  obtain ⟨CB, TB, hB⟩ := M2pred_asymp w hθ (by linarith) hM
  refine ⟨CA, CB, max TA TB, fun T hT => ?_⟩
  have a := hA T (le_trans (le_max_left _ _) hT)
  have b := hB T (le_trans (le_max_right _ _) hT)
  have e : M2inf w.h θ T - cM θ * w.kap1 * T * Real.log T ^ 3 / (2 * π)
      = (M2inf w.h θ T - M2pred w θ T)
        + (M2pred w θ T - cM θ * w.kap1 * T * Real.log T ^ 3 / (2 * π)) := by ring
  rw [e]
  exact (abs_add_le _ _).trans (add_le_add a b)
end BHB.M2
theorem BHB.M2inf_asymp (hRH : RiemannHypothesis) (w : Weight) {θ : ℝ} (hθ : 0 < θ)
    (hθ' : θ < 1 / 2) :
    ∀ δ > 0, ∃ T₀ : ℝ, ∀ T ≥ T₀,
      |M2inf w.h θ T - cM θ * w.kap1 * T * Real.log T ^ 3 / (2 * π)|
        ≤ δ * T * Real.log T ^ 3 := by
  intro δ hδ
  obtain ⟨C₀, hM⟩ := BHB.MT.mobiusHyp_of_RH hRH
  obtain ⟨CA, CB, T₁, h₁⟩ := BHB.M2.M2inf_asymp_O w hθ hθ' hM
  obtain ⟨T₂, h₂⟩ := BHB.Red.eventually_power_le (a := 1 / 2 + θ) (by linarith) 5 CA
    (δ := δ / 2) (by positivity)
  refine ⟨max (max T₁ T₂) (max 3 (Real.exp (2 * |CB| / δ))), fun T hT => ?_⟩
  have hT1 : T₁ ≤ T := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hT
  have hT2 : T₂ ≤ T := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hT
  have hT3 : (3 : ℝ) ≤ T := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hT
  have hT4 : Real.exp (2 * |CB| / δ) ≤ T :=
    le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hT
  have hT0 : 0 < T := by linarith
  have hL : 1 ≤ Real.log T := BHB.M2.one_le_log hT3
  have hL0 : 0 ≤ Real.log T := le_trans zero_le_one hL
  have hLB : 2 * |CB| / δ ≤ Real.log T := by
    rw [Real.le_log_iff_exp_le hT0]
    exact hT4
  have hCB : |CB| ≤ δ / 2 * Real.log T := by
    rw [div_le_iff₀ hδ] at hLB
    linarith
  have hL3 : 1 ≤ Real.log T ^ 3 := one_le_pow₀ hL
  have a := h₁ T hT1
  have b := h₂ T hT2
  have c1 : CA * T ^ (1 / 2 + θ) * Real.log T ^ 5 ≤ δ / 2 * T * Real.log T ^ 3 := by
    calc CA * T ^ (1 / 2 + θ) * Real.log T ^ 5 ≤ δ / 2 * T := b
      _ = δ / 2 * T * 1 := (mul_one _).symm
      _ ≤ δ / 2 * T * Real.log T ^ 3 :=
          mul_le_mul_of_nonneg_left hL3 (by positivity)
  have c2 : CB * T * Real.log T ^ 2 ≤ δ / 2 * T * Real.log T ^ 3 := by
    have hTL : 0 ≤ T * Real.log T ^ 2 := by positivity
    calc CB * T * Real.log T ^ 2 = CB * (T * Real.log T ^ 2) := by ring
      _ ≤ |CB| * (T * Real.log T ^ 2) := mul_le_mul_of_nonneg_right (le_abs_self _) hTL
      _ ≤ δ / 2 * Real.log T * (T * Real.log T ^ 2) := mul_le_mul_of_nonneg_right hCB hTL
      _ = δ / 2 * T * Real.log T ^ 3 := by ring
  calc |M2inf w.h θ T - cM θ * w.kap1 * T * Real.log T ^ 3 / (2 * π)|
      ≤ CA * T ^ (1 / 2 + θ) * Real.log T ^ 5 + CB * T * Real.log T ^ 2 := a
    _ ≤ δ / 2 * T * Real.log T ^ 3 + δ / 2 * T * Real.log T ^ 3 := add_le_add c1 c2
    _ = δ * T * Real.log T ^ 3 := by ring
end
end Src_BHB_MainT2_Main
section Src_BHB_MainTP_Defs
open MeasureTheory Complex
open scoped BigOperators ArithmeticFunction ArithmeticFunction.Moebius Nat Real
noncomputable section
namespace BHB.MTP
open BHB.MT
def rhoT (T : ℝ) : ℝ := 1 / (50 * Real.log T)
def cc (ρ : ℝ) (n : ℕ) (f : ℂ → ℂ) : ℂ :=
  (2 * π * I)⁻¹ * ∮ z in C(0, ρ), f z / z ^ (n + 1)
def DDc (ρ : ℝ) (F : ℂ → ℂ → ℂ → ℂ → ℂ) : ℂ :=
  -(2 * cc ρ 2 (fun α => cc ρ 1 (fun β => F α 0 β 0))
    + cc ρ 1 (fun α => cc ρ 1 (fun ν => cc ρ 1 (fun β => F α ν β 0)))
    + cc ρ 1 (fun α => cc ρ 1 (fun w => cc ρ 1 (fun β => F α 0 β w))))
def polyD (ρ : ℝ) : Set (ℂ × ℂ × ℂ × ℂ) :=
  {x | ‖x.1‖ ≤ ρ ∧ ‖x.2.1‖ ≤ ρ ∧ ‖x.2.2.1‖ ≤ ρ ∧ ‖x.2.2.2‖ ≤ ρ}
def PolyCont (ρ : ℝ) (F : ℂ → ℂ → ℂ → ℂ → ℂ) : Prop :=
  ContinuousOn (fun x : ℂ × ℂ × ℂ × ℂ => F x.1 x.2.1 x.2.2.1 x.2.2.2) (polyD ρ)
def sqBdy (r : ℝ) : Set ℂ := {ε | max |ε.re| |ε.im| = r}
def sqInt (r : ℝ) (f : ℂ → ℂ) : ℂ :=
  (∫ x in (-r)..r, f ((x : ℂ) + ((-r : ℝ) : ℂ) * I)) - (∫ x in (-r)..r, f ((x : ℂ) + (r : ℂ) * I))
    + I * (∫ y in (-r)..r, f ((r : ℂ) + (y : ℂ) * I))
    - I * (∫ y in (-r)..r, f (((-r : ℝ) : ℂ) + (y : ℂ) * I))
def csh (ν β : ℂ) (n : ℕ) : ℂ :=
  ∑ e ∈ n.divisors, (μ (n / e) : ℂ) * ((n / e : ℕ) : ℂ) ^ (-ν) * (e : ℂ) ^ (-ν - β)
def ash (α ν β : ℂ) (M : ℕ) : ℂ :=
  ∑ d ∈ M.divisors, ∑ n ∈ d.divisors, ((d / n : ℕ) : ℂ) ^ (-α) * csh ν β n
def MainPsh (h : ℝ → ℝ) (θ T : ℝ) (α ν β w : ℂ) : ℂ :=
  -2 * ∑ k₁ ∈ Krange θ T, ∑ k₂ ∈ Krange θ T, ((bcoef θ T k₁ * bcoef θ T k₂ / k₂ : ℝ) : ℂ) *
    (((k₂ : ℂ) / (k₁ : ℂ)) ^ w *
      ∑' M : ℕ, ash α ν β M *
        ((rmean k₂ (M * k₁) * Hsym h (2 * π * ((M : ℝ) * k₁ / k₂) / T) : ℝ) : ℂ))
def Vsh (h : ℝ → ℝ) (q : ℕ) (Y : ℝ) (α ν β : ℂ) : ℂ :=
  ∑' M : ℕ, ash α ν β M * ((rmean q M * Hsym h ((M : ℝ) / Y) : ℝ) : ℂ)
def Ht (h : ℝ → ℝ) (s : ℂ) : ℂ := mellin (fun x : ℝ => ((Hsym h x : ℝ) : ℂ)) s
def Zsh (α ν β s : ℂ) : ℂ :=
  riemannZeta s * riemannZeta (s + α) * riemannZeta (s + ν + β) / riemannZeta (s + ν)
def thp (α ν β : ℂ) (p : ℕ) (s : ℂ) : ℂ :=
  1 - (p : ℂ) / ((p : ℂ) - 1) *
    ((1 - (p : ℂ) ^ (-s)) * (1 - (p : ℂ) ^ (-s - α)) * (1 - (p : ℂ) ^ (-s - ν - β))
      / (1 - (p : ℂ) ^ (-s - ν)))
def Thq (α ν β : ℂ) (q : ℕ) (s : ℂ) : ℂ := ∏ p ∈ q.primeFactors, thp α ν β p s
def Zl (ε α ν β : ℂ) : ℂ := (ε + ν) / (ε * (ε + α) * (ε + ν + β))
def Pm (y : ℝ) (k : ℕ) : ℝ := Ppoly (Real.log (y / k) / Real.log y)
def SS (y : ℝ) (ε α ν β w : ℂ) : ℂ :=
  ∑ k₁ ∈ Finset.Icc 1 ⌊y⌋₊, ∑ k₂ ∈ Finset.Icc 1 ⌊y⌋₊,
    (((μ k₁ : ℝ) * Pm y k₁ * ((μ k₂ : ℝ) * Pm y k₂) : ℝ) : ℂ) *
      ((k₁ : ℂ) ^ (-1 - (ε + w)) * (k₂ : ℂ) ^ (ε + w) * Thq α ν β (k₂ / Nat.gcd k₁ k₂) (1 + ε))
def taup (ε α ν β w : ℂ) (p : ℕ) : ℂ := (p : ℂ) ^ (1 + (ε + w)) * thp α ν β p (1 + ε)
def psiN (ε α ν β : ℂ) (n : ℕ) : ℂ := ∏ p ∈ n.primeFactors, (1 - thp α ν β p (1 + ε)) / (p : ℂ)
def AAn (y : ℝ) (lam : ℂ) (n : ℕ) : ℂ :=
  ∑ a ∈ (Finset.Icc 1 ⌊y / n⌋₊).filter (fun a => Nat.Coprime a n),
    (μ a : ℂ) * (a : ℂ) ^ (-1 - lam) * (Pm y (n * a) : ℂ)
def QQn (y : ℝ) (ε α ν β w : ℂ) (n : ℕ) : ℂ :=
  ∑ q ∈ (Finset.Icc 1 ⌊y / n⌋₊).filter (fun q => Nat.Coprime q n),
    (μ q : ℂ) * (∏ p ∈ q.primeFactors, taup ε α ν β w p) / (q : ℂ) * (Pm y (n * q) : ℂ)
def varpi (n : ℕ) : ℝ := ∑ p ∈ n.primeFactors, Real.log p / ((p : ℝ) - 1)
def cv (f g : ℝ → ℂ) (v : ℝ) : ℂ := ∫ u in (0 : ℝ)..v, f u * g (v - u)
def x1 (ε w : ℂ) (v : ℝ) : ℂ := ε * exp ((ε + w) * v)
def x2 (ν β w : ℂ) (v : ℝ) : ℂ := β * exp ((w - ν) * v)
def x3 (α w : ℂ) (_v : ℝ) : ℂ := α - w
def Dker (ε α ν β w : ℂ) (v : ℝ) : ℂ :=
  x1 ε w v + x2 ν β w v + x3 α w v + cv (x1 ε w) (x2 ν β w) v + cv (x1 ε w) (x3 α w) v
    + cv (x2 ν β w) (x3 α w) v + cv (x1 ε w) (cv (x2 ν β w) (x3 α w)) v
def msh (ε α ν β w : ℂ) (t : ℝ) : ℂ :=
  (exp ((ε + w) * t) - exp (w * t)) + (exp ((w - ν) * t) - exp ((w - ν - β) * t))
    + (1 - exp ((w - α) * t))
def AAm (ly : ℝ) (lam : ℂ) (V : ℝ) : ℂ := (dPpoly (V / ly) / ly : ℝ) + lam * (Ppoly (V / ly) : ℝ)
def QQm (ly : ℝ) (ε α ν β w : ℂ) (V : ℝ) : ℂ :=
  (1 / ly : ℝ) * ((dPpoly (V / ly) : ℝ)
    + ∫ v in (0 : ℝ)..V, (dPpoly ((V - v) / ly) : ℝ) * Dker ε α ν β w v)
def SSlead (ly : ℝ) (ε α ν β w : ℂ) : ℂ :=
  ∫ V in (0 : ℝ)..ly, AAm ly (ε + w) V * QQm ly ε α ν β w V
def Xi (ly : ℝ) (ε : ℂ) : ℂ :=
  (13 / 4 : ℂ) / (ly * ε ^ 5) + 1 / (2 * ε ^ 4) - (19 / 120 : ℂ) * ly / ε ^ 3
    - (49 / 288 : ℂ) * ly ^ 2 / ε ^ 2
def leadPoly (L₀ ly : ℝ) : ℝ :=
  13 * L₀ ^ 4 / (96 * ly) + L₀ ^ 3 / 12 - 19 * ly * L₀ ^ 2 / 240 - 49 * ly ^ 2 * L₀ / 288
def JJ (h : ℝ → ℝ) (θ T : ℝ) (α ν β w : ℂ) : ℂ :=
  (2 * π * I)⁻¹ * sqInt (4 * rhoT T) (fun ε =>
    Ht h (1 + ε) * ((T / (2 * π) : ℝ) : ℂ) ^ ε * Zsh α ν β (1 + ε) * SS (ymol θ T) ε α ν β w)
def JJlead (κ θ T : ℝ) (α ν β w : ℂ) : ℂ :=
  (κ : ℂ) * ((2 * π * I)⁻¹ * sqInt (4 * rhoT T) (fun ε =>
    exp (ε * (L0 T : ℝ)) * (Zl ε α ν β * SSlead (Real.log (ymol θ T)) ε α ν β w)))
theorem abs_rmean_le (q M : ℕ) : |rmean q M| ≤ 1 := by
  unfold rmean
  set n := q / Nat.gcd q M with hn
  rw [abs_div]
  have h1 : |(μ n : ℝ)| ≤ 1 := by
    have h := ArithmeticFunction.abs_moebius_le_one (n := n)
    have h' : ((|μ n| : ℤ) : ℝ) ≤ 1 := by exact_mod_cast h
    simpa using h'
  rcases Nat.eq_zero_or_pos n with h0 | hpos
  · rw [h0]
    simp
  · have h2 : (1 : ℝ) ≤ |(φ n : ℝ)| := by
      rw [abs_of_nonneg (Nat.cast_nonneg _)]
      exact_mod_cast Nat.totient_pos.mpr hpos
    rw [div_le_one (by linarith)]
    linarith
theorem rhoT_pos {T : ℝ} (hT : 1 < T) : 0 < rhoT T := by
  unfold rhoT
  have := Real.log_pos hT
  positivity
theorem rhoT_mul_log_ymol {T : ℝ} (hT : 1 < T) (θ : ℝ) :
    rhoT T * Real.log (ymol θ T) = θ / 50 := by
  have hL := Real.log_pos hT
  rw [log_ymol (by linarith) θ]
  unfold rhoT
  field_simp
theorem leadPoly_diag {θ L : ℝ} (hθ : θ ≠ 0) (hL : L ≠ 0) :
    leadPoly L (θ * L) = -(cP θ) / 2 * L ^ 3 := by
  unfold leadPoly cP
  field_simp
  ring
end BHB.MTP
end
end Src_BHB_MainTP_Defs
section Src_BHB_MainTP_Cauchy
open MeasureTheory Complex
open scoped BigOperators Nat Real
noncomputable section
namespace BHB.MTP
theorem cc_const_mul (ρ : ℝ) (n : ℕ) (c : ℂ) (f : ℂ → ℂ) :
    cc ρ n (fun z => c * f z) = c * cc ρ n f := by
  unfold cc
  have h : (fun z : ℂ => c * f z / z ^ (n + 1)) = fun z : ℂ => c • (f z / z ^ (n + 1)) := by
    funext z
    rw [smul_eq_mul, mul_div_assoc]
  rw [h, circleIntegral.integral_smul, smul_eq_mul]
  ring
theorem cc_congr {ρ : ℝ} (hρ : 0 ≤ ρ) (n : ℕ) {f g : ℂ → ℂ}
    (h : ∀ z : ℂ, ‖z‖ = ρ → f z = g z) : cc ρ n f = cc ρ n g := by
  unfold cc
  congr 1
  apply circleIntegral.integral_congr hρ
  intro z hz
  have hz' : ‖z‖ = ρ := by simpa using hz
  change f z / z ^ (n + 1) = g z / z ^ (n + 1)
  rw [h z hz']
theorem norm_cc_le {ρ : ℝ} (hρ : 0 < ρ) (n : ℕ) {f : ℂ → ℂ} {E : ℝ}
    (hf : ∀ z : ℂ, ‖z‖ = ρ → ‖f z‖ ≤ E) : ‖cc ρ n f‖ ≤ E / ρ ^ n := by
  unfold cc
  have h1 : ‖∮ z in C(0, ρ), f z / z ^ (n + 1)‖ ≤ 2 * π * ρ * (E / ρ ^ (n + 1)) := by
    apply circleIntegral.norm_integral_le_of_norm_le_const hρ.le
    intro z hz
    have hz' : ‖z‖ = ρ := by simpa using hz
    rw [norm_div, norm_pow, hz']
    exact div_le_div_of_nonneg_right (hf z hz') (by positivity)
  have h2 : ‖(2 * π * I : ℂ)⁻¹‖ = (2 * π)⁻¹ := by
    rw [norm_inv, norm_mul, norm_mul, Complex.norm_I, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos Real.pi_pos]
    norm_num
  rw [norm_mul, h2]
  have hπ : (0 : ℝ) < 2 * π := by positivity
  calc (2 * π)⁻¹ * ‖∮ z in C(0, ρ), f z / z ^ (n + 1)‖
      ≤ (2 * π)⁻¹ * (2 * π * ρ * (E / ρ ^ (n + 1))) :=
        mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr hπ.le)
    _ = E / ρ ^ n := by
        rw [pow_succ]
        field_simp
theorem continuousOn_inv_pow_sphere {ρ : ℝ} (hρ : 0 < ρ) (n : ℕ) :
    ContinuousOn (fun z : ℂ => (z ^ (n + 1))⁻¹) (Metric.sphere (0 : ℂ) ρ) := by
  apply ContinuousOn.inv₀ (by fun_prop)
  intro z hz
  have hz' : ‖z‖ = ρ := by simpa using hz
  have : z ≠ 0 := by
    intro h
    rw [h, norm_zero] at hz'
    linarith
  exact pow_ne_zero _ this
theorem cc_add {ρ : ℝ} (hρ : 0 < ρ) (n : ℕ) {f g : ℂ → ℂ}
    (hf : ContinuousOn f (Metric.sphere (0 : ℂ) ρ)) (hg : ContinuousOn g (Metric.sphere (0 : ℂ) ρ)) :
    cc ρ n (fun z => f z + g z) = cc ρ n f + cc ρ n g := by
  unfold cc
  have hz := continuousOn_inv_pow_sphere hρ n
  have h1 : CircleIntegrable (fun z => f z / z ^ (n + 1)) 0 ρ :=
    (hf.mul hz).circleIntegrable hρ.le
  have h2 : CircleIntegrable (fun z => g z / z ^ (n + 1)) 0 ρ :=
    (hg.mul hz).circleIntegrable hρ.le
  have e : (fun z : ℂ => (f z + g z) / z ^ (n + 1))
      = fun z => f z / z ^ (n + 1) + g z / z ^ (n + 1) := by
    funext z
    ring
  rw [e, circleIntegral.integral_add h1 h2]
  ring
theorem cc_sub {ρ : ℝ} (hρ : 0 < ρ) (n : ℕ) {f g : ℂ → ℂ}
    (hf : ContinuousOn f (Metric.sphere (0 : ℂ) ρ)) (hg : ContinuousOn g (Metric.sphere (0 : ℂ) ρ)) :
    cc ρ n (fun z => f z - g z) = cc ρ n f - cc ρ n g := by
  unfold cc
  have hz := continuousOn_inv_pow_sphere hρ n
  have h1 : CircleIntegrable (fun z => f z / z ^ (n + 1)) 0 ρ :=
    (hf.mul hz).circleIntegrable hρ.le
  have h2 : CircleIntegrable (fun z => g z / z ^ (n + 1)) 0 ρ :=
    (hg.mul hz).circleIntegrable hρ.le
  have e : (fun z : ℂ => (f z - g z) / z ^ (n + 1))
      = fun z => f z / z ^ (n + 1) - g z / z ^ (n + 1) := by
    funext z
    ring
  rw [e, circleIntegral.integral_sub h1 h2]
  ring
theorem cc_finset_sum {ρ : ℝ} (hρ : 0 < ρ) (n : ℕ) {ι : Type*} (s : Finset ι) {f : ι → ℂ → ℂ}
    (hf : ∀ i ∈ s, ContinuousOn (f i) (Metric.sphere (0 : ℂ) ρ)) :
    cc ρ n (fun z => ∑ i ∈ s, f i z) = ∑ i ∈ s, cc ρ n (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    have h := cc_const_mul ρ n 0 (fun _ => 0)
    simpa using h
  | insert a s ha ih =>
    have hfa := hf a (Finset.mem_insert_self a s)
    have hfs : ∀ i ∈ s, ContinuousOn (f i) (Metric.sphere (0 : ℂ) ρ) :=
      fun i hi => hf i (Finset.mem_insert_of_mem hi)
    have hsum : ContinuousOn (fun z => ∑ i ∈ s, f i z) (Metric.sphere (0 : ℂ) ρ) :=
      continuousOn_finsetSum s hfs
    simp only [Finset.sum_insert ha]
    rw [cc_add hρ n hfa hsum, ih hfs]
theorem cc_eq_iteratedDeriv {ρ : ℝ} (hρ : 0 < ρ) (n : ℕ) {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (Metric.closedBall (0 : ℂ) ρ)) :
    cc ρ n f = iteratedDeriv n f 0 / (n ! : ℂ) := by
  unfold cc
  have h := DifferentiableOn.circleIntegral_one_div_sub_center_pow_smul hρ n hf
  have e : (∮ z in C(0, ρ), f z / z ^ (n + 1)) = ∮ z in C(0, ρ), (1 / (z - 0) ^ (n + 1)) • f z := by
    congr 1
    funext z
    rw [sub_zero, smul_eq_mul]
    ring
  rw [e, h, smul_eq_mul]
  have h2 : (2 * π * I : ℂ) ≠ 0 := Complex.two_pi_I_ne_zero
  field_simp
theorem cc_zero_eq {ρ : ℝ} (hρ : 0 < ρ) {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (Metric.closedBall (0 : ℂ) ρ)) : cc ρ 0 f = f 0 := by
  rw [cc_eq_iteratedDeriv hρ 0 hf]
  simp
theorem cc_one_eq_deriv {ρ : ℝ} (hρ : 0 < ρ) {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (Metric.closedBall (0 : ℂ) ρ)) : cc ρ 1 f = deriv f 0 := by
  rw [cc_eq_iteratedDeriv hρ 1 hf]
  simp
theorem cc_const {ρ : ℝ} (hρ : 0 < ρ) (n : ℕ) (c : ℂ) :
    cc ρ n (fun _ => c) = if n = 0 then c else 0 := by
  rw [cc_eq_iteratedDeriv hρ n (differentiableOn_const c), iteratedDeriv_const]
  split_ifs with h
  · subst h
    simp
  · simp
theorem cc_exp {ρ : ℝ} (hρ : 0 < ρ) (n : ℕ) (a : ℂ) :
    cc ρ n (fun z => exp (a * z)) = a ^ n / (n ! : ℂ) := by
  rw [cc_eq_iteratedDeriv hρ n
    (by fun_prop : Differentiable ℂ fun z => exp (a * z)).differentiableOn]
  rw [iteratedDeriv_cexp_const_mul]
  simp
theorem cc_cpow_neg {ρ : ℝ} (hρ : 0 < ρ) (n : ℕ) {x : ℝ} (hx : 0 < x) :
    cc ρ n (fun z => (x : ℂ) ^ (-z)) = (-(Real.log x : ℂ)) ^ n / (n ! : ℂ) := by
  have e : (fun z : ℂ => (x : ℂ) ^ (-z)) = fun z => exp (-(Real.log x : ℂ) * z) := by
    funext z
    rw [Complex.cpow_def_of_ne_zero (by exact_mod_cast hx.ne'), Complex.ofReal_log hx.le]
    ring_nf
  rw [e, cc_exp hρ n]
theorem cc_succ_mul_id (ρ : ℝ) (n : ℕ) (f : ℂ → ℂ) :
    cc ρ (n + 1) (fun z => z * f z) = cc ρ n f := by
  unfold cc
  have h : (fun z : ℂ => z * f z / z ^ (n + 1 + 1)) = fun z : ℂ => f z / z ^ (n + 1) := by
    funext z
    rcases eq_or_ne z 0 with rfl | hz
    · simp
    · field_simp
      ring
  rw [h]
theorem cc_inv_add {ρ : ℝ} (hρ : 0 < ρ) (n : ℕ) {e : ℂ} (he : ρ < ‖e‖) :
    cc ρ n (fun z => (e + z)⁻¹) = (-1) ^ n / e ^ (n + 1) := by
  have he0 : e ≠ 0 := by
    intro h
    rw [h, norm_zero] at he
    linarith
  have hne : ∀ z : ℂ, ‖z‖ ≤ ρ → e + z ≠ 0 := by
    intro z hz h
    have h' : e = -z := eq_neg_of_add_eq_zero_left h
    rw [h', norm_neg] at he
    linarith
  induction n with
  | zero =>
    have hd : DifferentiableOn ℂ (fun z : ℂ => (e + z)⁻¹) (Metric.closedBall (0 : ℂ) ρ) := by
      intro z hz
      have hz' : ‖z‖ ≤ ρ := by simpa using hz
      exact (((differentiableAt_const e).add differentiableAt_id).inv
        (hne z hz')).differentiableWithinAt
    rw [cc_zero_eq hρ hd]
    simp
  | succ n ih =>
    have h1 : cc ρ (n + 1) (fun z => (e + z)⁻¹)
        = cc ρ (n + 1) (fun z => e⁻¹ - e⁻¹ * (z * (e + z)⁻¹)) := by
      apply cc_congr hρ.le
      intro z hz
      have h2 := hne z hz.le
      field_simp
      ring
    have hc1 : ContinuousOn (fun _ : ℂ => e⁻¹) (Metric.sphere (0 : ℂ) ρ) := continuousOn_const
    have hc2 : ContinuousOn (fun z : ℂ => e⁻¹ * (z * (e + z)⁻¹)) (Metric.sphere (0 : ℂ) ρ) := by
      apply ContinuousOn.mul continuousOn_const
      apply ContinuousOn.mul continuousOn_id
      apply ContinuousOn.inv₀ (by fun_prop)
      intro z hz
      have hz' : ‖z‖ = ρ := by simpa using hz
      exact hne z hz'.le
    rw [h1, cc_sub hρ (n + 1) hc1 hc2, cc_const hρ, cc_const_mul, cc_succ_mul_id, ih,
      if_neg (Nat.succ_ne_zero n)]
    field_simp
    ring
theorem continuousOn_cc {X : Type*} [TopologicalSpace X] [FirstCountableTopology X] {ρ : ℝ} (hρ : 0 < ρ) (n : ℕ)
    {f : X → ℂ → ℂ} {s : Set X}
    (hf : ContinuousOn (fun x : X × ℂ => f x.1 x.2) (s ×ˢ Metric.sphere (0 : ℂ) ρ)) :
    ContinuousOn (fun x => cc ρ n (f x)) s := by
  rw [continuousOn_iff_continuous_domRestrict]
  have hg : Continuous (Function.uncurry (fun (x : s) (θ : ℝ) =>
      deriv (circleMap 0 ρ) θ • (f x (circleMap 0 ρ θ) / circleMap 0 ρ θ ^ (n + 1)))) := by
    have h1 : Continuous (fun p : s × ℝ => f p.1 (circleMap 0 ρ p.2)) := by
      apply hf.comp_continuous (f := fun p : s × ℝ => ((p.1 : X), circleMap 0 ρ p.2))
      · exact (continuous_subtype_val.comp continuous_fst).prodMk
          ((continuous_circleMap 0 ρ).comp continuous_snd)
      · intro p
        exact ⟨p.1.2, circleMap_mem_sphere 0 hρ.le p.2⟩
    have h2 : Continuous (fun p : s × ℝ => circleMap 0 ρ p.2) :=
      (continuous_circleMap 0 ρ).comp continuous_snd
    have h3 : Continuous (fun p : s × ℝ => deriv (circleMap 0 ρ) p.2) := by
      simp only [deriv_circleMap]
      exact h2.mul continuous_const
    have h4 : ∀ p : s × ℝ, circleMap 0 ρ p.2 ^ (n + 1) ≠ 0 :=
      fun p => pow_ne_zero _ (circleMap_ne_center hρ.ne')
    exact h3.smul (h1.div (h2.pow (n + 1)) h4)
  exact continuous_const.mul
    (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hg 0 (2 * π))
theorem PolyCont.add {ρ : ℝ} {F G : ℂ → ℂ → ℂ → ℂ → ℂ} (hF : PolyCont ρ F) (hG : PolyCont ρ G) :
    PolyCont ρ (fun α ν β w => F α ν β w + G α ν β w) :=
  ContinuousOn.add hF hG
theorem PolyCont.sub {ρ : ℝ} {F G : ℂ → ℂ → ℂ → ℂ → ℂ} (hF : PolyCont ρ F) (hG : PolyCont ρ G) :
    PolyCont ρ (fun α ν β w => F α ν β w - G α ν β w) :=
  ContinuousOn.sub hF hG
theorem PolyCont.const_mul {ρ : ℝ} {F : ℂ → ℂ → ℂ → ℂ → ℂ} (hF : PolyCont ρ F) (c : ℂ) :
    PolyCont ρ (fun α ν β w => c * F α ν β w) :=
  ContinuousOn.mul continuousOn_const hF
theorem DDc_const_mul (ρ : ℝ) (c : ℂ) (F : ℂ → ℂ → ℂ → ℂ → ℂ) :
    DDc ρ (fun α ν β w => c * F α ν β w) = c * DDc ρ F := by
  unfold DDc
  simp only [cc_const_mul]
  ring
theorem norm_DDc_le {ρ : ℝ} (hρ : 0 < ρ) {F : ℂ → ℂ → ℂ → ℂ → ℂ} {E : ℝ}
    (hF : ∀ α ν β w : ℂ, ‖α‖ ≤ ρ → ‖ν‖ ≤ ρ → ‖β‖ ≤ ρ → ‖w‖ ≤ ρ → ‖F α ν β w‖ ≤ E) :
    ‖DDc ρ F‖ ≤ 4 * E / ρ ^ 3 := by
  have h0 : ‖(0 : ℂ)‖ ≤ ρ := by simpa using hρ.le
  have b1 : ‖cc ρ 2 (fun α => cc ρ 1 (fun β => F α 0 β 0))‖ ≤ E / ρ ^ 1 / ρ ^ 2 :=
    norm_cc_le hρ 2 fun α hα => norm_cc_le hρ 1 fun β hβ => hF α 0 β 0 hα.le h0 hβ.le h0
  have b2 : ‖cc ρ 1 (fun α => cc ρ 1 (fun ν => cc ρ 1 (fun β => F α ν β 0)))‖
      ≤ E / ρ ^ 1 / ρ ^ 1 / ρ ^ 1 :=
    norm_cc_le hρ 1 fun α hα => norm_cc_le hρ 1 fun ν hν => norm_cc_le hρ 1 fun β hβ =>
      hF α ν β 0 hα.le hν.le hβ.le h0
  have b3 : ‖cc ρ 1 (fun α => cc ρ 1 (fun w => cc ρ 1 (fun β => F α 0 β w)))‖
      ≤ E / ρ ^ 1 / ρ ^ 1 / ρ ^ 1 :=
    norm_cc_le hρ 1 fun α hα => norm_cc_le hρ 1 fun w hw => norm_cc_le hρ 1 fun β hβ =>
      hF α 0 β w hα.le h0 hβ.le hw.le
  unfold DDc
  rw [norm_neg]
  have e : 4 * E / ρ ^ 3
      = 2 * (E / ρ ^ 1 / ρ ^ 2) + E / ρ ^ 1 / ρ ^ 1 / ρ ^ 1 + E / ρ ^ 1 / ρ ^ 1 / ρ ^ 1 := by
    field_simp
    ring
  rw [e]
  refine (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add ?_ b2)) b3)
  rw [norm_mul]
  have h2 : ‖(2 : ℂ)‖ = 2 := by norm_num
  rw [h2]
  exact mul_le_mul_of_nonneg_left b1 (by norm_num)
namespace CA
theorem PolyCont.comp₄ {ρ : ℝ} {F : ℂ → ℂ → ℂ → ℂ → ℂ} (hF : PolyCont ρ F) {X : Type*}
    [TopologicalSpace X] {s : Set X} {a b c d : X → ℂ} (ha : ContinuousOn a s)
    (hb : ContinuousOn b s) (hc : ContinuousOn c s) (hd : ContinuousOn d s)
    (hm : ∀ x ∈ s, ‖a x‖ ≤ ρ ∧ ‖b x‖ ≤ ρ ∧ ‖c x‖ ≤ ρ ∧ ‖d x‖ ≤ ρ) :
    ContinuousOn (fun x => F (a x) (b x) (c x) (d x)) s :=
  ContinuousOn.comp (g := fun x : ℂ × ℂ × ℂ × ℂ => F x.1 x.2.1 x.2.2.1 x.2.2.2) hF
    (ha.prodMk (hb.prodMk (hc.prodMk hd))) (fun x hx => hm x hx)
theorem polyCont_slice₁₃ {ρ : ℝ} (hρ : 0 ≤ ρ) {F : ℂ → ℂ → ℂ → ℂ → ℂ} (hF : PolyCont ρ F) :
    ContinuousOn (fun x : ℂ × ℂ => F x.1 0 x.2 0)
      (Metric.sphere (0 : ℂ) ρ ×ˢ Metric.sphere (0 : ℂ) ρ) := by
  have h0 : ‖(0 : ℂ)‖ ≤ ρ := by simpa using hρ
  refine PolyCont.comp₄ hF continuousOn_fst continuousOn_const continuousOn_snd continuousOn_const ?_
  rintro ⟨x, y⟩ ⟨hx, hy⟩
  have hx' : ‖x‖ = ρ := by simpa using hx
  have hy' : ‖y‖ = ρ := by simpa using hy
  exact ⟨hx'.le, h0, hy'.le, h0⟩
theorem polyCont_slice₁₂₃ {ρ : ℝ} (hρ : 0 ≤ ρ) {F : ℂ → ℂ → ℂ → ℂ → ℂ} (hF : PolyCont ρ F) :
    ContinuousOn (fun x : ℂ × ℂ × ℂ => F x.1 x.2.1 x.2.2 0)
      (Metric.sphere (0 : ℂ) ρ ×ˢ Metric.sphere (0 : ℂ) ρ ×ˢ Metric.sphere (0 : ℂ) ρ) := by
  have h0 : ‖(0 : ℂ)‖ ≤ ρ := by simpa using hρ
  refine PolyCont.comp₄ hF continuousOn_fst (continuousOn_fst.comp continuousOn_snd fun _ _ => Set.mem_univ _)
    (continuousOn_snd.comp continuousOn_snd fun _ _ => Set.mem_univ _) continuousOn_const ?_
  rintro ⟨x, y, z⟩ ⟨hx, hy, hz⟩
  have hx' : ‖x‖ = ρ := by simpa using hx
  have hy' : ‖y‖ = ρ := by simpa using hy
  have hz' : ‖z‖ = ρ := by simpa using hz
  exact ⟨hx'.le, hy'.le, hz'.le, h0⟩
theorem polyCont_slice₁₄₃ {ρ : ℝ} (hρ : 0 ≤ ρ) {F : ℂ → ℂ → ℂ → ℂ → ℂ} (hF : PolyCont ρ F) :
    ContinuousOn (fun x : ℂ × ℂ × ℂ => F x.1 0 x.2.2 x.2.1)
      (Metric.sphere (0 : ℂ) ρ ×ˢ Metric.sphere (0 : ℂ) ρ ×ˢ Metric.sphere (0 : ℂ) ρ) := by
  have h0 : ‖(0 : ℂ)‖ ≤ ρ := by simpa using hρ
  refine PolyCont.comp₄ hF continuousOn_fst continuousOn_const
    (continuousOn_snd.comp continuousOn_snd fun _ _ => Set.mem_univ _)
    (continuousOn_fst.comp continuousOn_snd fun _ _ => Set.mem_univ _) ?_
  rintro ⟨x, y, z⟩ ⟨hx, hy, hz⟩
  have hx' : ‖x‖ = ρ := by simpa using hx
  have hy' : ‖y‖ = ρ := by simpa using hy
  have hz' : ‖z‖ = ρ := by simpa using hz
  exact ⟨hx'.le, h0, hz'.le, hy'.le⟩
theorem continuousOn_slice {ρ : ℝ} {K : ℂ → ℂ → ℂ}
    (hK : ContinuousOn (fun x : ℂ × ℂ => K x.1 x.2)
      (Metric.sphere (0 : ℂ) ρ ×ˢ Metric.sphere (0 : ℂ) ρ)) {x : ℂ} (hx : ‖x‖ = ρ) :
    ContinuousOn (K x) (Metric.sphere (0 : ℂ) ρ) :=
  ContinuousOn.comp (g := fun p : ℂ × ℂ => K p.1 p.2) (f := fun y : ℂ => (x, y)) hK
    (continuousOn_const.prodMk continuousOn_id) (fun y hy => ⟨by simpa using hx, hy⟩)
theorem continuousOn_slice₂ {ρ : ℝ} {K : ℂ → ℂ → ℂ → ℂ}
    (hK : ContinuousOn (fun x : ℂ × ℂ × ℂ => K x.1 x.2.1 x.2.2)
      (Metric.sphere (0 : ℂ) ρ ×ˢ Metric.sphere (0 : ℂ) ρ ×ˢ Metric.sphere (0 : ℂ) ρ)) {x : ℂ}
    (hx : ‖x‖ = ρ) :
    ContinuousOn (fun p : ℂ × ℂ => K x p.1 p.2)
      (Metric.sphere (0 : ℂ) ρ ×ˢ Metric.sphere (0 : ℂ) ρ) :=
  ContinuousOn.comp (g := fun p : ℂ × ℂ × ℂ => K p.1 p.2.1 p.2.2) (f := fun p : ℂ × ℂ => (x, p)) hK
    (continuousOn_const.prodMk continuousOn_id) (fun p hp => ⟨by simpa using hx, hp⟩)
theorem continuousOn_cc2 {ρ : ℝ} (hρ : 0 < ρ) (c : ℕ) {K : ℂ → ℂ → ℂ → ℂ}
    (hK : ContinuousOn (fun x : ℂ × ℂ × ℂ => K x.1 x.2.1 x.2.2)
      (Metric.sphere (0 : ℂ) ρ ×ˢ Metric.sphere (0 : ℂ) ρ ×ˢ Metric.sphere (0 : ℂ) ρ)) :
    ContinuousOn (fun p : ℂ × ℂ => cc ρ c (K p.1 p.2))
      (Metric.sphere (0 : ℂ) ρ ×ˢ Metric.sphere (0 : ℂ) ρ) := by
  apply continuousOn_cc hρ c (X := ℂ × ℂ) (f := fun p z => K p.1 p.2 z)
  exact ContinuousOn.comp (g := fun p : ℂ × ℂ × ℂ => K p.1 p.2.1 p.2.2)
    (f := fun q : (ℂ × ℂ) × ℂ => (q.1.1, q.1.2, q.2)) hK
    (by fun_prop) (fun q hq => ⟨hq.1.1, hq.1.2, hq.2⟩)
theorem cc2_add {ρ : ℝ} (hρ : 0 < ρ) (a b : ℕ) {K K' : ℂ → ℂ → ℂ}
    (hK : ContinuousOn (fun x : ℂ × ℂ => K x.1 x.2)
      (Metric.sphere (0 : ℂ) ρ ×ˢ Metric.sphere (0 : ℂ) ρ))
    (hK' : ContinuousOn (fun x : ℂ × ℂ => K' x.1 x.2)
      (Metric.sphere (0 : ℂ) ρ ×ˢ Metric.sphere (0 : ℂ) ρ)) :
    cc ρ a (fun x => cc ρ b (fun y => K x y + K' x y))
      = cc ρ a (fun x => cc ρ b (K x)) + cc ρ a (fun x => cc ρ b (K' x)) := by
  have e : cc ρ a (fun x => cc ρ b (fun y => K x y + K' x y))
      = cc ρ a (fun x => cc ρ b (K x) + cc ρ b (K' x)) :=
    cc_congr hρ.le a fun x hx => cc_add hρ b (continuousOn_slice hK hx) (continuousOn_slice hK' hx)
  rw [e]
  exact cc_add hρ a (continuousOn_cc hρ b hK) (continuousOn_cc hρ b hK')
theorem cc3_add {ρ : ℝ} (hρ : 0 < ρ) (a b c : ℕ) {K K' : ℂ → ℂ → ℂ → ℂ}
    (hK : ContinuousOn (fun x : ℂ × ℂ × ℂ => K x.1 x.2.1 x.2.2)
      (Metric.sphere (0 : ℂ) ρ ×ˢ Metric.sphere (0 : ℂ) ρ ×ˢ Metric.sphere (0 : ℂ) ρ))
    (hK' : ContinuousOn (fun x : ℂ × ℂ × ℂ => K' x.1 x.2.1 x.2.2)
      (Metric.sphere (0 : ℂ) ρ ×ˢ Metric.sphere (0 : ℂ) ρ ×ˢ Metric.sphere (0 : ℂ) ρ)) :
    cc ρ a (fun x => cc ρ b (fun y => cc ρ c (fun z => K x y z + K' x y z)))
      = cc ρ a (fun x => cc ρ b (fun y => cc ρ c (K x y)))
        + cc ρ a (fun x => cc ρ b (fun y => cc ρ c (K' x y))) := by
  have e : cc ρ a (fun x => cc ρ b (fun y => cc ρ c (fun z => K x y z + K' x y z)))
      = cc ρ a (fun x => cc ρ b (fun y => cc ρ c (K x y)) + cc ρ b (fun y => cc ρ c (K' x y))) :=
    cc_congr hρ.le a fun x hx =>
      cc2_add hρ b c (K := K x) (K' := K' x) (continuousOn_slice₂ hK hx) (continuousOn_slice₂ hK' hx)
  rw [e]
  exact cc_add hρ a
    (continuousOn_cc hρ b (f := fun x y => cc ρ c (K x y)) (continuousOn_cc2 hρ c hK))
    (continuousOn_cc hρ b (f := fun x y => cc ρ c (K' x y)) (continuousOn_cc2 hρ c hK'))
end CA
theorem DDc_add {ρ : ℝ} (hρ : 0 < ρ) {F G : ℂ → ℂ → ℂ → ℂ → ℂ} (hF : PolyCont ρ F)
    (hG : PolyCont ρ G) :
    DDc ρ (fun α ν β w => F α ν β w + G α ν β w) = DDc ρ F + DDc ρ G := by
  have e1 : cc ρ 2 (fun α => cc ρ 1 (fun β => F α 0 β 0 + G α 0 β 0))
      = cc ρ 2 (fun α => cc ρ 1 (fun β => F α 0 β 0))
        + cc ρ 2 (fun α => cc ρ 1 (fun β => G α 0 β 0)) :=
    CA.cc2_add hρ 2 1 (K := fun α β => F α 0 β 0) (K' := fun α β => G α 0 β 0)
      (CA.polyCont_slice₁₃ hρ.le hF) (CA.polyCont_slice₁₃ hρ.le hG)
  have e2 : cc ρ 1 (fun α => cc ρ 1 (fun ν => cc ρ 1 (fun β => F α ν β 0 + G α ν β 0)))
      = cc ρ 1 (fun α => cc ρ 1 (fun ν => cc ρ 1 (fun β => F α ν β 0)))
        + cc ρ 1 (fun α => cc ρ 1 (fun ν => cc ρ 1 (fun β => G α ν β 0))) :=
    CA.cc3_add hρ 1 1 1 (K := fun α ν β => F α ν β 0) (K' := fun α ν β => G α ν β 0)
      (CA.polyCont_slice₁₂₃ hρ.le hF) (CA.polyCont_slice₁₂₃ hρ.le hG)
  have e3 : cc ρ 1 (fun α => cc ρ 1 (fun w => cc ρ 1 (fun β => F α 0 β w + G α 0 β w)))
      = cc ρ 1 (fun α => cc ρ 1 (fun w => cc ρ 1 (fun β => F α 0 β w)))
        + cc ρ 1 (fun α => cc ρ 1 (fun w => cc ρ 1 (fun β => G α 0 β w))) :=
    CA.cc3_add hρ 1 1 1 (K := fun α w β => F α 0 β w) (K' := fun α w β => G α 0 β w)
      (CA.polyCont_slice₁₄₃ hρ.le hF) (CA.polyCont_slice₁₄₃ hρ.le hG)
  unfold DDc
  rw [e1, e2, e3]
  ring
theorem DDc_sub {ρ : ℝ} (hρ : 0 < ρ) {F G : ℂ → ℂ → ℂ → ℂ → ℂ} (hF : PolyCont ρ F)
    (hG : PolyCont ρ G) :
    DDc ρ (fun α ν β w => F α ν β w - G α ν β w) = DDc ρ F - DDc ρ G := by
  have e : (fun α ν β w => F α ν β w - G α ν β w)
      = fun α ν β w => F α ν β w + (-1) * G α ν β w := by
    funext α ν β w
    ring
  rw [e, DDc_add hρ hF (hG.const_mul (-1)), DDc_const_mul]
  ring
theorem polyCont_finset_sum {ρ : ℝ} {ι : Type*} (s : Finset ι) {F : ι → ℂ → ℂ → ℂ → ℂ → ℂ}
    (hF : ∀ i ∈ s, PolyCont ρ (F i)) : PolyCont ρ (fun α ν β w => ∑ i ∈ s, F i α ν β w) :=
  continuousOn_finsetSum s hF
theorem DDc_finset_sum {ρ : ℝ} (hρ : 0 < ρ) {ι : Type*} (s : Finset ι)
    {F : ι → ℂ → ℂ → ℂ → ℂ → ℂ} (hF : ∀ i ∈ s, PolyCont ρ (F i)) :
    DDc ρ (fun α ν β w => ∑ i ∈ s, F i α ν β w) = ∑ i ∈ s, DDc ρ (F i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    have h := DDc_const_mul ρ 0 (fun _ _ _ _ => 0)
    simpa using h
  | insert a s ha ih =>
    have hFa := hF a (Finset.mem_insert_self a s)
    have hFs : ∀ i ∈ s, PolyCont ρ (F i) := fun i hi => hF i (Finset.mem_insert_of_mem hi)
    simp only [Finset.sum_insert ha]
    rw [DDc_add hρ hFa (polyCont_finset_sum s hFs), ih hFs]
theorem polyCont_tsum {ρ : ℝ} {F : ℕ → ℂ → ℂ → ℂ → ℂ → ℂ} {b : ℕ → ℝ} (hb : Summable b)
    (hF : ∀ M, PolyCont ρ (F M))
    (hFb : ∀ M (α ν β w : ℂ), ‖α‖ ≤ ρ → ‖ν‖ ≤ ρ → ‖β‖ ≤ ρ → ‖w‖ ≤ ρ → ‖F M α ν β w‖ ≤ b M) :
    PolyCont ρ (fun α ν β w => ∑' M, F M α ν β w) :=
  continuousOn_tsum hF hb fun M x hx => hFb M x.1 x.2.1 x.2.2.1 x.2.2.2 hx.1 hx.2.1 hx.2.2.1 hx.2.2.2
theorem DDc_tsum {ρ : ℝ} (hρ : 0 < ρ) {F : ℕ → ℂ → ℂ → ℂ → ℂ → ℂ} {b : ℕ → ℝ} (hb : Summable b)
    (hF : ∀ M, PolyCont ρ (F M))
    (hFb : ∀ M (α ν β w : ℂ), ‖α‖ ≤ ρ → ‖ν‖ ≤ ρ → ‖β‖ ≤ ρ → ‖w‖ ≤ ρ → ‖F M α ν β w‖ ≤ b M) :
    Summable (fun M => DDc ρ (F M)) ∧
    DDc ρ (fun α ν β w => ∑' M, F M α ν β w) = ∑' M, DDc ρ (F M) := by
  have hbd : ∀ M, ‖DDc ρ (F M)‖ ≤ 4 * b M / ρ ^ 3 := fun M => norm_DDc_le hρ (hFb M)
  have hsumb : Summable (fun M => 4 * b M / ρ ^ 3) := (hb.mul_left 4).div_const _
  have hsn : Summable (fun M => ‖DDc ρ (F M)‖) :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hbd hsumb
  have hs : Summable (fun M => DDc ρ (F M)) := hsn.of_norm
  refine ⟨hs, ?_⟩
  have hS : PolyCont ρ (fun α ν β w => ∑' M, F M α ν β w) := polyCont_tsum hb hF hFb
  have key : HasSum (fun M => DDc ρ (F M)) (DDc ρ (fun α ν β w => ∑' M, F M α ν β w)) := by
    rw [hasSum_iff_tendsto_nat_of_summable_norm hsn]
    have htail : Filter.Tendsto (fun N => 4 * (∑' M, b (M + N)) / ρ ^ 3) Filter.atTop (nhds 0) := by
      have h := ((tendsto_sum_nat_add b).const_mul 4).div_const (ρ ^ 3)
      simpa using h
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (fun _ => norm_nonneg _) (fun N => ?_) htail
    have hSN : PolyCont ρ (fun α ν β w => ∑ M ∈ Finset.range N, F M α ν β w) :=
      polyCont_finset_sum _ fun i _ => hF i
    rw [← DDc_finset_sum hρ _ fun i _ => hF i, ← norm_neg, neg_sub, ← DDc_sub hρ hS hSN]
    apply norm_DDc_le hρ
    intro α ν β w hα hν hβ hw
    have hsF : Summable (fun M => F M α ν β w) :=
      Summable.of_norm_bounded hb fun M => hFb M α ν β w hα hν hβ hw
    have e : ∑' M, F M α ν β w - ∑ M ∈ Finset.range N, F M α ν β w = ∑' M, F (M + N) α ν β w := by
      rw [← hsF.sum_add_tsum_nat_add N]
      ring
    rw [e]
    exact tsum_of_norm_bounded ((summable_nat_add_iff N).2 hb).hasSum
      fun M => hFb (M + N) α ν β w hα hν hβ hw
  exact key.tsum_eq.symm
end BHB.MTP
end
end Src_BHB_MainTP_Cauchy
section Src_BHB_MainTP_Shift
open MeasureTheory Complex
open scoped BigOperators ArithmeticFunction ArithmeticFunction.Moebius Nat Real
noncomputable section
namespace BHB.MTP
open BHB.MT
theorem ash_zero (α ν β : ℂ) : ash α ν β 0 = 0 := by
  unfold ash
  simp
namespace SH
theorem natCast_ne_zero_of_pos {m : ℕ} (hm : 1 ≤ m) : (m : ℂ) ≠ 0 := by
  exact_mod_cast (Nat.pos_iff_ne_zero.mp hm)
theorem norm_natCast_cpow_neg_le {m : ℕ} (hm : 1 ≤ m) {z : ℂ} {R : ℝ} (hz : ‖z‖ ≤ R) :
    ‖(m : ℂ) ^ (-z)‖ ≤ (m : ℝ) ^ R := by
  rw [Complex.norm_natCast_cpow_of_pos hm]
  apply Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hm)
  have h1 := Complex.abs_re_le_norm z
  have h2 := neg_le_abs z.re
  rw [Complex.neg_re]
  linarith
theorem norm_moebius_le_one (k : ℕ) : ‖((μ k : ℤ) : ℂ)‖ ≤ 1 := by
  have h := ArithmeticFunction.abs_moebius_le_one (n := k)
  have h' : ((|μ k| : ℤ) : ℝ) ≤ 1 := by exact_mod_cast h
  rw [Complex.norm_intCast]
  simpa using h'
theorem cpow_div_mul {n e : ℕ} (he : e ∈ n.divisors) (ν β : ℂ) :
    ((n / e : ℕ) : ℂ) ^ (-ν) * (e : ℂ) ^ (-ν - β) = (n : ℂ) ^ (-ν) * (e : ℂ) ^ (-β) := by
  have hen : e ∣ n := (Nat.mem_divisors.mp he).1
  have he0 : (e : ℂ) ≠ 0 := natCast_ne_zero_of_pos (Nat.pos_of_mem_divisors he)
  have h1 : (n : ℂ) = ((n / e : ℕ) : ℂ) * (e : ℂ) := by
    rw [← Nat.cast_mul, Nat.div_mul_cancel hen]
  conv_rhs => rw [h1]
  rw [Complex.natCast_mul_natCast_cpow, sub_eq_add_neg, Complex.cpow_add _ _ he0]
  ring
theorem csh_eq (ν β : ℂ) (n : ℕ) :
    csh ν β n = ∑ e ∈ n.divisors, ((μ (n / e) : ℂ) * (n : ℂ) ^ (-ν)) * (e : ℂ) ^ (-β) := by
  unfold csh
  refine Finset.sum_congr rfl fun e he => ?_
  rw [mul_assoc, cpow_div_mul he, mul_assoc]
theorem continuous_natCast_cpow_neg {m : ℕ} (hm : 1 ≤ m) :
    Continuous (fun z : ℂ => (m : ℂ) ^ (-z)) :=
  Continuous.const_cpow continuous_neg (Or.inl (natCast_ne_zero_of_pos hm))
theorem cc_mul_const (ρ : ℝ) (n : ℕ) (f : ℂ → ℂ) (c : ℂ) :
    cc ρ n (fun z => f z * c) = cc ρ n f * c := by
  have e : (fun z => f z * c) = fun z => c * f z := by
    funext z
    ring
  rw [e, cc_const_mul, mul_comm]
theorem cc_natCast_cpow_neg {ρ : ℝ} (hρ : 0 < ρ) (j : ℕ) {m : ℕ} (hm : 1 ≤ m) :
    cc ρ j (fun z => (m : ℂ) ^ (-z)) = (-(Real.log m : ℂ)) ^ j / (j ! : ℂ) := by
  have h := cc_cpow_neg hρ j (x := (m : ℝ)) (by exact_mod_cast hm)
  rw [Complex.ofReal_natCast] at h
  exact h
theorem cc_sum_sum_cpow {ρ : ℝ} (hρ : 0 < ρ) (j : ℕ) {ι κ : Type*} (s : Finset ι)
    (t : ι → Finset κ) (a : ι → κ → ℂ) (m : ι → κ → ℕ)
    (hm : ∀ i ∈ s, ∀ k ∈ t i, 1 ≤ m i k) :
    cc ρ j (fun z => ∑ i ∈ s, ∑ k ∈ t i, a i k * (m i k : ℂ) ^ (-z))
      = ∑ i ∈ s, ∑ k ∈ t i, a i k * ((-(Real.log (m i k) : ℂ)) ^ j / (j ! : ℂ)) := by
  rw [cc_finset_sum hρ j s (f := fun i z => ∑ k ∈ t i, a i k * (m i k : ℂ) ^ (-z))]
  · refine Finset.sum_congr rfl fun i hi => ?_
    rw [cc_finset_sum hρ j (t i) (f := fun k z => a i k * (m i k : ℂ) ^ (-z))]
    · refine Finset.sum_congr rfl fun k hk => ?_
      rw [cc_const_mul, cc_natCast_cpow_neg hρ j (hm i hi k hk)]
    · intro k hk
      exact (continuous_const.mul (continuous_natCast_cpow_neg (hm i hi k hk))).continuousOn
  · intro i hi
    exact (continuous_finsetSum _ fun k hk =>
      continuous_const.mul (continuous_natCast_cpow_neg (hm i hi k hk))).continuousOn
theorem continuous_csh_beta (ν : ℂ) (n : ℕ) : Continuous (fun β => csh ν β n) := by
  have e : (fun β => csh ν β n)
      = fun β => ∑ e ∈ n.divisors, ((μ (n / e) : ℂ) * (n : ℂ) ^ (-ν)) * (e : ℂ) ^ (-β) := by
    funext β
    exact csh_eq ν β n
  rw [e]
  exact continuous_finsetSum _ fun e he =>
    continuous_const.mul (continuous_natCast_cpow_neg (Nat.pos_of_mem_divisors he))
end SH
theorem norm_ash_le {R : ℝ} (hR : 0 ≤ R) {α ν β : ℂ} (hα : ‖α‖ ≤ R) (hν : ‖ν‖ ≤ R)
    (hβ : ‖β‖ ≤ R) (M : ℕ) : ‖ash α ν β M‖ ≤ (M : ℝ) ^ 3 * (M : ℝ) ^ (3 * R) := by
  rcases Nat.eq_zero_or_pos M with h0 | hM
  · subst h0
    rw [ash_zero]
    simp
  have hM1 : (1 : ℝ) ≤ M := by exact_mod_cast hM
  set B : ℝ := (M : ℝ) ^ R with hB
  have hB0 : 0 ≤ B := by positivity
  have hpow : ∀ m : ℕ, 1 ≤ m → m ≤ M → ∀ z : ℂ, ‖z‖ ≤ R → ‖(m : ℂ) ^ (-z)‖ ≤ B := by
    intro m hm hmM z hz
    exact (SH.norm_natCast_cpow_neg_le hm hz).trans
      (Real.rpow_le_rpow (by positivity) (by exact_mod_cast hmM) hR)
  have e3 : (M : ℝ) ^ (3 * R) = B ^ 3 := by
    rw [mul_comm, hB]
    exact_mod_cast Real.rpow_mul_natCast (by positivity : (0 : ℝ) ≤ M) R 3
  have hc : ∀ n : ℕ, 1 ≤ n → n ≤ M → ‖csh ν β n‖ ≤ M * (B * B) := by
    intro n hn hnM
    rw [SH.csh_eq]
    calc ‖∑ e ∈ n.divisors, ((μ (n / e) : ℂ) * (n : ℂ) ^ (-ν)) * (e : ℂ) ^ (-β)‖
        ≤ ∑ _e ∈ n.divisors, B * B := by
          apply norm_sum_le_of_le
          intro e he
          have he1 : 1 ≤ e := Nat.pos_of_mem_divisors he
          have heM : e ≤ M := (Nat.divisor_le he).trans hnM
          rw [norm_mul, norm_mul]
          have h1 := SH.norm_moebius_le_one (n / e)
          have h2 := hpow n hn hnM ν hν
          have h3 := hpow e he1 heM β hβ
          calc ‖((μ (n / e) : ℤ) : ℂ)‖ * ‖(n : ℂ) ^ (-ν)‖ * ‖(e : ℂ) ^ (-β)‖
              ≤ 1 * B * B := by gcongr
            _ = B * B := by ring
      _ = (n.divisors.card : ℝ) * (B * B) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ M * (B * B) := by
          gcongr
          exact_mod_cast (Nat.card_divisors_le_self n).trans hnM
  unfold ash
  calc ‖∑ d ∈ M.divisors, ∑ n ∈ d.divisors, ((d / n : ℕ) : ℂ) ^ (-α) * csh ν β n‖
      ≤ ∑ _d ∈ M.divisors, (M : ℝ) * (B * (M * (B * B))) := by
        apply norm_sum_le_of_le
        intro d hd
        have hd1 : 1 ≤ d := Nat.pos_of_mem_divisors hd
        have hdM : d ≤ M := Nat.divisor_le hd
        calc ‖∑ n ∈ d.divisors, ((d / n : ℕ) : ℂ) ^ (-α) * csh ν β n‖
            ≤ ∑ _n ∈ d.divisors, B * (M * (B * B)) := by
              apply norm_sum_le_of_le
              intro n hn
              have hn1 : 1 ≤ n := Nat.pos_of_mem_divisors hn
              have hnd : n ∣ d := (Nat.mem_divisors.mp hn).1
              have hnM : n ≤ M := (Nat.divisor_le hn).trans hdM
              have hq1 : 1 ≤ d / n := Nat.div_pos (Nat.le_of_dvd hd1 hnd) hn1
              have hqM : d / n ≤ M := (Nat.div_le_self d n).trans hdM
              rw [norm_mul]
              exact mul_le_mul (hpow _ hq1 hqM α hα) (hc n hn1 hnM) (norm_nonneg _) hB0
          _ = (d.divisors.card : ℝ) * (B * (M * (B * B))) := by
              rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ M * (B * (M * (B * B))) := by
              gcongr
              exact_mod_cast (Nat.card_divisors_le_self d).trans hdM
    _ = (M.divisors.card : ℝ) * (M * (B * (M * (B * B)))) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ M * (M * (B * (M * (B * B)))) := by
        gcongr
        exact_mod_cast Nat.card_divisors_le_self M
    _ = (M : ℝ) ^ 3 * (M : ℝ) ^ (3 * R) := by
        rw [e3]
        ring
theorem SH.continuous_ash4 (M : ℕ) :
    Continuous (fun x : ℂ × ℂ × ℂ × ℂ => ash x.1 x.2.1 x.2.2.1 M) := by
  unfold ash csh
  refine continuous_finsetSum _ fun d hd => continuous_finsetSum _ fun n hn => ?_
  have hd1 : 1 ≤ d := Nat.pos_of_mem_divisors hd
  have hn1 : 1 ≤ n := Nat.pos_of_mem_divisors hn
  have hnd : n ∣ d := (Nat.mem_divisors.mp hn).1
  have hq1 : 1 ≤ d / n := Nat.div_pos (Nat.le_of_dvd hd1 hnd) hn1
  refine Continuous.mul ?_ (continuous_finsetSum _ fun e he => ?_)
  · exact Continuous.const_cpow (by fun_prop) (Or.inl (SH.natCast_ne_zero_of_pos hq1))
  · have he1 : 1 ≤ e := Nat.pos_of_mem_divisors he
    have hen : e ∣ n := (Nat.mem_divisors.mp he).1
    have hq2 : 1 ≤ n / e := Nat.div_pos (Nat.le_of_dvd hn1 hen) he1
    refine Continuous.mul (Continuous.mul continuous_const ?_) ?_
    · exact Continuous.const_cpow (by fun_prop) (Or.inl (SH.natCast_ne_zero_of_pos hq2))
    · exact Continuous.const_cpow (by fun_prop) (Or.inl (SH.natCast_ne_zero_of_pos he1))
theorem sum_divisors_moebius_log (n : ℕ) :
    ∑ e ∈ n.divisors, (μ (n / e) : ℝ) * Real.log e = Λ n := by
  have h := congrArg (fun f : ArithmeticFunction ℝ => f n)
    ArithmeticFunction.moebius_mul_log_eq_vonMangoldt
  simp only [ArithmeticFunction.mul_apply] at h
  rw [← h, Nat.sum_divisorsAntidiagonal'
    (f := fun a b => ((μ : ArithmeticFunction ℤ) : ArithmeticFunction ℝ) a
      * ArithmeticFunction.log b)]
  refine Finset.sum_congr rfl fun e _ => ?_
  simp [ArithmeticFunction.log_apply]
theorem cc_beta_csh {ρ : ℝ} (hρ : 0 < ρ) (ν : ℂ) (n : ℕ) :
    cc ρ 1 (fun β => csh ν β n) = -((n : ℂ) ^ (-ν) * (Λ n : ℂ)) := by
  have e : (fun β => csh ν β n)
      = fun β => ∑ e ∈ n.divisors, ∑ _k ∈ ({0} : Finset ℕ),
          ((μ (n / e) : ℂ) * (n : ℂ) ^ (-ν)) * (e : ℂ) ^ (-β) := by
    funext β
    rw [SH.csh_eq]
    refine Finset.sum_congr rfl fun e _ => ?_
    rw [Finset.sum_singleton]
  rw [e, SH.cc_sum_sum_cpow hρ 1 n.divisors (fun _ => ({0} : Finset ℕ))
    (fun e _ => (μ (n / e) : ℂ) * (n : ℂ) ^ (-ν)) (fun e _ => e)
    (fun e he _ _ => Nat.pos_of_mem_divisors he)]
  have h : ∀ e ∈ n.divisors, ∑ _k ∈ ({0} : Finset ℕ), ((μ (n / e) : ℂ) * (n : ℂ) ^ (-ν))
      * ((-(Real.log e : ℂ)) ^ 1 / ((1 ! : ℕ) : ℂ))
      = -((n : ℂ) ^ (-ν) * (((μ (n / e) : ℝ) * Real.log e : ℝ) : ℂ)) := by
    intro e _
    rw [Finset.sum_singleton, pow_one, Nat.factorial_one, Nat.cast_one, div_one]
    push_cast
    ring
  rw [Finset.sum_congr rfl h, Finset.sum_neg_distrib, ← Finset.mul_sum, ← Complex.ofReal_sum,
    sum_divisors_moebius_log]
theorem cc_beta_ash {ρ : ℝ} (hρ : 0 < ρ) (α ν : ℂ) (M : ℕ) :
    cc ρ 1 (fun β => ash α ν β M)
      = -∑ d ∈ M.divisors, ∑ n ∈ d.divisors,
          ((d / n : ℕ) : ℂ) ^ (-α) * ((n : ℂ) ^ (-ν) * (Λ n : ℂ)) := by
  unfold ash
  have hcont : ∀ n : ℕ, ContinuousOn (fun β => csh ν β n) (Metric.sphere (0 : ℂ) ρ) :=
    fun n => (SH.continuous_csh_beta ν n).continuousOn
  rw [cc_finset_sum hρ 1 M.divisors
    (f := fun d β => ∑ n ∈ d.divisors, ((d / n : ℕ) : ℂ) ^ (-α) * csh ν β n)]
  · rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [cc_finset_sum hρ 1 d.divisors (f := fun n β => ((d / n : ℕ) : ℂ) ^ (-α) * csh ν β n)]
    · rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun n _ => ?_
      rw [cc_const_mul, cc_beta_csh hρ]
      ring
    · intro n _
      exact continuousOn_const.mul (hcont n)
  · intro d _
    exact continuousOn_finsetSum _ fun n _ => continuousOn_const.mul (hcont n)
namespace SH
theorem cc_ratio_cpow {ρ : ℝ} (hρ : 0 < ρ) {k₁ k₂ : ℕ} (h1 : 1 ≤ k₁) (h2 : 1 ≤ k₂) :
    cc ρ 1 (fun w => ((k₂ : ℂ) / (k₁ : ℂ)) ^ w) = (Real.log ((k₂ : ℝ) / k₁) : ℂ) := by
  have hx : (0 : ℝ) < (k₂ : ℝ) / k₁ := div_pos (by exact_mod_cast h2) (by exact_mod_cast h1)
  have e : (fun w : ℂ => ((k₂ : ℂ) / (k₁ : ℂ)) ^ w)
      = fun w => exp ((Real.log ((k₂ : ℝ) / k₁) : ℂ) * w) := by
    funext w
    have e1 : ((k₂ : ℂ) / (k₁ : ℂ)) = (((k₂ : ℝ) / k₁ : ℝ) : ℂ) := by
      push_cast
      rfl
    rw [e1, Complex.cpow_def_of_ne_zero (by exact_mod_cast hx.ne'), Complex.ofReal_log hx.le]
  rw [e, cc_exp hρ 1]
  simp
theorem norm_ratio_cpow_le {k₁ k₂ : ℕ} (h1 : 1 ≤ k₁) (h2 : 1 ≤ k₂) {z : ℂ} {R : ℝ}
    (hz : ‖z‖ ≤ R) :
    ‖((k₂ : ℂ) / (k₁ : ℂ)) ^ z‖ ≤ Real.exp (|Real.log ((k₂ : ℝ) / k₁)| * R) := by
  have hx : (0 : ℝ) < (k₂ : ℝ) / k₁ := div_pos (by exact_mod_cast h2) (by exact_mod_cast h1)
  have e1 : ((k₂ : ℂ) / (k₁ : ℂ)) = (((k₂ : ℝ) / k₁ : ℝ) : ℂ) := by
    push_cast
    rfl
  rw [e1, Complex.norm_cpow_eq_rpow_re_of_pos hx, Real.rpow_def_of_pos hx]
  apply Real.exp_le_exp.mpr
  have h3 : |z.re| ≤ R := (Complex.abs_re_le_norm z).trans hz
  calc Real.log ((k₂ : ℝ) / k₁) * z.re ≤ |Real.log ((k₂ : ℝ) / k₁) * z.re| := le_abs_self _
    _ = |Real.log ((k₂ : ℝ) / k₁)| * |z.re| := abs_mul _ _
    _ ≤ |Real.log ((k₂ : ℝ) / k₁)| * R := mul_le_mul_of_nonneg_left h3 (abs_nonneg _)
theorem wmean_eq' (h : ℝ → ℝ) (T x r : ℝ) :
    wmean h T x r = ((r * Hsym h (2 * π * x / T) : ℝ) : ℂ) := by
  unfold wmean Hsym
  push_cast
  ring
theorem norm_term_le (w : Weight) (T : ℝ) (k₁ k₂ : ℕ) {R : ℝ} (hR : 0 ≤ R) {α ν β : ℂ}
    (hα : ‖α‖ ≤ R) (hν : ‖ν‖ ≤ R) (hβ : ‖β‖ ≤ R) (M : ℕ) :
    ‖ash α ν β M *
        ((rmean k₂ (M * k₁) * Hsym w.h (2 * π * ((M : ℝ) * k₁ / k₂) / T) : ℝ) : ℂ)‖
      ≤ (M : ℝ) ^ 3 * (M : ℝ) ^ (3 * R) * |Hsym w.h ((M : ℝ) * (2 * π * k₁ / (k₂ * T)))| := by
  have e : 2 * π * ((M : ℝ) * k₁ / k₂) / T = (M : ℝ) * (2 * π * k₁ / (k₂ * T)) := by ring
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_mul, e]
  have h1 := norm_ash_le hR hα hν hβ M
  have h2 := abs_rmean_le k₂ (M * k₁)
  have h3 : 0 ≤ (M : ℝ) ^ 3 * (M : ℝ) ^ (3 * R) := by positivity
  calc ‖ash α ν β M‖ * (|rmean k₂ (M * k₁)| * |Hsym w.h ((M : ℝ) * (2 * π * k₁ / (k₂ * T)))|)
      ≤ (M : ℝ) ^ 3 * (M : ℝ) ^ (3 * R)
          * (1 * |Hsym w.h ((M : ℝ) * (2 * π * k₁ / (k₂ * T)))|) := by gcongr
    _ = (M : ℝ) ^ 3 * (M : ℝ) ^ (3 * R) * |Hsym w.h ((M : ℝ) * (2 * π * k₁ / (k₂ * T)))| := by
        ring
end SH
theorem DDc_shift_term {k₁ k₂ : ℕ} (h1 : 1 ≤ k₁) (h2 : 1 ≤ k₂) (M : ℕ) {ρ : ℝ} (hρ : 0 < ρ) :
    DDc ρ (fun α ν β w => ((k₂ : ℂ) / (k₁ : ℂ)) ^ w * ash α ν β M) = (Acoef k₁ k₂ M : ℂ) := by
  have hβ : ∀ α ν w : ℂ, cc ρ 1 (fun β => ((k₂ : ℂ) / (k₁ : ℂ)) ^ w * ash α ν β M)
      = ((k₂ : ℂ) / (k₁ : ℂ)) ^ w * -∑ d ∈ M.divisors, ∑ n ∈ d.divisors,
          ((d / n : ℕ) : ℂ) ^ (-α) * ((n : ℂ) ^ (-ν) * (Λ n : ℂ)) := by
    intro α ν w
    rw [cc_const_mul, cc_beta_ash hρ]
  have hq : ∀ d ∈ M.divisors, ∀ n ∈ d.divisors, 1 ≤ d / n := by
    intro d hd n hn
    exact Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_mem_divisors hd) (Nat.mem_divisors.mp hn).1)
      (Nat.pos_of_mem_divisors hn)
  have hn1 : ∀ d ∈ M.divisors, ∀ n ∈ d.divisors, 1 ≤ n :=
    fun d _ n hn => Nat.pos_of_mem_divisors hn
  have t1 : cc ρ 2 (fun α => cc ρ 1 (fun β => ((k₂ : ℂ) / (k₁ : ℂ)) ^ (0 : ℂ) * ash α 0 β M))
      = ∑ d ∈ M.divisors, ∑ n ∈ d.divisors,
          (-(Λ n : ℂ)) * ((-(Real.log ((d / n : ℕ) : ℝ) : ℂ)) ^ 2 / ((2 ! : ℕ) : ℂ)) := by
    have e : (fun α => cc ρ 1 (fun β => ((k₂ : ℂ) / (k₁ : ℂ)) ^ (0 : ℂ) * ash α 0 β M))
        = fun α => ∑ d ∈ M.divisors, ∑ n ∈ d.divisors,
            (-(Λ n : ℂ)) * ((d / n : ℕ) : ℂ) ^ (-α) := by
      funext α
      rw [hβ, Complex.cpow_zero, one_mul, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun d _ => ?_
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun n _ => ?_
      rw [neg_zero, Complex.cpow_zero]
      ring
    rw [e, SH.cc_sum_sum_cpow hρ 2 M.divisors (fun d => d.divisors) (fun _ n => -(Λ n : ℂ))
      (fun d n => d / n) hq]
  have t2 : cc ρ 1 (fun α => cc ρ 1 (fun ν => cc ρ 1 (fun β =>
        ((k₂ : ℂ) / (k₁ : ℂ)) ^ (0 : ℂ) * ash α ν β M)))
      = ∑ d ∈ M.divisors, ∑ n ∈ d.divisors,
          (-((Λ n : ℂ) * ((-(Real.log n : ℂ)) ^ 1 / ((1 ! : ℕ) : ℂ))))
            * ((-(Real.log ((d / n : ℕ) : ℝ) : ℂ)) ^ 1 / ((1 ! : ℕ) : ℂ)) := by
    have e : (fun α => cc ρ 1 (fun ν => cc ρ 1 (fun β =>
          ((k₂ : ℂ) / (k₁ : ℂ)) ^ (0 : ℂ) * ash α ν β M)))
        = fun α => ∑ d ∈ M.divisors, ∑ n ∈ d.divisors,
            (-((Λ n : ℂ) * ((-(Real.log n : ℂ)) ^ 1 / ((1 ! : ℕ) : ℂ))))
              * ((d / n : ℕ) : ℂ) ^ (-α) := by
      funext α
      have e' : (fun ν => cc ρ 1 (fun β => ((k₂ : ℂ) / (k₁ : ℂ)) ^ (0 : ℂ) * ash α ν β M))
          = fun ν => ∑ d ∈ M.divisors, ∑ n ∈ d.divisors,
              (-(((d / n : ℕ) : ℂ) ^ (-α) * (Λ n : ℂ))) * (n : ℂ) ^ (-ν) := by
        funext ν
        rw [hβ, Complex.cpow_zero, one_mul, ← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun d _ => ?_
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun n _ => ?_
        ring
      rw [e', SH.cc_sum_sum_cpow hρ 1 M.divisors (fun d => d.divisors)
        (fun d n => -(((d / n : ℕ) : ℂ) ^ (-α) * (Λ n : ℂ))) (fun _ n => n) hn1]
      refine Finset.sum_congr rfl fun d _ => Finset.sum_congr rfl fun n _ => ?_
      ring
    rw [e, SH.cc_sum_sum_cpow hρ 1 M.divisors (fun d => d.divisors)
      (fun _ n => -((Λ n : ℂ) * ((-(Real.log n : ℂ)) ^ 1 / ((1 ! : ℕ) : ℂ))))
      (fun d n => d / n) hq]
  have t3 : cc ρ 1 (fun α => cc ρ 1 (fun w => cc ρ 1 (fun β =>
        ((k₂ : ℂ) / (k₁ : ℂ)) ^ w * ash α 0 β M)))
      = (Real.log ((k₂ : ℝ) / k₁) : ℂ) * ∑ d ∈ M.divisors, ∑ n ∈ d.divisors,
          (-(Λ n : ℂ)) * ((-(Real.log ((d / n : ℕ) : ℝ) : ℂ)) ^ 1 / ((1 ! : ℕ) : ℂ)) := by
    have e : (fun α => cc ρ 1 (fun w => cc ρ 1 (fun β =>
          ((k₂ : ℂ) / (k₁ : ℂ)) ^ w * ash α 0 β M)))
        = fun α => (Real.log ((k₂ : ℝ) / k₁) : ℂ) * ∑ d ∈ M.divisors, ∑ n ∈ d.divisors,
            (-(Λ n : ℂ)) * ((d / n : ℕ) : ℂ) ^ (-α) := by
      funext α
      have e' : (fun w : ℂ => cc ρ 1 (fun β => ((k₂ : ℂ) / (k₁ : ℂ)) ^ w * ash α 0 β M))
          = fun w : ℂ => ((k₂ : ℂ) / (k₁ : ℂ)) ^ w * -∑ d ∈ M.divisors, ∑ n ∈ d.divisors,
              ((d / n : ℕ) : ℂ) ^ (-α) * ((n : ℂ) ^ (-(0 : ℂ)) * (Λ n : ℂ)) := by
        funext w
        rw [hβ]
      rw [e', SH.cc_mul_const, SH.cc_ratio_cpow hρ h1 h2]
      congr 1
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun d _ => ?_
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun n _ => ?_
      rw [neg_zero, Complex.cpow_zero]
      ring
    rw [e, cc_const_mul, SH.cc_sum_sum_cpow hρ 1 M.divisors (fun d => d.divisors)
      (fun _ n => -(Λ n : ℂ)) (fun d n => d / n) hq]
  unfold DDc
  rw [t1, t2, t3]
  unfold Acoef
  have f1 : ((1 ! : ℕ) : ℂ) = 1 := by simp
  have f2 : ((2 ! : ℕ) : ℂ) = 2 := by norm_num [Nat.factorial]
  rw [Complex.ofReal_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib,
    ← Finset.sum_add_distrib, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun d hd => ?_
  rw [Complex.ofReal_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib,
    ← Finset.sum_add_distrib, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun n hn => ?_
  have hd0 : (0 : ℝ) < d := by exact_mod_cast Nat.pos_of_mem_divisors hd
  have hn0 : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_mem_divisors hn
  have hk1 : (0 : ℝ) < k₁ := by exact_mod_cast h1
  have hk2 : (0 : ℝ) < k₂ := by exact_mod_cast h2
  have hL : Real.log ((d : ℝ) / n) = Real.log ((d / n : ℕ) : ℝ) := by
    rw [Nat.cast_div (Nat.mem_divisors.mp hn).1 hn0.ne']
  have h3 : Real.log ((d : ℝ) * k₁ / k₂)
      = Real.log ((d / n : ℕ) : ℝ) + Real.log n - Real.log ((k₂ : ℝ) / k₁) := by
    rw [← hL, Real.log_div (mul_pos hd0 hk1).ne' hk2.ne', Real.log_mul hd0.ne' hk1.ne',
      Real.log_div hd0.ne' hn0.ne', Real.log_div hk2.ne' hk1.ne']
    ring
  rw [hL, h3, f1, f2]
  generalize Real.log ((d / n : ℕ) : ℝ) = L
  generalize Real.log (n : ℝ) = ln
  generalize Real.log ((k₂ : ℝ) / k₁) = lc
  generalize Λ n = Λn
  push_cast
  ring
theorem summable_pow_mul_Hsym (w : Weight) (R : ℝ) {u : ℝ} (hu : 0 < u) :
    Summable (fun M : ℕ => (M : ℝ) ^ 3 * (M : ℝ) ^ (3 * R) * |Hsym w.h ((M : ℝ) * u)|) := by
  set N : ℕ := ⌈3 * R⌉₊ with hN
  obtain ⟨C, hC0, hC⟩ := w.h_decay' (N + 5)
  have hs : Summable (fun M : ℕ => 2 * C / u ^ (N + 5) * (1 / (M : ℝ) ^ 2)) :=
    (Real.summable_one_div_nat_pow.mpr (by norm_num)).mul_left _
  refine Summable.of_nonneg_of_le (fun M => by positivity) (fun M => ?_) hs
  rcases Nat.eq_zero_or_pos M with h0 | hM
  · subst h0
    simp
  have hM1 : (1 : ℝ) ≤ M := by exact_mod_cast hM
  have hM0 : (0 : ℝ) < M := by linarith
  have hx : 0 < (M : ℝ) * u := by positivity
  have h1 : (M : ℝ) ^ (3 * R) ≤ (M : ℝ) ^ N := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le hM1 (Nat.le_ceil _)
  have h2 : |Hsym w.h ((M : ℝ) * u)| ≤ 2 * C / ((M : ℝ) * u) ^ (N + 5) := by
    have a := hC ((M : ℝ) * u)
    have b := hC (-((M : ℝ) * u))
    rw [abs_neg] at b
    rw [abs_of_pos hx] at a b
    have hle : C / (1 + (M : ℝ) * u) ^ (N + 5) ≤ C / ((M : ℝ) * u) ^ (N + 5) := by
      apply div_le_div_of_nonneg_left hC0 (by positivity)
      exact pow_le_pow_left₀ hx.le (by linarith) _
    have t : |Hsym w.h ((M : ℝ) * u)| ≤ |w.h ((M : ℝ) * u)| + |w.h (-((M : ℝ) * u))| :=
      abs_add_le _ _
    have e : 2 * C / ((M : ℝ) * u) ^ (N + 5)
        = C / ((M : ℝ) * u) ^ (N + 5) + C / ((M : ℝ) * u) ^ (N + 5) := by ring
    rw [e]
    linarith
  calc (M : ℝ) ^ 3 * (M : ℝ) ^ (3 * R) * |Hsym w.h ((M : ℝ) * u)|
      ≤ (M : ℝ) ^ 3 * (M : ℝ) ^ N * (2 * C / ((M : ℝ) * u) ^ (N + 5)) := by gcongr
    _ = 2 * C / u ^ (N + 5) * (1 / (M : ℝ) ^ 2) := by
        rw [mul_pow]
        field_simp
        ring
def innerSh (h : ℝ → ℝ) (T : ℝ) (k₁ k₂ : ℕ) (α ν β w : ℂ) : ℂ :=
  ((k₂ : ℂ) / (k₁ : ℂ)) ^ w *
    ∑' M : ℕ, ash α ν β M *
      ((rmean k₂ (M * k₁) * Hsym h (2 * π * ((M : ℝ) * k₁ / k₂) / T) : ℝ) : ℂ)
theorem MainPsh_eq (h : ℝ → ℝ) (θ T : ℝ) (α ν β w : ℂ) :
    MainPsh h θ T α ν β w
      = -2 * ∑ k₁ ∈ Krange θ T, ∑ k₂ ∈ Krange θ T,
          ((bcoef θ T k₁ * bcoef θ T k₂ / k₂ : ℝ) : ℂ) * innerSh h T k₁ k₂ α ν β w := rfl
theorem polyCont_innerSh (w : Weight) {T : ℝ} (hT : 0 < T) {k₁ k₂ : ℕ} (h1 : 1 ≤ k₁) (h2 : 1 ≤ k₂)
    (ρ : ℝ) : PolyCont ρ (innerSh w.h T k₁ k₂) := by
  have hk1 : (0 : ℝ) < k₁ := by exact_mod_cast h1
  have hk2 : (0 : ℝ) < k₂ := by exact_mod_cast h2
  have hu : 0 < 2 * π * (k₁ : ℝ) / (k₂ * T) := by positivity
  have hb := summable_pow_mul_Hsym w |ρ| hu
  have hG : PolyCont ρ (fun α ν β _ww => ∑' M : ℕ, ash α ν β M *
      ((rmean k₂ (M * k₁) * Hsym w.h (2 * π * ((M : ℝ) * k₁ / k₂) / T) : ℝ) : ℂ)) := by
    refine polyCont_tsum (F := fun M α ν β _ww => ash α ν β M *
      ((rmean k₂ (M * k₁) * Hsym w.h (2 * π * ((M : ℝ) * k₁ / k₂) / T) : ℝ) : ℂ)) hb
      (fun M => ?_) (fun M α ν β ww hα hν hβ _ => ?_)
    · unfold PolyCont
      exact ((SH.continuous_ash4 M).mul continuous_const).continuousOn
    · exact SH.norm_term_le w T k₁ k₂ (abs_nonneg ρ) (hα.trans (le_abs_self ρ))
        (hν.trans (le_abs_self ρ)) (hβ.trans (le_abs_self ρ)) M
  have hc0 : ((k₂ : ℂ) / (k₁ : ℂ)) ≠ 0 :=
    div_ne_zero (SH.natCast_ne_zero_of_pos h2) (SH.natCast_ne_zero_of_pos h1)
  have hp : Continuous (fun x : ℂ × ℂ × ℂ × ℂ => ((k₂ : ℂ) / (k₁ : ℂ)) ^ x.2.2.2) :=
    Continuous.const_cpow (by fun_prop) (Or.inl hc0)
  unfold PolyCont at hG ⊢
  unfold innerSh
  exact hp.continuousOn.mul hG
theorem DDc_innerSh (w : Weight) {T : ℝ} (hT : 0 < T) {k₁ k₂ : ℕ} (h1 : 1 ≤ k₁) (h2 : 1 ≤ k₂)
    {ρ : ℝ} (hρ : 0 < ρ) :
    DDc ρ (innerSh w.h T k₁ k₂)
      = ∑' M : ℕ, (Acoef k₁ k₂ M : ℂ) * wmean w.h T ((M : ℝ) * k₁ / k₂) (rmean k₂ (M * k₁)) := by
  have hk1 : (0 : ℝ) < k₁ := by exact_mod_cast h1
  have hk2 : (0 : ℝ) < k₂ := by exact_mod_cast h2
  have hu : 0 < 2 * π * (k₁ : ℝ) / (k₂ * T) := by positivity
  have hb : Summable (fun M : ℕ => Real.exp (|Real.log ((k₂ : ℝ) / k₁)| * ρ)
      * ((M : ℝ) ^ 3 * (M : ℝ) ^ (3 * ρ) * |Hsym w.h ((M : ℝ) * (2 * π * k₁ / (k₂ * T)))|)) :=
    (summable_pow_mul_Hsym w ρ hu).mul_left _
  have hc0 : ((k₂ : ℂ) / (k₁ : ℂ)) ≠ 0 :=
    div_ne_zero (SH.natCast_ne_zero_of_pos h2) (SH.natCast_ne_zero_of_pos h1)
  have hF : ∀ M : ℕ, PolyCont ρ (fun α ν β ww =>
      ((rmean k₂ (M * k₁) * Hsym w.h (2 * π * ((M : ℝ) * k₁ / k₂) / T) : ℝ) : ℂ)
        * (((k₂ : ℂ) / (k₁ : ℂ)) ^ ww * ash α ν β M)) := by
    intro M
    unfold PolyCont
    have hc := SH.continuous_ash4 M
    have hp : Continuous (fun x : ℂ × ℂ × ℂ × ℂ => ((k₂ : ℂ) / (k₁ : ℂ)) ^ x.2.2.2) :=
      Continuous.const_cpow (by fun_prop) (Or.inl hc0)
    exact (continuous_const.mul (hp.mul hc)).continuousOn
  have hFb : ∀ M (α ν β ww : ℂ), ‖α‖ ≤ ρ → ‖ν‖ ≤ ρ → ‖β‖ ≤ ρ → ‖ww‖ ≤ ρ →
      ‖((rmean k₂ (M * k₁) * Hsym w.h (2 * π * ((M : ℝ) * k₁ / k₂) / T) : ℝ) : ℂ)
        * (((k₂ : ℂ) / (k₁ : ℂ)) ^ ww * ash α ν β M)‖
      ≤ Real.exp (|Real.log ((k₂ : ℝ) / k₁)| * ρ)
        * ((M : ℝ) ^ 3 * (M : ℝ) ^ (3 * ρ)
          * |Hsym w.h ((M : ℝ) * (2 * π * k₁ / (k₂ * T)))|) := by
    intro M α ν β ww hα hν hβ hw
    have h3 := SH.norm_term_le w T k₁ k₂ hρ.le hα hν hβ M
    have h4 := SH.norm_ratio_cpow_le h1 h2 hw
    have e : ((rmean k₂ (M * k₁) * Hsym w.h (2 * π * ((M : ℝ) * k₁ / k₂) / T) : ℝ) : ℂ)
          * (((k₂ : ℂ) / (k₁ : ℂ)) ^ ww * ash α ν β M)
        = ((k₂ : ℂ) / (k₁ : ℂ)) ^ ww * (ash α ν β M
          * ((rmean k₂ (M * k₁) * Hsym w.h (2 * π * ((M : ℝ) * k₁ / k₂) / T) : ℝ) : ℂ)) := by
      ring
    rw [e, norm_mul]
    exact mul_le_mul h4 h3 (norm_nonneg _) (Real.exp_pos _).le
  obtain ⟨-, hd⟩ := DDc_tsum hρ hb hF hFb
  have e : innerSh w.h T k₁ k₂ = fun α ν β ww => ∑' M : ℕ,
      ((rmean k₂ (M * k₁) * Hsym w.h (2 * π * ((M : ℝ) * k₁ / k₂) / T) : ℝ) : ℂ)
        * (((k₂ : ℂ) / (k₁ : ℂ)) ^ ww * ash α ν β M) := by
    funext α ν β ww
    unfold innerSh
    rw [← tsum_mul_left]
    refine tsum_congr fun M => ?_
    ring
  rw [e, hd]
  refine tsum_congr fun M => ?_
  rw [DDc_const_mul, DDc_shift_term h1 h2 M hρ, SH.wmean_eq', mul_comm]
theorem polyCont_MainPsh (w : Weight) (θ : ℝ) {T : ℝ} (hT : 0 < T) (ρ : ℝ) :
    PolyCont ρ (MainPsh w.h θ T) := by
  have h1 : ∀ k₁ ∈ Krange θ T, PolyCont ρ (fun α ν β ww => ∑ k₂ ∈ Krange θ T,
      ((bcoef θ T k₁ * bcoef θ T k₂ / k₂ : ℝ) : ℂ) * innerSh w.h T k₁ k₂ α ν β ww) := by
    intro k₁ hk₁
    apply polyCont_finset_sum
    intro k₂ hk₂
    exact (polyCont_innerSh w hT (mem_Krange.mp hk₁).1 (mem_Krange.mp hk₂).1 ρ).const_mul _
  exact (polyCont_finset_sum (Krange θ T) h1).const_mul (-2)
theorem MainP_eq_DDc (w : Weight) (θ : ℝ) {T : ℝ} (hT : 0 < T) {ρ : ℝ} (hρ : 0 < ρ) :
    MainP w.h θ T = DDc ρ (MainPsh w.h θ T) := by
  have hc : ∀ k₁ ∈ Krange θ T, ∀ k₂ ∈ Krange θ T, PolyCont ρ (fun α ν β ww =>
      ((bcoef θ T k₁ * bcoef θ T k₂ / k₂ : ℝ) : ℂ) * innerSh w.h T k₁ k₂ α ν β ww) :=
    fun k₁ hk₁ k₂ hk₂ =>
      (polyCont_innerSh w hT (mem_Krange.mp hk₁).1 (mem_Krange.mp hk₂).1 ρ).const_mul _
  have h1 : ∀ k₁ ∈ Krange θ T, PolyCont ρ (fun α ν β ww => ∑ k₂ ∈ Krange θ T,
      ((bcoef θ T k₁ * bcoef θ T k₂ / k₂ : ℝ) : ℂ) * innerSh w.h T k₁ k₂ α ν β ww) :=
    fun k₁ hk₁ => polyCont_finset_sum _ (hc k₁ hk₁)
  have e : MainPsh w.h θ T = fun α ν β ww => -2 * ∑ k₁ ∈ Krange θ T, ∑ k₂ ∈ Krange θ T,
      ((bcoef θ T k₁ * bcoef θ T k₂ / k₂ : ℝ) : ℂ) * innerSh w.h T k₁ k₂ α ν β ww := by
    funext α ν β ww
    exact MainPsh_eq w.h θ T α ν β ww
  rw [e, DDc_const_mul, DDc_finset_sum hρ _ h1]
  unfold MainP
  congr 1
  apply Finset.sum_congr rfl
  intro k₁ hk₁
  rw [DDc_finset_sum hρ _ (hc k₁ hk₁)]
  apply Finset.sum_congr rfl
  intro k₂ hk₂
  rw [DDc_const_mul, DDc_innerSh w hT (mem_Krange.mp hk₁).1 (mem_Krange.mp hk₂).1 hρ]
end BHB.MTP
end
end Src_BHB_MainTP_Shift
section Src_BHB_MainTP_MellinHAux1
open MeasureTheory Complex Filter Topology
open scoped BigOperators Real SchwartzMap
noncomputable section
namespace BHB.MTP.HT
open BHB.MT
structure Tower (D : ℕ → ℝ → ℝ) : Prop where
  hasDeriv : ∀ (j : ℕ) (x : ℝ), HasDerivAt (D j) (D (j + 1) x) x
  decay : ∀ j n : ℕ, ∃ C : ℝ, ∀ x : ℝ, 0 ≤ x → |D j x| ≤ C / (1 + x) ^ n
variable {D : ℕ → ℝ → ℝ}
theorem Tower.continuous (hD : Tower D) (j : ℕ) : Continuous (D j) :=
  continuous_iff_continuousAt.mpr fun x => (hD.hasDeriv j x).continuousAt
theorem Tower.decay' (hD : Tower D) (j n : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x : ℝ, 0 ≤ x → |D j x| ≤ C / (1 + x) ^ n := by
  obtain ⟨C, hC⟩ := hD.decay j n
  refine ⟨|C|, abs_nonneg _, fun x hx => (hC x hx).trans ?_⟩
  exact div_le_div_of_nonneg_right (le_abs_self C) (by positivity)
theorem Tower.iteratedDeriv_eq (hD : Tower D) (j : ℕ) : iteratedDeriv j (D 0) = D j := by
  induction j with
  | zero => exact iteratedDeriv_zero
  | succ j ih =>
    rw [iteratedDeriv_succ, ih]
    exact funext fun x => (hD.hasDeriv j x).deriv
theorem Tower.continuous_ofReal (hD : Tower D) (j : ℕ) :
    Continuous (fun x : ℝ => ((D j x : ℝ) : ℂ)) :=
  Complex.continuous_ofReal.comp (hD.continuous j)
theorem Tower.locallyIntegrableOn (hD : Tower D) (j : ℕ) :
    LocallyIntegrableOn (fun x : ℝ => ((D j x : ℝ) : ℂ)) (Set.Ioi 0) :=
  (hD.continuous_ofReal j).locallyIntegrable.locallyIntegrableOn _
theorem Tower.isBigO_atTop (hD : Tower D) (j n : ℕ) :
    (fun x : ℝ => ((D j x : ℝ) : ℂ)) =O[atTop] (fun x : ℝ => x ^ (-(n : ℝ))) := by
  obtain ⟨C, hC0, hC⟩ := hD.decay' j n
  refine Asymptotics.IsBigO.of_bound C ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
  rw [Complex.norm_real, Real.norm_eq_abs, Real.rpow_neg hx.le, Real.rpow_natCast,
    Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (pow_pos hx n)), ← div_eq_mul_inv]
  refine (hC x hx.le).trans ?_
  exact div_le_div_of_nonneg_left hC0 (pow_pos hx n) (pow_le_pow_left₀ hx.le (by linarith) n)
theorem Tower.isBigO_zero (hD : Tower D) (j : ℕ) :
    (fun x : ℝ => ((D j x : ℝ) : ℂ)) =O[𝓝[>] 0] (fun x : ℝ => x ^ (-(0 : ℝ))) := by
  obtain ⟨C, hC0, hC⟩ := hD.decay' j 0
  refine Asymptotics.IsBigO.of_bound C ?_
  filter_upwards [eventually_mem_nhdsWithin] with x hx
  have hx0 : (0 : ℝ) < x := hx
  rw [Complex.norm_real, Real.norm_eq_abs, neg_zero, Real.rpow_zero, norm_one, mul_one]
  have h := hC x hx0.le
  rwa [pow_zero, div_one] at h
theorem mellinConvergent_tower (hD : Tower D) (j : ℕ) {s : ℂ} (hs : 0 < s.re) :
    MellinConvergent (fun x : ℝ => ((D j x : ℝ) : ℂ)) s := by
  obtain ⟨n, hn⟩ := exists_nat_gt s.re
  exact mellinConvergent_of_isBigO_rpow (hD.locallyIntegrableOn j) (hD.isBigO_atTop j n) hn
    (hD.isBigO_zero j) hs
theorem mellin_tower_differentiableAt (hD : Tower D) (j : ℕ) {s : ℂ} (hs : 0 < s.re) :
    DifferentiableAt ℂ (mellin (fun x : ℝ => ((D j x : ℝ) : ℂ))) s := by
  obtain ⟨n, hn⟩ := exists_nat_gt s.re
  exact mellin_differentiableAt_of_isBigO_rpow (hD.locallyIntegrableOn j) (hD.isBigO_atTop j n) hn
    (hD.isBigO_zero j) hs
theorem mellin_tower_succ (hD : Tower D) (j : ℕ) {s : ℂ} (hs : 0 < s.re) :
    mellin (fun x : ℝ => ((D j x : ℝ) : ℂ)) s
      = -(1 / s) * mellin (fun x : ℝ => ((D (j + 1) x : ℝ) : ℂ)) (s + 1) := by
  have hs0 : s ≠ 0 := by
    intro h
    rw [h] at hs
    simp at hs
  have hns : 0 < ‖s‖ := norm_pos_iff.mpr hs0
  set u : ℝ → ℂ := fun x => ((D j x : ℝ) : ℂ) with hu
  set u' : ℝ → ℂ := fun x => ((D (j + 1) x : ℝ) : ℂ) with hu'
  set v : ℝ → ℂ := fun x => (x : ℂ) ^ s / s with hv
  set v' : ℝ → ℂ := fun x => (x : ℂ) ^ (s - 1) with hv'
  have hud : ∀ x ∈ Set.Ioi (0 : ℝ), HasDerivAt u (u' x) x :=
    fun x _ => (hD.hasDeriv j x).ofReal_comp
  have hvd : ∀ x ∈ Set.Ioi (0 : ℝ), HasDerivAt v (v' x) x := by
    intro x hx
    have h := (hasDerivAt_ofReal_cpow_const (ne_of_gt hx) hs0).div_const s
    rw [mul_div_cancel_left₀ _ hs0] at h
    exact h
  have h1 : IntegrableOn (u * v') (Set.Ioi 0) := by
    have h := mellinConvergent_tower hD j hs
    unfold MellinConvergent at h
    refine h.congr_fun (fun x _ => ?_) measurableSet_Ioi
    simp only [Pi.mul_apply, hu, hv', smul_eq_mul]
    ring
  have h2 : IntegrableOn (u' * v) (Set.Ioi 0) := by
    have h := (mellinConvergent_tower hD (j + 1) (s := s + 1)
      (by rw [Complex.add_re, Complex.one_re]; linarith)).div_const s
    unfold MellinConvergent at h
    refine h.congr_fun (fun x _ => ?_) measurableSet_Ioi
    simp only [Pi.mul_apply, hu', hv, smul_eq_mul, add_sub_cancel_right]
    ring
  obtain ⟨C0, hC00, hC0⟩ := hD.decay' j 0
  obtain ⟨n, hn⟩ := exists_nat_gt s.re
  obtain ⟨Cn, hCn0, hCn⟩ := hD.decay' j n
  have hnorm : ∀ x : ℝ, 0 < x → ‖(u * v) x‖ = |D j x| * x ^ s.re / ‖s‖ := by
    intro x hx
    simp only [Pi.mul_apply, hu, hv, norm_mul, norm_div, Complex.norm_real, Real.norm_eq_abs,
      Complex.norm_cpow_eq_rpow_re_of_pos hx]
    ring
  have h3 : Tendsto (u * v) (𝓝[>] 0) (𝓝 0) := by
    have ht : Tendsto (fun x : ℝ => C0 * x ^ s.re / ‖s‖) (𝓝[>] 0) (𝓝 0) := by
      have h := (Real.continuousAt_rpow_const 0 s.re (Or.inr hs.le)).tendsto
      rw [Real.zero_rpow hs.ne'] at h
      have h' := ((h.const_mul C0).div_const ‖s‖).mono_left
        (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
      simpa using h'
    refine squeeze_zero_norm' ?_ ht
    filter_upwards [eventually_mem_nhdsWithin] with x hx
    have hx0 : (0 : ℝ) < x := hx
    rw [hnorm x hx0]
    have h := hC0 x hx0.le
    rw [pow_zero, div_one] at h
    have hp : 0 ≤ x ^ s.re := Real.rpow_nonneg hx0.le _
    gcongr
  have h4 : Tendsto (u * v) atTop (𝓝 0) := by
    have ht : Tendsto (fun x : ℝ => Cn * x ^ (-((n : ℝ) - s.re)) / ‖s‖) atTop (𝓝 0) := by
      have h := tendsto_rpow_neg_atTop (show 0 < (n : ℝ) - s.re by linarith)
      simpa using (h.const_mul Cn).div_const ‖s‖
    refine squeeze_zero_norm' ?_ ht
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
    rw [hnorm x hx]
    have hp : 0 < x ^ s.re := Real.rpow_pos_of_pos hx _
    have e : x ^ (-((n : ℝ) - s.re)) = x ^ s.re / x ^ n := by
      rw [neg_sub, Real.rpow_sub hx, Real.rpow_natCast]
    rw [e]
    have h := (hCn x hx.le).trans
      (div_le_div_of_nonneg_left hCn0 (pow_pos hx n) (pow_le_pow_left₀ hx.le (by linarith) n))
    calc |D j x| * x ^ s.re / ‖s‖ ≤ Cn / x ^ n * x ^ s.re / ‖s‖ := by gcongr
      _ = Cn * (x ^ s.re / x ^ n) / ‖s‖ := by ring
  have key := integral_Ioi_mul_deriv_eq_deriv_mul hud hvd h1 h2 h3 h4
  have e1 : mellin (fun x : ℝ => ((D j x : ℝ) : ℂ)) s = ∫ x in Set.Ioi (0 : ℝ), u x * v' x := by
    unfold mellin
    refine setIntegral_congr_fun measurableSet_Ioi (fun x _ => ?_)
    simp only [hu, hv', smul_eq_mul]
    ring
  have e2 : (∫ x in Set.Ioi (0 : ℝ), u' x * v x)
      = (1 / s) * mellin (fun x : ℝ => ((D (j + 1) x : ℝ) : ℂ)) (s + 1) := by
    unfold mellin
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi (fun x _ => ?_)
    simp only [hu', hv, smul_eq_mul, add_sub_cancel_right]
    ring
  rw [e1, key, e2]
  ring
theorem mellin_tower_iter (hD : Tower D) (k : ℕ) {s : ℂ} (hs : 0 < s.re) :
    mellin (fun x : ℝ => ((D 0 x : ℝ) : ℂ)) s
      = (-1) ^ k / (∏ j ∈ Finset.range k, (s + (j : ℂ)))
          * mellin (fun x : ℝ => ((D k x : ℝ) : ℂ)) (s + (k : ℂ)) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hk : 0 < (s + (k : ℂ)).re := by
      rw [Complex.add_re, Complex.natCast_re]
      have : (0 : ℝ) ≤ k := Nat.cast_nonneg k
      linarith
    have e : s + (k : ℂ) + 1 = s + ((k + 1 : ℕ) : ℂ) := by
      push_cast
      ring
    rw [ih, mellin_tower_succ hD k hk, Finset.prod_range_succ, e, pow_succ]
    generalize s + (k : ℂ) = z
    generalize ∏ j ∈ Finset.range k, (s + (j : ℂ)) = P
    ring
theorem norm_mellin_tower_le (hD : Tower D) (j : ℕ) {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ s : ℂ, a ≤ s.re → s.re ≤ b →
      ‖mellin (fun x : ℝ => ((D j x : ℝ) : ℂ)) s‖ ≤ B := by
  set g : ℝ → ℝ := fun x => (x ^ (a - 1) + x ^ (b - 1)) * |D j x| with hg
  have hmeas : AEStronglyMeasurable (fun x : ℝ => ((D j x : ℝ) : ℂ))
      (volume.restrict (Set.Ioi 0)) := (hD.continuous_ofReal j).aestronglyMeasurable
  have hgi : IntegrableOn g (Set.Ioi 0) := by
    have h1 := (mellin_convergent_iff_norm (f := fun x : ℝ => ((D j x : ℝ) : ℂ))
      (Set.Subset.refl _) measurableSet_Ioi hmeas).mp
      (mellinConvergent_tower hD j (s := (a : ℂ)) (by simpa using ha))
    have h2 := (mellin_convergent_iff_norm (f := fun x : ℝ => ((D j x : ℝ) : ℂ))
      (Set.Subset.refl _) measurableSet_Ioi hmeas).mp
      (mellinConvergent_tower hD j (s := (b : ℂ)) (by simpa using lt_of_lt_of_le ha hab))
    refine (h1.add h2).congr_fun (fun x _ => ?_) measurableSet_Ioi
    simp only [Pi.add_apply, hg, Complex.ofReal_re, Complex.norm_real, Real.norm_eq_abs]
    ring
  refine ⟨∫ x in Set.Ioi (0 : ℝ), g x,
    setIntegral_nonneg measurableSet_Ioi (fun x hx => ?_), fun s h1 h2 => ?_⟩
  · have hx0 : (0 : ℝ) < x := hx
    have := Real.rpow_nonneg hx0.le (a - 1)
    have := Real.rpow_nonneg hx0.le (b - 1)
    simp only [hg]
    positivity
  · unfold mellin
    refine norm_integral_le_of_norm_le hgi ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    have hx0 : (0 : ℝ) < x := hx
    rw [norm_smul, Complex.norm_cpow_eq_rpow_re_of_pos hx0, Complex.norm_real, Real.norm_eq_abs,
      Complex.sub_re, Complex.one_re]
    simp only [hg]
    refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
    have ha' := Real.rpow_nonneg hx0.le (a - 1)
    have hb' := Real.rpow_nonneg hx0.le (b - 1)
    rcases le_total x 1 with hx1 | hx1
    · have := Real.rpow_le_rpow_of_exponent_ge hx0 hx1 (show a - 1 ≤ s.re - 1 by linarith)
      linarith
    · have := Real.rpow_le_rpow_of_exponent_le hx1 (show s.re - 1 ≤ b - 1 by linarith)
      linarith
theorem abs_im_pow_le_norm_prod (s : ℂ) (k : ℕ) :
    |s.im| ^ k ≤ ‖∏ j ∈ Finset.range k, (s + (j : ℂ))‖ := by
  rw [norm_prod]
  calc |s.im| ^ k = ∏ _j ∈ Finset.range k, |s.im| := by simp
    _ ≤ ∏ j ∈ Finset.range k, ‖s + (j : ℂ)‖ :=
        Finset.prod_le_prod (fun _ _ => abs_nonneg _) (fun j _ => by
          have h := Complex.abs_im_le_norm (s + (j : ℂ))
          simpa using h)
theorem mellin_tower_decay (hD : Tower D) {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) (k : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ s : ℂ, a ≤ s.re → s.re ≤ b →
      ‖mellin (fun x : ℝ => ((D 0 x : ℝ) : ℂ)) s‖ ≤ C * (1 + |s.im|) ^ (-(k : ℝ)) := by
  obtain ⟨B0, hB0, hB0'⟩ := norm_mellin_tower_le hD 0 ha hab
  have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  obtain ⟨Bk, hBk, hBk'⟩ := norm_mellin_tower_le hD k (a := a + k) (b := b + k)
    (by linarith) (by linarith)
  refine ⟨2 ^ k * (B0 + Bk), by positivity, fun s h1 h2 => ?_⟩
  have hpos : 0 < 1 + |s.im| := by positivity
  rw [Real.rpow_neg hpos.le, Real.rpow_natCast, ← div_eq_mul_inv, le_div_iff₀ (pow_pos hpos k)]
  rcases le_total |s.im| 1 with ht | ht
  · have hM := hB0' s h1 h2
    have hp : (1 + |s.im|) ^ k ≤ 2 ^ k := pow_le_pow_left₀ hpos.le (by linarith) k
    calc ‖mellin (fun x : ℝ => ((D 0 x : ℝ) : ℂ)) s‖ * (1 + |s.im|) ^ k
        ≤ B0 * 2 ^ k := mul_le_mul hM hp (by positivity) hB0
      _ ≤ 2 ^ k * (B0 + Bk) := by nlinarith [pow_pos (two_pos : (0 : ℝ) < 2) k]
  · have hs : 0 < s.re := by linarith
    rw [mellin_tower_iter hD k hs, norm_mul, norm_div, norm_pow, norm_neg, norm_one, one_pow]
    have hP := abs_im_pow_le_norm_prod s k
    have hPpos : 0 < ‖∏ j ∈ Finset.range k, (s + (j : ℂ))‖ :=
      lt_of_lt_of_le (pow_pos (by linarith) k) hP
    have hM := hBk' (s + (k : ℂ))
      (by rw [Complex.add_re, Complex.natCast_re]; linarith)
      (by rw [Complex.add_re, Complex.natCast_re]; linarith)
    have h3 : (1 + |s.im|) ^ k ≤ 2 ^ k * ‖∏ j ∈ Finset.range k, (s + (j : ℂ))‖ := by
      calc (1 + |s.im|) ^ k ≤ (2 * |s.im|) ^ k := pow_le_pow_left₀ hpos.le (by linarith) k
        _ = 2 ^ k * |s.im| ^ k := mul_pow _ _ _
        _ ≤ 2 ^ k * ‖∏ j ∈ Finset.range k, (s + (j : ℂ))‖ := by gcongr
    calc 1 / ‖∏ j ∈ Finset.range k, (s + (j : ℂ))‖
          * ‖mellin (fun x : ℝ => ((D k x : ℝ) : ℂ)) (s + (k : ℂ))‖ * (1 + |s.im|) ^ k
        ≤ 1 / ‖∏ j ∈ Finset.range k, (s + (j : ℂ))‖ * Bk
            * (2 ^ k * ‖∏ j ∈ Finset.range k, (s + (j : ℂ))‖) := by gcongr
      _ = 2 ^ k * Bk := by field_simp
      _ ≤ 2 ^ k * (B0 + Bk) := by nlinarith [pow_pos (two_pos : (0 : ℝ) < 2) k]
def schD (F : 𝓢(ℝ, ℂ)) : ℕ → 𝓢(ℝ, ℂ)
  | 0 => F
  | j + 1 => SchwartzMap.derivCLM ℝ ℂ (schD F j)
def symD (F : 𝓢(ℝ, ℂ)) (j : ℕ) (x : ℝ) : ℝ :=
  (schD F j x).re + (-1) ^ j * (schD F j (-x)).re
theorem tower_symD (F : 𝓢(ℝ, ℂ)) : Tower (symD F) where
  hasDeriv := fun j x => by
    have h1 : HasDerivAt (fun x : ℝ => (schD F j x).re) ((schD F (j + 1) x).re) x :=
      WT.schwartz_re_hasDerivAt (schD F j) x
    have h2 : HasDerivAt (fun x : ℝ => (schD F j (-x)).re) ((schD F (j + 1) (-x)).re * (-1)) x :=
      (WT.schwartz_re_hasDerivAt (schD F j) (-x)).comp x (hasDerivAt_neg x)
    have h3 := h1.add (h2.const_mul ((-1 : ℝ) ^ j))
    have e : symD F (j + 1) x
        = (schD F (j + 1) x).re + (-1 : ℝ) ^ j * ((schD F (j + 1) (-x)).re * (-1)) := by
      unfold symD
      rw [pow_succ]
      ring
    rw [e]
    exact h3
  decay := fun j n => by
    obtain ⟨C, hC0, hC⟩ := WT.schwartz_decay (schD F j) n
    refine ⟨2 * C, fun x hx => ?_⟩
    have a1 := (Complex.abs_re_le_norm _).trans (hC x)
    have a2 := (Complex.abs_re_le_norm _).trans (hC (-x))
    rw [abs_neg] at a2
    rw [abs_of_nonneg hx] at a1 a2
    unfold symD
    have t : |(schD F j x).re + (-1) ^ j * (schD F j (-x)).re|
        ≤ |(schD F j x).re| + |(schD F j (-x)).re| := by
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
    have e : 2 * C / (1 + x) ^ n = C / (1 + x) ^ n + C / (1 + x) ^ n := by ring
    rw [e]
    linarith
theorem symD_zero (F : 𝓢(ℝ, ℂ)) : symD F 0 = Hsym (fun x : ℝ => (F x).re) := by
  funext x
  simp [symD, schD, Hsym]
end BHB.MTP.HT
end
end Src_BHB_MainTP_MellinHAux1
section Src_BHB_MainTP_MellinH
open MeasureTheory Complex
open scoped BigOperators Real
noncomputable section
namespace BHB.MTP
open BHB.MT
namespace HT
theorem exists_tower (w : Weight) : ∃ D : ℕ → ℝ → ℝ, Tower D ∧ D 0 = Hsym w.h := by
  obtain ⟨F, hF⟩ := WT.weight_eq_re w
  refine ⟨symD F, tower_symD F, ?_⟩
  rw [symD_zero, hF]
end HT
theorem contDiff_Hsym (w : Weight) (n : ℕ) : ContDiff ℝ n (Hsym w.h) := by
  have hc : ContDiff ℝ n w.h := weight_contDiff w n
  have hc' : ContDiff ℝ n (fun x : ℝ => w.h x + w.h (-x)) := hc.add (hc.comp contDiff_neg)
  exact hc'
theorem mellinConvergent_Hsym (w : Weight) {s : ℂ} (hs : 0 < s.re) :
    MellinConvergent (fun x : ℝ => ((Hsym w.h x : ℝ) : ℂ)) s := by
  obtain ⟨D, hD, h0⟩ := HT.exists_tower w
  rw [← h0]
  exact HT.mellinConvergent_tower hD 0 hs
theorem Ht_differentiableAt (w : Weight) {s : ℂ} (hs : 0 < s.re) :
    DifferentiableAt ℂ (Ht w.h) s := by
  obtain ⟨D, hD, h0⟩ := HT.exists_tower w
  have h := HT.mellin_tower_differentiableAt hD 0 hs
  rw [h0] at h
  exact h
namespace HT
theorem Ht_decay_strip (w : Weight) {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) (k : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ s : ℂ, a ≤ s.re → s.re ≤ b →
      ‖Ht w.h s‖ ≤ C * (1 + |s.im|) ^ (-(k : ℝ)) := by
  obtain ⟨D, hD, h0⟩ := exists_tower w
  have h := mellin_tower_decay hD ha hab k
  rw [h0] at h
  exact h
theorem continuous_Ht_line (w : Weight) {c : ℝ} (hc : 0 < c) :
    Continuous (fun t : ℝ => Ht w.h ((c : ℂ) + t * I)) := by
  refine continuous_iff_continuousAt.mpr fun t => ?_
  have h1 : ContinuousAt (Ht w.h) ((c : ℂ) + t * I) :=
    (Ht_differentiableAt w (by simpa using hc)).continuousAt
  have h2 : ContinuousAt (fun t : ℝ => (c : ℂ) + t * I) t := by fun_prop
  exact ContinuousAt.comp (g := Ht w.h) h1 h2
theorem integrable_Ht_line (w : Weight) {c : ℝ} (hc : 0 < c) :
    Integrable (fun t : ℝ => Ht w.h ((c : ℂ) + t * I)) := by
  obtain ⟨C, hC0, hC⟩ := Ht_decay_strip w hc le_rfl 2
  refine Integrable.mono' (integrable_inv_one_add_sq.const_mul C)
    (continuous_Ht_line w hc).aestronglyMeasurable (Filter.Eventually.of_forall fun t => ?_)
  have h := hC ((c : ℂ) + t * I) (by simp) (by simp)
  have him : ((c : ℂ) + t * I).im = t := by simp
  rw [him] at h
  refine h.trans ?_
  have hpos : (0 : ℝ) < 1 + |t| := by positivity
  rw [Real.rpow_neg hpos.le, Real.rpow_natCast]
  refine mul_le_mul_of_nonneg_left ?_ hC0
  refine inv_anti₀ (by positivity) ?_
  nlinarith [abs_nonneg t, sq_abs t]
theorem mellin_inversion_Hsym (w : Weight) {c : ℝ} (hc : 0 < c) {x : ℝ} (hx : 0 < x) :
    (∫ t : ℝ, ((x : ℝ) : ℂ) ^ (-((c : ℂ) + t * I)) • Ht w.h ((c : ℂ) + t * I))
      = (2 * π : ℂ) * ((Hsym w.h x : ℝ) : ℂ) := by
  have hconv : MellinConvergent (fun x : ℝ => ((Hsym w.h x : ℝ) : ℂ)) (c : ℂ) :=
    mellinConvergent_Hsym w (by simpa using hc)
  have hvert : VerticalIntegrable (mellin (fun x : ℝ => ((Hsym w.h x : ℝ) : ℂ))) c :=
    integrable_Ht_line w hc
  have hcont : ContinuousAt (fun x : ℝ => ((Hsym w.h x : ℝ) : ℂ)) x :=
    (Complex.continuous_ofReal.comp (contDiff_Hsym w 0).continuous).continuousAt
  have hk := mellinInv_mellin_eq c (fun x : ℝ => ((Hsym w.h x : ℝ) : ℂ)) hx hconv hvert hcont
  unfold mellinInv at hk
  rw [Complex.real_smul] at hk
  have hpi : (2 * π : ℂ) ≠ 0 := by
    exact_mod_cast (by positivity : (2 * π : ℝ) ≠ 0)
  have e : (2 * π : ℂ) * ((1 / (2 * π) : ℝ) : ℂ) = 1 := by
    push_cast
    field_simp
  rw [← hk, ← mul_assoc, e, one_mul]
  rfl
end HT
theorem Ht_decay (w : Weight) (k : ℕ) : ∃ C : ℝ, ∀ s : ℂ, 1 / 4 ≤ s.re → s.re ≤ 2 →
    ‖Ht w.h s‖ ≤ C * (1 + |s.im|) ^ (-(k : ℝ)) := by
  obtain ⟨C, -, hC⟩ := HT.Ht_decay_strip w (a := 1 / 4) (b := 2) (by norm_num) (by norm_num) k
  exact ⟨C, hC⟩
theorem Ht_one (w : Weight) : Ht w.h 1 = (w.kap1 : ℂ) := by
  have h := kapF_Hsym w
  unfold kapF at h
  unfold Ht mellin
  simp only [sub_self, cpow_zero, one_smul]
  rw [integral_complex_ofReal, h]
theorem Ht_near (w : Weight) : ∃ C : ℝ, ∀ ε : ℂ, ‖ε‖ ≤ 1 / 2 →
    ‖Ht w.h (1 + ε) - (w.kap1 : ℂ)‖ ≤ C * ‖ε‖ := by
  set U : Set ℂ := {s | 0 < s.re} with hU
  have hUo : IsOpen U := isOpen_lt continuous_const Complex.continuous_re
  have hdiff : DifferentiableOn ℂ (Ht w.h) U :=
    fun s hs => (Ht_differentiableAt w hs).differentiableWithinAt
  have hd' : ContinuousOn (deriv (Ht w.h)) U := (hdiff.deriv hUo).continuousOn
  have hsub : Metric.closedBall (1 : ℂ) (1 / 2) ⊆ U := by
    intro s hs
    rw [Metric.mem_closedBall, dist_eq_norm] at hs
    have h1 := Complex.abs_re_le_norm (s - 1)
    rw [Complex.sub_re, Complex.one_re] at h1
    have h2 := abs_le.mp (h1.trans hs)
    show 0 < s.re
    linarith [h2.1]
  obtain ⟨C, hC⟩ :=
    (isCompact_closedBall (1 : ℂ) (1 / 2)).exists_bound_of_continuousOn (hd'.mono hsub)
  refine ⟨C, fun ε hε => ?_⟩
  have h1 : (1 : ℂ) ∈ Metric.closedBall (1 : ℂ) (1 / 2) :=
    Metric.mem_closedBall_self (by norm_num)
  have h2 : (1 : ℂ) + ε ∈ Metric.closedBall (1 : ℂ) (1 / 2) := by
    rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left]
    exact hε
  have h := Convex.norm_image_sub_le_of_norm_deriv_le (f := Ht w.h)
    (fun s hs => Ht_differentiableAt w (hsub hs)) hC (convex_closedBall _ _) h1 h2
  rw [Ht_one, add_sub_cancel_left] at h
  exact h
theorem tsum_eq_mellin_line (w : Weight) {a : ℕ → ℂ} {c : ℝ} (hc : 0 < c)
    (ha : LSeriesSummable a (c : ℂ)) {Y : ℝ} (hY : 0 < Y) :
    ∑' M : ℕ, a M * ((Hsym w.h ((M : ℝ) / Y) : ℝ) : ℂ)
      = (1 / (2 * π) : ℂ) * ∫ t : ℝ,
          Ht w.h ((c : ℂ) + t * I) * (Y : ℂ) ^ ((c : ℂ) + t * I) * LSeries a ((c : ℂ) + t * I) := by
  set P : ℝ → ℂ := fun t => Ht w.h ((c : ℂ) + t * I) * (Y : ℂ) ^ ((c : ℂ) + t * I) with hP
  have hY0 : (Y : ℂ) ≠ 0 := by exact_mod_cast hY.ne'
  have hYn : ∀ t : ℝ, ‖(Y : ℂ) ^ ((c : ℂ) + t * I)‖ = Y ^ c := fun t => by
    rw [Complex.norm_cpow_eq_rpow_re_of_pos hY]
    simp
  have hYc : Continuous (fun t : ℝ => (Y : ℂ) ^ ((c : ℂ) + t * I)) :=
    Continuous.const_cpow (by fun_prop) (Or.inl hY0)
  have hPint : Integrable P :=
    (HT.integrable_Ht_line w hc).mul_bdd (c := Y ^ c) hYc.aestronglyMeasurable
      (Filter.Eventually.of_forall fun t => (hYn t).le)
  set F : ℕ → ℝ → ℂ := fun n t => LSeries.term a ((c : ℂ) + t * I) n * P t with hF
  have hF0 : F 0 = fun _ => 0 := by
    funext t
    simp [hF]
  have hFeq : ∀ n : ℕ, n ≠ 0 → ∀ t : ℝ, F n t = a n *
      ((((n : ℝ) / Y : ℝ) : ℂ) ^ (-((c : ℂ) + t * I)) • Ht w.h ((c : ℂ) + t * I)) := by
    intro n hn t
    have hn0 : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero hn
    have hx : (0 : ℝ) ≤ (n : ℝ) / Y := (div_pos hn0 hY).le
    have hFt : F n t = a n / (n : ℂ) ^ ((c : ℂ) + t * I)
        * (Ht w.h ((c : ℂ) + t * I) * (Y : ℂ) ^ ((c : ℂ) + t * I)) := by
      simp only [hF, hP, LSeries.term_of_ne_zero hn]
    rw [hFt, smul_eq_mul]
    generalize (c : ℂ) + t * I = s
    have e1 : ((n : ℝ) : ℂ) ^ (-s) = (((n : ℝ) / Y : ℝ) : ℂ) ^ (-s) * (Y : ℂ) ^ (-s) := by
      rw [← Complex.mul_cpow_ofReal_nonneg hx hY.le]
      congr 1
      rw [← Complex.ofReal_mul]
      congr 1
      field_simp
    have hYs : (Y : ℂ) ^ s ≠ 0 := by
      rw [Ne, Complex.cpow_eq_zero_iff]
      exact fun h => hY0 h.1
    have hns : ((n : ℝ) : ℂ) ^ s ≠ 0 := by
      rw [Ne, Complex.cpow_eq_zero_iff]
      intro h
      exact absurd h.1 (by exact_mod_cast hn0.ne')
    rw [Complex.cpow_neg ((n : ℝ) : ℂ), Complex.cpow_neg (Y : ℂ)] at e1
    have e2 : (((n : ℝ) / Y : ℝ) : ℂ) ^ (-s) = (Y : ℂ) ^ s / ((n : ℝ) : ℂ) ^ s := by
      calc (((n : ℝ) / Y : ℝ) : ℂ) ^ (-s)
          = (((n : ℝ) / Y : ℝ) : ℂ) ^ (-s) * ((Y : ℂ) ^ s)⁻¹ * (Y : ℂ) ^ s := by
            rw [mul_assoc, inv_mul_cancel₀ hYs, mul_one]
        _ = (((n : ℝ) : ℂ) ^ s)⁻¹ * (Y : ℂ) ^ s := by rw [← e1]
        _ = (Y : ℂ) ^ s / ((n : ℝ) : ℂ) ^ s := by rw [div_eq_mul_inv, mul_comm]
    rw [e2]
    have hcast : ((n : ℝ) : ℂ) = (n : ℂ) := by simp
    rw [hcast] at hns ⊢
    field_simp
  have hFint : ∀ n : ℕ, Integrable (F n) := by
    intro n
    rcases eq_or_ne n 0 with rfl | hn
    · rw [hF0]
      exact integrable_zero _ _ _
    · have hn0 : (n : ℂ) ≠ 0 := by exact_mod_cast hn
      have hcont : Continuous (fun t : ℝ => LSeries.term a ((c : ℂ) + t * I) n) := by
        have e : (fun t : ℝ => LSeries.term a ((c : ℂ) + t * I) n)
            = fun t : ℝ => a n / (n : ℂ) ^ ((c : ℂ) + t * I) := by
          funext t
          rw [LSeries.term_of_ne_zero hn]
        rw [e]
        refine Continuous.div continuous_const
          (Continuous.const_cpow (by fun_prop) (Or.inl hn0)) (fun t => ?_)
        rw [Ne, Complex.cpow_eq_zero_iff]
        exact fun h => hn0 h.1
      refine hPint.bdd_mul (c := ‖LSeries.term a c n‖) hcont.aestronglyMeasurable
        (Filter.Eventually.of_forall fun t => ?_)
      rw [LSeries.norm_term_eq, LSeries.norm_term_eq]
      simp
  have hnorm : ∀ (n : ℕ) (t : ℝ), ‖F n t‖ = ‖LSeries.term a c n‖ * ‖P t‖ := by
    intro n t
    simp only [hF, norm_mul, LSeries.norm_term_eq]
    simp
  have hsum : Summable fun n : ℕ => ∫ t : ℝ, ‖F n t‖ := by
    have h1 : (fun n : ℕ => ∫ t : ℝ, ‖F n t‖)
        = fun n : ℕ => ‖LSeries.term a c n‖ * ∫ t : ℝ, ‖P t‖ := by
      funext n
      simp only [hnorm]
      rw [integral_const_mul]
    rw [h1]
    exact (ha.norm).mul_right _
  have hHS := integral_tsum_of_summable_integral_norm hFint hsum
  have hR : (∫ t : ℝ, ∑' n : ℕ, F n t)
      = ∫ t : ℝ, Ht w.h ((c : ℂ) + t * I) * (Y : ℂ) ^ ((c : ℂ) + t * I)
          * LSeries a ((c : ℂ) + t * I) := by
    congr 1
    funext t
    simp only [hF]
    rw [tsum_mul_right, hP, LSeries]
    ring
  have hL : ∀ n : ℕ, (∫ t : ℝ, F n t)
      = (2 * π : ℂ) * (a n * ((Hsym w.h ((n : ℝ) / Y) : ℝ) : ℂ)) := by
    intro n
    rcases eq_or_ne n 0 with rfl | hn
    · rw [hF0]
      simp [Hsym_zero w]
    · have hn0 : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero hn
      have hx : (0 : ℝ) < (n : ℝ) / Y := div_pos hn0 hY
      have e : (fun t : ℝ => F n t) = fun t : ℝ => a n *
          ((((n : ℝ) / Y : ℝ) : ℂ) ^ (-((c : ℂ) + t * I)) • Ht w.h ((c : ℂ) + t * I)) :=
        funext (hFeq n hn)
      rw [e, integral_const_mul, HT.mellin_inversion_Hsym w hc hx]
      ring
  have hpi : (2 * π : ℂ) ≠ 0 := by
    exact_mod_cast (by positivity : (2 * π : ℝ) ≠ 0)
  rw [← hR, ← hHS]
  simp_rw [hL]
  rw [tsum_mul_left, ← mul_assoc, one_div_mul_cancel hpi, one_mul]
end BHB.MTP
end
end Src_BHB_MainTP_MellinH
section Src_BHB_MainTP_Dirichlet
open MeasureTheory Complex
open scoped BigOperators ArithmeticFunction ArithmeticFunction.Moebius Nat Real
noncomputable section
namespace BHB.MTP
open BHB.MT
def locp (α ν β : ℂ) (p : ℕ) (s : ℂ) : ℂ :=
  (1 - (p : ℂ) ^ (-s)) * (1 - (p : ℂ) ^ (-s - α)) * (1 - (p : ℂ) ^ (-s - ν - β))
    / (1 - (p : ℂ) ^ (-s - ν))
theorem thp_eq (α ν β : ℂ) (p : ℕ) (s : ℂ) :
    thp α ν β p s = 1 - (p : ℂ) / ((p : ℂ) - 1) * locp α ν β p s := rfl
namespace TD
theorem convolution_apply (f g : ℕ → ℂ) (n : ℕ) :
    LSeries.convolution f g n = ∑ d ∈ n.divisors, f (n / d) * g d := by
  rw [LSeries.convolution_def]
  exact Nat.sum_divisorsAntidiagonal' (fun a b => f a * g b)
end TD
theorem ash_eq_convolution (α ν β : ℂ) :
    (fun M => ash α ν β M)
      = LSeries.convolution (fun _ => (1 : ℂ)) (LSeries.convolution (fun m => (m : ℂ) ^ (-α))
          (LSeries.convolution (fun d => (μ d : ℂ) * (d : ℂ) ^ (-ν))
            (fun e => (e : ℂ) ^ (-ν - β)))) := by
  funext M
  rw [TD.convolution_apply]
  unfold ash
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [one_mul, TD.convolution_apply]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [TD.convolution_apply]
  rfl
namespace TD
theorem term_mul_cpow (f : ℕ → ℂ) (z s : ℂ) (n : ℕ) :
    LSeries.term (fun n => f n * (n : ℂ) ^ (-z)) s n = LSeries.term f (s + z) n := by
  rcases eq_or_ne n 0 with rfl | hn
  · rw [LSeries.term_zero, LSeries.term_zero]
  · rw [LSeries.term_of_ne_zero hn, LSeries.term_of_ne_zero hn,
      Complex.cpow_add _ _ (Nat.cast_ne_zero.mpr hn), Complex.cpow_neg, div_eq_mul_inv,
      div_eq_mul_inv, mul_inv]
    ring
theorem LSeries_mul_cpow (f : ℕ → ℂ) (z s : ℂ) :
    LSeries (fun n => f n * (n : ℂ) ^ (-z)) s = LSeries f (s + z) :=
  tsum_congr (term_mul_cpow f z s)
theorem LSeriesSummable_mul_cpow {f : ℕ → ℂ} {z s : ℂ} (h : LSeriesSummable f (s + z)) :
    LSeriesSummable (fun n => f n * (n : ℂ) ^ (-z)) s :=
  Summable.congr h (fun n => (term_mul_cpow f z s n).symm)
theorem LSeriesSummable_mul_real {f : ℕ → ℂ} {s : ℂ} (h : LSeriesSummable f s) {r : ℕ → ℝ}
    (hr : ∀ n, |r n| ≤ 1) : LSeriesSummable (fun n => f n * ((r n : ℝ) : ℂ)) s := by
  have hterm : ∀ n, LSeries.term (fun n => f n * ((r n : ℝ) : ℂ)) s n
      = LSeries.term f s n * ((r n : ℝ) : ℂ) := by
    intro n
    rcases eq_or_ne n 0 with rfl | hn
    · rw [LSeries.term_zero, LSeries.term_zero, zero_mul]
    · rw [LSeries.term_of_ne_zero hn, LSeries.term_of_ne_zero hn]
      ring
  refine Summable.of_norm_bounded h.norm fun n => ?_
  rw [hterm n, norm_mul, Complex.norm_real, Real.norm_eq_abs]
  exact mul_le_of_le_one_right (norm_nonneg _) (hr n)
abbrev X (e : ℕ) : ℕ → ℂ := fun n => (1 : DirichletCharacter ℂ e) (n : ZMod e)
theorem X_apply (e n : ℕ) : X e n = if Nat.Coprime n e then 1 else 0 := by
  by_cases h : Nat.Coprime n e
  · rw [if_pos h]
    exact MulChar.one_apply ((ZMod.isUnit_iff_coprime n e).mpr h)
  · rw [if_neg h]
    exact MulChar.map_nonunit _ (fun hu => h ((ZMod.isUnit_iff_coprime n e).mp hu))
theorem summable_X (e : ℕ) {u : ℂ} (hu : 1 < u.re) : LSeriesSummable (X e) u :=
  DirichletCharacter.LSeriesSummable_of_one_lt_re 1 hu
theorem summable_X_mu (e : ℕ) {u : ℂ} (hu : 1 < u.re) :
    LSeriesSummable (fun n => X e n * (μ n : ℂ)) u :=
  DirichletCharacter.LSeriesSummable_mul 1 (ArithmeticFunction.LSeriesSummable_moebius_iff.mpr hu)
theorem LSeries_X {e : ℕ} (he : 1 ≤ e) {u : ℂ} (hu : 1 < u.re) :
    LSeries (X e) u = (∏ p ∈ e.primeFactors, (1 - (p : ℂ) ^ (-u))) * riemannZeta u := by
  have : NeZero e := ⟨by omega⟩
  have hu1 : u ≠ 1 := by
    intro h
    rw [h, Complex.one_re] at hu
    exact lt_irrefl _ hu
  rw [← DirichletCharacter.LFunctionTrivChar_eq_mul_riemannZeta hu1]
  exact (DirichletCharacter.LFunction_eq_LSeries 1 hu).symm
theorem LSeries_X_mu (e : ℕ) {u : ℂ} (hu : 1 < u.re) :
    LSeries (fun n => X e n * (μ n : ℂ)) u = (LSeries (X e) u)⁻¹ :=
  eq_inv_of_mul_eq_one_right (DirichletCharacter.LSeries.mul_mu_eq_one 1 hu)
theorem coprime_ash_eq (e : ℕ) (α ν β : ℂ) :
    (fun M => if Nat.Coprime M e then ash α ν β M else 0)
      = LSeries.convolution (X e) (LSeries.convolution (fun n => X e n * (n : ℂ) ^ (-α))
          (LSeries.convolution (fun n => X e n * (μ n : ℂ) * (n : ℂ) ^ (-ν))
            (fun n => X e n * (n : ℂ) ^ (-(ν + β))))) := by
  have h3 := DirichletCharacter.mul_convolution_distrib (1 : DirichletCharacter ℂ e)
    (fun d : ℕ => (μ d : ℂ) * (d : ℂ) ^ (-ν)) (fun n : ℕ => (n : ℂ) ^ (-ν - β))
  have h2 := DirichletCharacter.mul_convolution_distrib (1 : DirichletCharacter ℂ e)
    (fun m : ℕ => (m : ℂ) ^ (-α))
    (LSeries.convolution (fun d : ℕ => (μ d : ℂ) * (d : ℂ) ^ (-ν))
      (fun n : ℕ => (n : ℂ) ^ (-ν - β)))
  have h1 := DirichletCharacter.mul_convolution_distrib (1 : DirichletCharacter ℂ e)
    (fun _ : ℕ => (1 : ℂ))
    (LSeries.convolution (fun m : ℕ => (m : ℂ) ^ (-α))
      (LSeries.convolution (fun d : ℕ => (μ d : ℂ) * (d : ℂ) ^ (-ν))
        (fun n : ℕ => (n : ℂ) ^ (-ν - β))))
  have h0 : (fun M => if Nat.Coprime M e then ash α ν β M else 0)
      = X e * LSeries.convolution (fun _ : ℕ => (1 : ℂ))
          (LSeries.convolution (fun m : ℕ => (m : ℂ) ^ (-α))
            (LSeries.convolution (fun d : ℕ => (μ d : ℂ) * (d : ℂ) ^ (-ν))
              (fun n : ℕ => (n : ℂ) ^ (-ν - β)))) := by
    rw [← ash_eq_convolution]
    funext M
    rw [Pi.mul_apply, X_apply]
    by_cases h : Nat.Coprime M e
    · rw [if_pos h, if_pos h, one_mul]
    · rw [if_neg h, if_neg h, zero_mul]
  rw [h0, ← h1, ← h2, ← h3]
  refine LSeries.convolution_congr (fun {n} _ => ?_) (fun {n} _ => congrFun
    (LSeries.convolution_congr (fun {n} _ => ?_) (fun {n} _ => congrFun
      (LSeries.convolution_congr (fun {n} _ => ?_) (fun {n} _ => ?_)) n)) n)
  · rw [Pi.mul_apply, mul_one]
  · rw [Pi.mul_apply]
  · rw [Pi.mul_apply, mul_assoc]
  · rw [Pi.mul_apply, neg_add']
theorem re_bounds {α ν β : ℂ} (hα : ‖α‖ ≤ 1 / 16) (hν : ‖ν‖ ≤ 1 / 16) (hβ : ‖β‖ ≤ 1 / 16)
    {s : ℂ} (hs : 3 / 2 ≤ s.re) :
    1 < s.re ∧ 1 < (s + α).re ∧ 1 < (s + ν).re ∧ 1 < (s + (ν + β)).re := by
  have h1 := abs_le.mp ((Complex.abs_re_le_norm α).trans hα)
  have h2 := abs_le.mp ((Complex.abs_re_le_norm ν).trans hν)
  have h3 := abs_le.mp ((Complex.abs_re_le_norm β).trans hβ)
  simp only [Complex.add_re]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith [h1.1, h2.1, h3.1]
theorem summable_coprime_ash (e : ℕ) {α ν β : ℂ} (hα : ‖α‖ ≤ 1 / 16) (hν : ‖ν‖ ≤ 1 / 16)
    (hβ : ‖β‖ ≤ 1 / 16) {s : ℂ} (hs : 3 / 2 ≤ s.re) :
    LSeriesSummable (fun M => if Nat.Coprime M e then ash α ν β M else 0) s := by
  obtain ⟨h1, h2, h3, h4⟩ := re_bounds hα hν hβ hs
  rw [coprime_ash_eq]
  exact (summable_X e h1).convolution ((LSeriesSummable_mul_cpow (summable_X e h2)).convolution
    ((LSeriesSummable_mul_cpow (summable_X_mu e h3)).convolution
      (LSeriesSummable_mul_cpow (summable_X e h4))))
def locF (α ν β s : ℂ) : ArithmeticFunction ℂ :=
  ⟨fun e => (e : ℂ) / (φ e : ℂ) * ∏ p ∈ e.primeFactors, locp α ν β p s, by simp⟩
theorem locF_apply (α ν β s : ℂ) (e : ℕ) :
    locF α ν β s e = (e : ℂ) / (φ e : ℂ) * ∏ p ∈ e.primeFactors, locp α ν β p s := rfl
theorem isMultiplicative_locF (α ν β s : ℂ) : (locF α ν β s).IsMultiplicative := by
  refine ⟨by simp [locF_apply], ?_⟩
  intro m n h
  simp only [locF_apply, Nat.totient_mul h, Nat.cast_mul, h.primeFactors_mul,
    Finset.prod_union h.disjoint_primeFactors]
  rw [mul_div_mul_comm]
  ring
end TD
theorem LSeriesSummable_ash {α ν β : ℂ} (hα : ‖α‖ ≤ 1 / 16) (hν : ‖ν‖ ≤ 1 / 16)
    (hβ : ‖β‖ ≤ 1 / 16) {s : ℂ} (hs : 3 / 2 ≤ s.re) :
    LSeriesSummable (fun M => ash α ν β M) s := by
  have h := TD.summable_coprime_ash 1 hα hν hβ hs
  simpa only [Nat.coprime_one_right_eq_true, if_true] using h
theorem LSeriesSummable_ash_rmean (q : ℕ) {α ν β : ℂ} (hα : ‖α‖ ≤ 1 / 16) (hν : ‖ν‖ ≤ 1 / 16)
    (hβ : ‖β‖ ≤ 1 / 16) {s : ℂ} (hs : 3 / 2 ≤ s.re) :
    LSeriesSummable (fun M => ash α ν β M * ((rmean q M : ℝ) : ℂ)) s :=
  TD.LSeriesSummable_mul_real (LSeriesSummable_ash hα hν hβ hs) (fun M => abs_rmean_le q M)
theorem LSeries_ash_coprime {e : ℕ} (he : 1 ≤ e) {α ν β : ℂ} (hα : ‖α‖ ≤ 1 / 16)
    (hν : ‖ν‖ ≤ 1 / 16) (hβ : ‖β‖ ≤ 1 / 16) {s : ℂ} (hs : 3 / 2 ≤ s.re) :
    LSeries (fun M => if Nat.Coprime M e then ash α ν β M else 0) s
      = Zsh α ν β s * ∏ p ∈ e.primeFactors, locp α ν β p s := by
  obtain ⟨h1, h2, h3, h4⟩ := TD.re_bounds hα hν hβ hs
  have s4 := TD.LSeriesSummable_mul_cpow (TD.summable_X e h4)
  have s3 := TD.LSeriesSummable_mul_cpow (TD.summable_X_mu e h3)
  have s2 := TD.LSeriesSummable_mul_cpow (TD.summable_X e h2)
  rw [TD.coprime_ash_eq, LSeries_convolution' (TD.summable_X e h1) (s2.convolution (s3.convolution s4)),
    LSeries_convolution' s2 (s3.convolution s4), LSeries_convolution' s3 s4,
    TD.LSeries_mul_cpow, TD.LSeries_mul_cpow, TD.LSeries_mul_cpow, TD.LSeries_X_mu e h3,
    TD.LSeries_X he h1, TD.LSeries_X he h2, TD.LSeries_X he h3, TD.LSeries_X he h4]
  unfold Zsh locp
  rw [Finset.prod_div_distrib, Finset.prod_mul_distrib, Finset.prod_mul_distrib]
  simp only [← add_assoc, neg_add']
  ring
theorem sum_divisors_locp {q : ℕ} (hq : Squarefree q) (α ν β s : ℂ) :
    ∑ e ∈ q.divisors, ((μ e : ℝ) * ((e : ℝ) / φ e) : ℝ) * ∏ p ∈ e.primeFactors, locp α ν β p s
      = Thq α ν β q s := by
  have h := ArithmeticFunction.IsMultiplicative.prodPrimeFactors_one_sub_of_squarefree
    (TD.locF α ν β s) (TD.isMultiplicative_locF α ν β s) hq
  unfold Thq
  have hL : ∏ p ∈ q.primeFactors, thp α ν β p s
      = ∏ p ∈ q.primeFactors, (1 - TD.locF α ν β s p) := by
    refine Finset.prod_congr rfl fun p hp => ?_
    have hp' : p.Prime := Nat.prime_of_mem_primeFactors hp
    rw [thp_eq, TD.locF_apply, Nat.totient_prime hp', hp'.primeFactors, Finset.prod_singleton,
      Nat.cast_sub hp'.one_le, Nat.cast_one]
  rw [hL, h]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [TD.locF_apply]
  push_cast
  ring
theorem LSeries_ash_rmean {q : ℕ} (hq : Squarefree q) {α ν β : ℂ} (hα : ‖α‖ ≤ 1 / 16)
    (hν : ‖ν‖ ≤ 1 / 16) (hβ : ‖β‖ ≤ 1 / 16) {s : ℂ} (hs : 3 / 2 ≤ s.re) :
    LSeries (fun M => ash α ν β M * ((rmean q M : ℝ) : ℂ)) s = Zsh α ν β s * Thq α ν β q s := by
  have hterm : ∀ M : ℕ, LSeries.term (fun M => ash α ν β M * ((rmean q M : ℝ) : ℂ)) s M
      = ∑ e ∈ q.divisors, (((μ e : ℝ) * ((e : ℝ) / φ e) : ℝ) : ℂ)
          * LSeries.term (fun M => if Nat.Coprime M e then ash α ν β M else 0) s M := by
    intro M
    rcases eq_or_ne M 0 with rfl | hM
    · simp only [LSeries.term_zero, mul_zero, Finset.sum_const_zero]
    · rw [LSeries.term_of_ne_zero hM, rmean_eq_sum_divisors hq M, Complex.ofReal_sum,
        Finset.mul_sum, Finset.sum_div]
      refine Finset.sum_congr rfl fun e _ => ?_
      rw [LSeries.term_of_ne_zero hM]
      by_cases h : Nat.Coprime M e
      · rw [if_pos h, if_pos h]
        ring
      · rw [if_neg h, if_neg h, Complex.ofReal_zero, mul_zero, zero_div, mul_zero]
  have hsum : ∀ e ∈ q.divisors, Summable (fun M : ℕ => (((μ e : ℝ) * ((e : ℝ) / φ e) : ℝ) : ℂ)
      * LSeries.term (fun M => if Nat.Coprime M e then ash α ν β M else 0) s M) :=
    fun e _ => (TD.summable_coprime_ash e hα hν hβ hs).mul_left _
  rw [LSeries, tsum_congr hterm, Summable.tsum_finsetSum hsum, ← sum_divisors_locp hq,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun e he => ?_
  have he1 : 1 ≤ e := Nat.pos_of_mem_divisors he
  have hL := LSeries_ash_coprime he1 hα hν hβ hs
  rw [LSeries] at hL
  rw [tsum_mul_left, hL]
  ring
end BHB.MTP
end
end Src_BHB_MainTP_Dirichlet
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
