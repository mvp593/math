/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import Submission.PublicKnausgard.Part29
section Src_BHB_MainT2_LinearAux2
open MeasureTheory Complex Filter
open scoped BigOperators Real
noncomputable section
namespace BHB.M2.LI
open BHB.Red
theorem log_two_le_log {T : ℝ} (hT : 3 ≤ T) : Real.log 2 ≤ Real.log T :=
  Real.log_le_log (by norm_num) (by linarith)
theorem log_two_Xtr_le {T : ℝ} (hT : 3 ≤ T) : Real.log (2 * Xtr T) ≤ 3 * Real.log T := by
  have hT0 : 0 < T := by linarith
  rw [Real.log_mul (by norm_num) (Xtr_pos hT0).ne', log_Xtr hT0]
  have h1 := log_two_le_log hT
  have h2 := one_le_log hT
  linarith
theorem dco_le_three_log {T : ℝ} (hT : 3 ≤ T) {m : ℕ} (hm : m ∈ Mrange (Xtr T)) :
    dco (Xtr T) m ≤ 3 * Real.log T :=
  (dco_le_log_two_mul (Xtr_pos (by linarith)).le hm).trans (log_two_Xtr_le hT)
theorem Am_pos {k₁ k₂ m : ℕ} (h1 : 1 ≤ k₁) (h2 : 1 ≤ k₂) (hm : 1 ≤ m) : 0 < Am k₁ k₂ m := by
  have a1 : (0 : ℝ) < k₁ := by exact_mod_cast h1
  have a2 : (0 : ℝ) < k₂ := by exact_mod_cast h2
  have a3 : (0 : ℝ) < m := by exact_mod_cast hm
  unfold Am
  positivity
theorem k2_mul_Am {k₁ k₂ m : ℕ} (h2 : 1 ≤ k₂) : (k₂ : ℝ) * Am k₁ k₂ m = (m : ℝ) * k₁ := by
  have a2 : (0 : ℝ) < k₂ := by exact_mod_cast h2
  unfold Am
  field_simp
theorem Am_mem {T : ℝ} (hT : 3 ≤ T) {k₁ k₂ m : ℕ} (h1 : 1 ≤ k₁) (h1T : (k₁ : ℝ) ≤ T)
    (h2 : 1 ≤ k₂) (h2T : (k₂ : ℝ) ≤ T) (hm : m ∈ Mrange (Xtr T)) :
    0 < Am k₁ k₂ m ∧ |Real.log (Am k₁ k₂ m)| ≤ 4 * Real.log T ∧
    Real.log (1 + Am k₁ k₂ m) ≤ 4 * Real.log T := by
  have hT0 : 0 < T := by linarith
  have hm1 : 1 ≤ m := (Finset.mem_Icc.mp hm).1
  have hX := Xtr_pos hT0
  have hmX : (m : ℝ) ≤ 2 * Xtr T := mem_Mrange_le hX.le hm
  have a1 : (1 : ℝ) ≤ k₁ := by exact_mod_cast h1
  have a2 : (1 : ℝ) ≤ k₂ := by exact_mod_cast h2
  have a3 : (1 : ℝ) ≤ m := by exact_mod_cast hm1
  have hA := Am_pos (k₁ := k₁) (k₂ := k₂) h1 h2 hm1
  have hL := one_le_log hT
  have hX1 := one_le_Xtr (show 1 ≤ T by linarith)
  have hmk : 1 ≤ (m : ℝ) * k₁ := by nlinarith
  have hmk' : (m : ℝ) * k₁ ≤ 2 * Xtr T * T :=
    mul_le_mul hmX h1T (by linarith) (by positivity)
  have hlow : 1 / T ≤ Am k₁ k₂ m := by
    unfold Am
    rw [div_le_div_iff₀ hT0 (by linarith)]
    nlinarith
  have hupp : Am k₁ k₂ m ≤ 2 * Xtr T * T := by
    unfold Am
    rw [div_le_iff₀ (by linarith)]
    have : 0 ≤ 2 * Xtr T * T := by positivity
    nlinarith
  have hl2 : Real.log (2 * Xtr T * T) = Real.log 2 + 5 / 2 * Real.log T := by
    rw [Real.log_mul (by positivity) hT0.ne', Real.log_mul (by norm_num) hX.ne', log_Xtr hT0]
    ring
  have h2L := log_two_le_log hT
  refine ⟨hA, ?_, ?_⟩
  · rw [abs_le]
    constructor
    · have h3 := Real.log_le_log (by positivity) hlow
      rw [one_div, Real.log_inv] at h3
      linarith
    · have h3 := Real.log_le_log hA hupp
      rw [hl2] at h3
      linarith
  · have hXT : 1 ≤ Xtr T * T := by nlinarith
    have h3 : 1 + Am k₁ k₂ m ≤ 3 * (Xtr T * T) := by nlinarith
    have h4 := Real.log_le_log (by linarith) h3
    rw [Real.log_mul (by norm_num) (by positivity), Real.log_mul hX.ne' hT0.ne', log_Xtr hT0]
      at h4
    have h5 : Real.log 3 ≤ Real.log T := Real.log_le_log (by norm_num) hT
    linarith
theorem sum_Mrange_le {T : ℝ} (hT : 4 ≤ T) :
    ∑ m ∈ Mrange (Xtr T), 1 / (m : ℝ) ≤ 3 * Real.log T ∧
    ((Mrange (Xtr T)).card : ℝ) ≤ 2 * Xtr T ∧
    ∑ m ∈ Mrange (Xtr T), 1 / Real.sqrt m ≤ 3 * Real.sqrt (Xtr T) := by
  have hT0 : 0 < T := by linarith
  have hX := Xtr_pos hT0
  have hX1 := one_le_Xtr (show 1 ≤ T by linarith)
  have hfl : (⌊2 * Xtr T⌋₊ : ℝ) ≤ 2 * Xtr T := Nat.floor_le (by positivity)
  refine ⟨?_, ?_, ?_⟩
  · have h1 := harmonic_le_one_add_log ⌊2 * Xtr T⌋₊
    rw [harmonic_eq_sum_Icc] at h1
    push_cast at h1
    have e : ∑ m ∈ Mrange (Xtr T), 1 / (m : ℝ)
        = ∑ m ∈ Finset.Icc 1 ⌊2 * Xtr T⌋₊, ((m : ℝ))⁻¹ := by
      unfold Mrange
      simp only [one_div]
    rw [e]
    refine h1.trans ?_
    have hN : 1 ≤ ⌊2 * Xtr T⌋₊ := Nat.le_floor (by norm_num; linarith)
    have h2 : Real.log (⌊2 * Xtr T⌋₊ : ℝ) ≤ Real.log (2 * Xtr T) :=
      Real.log_le_log (by exact_mod_cast hN) hfl
    rw [Real.log_mul (by norm_num) hX.ne', log_Xtr hT0] at h2
    have h3 : Real.log 4 ≤ Real.log T := Real.log_le_log (by norm_num) hT
    have h4 : Real.log 4 = 2 * Real.log 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
      norm_num
    have h5 := Real.log_two_gt_d9
    linarith
  · unfold Mrange
    rw [Nat.card_Icc]
    simpa using hfl
  · have h1 := sum_Icc_inv_sqrt_le ⌊2 * Xtr T⌋₊
    unfold Mrange
    refine h1.trans ?_
    have h2 : Real.sqrt (⌊2 * Xtr T⌋₊ : ℝ) ≤ Real.sqrt (2 * Xtr T) := Real.sqrt_le_sqrt hfl
    have h3 : Real.sqrt (2 * Xtr T) = Real.sqrt 2 * Real.sqrt (Xtr T) :=
      Real.sqrt_mul (by norm_num) _
    have h4 : Real.sqrt 2 ≤ 3 / 2 := by
      rw [show (3 / 2 : ℝ) = Real.sqrt ((3 / 2) ^ 2) by rw [Real.sqrt_sq (by norm_num)]]
      exact Real.sqrt_le_sqrt (by norm_num)
    have h5 := Real.sqrt_nonneg (Xtr T)
    nlinarith
theorem T1_eq {w : Weight} {T : ℝ} {k₁ k₂ m n : ℕ} (h1 : 1 ≤ k₁) (h2 : 1 ≤ k₂) (hm : 1 ≤ m)
    (hn : 1 ≤ n) :
    T1 w T k₁ k₂ m n
      = ((dco (Xtr T) m / ((k₂ : ℝ) * Am k₁ k₂ m)
          * (Real.log n * vcut ((n : ℝ) / Xtr T) / Real.sqrt ((n : ℝ) / Am k₁ k₂ m)) : ℝ) : ℂ)
        * G0 w T (-Real.log ((n : ℝ) / Am k₁ k₂ m)) := by
  have a1 : (0 : ℝ) < k₁ := by exact_mod_cast h1
  have a2 : (0 : ℝ) < k₂ := by exact_mod_cast h2
  have a3 : (0 : ℝ) < m := by exact_mod_cast hm
  have a4 : (0 : ℝ) < n := by exact_mod_cast hn
  have hA := Am_pos (k₁ := k₁) (k₂ := k₂) h1 h2 hm
  have hkA := k2_mul_Am (k₁ := k₁) (m := m) h2
  have hlog : Real.log (((m : ℝ) * k₁) / ((n : ℝ) * k₂))
      = -Real.log ((n : ℝ) / Am k₁ k₂ m) := by
    rw [← Real.log_inv]
    congr 1
    unfold Am
    field_simp
  have hsqrt : Real.sqrt (((m : ℝ) * k₁) * ((n : ℝ) * k₂))
      = (k₂ : ℝ) * Am k₁ k₂ m * Real.sqrt ((n : ℝ) / Am k₁ k₂ m) := by
    have e : ((m : ℝ) * k₁) * ((n : ℝ) * k₂)
        = ((k₂ : ℝ) * Am k₁ k₂ m) ^ 2 * ((n : ℝ) / Am k₁ k₂ m) := by
      rw [hkA]
      unfold Am
      field_simp
    rw [e, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)]
  have hc : dco (Xtr T) m * dco (Xtr T) n
        / ((k₂ : ℝ) * Am k₁ k₂ m * Real.sqrt ((n : ℝ) / Am k₁ k₂ m))
      = dco (Xtr T) m / ((k₂ : ℝ) * Am k₁ k₂ m)
        * (Real.log n * vcut ((n : ℝ) / Xtr T) / Real.sqrt ((n : ℝ) / Am k₁ k₂ m)) := by
    have hd : dco (Xtr T) n = Real.log n * vcut ((n : ℝ) / Xtr T) := rfl
    rw [hd, div_mul_div_comm]
  unfold T1
  rw [hlog, hsqrt, hc]
theorem phi_lipschitz : ∃ C T₀ : ℝ, ∀ T : ℝ, T₀ ≤ T → ∀ A : ℝ, 0 < A →
    |Real.log A| ≤ 4 * Real.log T → ∀ n : ℕ, |(n : ℝ) - A| ≤ A / 2 →
      |Real.log n * vcut ((n : ℝ) / Xtr T) / Real.sqrt ((n : ℝ) / A)
          - Real.log A * vcut (A / Xtr T)| ≤ C * Real.log T * (|(n : ℝ) - A| / A) := by
  obtain ⟨Cw, hCw0, hCw⟩ := wcut_lipschitz
  refine ⟨12 + 16 * Cw, 3, fun T hT A hA hlA n hn => ?_⟩
  have hT0 : 0 < T := by linarith
  have hL : 1 ≤ Real.log T := one_le_log hT
  have hL0 : 0 ≤ Real.log T := by linarith
  have hX : 0 < Xtr T := Xtr_pos hT0
  set ε : ℝ := ((n : ℝ) - A) / A with hε
  have hεabs : |ε| = |(n : ℝ) - A| / A := by rw [hε, abs_div, abs_of_pos hA]
  have hε2 : |ε| ≤ 1 / 2 := by
    rw [hεabs, div_le_iff₀ hA]
    linarith
  have hnA : (n : ℝ) / A = 1 + ε := by
    rw [hε]
    field_simp
    ring
  have hn0 : (0 : ℝ) < n := by
    have := (abs_le.mp hn).1
    linarith
  have hlogn : Real.log n = Real.log A + Real.log (1 + ε) := by
    rw [← hnA, Real.log_div hn0.ne' hA.ne']
    ring
  have hl1 : |Real.log (1 + ε)| ≤ 2 * |ε| := abs_log_one_add_le hε2
  obtain ⟨hs1, hs2, hs0⟩ := inv_sqrt_one_add hε2
  have hv : |vcut ((n : ℝ) / Xtr T) - vcut (A / Xtr T)| ≤ Cw * (2 * |ε|) := by
    unfold vcut
    refine (hCw _ _).trans ?_
    have e : Real.log ((n : ℝ) / Xtr T) - Real.log (A / Xtr T) = Real.log (1 + ε) := by
      rw [Real.log_div hn0.ne' hX.ne', Real.log_div hA.ne' hX.ne', hlogn]
      ring
    rw [e]
    exact mul_le_mul_of_nonneg_left hl1 hCw0
  have hv1a : |vcut ((n : ℝ) / Xtr T)| ≤ 1 := by
    rw [abs_of_nonneg (vcut_nonneg _)]
    exact vcut_le_one _
  have hv0a : |vcut (A / Xtr T)| ≤ 1 := by
    rw [abs_of_nonneg (vcut_nonneg _)]
    exact vcut_le_one _
  rw [← hεabs, hnA, hlogn]
  have e : (Real.log A + Real.log (1 + ε)) * vcut ((n : ℝ) / Xtr T) / Real.sqrt (1 + ε)
        - Real.log A * vcut (A / Xtr T)
      = Real.log (1 + ε) * vcut ((n : ℝ) / Xtr T) * (1 / Real.sqrt (1 + ε))
        + Real.log A * (vcut ((n : ℝ) / Xtr T) - vcut (A / Xtr T)) * (1 / Real.sqrt (1 + ε))
        + Real.log A * vcut (A / Xtr T) * (1 / Real.sqrt (1 + ε) - 1) := by
    ring
  rw [e]
  have hε0 : 0 ≤ |ε| := abs_nonneg ε
  have b1 : |Real.log (1 + ε) * vcut ((n : ℝ) / Xtr T) * (1 / Real.sqrt (1 + ε))|
      ≤ 2 * |ε| * 1 * 2 := by
    rw [abs_mul, abs_mul, abs_of_nonneg hs0]
    exact mul_le_mul (mul_le_mul hl1 hv1a (abs_nonneg _) (by positivity)) hs2 hs0
      (by positivity)
  have b2 : |Real.log A * (vcut ((n : ℝ) / Xtr T) - vcut (A / Xtr T))
      * (1 / Real.sqrt (1 + ε))| ≤ 4 * Real.log T * (Cw * (2 * |ε|)) * 2 := by
    rw [abs_mul, abs_mul, abs_of_nonneg hs0]
    exact mul_le_mul (mul_le_mul hlA hv (abs_nonneg _) (by positivity)) hs2 hs0
      (by positivity)
  have b3 : |Real.log A * vcut (A / Xtr T) * (1 / Real.sqrt (1 + ε) - 1)|
      ≤ 4 * Real.log T * 1 * (2 * |ε|) := by
    rw [abs_mul, abs_mul]
    exact mul_le_mul (mul_le_mul hlA hv0a (abs_nonneg _) (by positivity)) hs1 (abs_nonneg _)
      (by positivity)
  have b0 := abs_add_three
    (Real.log (1 + ε) * vcut ((n : ℝ) / Xtr T) * (1 / Real.sqrt (1 + ε)))
    (Real.log A * (vcut ((n : ℝ) / Xtr T) - vcut (A / Xtr T)) * (1 / Real.sqrt (1 + ε)))
    (Real.log A * vcut (A / Xtr T) * (1 / Real.sqrt (1 + ε) - 1))
  have h4 : |ε| ≤ Real.log T * |ε| := by nlinarith
  have h5 : 0 ≤ Cw * (Real.log T * |ε|) := by positivity
  nlinarith
theorem G0_log_sub_le (w : Weight) : ∃ C T₀ : ℝ, ∀ T : ℝ, T₀ ≤ T → ∀ ε : ℝ, |ε| ≤ 1 / 2 →
    ‖G0 w T (-Real.log (1 + ε)) - G0 w T (-ε)‖
        ≤ C * Real.log T * T ^ 2 * ε ^ 2 / (1 + 2 / 3 * T * |ε|) ^ 3 ∧
    ‖G0 w T (-Real.log (1 + ε))‖ ≤ C * Real.log T * T / (1 + 2 / 3 * T * |ε|) ^ 2 := by
  obtain ⟨C₁, T₁, h₁⟩ := norm_G0_le w
  obtain ⟨C₂, T₂, h₂⟩ := norm_dG0_le w
  refine ⟨|C₁| + 2 * |C₂|, max (max T₁ T₂) 3, fun T hT ε hε => ?_⟩
  have hT1 : T₁ ≤ T := (le_max_left _ _).trans ((le_max_left _ _).trans hT)
  have hT2 : T₂ ≤ T := (le_max_right _ _).trans ((le_max_left _ _).trans hT)
  have hT3 : 3 ≤ T := (le_max_right _ _).trans hT
  have hT0 : 0 < T := by linarith
  have hL : 1 ≤ Real.log T := one_le_log hT3
  have hL0 : 0 ≤ Real.log T := by linarith
  have hεb := abs_le.mp hε
  have hε0 : 0 ≤ |ε| := abs_nonneg ε
  have hden : 0 < 1 + 2 / 3 * T * |ε| := by positivity
  have hfar : ∀ lam : ℝ, 2 / 3 * |ε| ≤ |lam| → 1 + 2 / 3 * T * |ε| ≤ 1 + T * |lam| := by
    intro lam h
    have := mul_le_mul_of_nonneg_left h hT0.le
    linarith
  have hG : ∀ lam : ℝ, 2 / 3 * |ε| ≤ |lam| →
      ‖G0 w T lam‖ ≤ |C₁| * Real.log T * T / (1 + 2 / 3 * T * |ε|) ^ 2 := by
    intro lam h
    refine (h₁ T hT1 lam).trans ?_
    have hnum : C₁ * Real.log T * T ≤ |C₁| * Real.log T * T :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_abs_self C₁) hL0) hT0.le
    have hnum0 : 0 ≤ |C₁| * Real.log T * T := by positivity
    calc C₁ * Real.log T * T / (1 + T * |lam|) ^ 2
        ≤ |C₁| * Real.log T * T / (1 + T * |lam|) ^ 2 :=
          div_le_div_of_nonneg_right hnum (by positivity)
      _ ≤ |C₁| * Real.log T * T / (1 + 2 / 3 * T * |ε|) ^ 2 :=
          div_le_div_of_nonneg_left hnum0 (by positivity)
            (pow_le_pow_left₀ hden.le (hfar lam h) 2)
  have hdG : ∀ lam : ℝ, 2 / 3 * |ε| ≤ |lam| →
      ‖dG0 w T lam‖ ≤ |C₂| * Real.log T * T ^ 2 / (1 + 2 / 3 * T * |ε|) ^ 3 := by
    intro lam h
    refine (h₂ T hT2 lam).trans ?_
    have hnum : C₂ * Real.log T * T ^ 2 ≤ |C₂| * Real.log T * T ^ 2 :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_abs_self C₂) hL0)
        (by positivity)
    have hnum0 : 0 ≤ |C₂| * Real.log T * T ^ 2 := by positivity
    calc C₂ * Real.log T * T ^ 2 / (1 + T * |lam|) ^ 3
        ≤ |C₂| * Real.log T * T ^ 2 / (1 + T * |lam|) ^ 3 :=
          div_le_div_of_nonneg_right hnum (by positivity)
      _ ≤ |C₂| * Real.log T * T ^ 2 / (1 + 2 / 3 * T * |ε|) ^ 3 :=
          div_le_div_of_nonneg_left hnum0 (by positivity)
            (pow_le_pow_left₀ hden.le (hfar lam h) 3)
  obtain ⟨hlb, hub⟩ := log_one_add_bounds hε
  obtain ⟨hs0, hs2⟩ := sub_log_one_add hε
  have hlogfar : 2 / 3 * |ε| ≤ |-Real.log (1 + ε)| := by
    rw [abs_neg]
    rcases le_total 0 ε with h0 | h0
    · rw [abs_of_nonneg h0]
      exact (two_thirds_le_log_one_add h0 hεb.2).trans (le_abs_self _)
    · rw [abs_of_nonpos h0]
      have h1 : Real.log (1 + ε) ≤ 0 := by linarith
      rw [abs_of_nonpos h1]
      linarith
  constructor
  · have hmvt : ‖G0 w T (-Real.log (1 + ε)) - G0 w T (-ε)‖
        ≤ |C₂| * Real.log T * T ^ 2 / (1 + 2 / 3 * T * |ε|) ^ 3
          * ‖-Real.log (1 + ε) - (-ε)‖ := by
      rcases le_total 0 ε with h0 | h0
      · have hs : Convex ℝ (Set.Iic (-(2 / 3 * ε))) := convex_Iic _
        refine hs.norm_image_sub_le_of_norm_hasDerivWithin_le (f := G0 w T) (f' := dG0 w T)
          (fun x _ => (hasDerivAt_G0 w hT0 x).hasDerivWithinAt) (fun x hx => hdG x ?_) ?_ ?_
        · have hx' : x ≤ -(2 / 3 * ε) := hx
          rw [abs_of_nonneg h0, abs_of_nonpos (by linarith)]
          linarith
        · show -ε ≤ -(2 / 3 * ε)
          linarith
        · show -Real.log (1 + ε) ≤ -(2 / 3 * ε)
          have := two_thirds_le_log_one_add h0 hεb.2
          linarith
      · have hs : Convex ℝ (Set.Ici (2 / 3 * (-ε))) := convex_Ici _
        refine hs.norm_image_sub_le_of_norm_hasDerivWithin_le (f := G0 w T) (f' := dG0 w T)
          (fun x _ => (hasDerivAt_G0 w hT0 x).hasDerivWithinAt) (fun x hx => hdG x ?_) ?_ ?_
        · have hx' : 2 / 3 * (-ε) ≤ x := hx
          rw [abs_of_nonpos h0, abs_of_nonneg (by linarith)]
          linarith
        · show 2 / 3 * (-ε) ≤ -ε
          linarith
        · show 2 / 3 * (-ε) ≤ -Real.log (1 + ε)
          linarith
    refine hmvt.trans ?_
    have hnorm : ‖-Real.log (1 + ε) - (-ε)‖ ≤ 2 * ε ^ 2 := by
      rw [Real.norm_eq_abs, show -Real.log (1 + ε) - (-ε) = ε - Real.log (1 + ε) by ring,
        abs_of_nonneg hs0]
      exact hs2
    have hD3 : 0 < (1 + 2 / 3 * T * |ε|) ^ 3 := by positivity
    calc |C₂| * Real.log T * T ^ 2 / (1 + 2 / 3 * T * |ε|) ^ 3 * ‖-Real.log (1 + ε) - (-ε)‖
        ≤ |C₂| * Real.log T * T ^ 2 / (1 + 2 / 3 * T * |ε|) ^ 3 * (2 * ε ^ 2) :=
          mul_le_mul_of_nonneg_left hnorm (by positivity)
      _ = (2 * |C₂|) * Real.log T * T ^ 2 * ε ^ 2 / (1 + 2 / 3 * T * |ε|) ^ 3 := by ring
      _ ≤ (|C₁| + 2 * |C₂|) * Real.log T * T ^ 2 * ε ^ 2 / (1 + 2 / 3 * T * |ε|) ^ 3 := by
          apply div_le_div_of_nonneg_right _ hD3.le
          have h6 : 0 ≤ |C₁| * (Real.log T * T ^ 2 * ε ^ 2) := by positivity
          nlinarith
  · refine (hG _ hlogfar).trans ?_
    apply div_le_div_of_nonneg_right _ (by positivity)
    have h6 : 0 ≤ |C₂| * (Real.log T * T) := by positivity
    nlinarith
end BHB.M2.LI
end
end Src_BHB_MainT2_LinearAux2
section Src_BHB_MainT2_LinearAux3
open MeasureTheory Complex Filter
open scoped BigOperators Real
noncomputable section
namespace BHB.M2.LI
open BHB.Red
theorem T1_sub_T2_core {T L Cφ Cg d K φε la v ε : ℝ} {G1 G2 : ℂ} (hT : 0 < T) (hL : 1 ≤ L)
    (hd0 : 0 ≤ d) (hd : d ≤ 3 * L) (hK : 0 < K)
    (hφ : |φε - la * v| ≤ Cφ * L * |ε|) (hφ0 : |la * v| ≤ 4 * L)
    (hG1 : ‖G1 - G2‖ ≤ Cg * L * T ^ 2 * ε ^ 2 / (1 + 2 / 3 * T * |ε|) ^ 3)
    (hG2 : ‖G1‖ ≤ Cg * L * T / (1 + 2 / 3 * T * |ε|) ^ 2) :
    ‖((d / K * φε : ℝ) : ℂ) * G1 - ((d * la * v / K : ℝ) : ℂ) * G2‖
      ≤ 3 * (|Cφ| * |Cg| * (9 / 4) + 4 * |Cg| * (27 / 8)) * L ^ 3 / K * psiL (T * ε) := by
  have hL0 : 0 ≤ L := by linarith
  have hε0 : 0 ≤ |ε| := abs_nonneg ε
  have hu : 0 ≤ T * |ε| := by positivity
  have hψ : psiL (T * ε) = T * |ε| / (1 + T * |ε|) ^ 2 := by
    unfold psiL
    rw [abs_mul, abs_of_pos hT]
  have hψ0 : 0 ≤ psiL (T * ε) := psiL_nonneg _
  have i1 := psi_ineq_one hu
  have i2 := psi_ineq_two hu
  rw [← hψ, show 1 + 2 / 3 * (T * |ε|) = 1 + 2 / 3 * T * |ε| by ring] at i1 i2
  have hD : 0 < 1 + 2 / 3 * T * |ε| := by positivity
  have B1 : |φε - la * v| * ‖G1‖ ≤ |Cφ| * |Cg| * L ^ 2 * (9 / 4 * psiL (T * ε)) := by
    have s1 : |φε - la * v| ≤ |Cφ| * L * |ε| :=
      hφ.trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (le_abs_self _) hL0) hε0)
    have s2 : ‖G1‖ ≤ |Cg| * L * T / (1 + 2 / 3 * T * |ε|) ^ 2 :=
      hG2.trans (div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_abs_self _) hL0) hT.le)
        (by positivity))
    calc |φε - la * v| * ‖G1‖
        ≤ (|Cφ| * L * |ε|) * (|Cg| * L * T / (1 + 2 / 3 * T * |ε|) ^ 2) :=
          mul_le_mul s1 s2 (norm_nonneg _) (by positivity)
      _ = |Cφ| * |Cg| * L ^ 2 * (T * |ε| / (1 + 2 / 3 * T * |ε|) ^ 2) := by ring
      _ ≤ |Cφ| * |Cg| * L ^ 2 * (9 / 4 * psiL (T * ε)) :=
          mul_le_mul_of_nonneg_left i1 (by positivity)
  have B2 : |la * v| * ‖G1 - G2‖ ≤ 4 * |Cg| * L ^ 2 * (27 / 8 * psiL (T * ε)) := by
    have s2 : ‖G1 - G2‖ ≤ |Cg| * L * T ^ 2 * ε ^ 2 / (1 + 2 / 3 * T * |ε|) ^ 3 :=
      hG1.trans (div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (le_abs_self _) hL0) (by positivity)) (by positivity))
        (by positivity))
    calc |la * v| * ‖G1 - G2‖
        ≤ (4 * L) * (|Cg| * L * T ^ 2 * ε ^ 2 / (1 + 2 / 3 * T * |ε|) ^ 3) :=
          mul_le_mul hφ0 s2 (norm_nonneg _) (by positivity)
      _ = 4 * |Cg| * L ^ 2 * ((T * |ε|) ^ 2 / (1 + 2 / 3 * T * |ε|) ^ 3) := by
          rw [mul_pow, sq_abs]
          ring
      _ ≤ 4 * |Cg| * L ^ 2 * (27 / 8 * psiL (T * ε)) :=
          mul_le_mul_of_nonneg_left i2 (by positivity)
  have hid : ((d / K * φε : ℝ) : ℂ) * G1 - ((d * la * v / K : ℝ) : ℂ) * G2
      = ((d / K : ℝ) : ℂ) * (((φε - la * v : ℝ) : ℂ) * G1 + ((la * v : ℝ) : ℂ) * (G1 - G2)) := by
    push_cast
    ring
  have hdK : 0 ≤ d / K := by positivity
  rw [hid, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hdK]
  have hin : ‖((φε - la * v : ℝ) : ℂ) * G1 + ((la * v : ℝ) : ℂ) * (G1 - G2)‖
      ≤ |φε - la * v| * ‖G1‖ + |la * v| * ‖G1 - G2‖ := by
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
      Real.norm_eq_abs]
  have hdK' : d / K ≤ 3 * L / K := div_le_div_of_nonneg_right hd hK.le
  have hsum0 : 0 ≤ |Cφ| * |Cg| * L ^ 2 * (9 / 4 * psiL (T * ε))
      + 4 * |Cg| * L ^ 2 * (27 / 8 * psiL (T * ε)) := by positivity
  calc d / K * ‖((φε - la * v : ℝ) : ℂ) * G1 + ((la * v : ℝ) : ℂ) * (G1 - G2)‖
      ≤ 3 * L / K * (|Cφ| * |Cg| * L ^ 2 * (9 / 4 * psiL (T * ε))
          + 4 * |Cg| * L ^ 2 * (27 / 8 * psiL (T * ε))) :=
        mul_le_mul hdK' (hin.trans (add_le_add B1 B2)) (norm_nonneg _) (by positivity)
    _ = 3 * (|Cφ| * |Cg| * (9 / 4) + 4 * |Cg| * (27 / 8)) * L ^ 3 / K * psiL (T * ε) := by
        ring
theorem T1_sub_T2_le (w : Weight) : ∃ C T₀ : ℝ, ∀ T : ℝ, T₀ ≤ T → ∀ k₁ k₂ : ℕ, 1 ≤ k₁ →
    (k₁ : ℝ) ≤ T → 1 ≤ k₂ → (k₂ : ℝ) ≤ T → ∀ m ∈ Mrange (Xtr T), ∀ n ∈ nearSet (Am k₁ k₂ m),
      ‖T1 w T k₁ k₂ m n - T2 w T k₁ k₂ m (n : ℤ)‖
        ≤ C * Real.log T ^ 3 / ((k₂ : ℝ) * Am k₁ k₂ m)
          * psiL (T * (((n : ℝ) - Am k₁ k₂ m) / Am k₁ k₂ m)) := by
  obtain ⟨Cφ, Tφ, hφ⟩ := phi_lipschitz
  obtain ⟨Cg, Tg, hg⟩ := G0_log_sub_le w
  refine ⟨3 * (|Cφ| * |Cg| * (9 / 4) + 4 * |Cg| * (27 / 8)), max (max Tφ Tg) 3, ?_⟩
  intro T hT k₁ k₂ h1 h1T h2 h2T m hm n hn
  have hTφ : Tφ ≤ T := (le_max_left _ _).trans ((le_max_left _ _).trans hT)
  have hTg : Tg ≤ T := (le_max_right _ _).trans ((le_max_left _ _).trans hT)
  have hT3 : 3 ≤ T := (le_max_right _ _).trans hT
  have hT0 : 0 < T := by linarith
  have hL : 1 ≤ Real.log T := one_le_log hT3
  have hm1 : 1 ≤ m := (Finset.mem_Icc.mp hm).1
  have a2 : (0 : ℝ) < k₂ := by exact_mod_cast h2
  obtain ⟨hA, hlA, -⟩ := Am_mem hT3 h1 h1T h2 h2T hm
  have hnear := (mem_nearSet hA).mp hn
  have hn0 : (0 : ℝ) < n := by
    have := (abs_le.mp hnear).1
    linarith
  have hn1 : 1 ≤ n := Nat.cast_pos.mp hn0
  rw [T1_eq h1 h2 hm1 hn1]
  unfold T2
  generalize Am k₁ k₂ m = A at *
  obtain ⟨ε, hε⟩ : ∃ ε : ℝ, ε = ((n : ℝ) - A) / A := ⟨_, rfl⟩
  have hεabs : |ε| = |(n : ℝ) - A| / A := by rw [hε, abs_div, abs_of_pos hA]
  have hε2 : |ε| ≤ 1 / 2 := by
    rw [hεabs, div_le_iff₀ hA]
    linarith
  have hnA : (n : ℝ) / A = 1 + ε := by
    rw [hε]
    field_simp
    ring
  have hAn : (A - ((n : ℤ) : ℝ)) / A = -ε := by
    rw [hε]
    push_cast
    field_simp
    ring
  obtain ⟨hg1, hg2⟩ := hg T hTg ε hε2
  have hφ' := hφ T hTφ A hA hlA n hnear
  rw [hnA, ← hεabs] at hφ'
  have hv0a : |vcut (A / Xtr T)| ≤ 1 := by
    rw [abs_of_nonneg (vcut_nonneg _)]
    exact vcut_le_one _
  have hφ0 : |Real.log A * vcut (A / Xtr T)| ≤ 4 * Real.log T := by
    rw [abs_mul]
    calc |Real.log A| * |vcut (A / Xtr T)| ≤ 4 * Real.log T * 1 :=
          mul_le_mul hlA hv0a (abs_nonneg _) (by linarith)
      _ = 4 * Real.log T := by ring
  rw [hnA, hAn, ← hε]
  exact T1_sub_T2_core hT0 hL (dco_nonneg _ _) (dco_le_three_log hT3 hm) (by positivity)
    hφ' hφ0 hg1 hg2
theorem sum_near_le (w : Weight) : ∃ C T₀ : ℝ, ∀ T : ℝ, T₀ ≤ T → ∀ k₁ k₂ : ℕ, 1 ≤ k₁ →
    (k₁ : ℝ) ≤ T → 1 ≤ k₂ → (k₂ : ℝ) ≤ T → ∀ m ∈ Mrange (Xtr T),
      ∑ n ∈ nearSet (Am k₁ k₂ m), ‖T1 w T k₁ k₂ m n - T2 w T k₁ k₂ m (n : ℤ)‖
        ≤ C * (Real.log T ^ 3 / ((m : ℝ) * k₁) + Real.log T ^ 4 / ((k₂ : ℝ) * T)) := by
  obtain ⟨C, T₀, h⟩ := T1_sub_T2_le w
  refine ⟨10 * |C|, max T₀ 3, fun T hT k₁ k₂ h1 h1T h2 h2T m hm => ?_⟩
  have hT0' : T₀ ≤ T := (le_max_left _ _).trans hT
  have hT3 : 3 ≤ T := (le_max_right _ _).trans hT
  have hT0 : 0 < T := by linarith
  have hL : 1 ≤ Real.log T := one_le_log hT3
  have hL0 : 0 ≤ Real.log T := by linarith
  have hm1 : 1 ≤ m := (Finset.mem_Icc.mp hm).1
  have a1 : (0 : ℝ) < k₁ := by exact_mod_cast h1
  have a2 : (0 : ℝ) < k₂ := by exact_mod_cast h2
  have a3 : (0 : ℝ) < m := by exact_mod_cast hm1
  obtain ⟨hA, hlA, hlA1⟩ := Am_mem hT3 h1 h1T h2 h2T hm
  have hkA := k2_mul_Am (k₁ := k₁) (m := m) h2
  have hpt := h T hT0' k₁ k₂ h1 h1T h2 h2T m hm
  have hsum := sum_psiL_le hT0 hA
  generalize Am k₁ k₂ m = A at *
  have hcoef : 0 ≤ |C| * Real.log T ^ 3 / ((k₂ : ℝ) * A) := by positivity
  have hlog1 : 0 ≤ 1 + Real.log (1 + A) := by
    have := Real.log_nonneg (show (1 : ℝ) ≤ 1 + A by linarith)
    linarith
  calc ∑ n ∈ nearSet A, ‖T1 w T k₁ k₂ m n - T2 w T k₁ k₂ m (n : ℤ)‖
      ≤ ∑ n ∈ nearSet A, |C| * Real.log T ^ 3 / ((k₂ : ℝ) * A)
          * psiL (T * (((n : ℝ) - A) / A)) := by
        apply Finset.sum_le_sum
        intro n hn
        refine (hpt n hn).trans (mul_le_mul_of_nonneg_right ?_ (psiL_nonneg _))
        exact div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_right (le_abs_self C) (by positivity)) (by positivity)
    _ = |C| * Real.log T ^ 3 / ((k₂ : ℝ) * A)
          * ∑ n ∈ nearSet A, psiL (T * (((n : ℝ) - A) / A)) := by
        rw [Finset.mul_sum]
    _ ≤ |C| * Real.log T ^ 3 / ((k₂ : ℝ) * A)
          * (1 / 2 + 2 * A / T * (1 + Real.log (1 + A))) :=
        mul_le_mul_of_nonneg_left hsum hcoef
    _ = |C| * Real.log T ^ 3 / ((m : ℝ) * k₁) * (1 / 2)
          + |C| * Real.log T ^ 3 * 2 / ((k₂ : ℝ) * T) * (1 + Real.log (1 + A)) := by
        rw [← hkA]
        field_simp
    _ ≤ |C| * Real.log T ^ 3 / ((m : ℝ) * k₁) * 10
          + |C| * Real.log T ^ 3 * 2 / ((k₂ : ℝ) * T) * (5 * Real.log T) := by
        apply add_le_add
        · exact mul_le_mul_of_nonneg_left (by norm_num) (by positivity)
        · exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    _ = 10 * |C| * (Real.log T ^ 3 / ((m : ℝ) * k₁) + Real.log T ^ 4 / ((k₂ : ℝ) * T)) := by
        ring
theorem sum_far_T1_le (w : Weight) : ∃ C T₀ : ℝ, ∀ T : ℝ, T₀ ≤ T → ∀ k₁ k₂ : ℕ, 1 ≤ k₁ →
    (k₁ : ℝ) ≤ T → 1 ≤ k₂ → (k₂ : ℝ) ≤ T → ∀ m ∈ Mrange (Xtr T),
      ∑ n ∈ (Mrange (Xtr T)).filter (fun n => n ∉ nearSet (Am k₁ k₂ m)), ‖T1 w T k₁ k₂ m n‖
        ≤ C * Real.log T ^ 3 * Real.sqrt (Xtr T)
          / (T * Real.sqrt ((m : ℝ) * k₁ * k₂)) := by
  obtain ⟨C₁, T₁, h₁⟩ := norm_G0_le w
  refine ⟨324 * |C₁|, max T₁ 3, fun T hT k₁ k₂ h1 h1T h2 h2T m hm => ?_⟩
  have hT1 : T₁ ≤ T := (le_max_left _ _).trans hT
  have hT3 : 3 ≤ T := (le_max_right _ _).trans hT
  have hT0 : 0 < T := by linarith
  have hL : 1 ≤ Real.log T := one_le_log hT3
  have hL0 : 0 ≤ Real.log T := by linarith
  have hX := Xtr_pos hT0
  have hX1 := one_le_Xtr (show 1 ≤ T by linarith)
  have hm1 : 1 ≤ m := (Finset.mem_Icc.mp hm).1
  have a1 : (0 : ℝ) < k₁ := by exact_mod_cast h1
  have a2 : (0 : ℝ) < k₂ := by exact_mod_cast h2
  have a3 : (0 : ℝ) < m := by exact_mod_cast hm1
  have hA := Am_pos (k₁ := k₁) (k₂ := k₂) h1 h2 hm1
  have hS : 0 < Real.sqrt ((m : ℝ) * k₁ * k₂) := Real.sqrt_pos.mpr (by positivity)
  have hdm0 := dco_nonneg (Xtr T) m
  have hdm := dco_le_three_log hT3 hm
  have hpt : ∀ n ∈ (Mrange (Xtr T)).filter (fun n => n ∉ nearSet (Am k₁ k₂ m)),
      ‖T1 w T k₁ k₂ m n‖ ≤ 27 * |C₁| * Real.log T ^ 2 / (T * Real.sqrt ((m : ℝ) * k₁ * k₂))
        * (dco (Xtr T) n / Real.sqrt n) := by
    intro n hn
    obtain ⟨hnM, hnfar⟩ := Finset.mem_filter.mp hn
    have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hnM).1
    have a4 : (0 : ℝ) < n := by exact_mod_cast hn1
    have hsn : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr a4
    have hdn0 := dco_nonneg (Xtr T) n
    rw [mem_nearSet hA, not_le] at hnfar
    have hlam : 1 / 3 ≤ |Real.log (((m : ℝ) * k₁) / ((n : ℝ) * k₂))| := by
      have e : ((m : ℝ) * k₁) / ((n : ℝ) * k₂) = Am k₁ k₂ m / n := by
        unfold Am
        field_simp
      rw [e]
      rcases lt_abs.mp hnfar with h | h
      ·
        have h3 : Am k₁ k₂ m / n ≤ 2 / 3 := by
          rw [div_le_iff₀ a4]
          linarith
        have h4 := Real.one_sub_inv_le_log_of_pos (show 0 < (n : ℝ) / Am k₁ k₂ m by positivity)
        rw [inv_div] at h4
        have h5 : Real.log (Am k₁ k₂ m / n) = -Real.log ((n : ℝ) / Am k₁ k₂ m) := by
          rw [← Real.log_inv, inv_div]
        have h6 := neg_le_abs (Real.log (Am k₁ k₂ m / n))
        rw [h5] at h6 ⊢
        rw [neg_neg] at h6
        linarith
      ·
        have h3 : (n : ℝ) / Am k₁ k₂ m ≤ 1 / 2 := by
          rw [div_le_iff₀ hA]
          linarith
        have h4 := Real.one_sub_inv_le_log_of_pos (show 0 < Am k₁ k₂ m / (n : ℝ) by positivity)
        rw [inv_div] at h4
        have h6 := le_abs_self (Real.log (Am k₁ k₂ m / n))
        linarith
    have hG : ‖G0 w T (Real.log (((m : ℝ) * k₁) / ((n : ℝ) * k₂)))‖
        ≤ 9 * |C₁| * Real.log T / T := by
      refine (h₁ T hT1 _).trans ?_
      have h7 : T / 3 ≤ 1 + T * |Real.log (((m : ℝ) * k₁) / ((n : ℝ) * k₂))| := by
        have := mul_le_mul_of_nonneg_left hlam hT0.le
        linarith
      have hnum : C₁ * Real.log T * T ≤ |C₁| * Real.log T * T :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_abs_self C₁) hL0) hT0.le
      have hnum0 : 0 ≤ |C₁| * Real.log T * T := by positivity
      calc C₁ * Real.log T * T / (1 + T * |Real.log (((m : ℝ) * k₁) / ((n : ℝ) * k₂))|) ^ 2
          ≤ |C₁| * Real.log T * T
              / (1 + T * |Real.log (((m : ℝ) * k₁) / ((n : ℝ) * k₂))|) ^ 2 :=
            div_le_div_of_nonneg_right hnum (by positivity)
        _ ≤ |C₁| * Real.log T * T / (T / 3) ^ 2 :=
            div_le_div_of_nonneg_left hnum0 (by positivity)
              (pow_le_pow_left₀ (by positivity) h7 2)
        _ = 9 * |C₁| * Real.log T / T := by
            field_simp
            ring
    have hs : Real.sqrt (((m : ℝ) * k₁) * ((n : ℝ) * k₂))
        = Real.sqrt ((m : ℝ) * k₁ * k₂) * Real.sqrt n := by
      rw [← Real.sqrt_mul (by positivity)]
      congr 1
      ring
    unfold T1
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, hs,
      abs_of_nonneg (by positivity)]
    calc dco (Xtr T) m * dco (Xtr T) n / (Real.sqrt ((m : ℝ) * k₁ * k₂) * Real.sqrt n)
          * ‖G0 w T (Real.log (((m : ℝ) * k₁) / ((n : ℝ) * k₂)))‖
        ≤ 3 * Real.log T * dco (Xtr T) n / (Real.sqrt ((m : ℝ) * k₁ * k₂) * Real.sqrt n)
          * (9 * |C₁| * Real.log T / T) := by
          apply mul_le_mul _ hG (norm_nonneg _) (by positivity)
          exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hdm hdn0) (by positivity)
      _ = 27 * |C₁| * Real.log T ^ 2 / (T * Real.sqrt ((m : ℝ) * k₁ * k₂))
          * (dco (Xtr T) n / Real.sqrt n) := by
          field_simp
          ring
  have hc0 : 0 ≤ 27 * |C₁| * Real.log T ^ 2 / (T * Real.sqrt ((m : ℝ) * k₁ * k₂)) := by
    positivity
  have hsumd : ∑ n ∈ (Mrange (Xtr T)).filter (fun n => n ∉ nearSet (Am k₁ k₂ m)),
      dco (Xtr T) n / Real.sqrt n ≤ 12 * Real.sqrt (Xtr T) * Real.log T := by
    have s1 : ∑ n ∈ (Mrange (Xtr T)).filter (fun n => n ∉ nearSet (Am k₁ k₂ m)),
        dco (Xtr T) n / Real.sqrt n ≤ ∑ n ∈ Mrange (Xtr T), dco (Xtr T) n / Real.sqrt n :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
        (fun n _ _ => div_nonneg (dco_nonneg _ _) (Real.sqrt_nonneg _))
    have s2 := sum_dco_div_sqrt_le hX1
    have s3 := log_two_Xtr_le hT3
    have s4 : 4 * Real.sqrt (Xtr T) * Real.log (2 * Xtr T)
        ≤ 4 * Real.sqrt (Xtr T) * (3 * Real.log T) :=
      mul_le_mul_of_nonneg_left s3 (by positivity)
    linarith
  calc ∑ n ∈ (Mrange (Xtr T)).filter (fun n => n ∉ nearSet (Am k₁ k₂ m)), ‖T1 w T k₁ k₂ m n‖
      ≤ ∑ n ∈ (Mrange (Xtr T)).filter (fun n => n ∉ nearSet (Am k₁ k₂ m)),
          27 * |C₁| * Real.log T ^ 2 / (T * Real.sqrt ((m : ℝ) * k₁ * k₂))
            * (dco (Xtr T) n / Real.sqrt n) := Finset.sum_le_sum hpt
    _ = 27 * |C₁| * Real.log T ^ 2 / (T * Real.sqrt ((m : ℝ) * k₁ * k₂))
          * ∑ n ∈ (Mrange (Xtr T)).filter (fun n => n ∉ nearSet (Am k₁ k₂ m)),
            dco (Xtr T) n / Real.sqrt n := by
        rw [Finset.mul_sum]
    _ ≤ 27 * |C₁| * Real.log T ^ 2 / (T * Real.sqrt ((m : ℝ) * k₁ * k₂))
          * (12 * Real.sqrt (Xtr T) * Real.log T) := mul_le_mul_of_nonneg_left hsumd hc0
    _ = 324 * |C₁| * Real.log T ^ 3 * Real.sqrt (Xtr T)
          / (T * Real.sqrt ((m : ℝ) * k₁ * k₂)) := by
        ring
theorem finite_near (A : ℝ) : {n : ℤ | |(n : ℝ) - A| ≤ A / 2}.Finite := by
  refine (Set.finite_Icc ⌊A / 2⌋ ⌈3 * A / 2⌉).subset ?_
  intro n hn
  have h := abs_le.mp (show |(n : ℝ) - A| ≤ A / 2 from hn)
  constructor
  · have h1 : ((⌊A / 2⌋ : ℤ) : ℝ) ≤ n := (Int.floor_le _).trans (by linarith)
    exact_mod_cast h1
  · have h1 : (n : ℝ) ≤ ((⌈3 * A / 2⌉ : ℤ) : ℝ) := le_trans (by linarith) (Int.le_ceil _)
    exact_mod_cast h1
theorem norm_G0_far_le {w : Weight} {T K A : ℝ} (hT : 0 < T) (hK0 : 0 ≤ K)
    (hK : ∀ lam : ℝ, ‖G0 w T lam‖ ≤ K / (1 + T * |lam|) ^ 2) (hA : 0 < A) {x : ℝ}
    (hx : x ≠ A) :
    ‖G0 w T ((A - x) / A)‖ ≤ K * A ^ 2 / T ^ 2 * (1 / (x - A) ^ 2) := by
  refine (hK _).trans ?_
  have hne : x - A ≠ 0 := sub_ne_zero.mpr hx
  have hxA : 0 < |x - A| := abs_pos.mpr hne
  have e : |(A - x) / A| = |x - A| / A := by rw [abs_div, abs_of_pos hA, abs_sub_comm]
  rw [e]
  have h1 : 0 < T * (|x - A| / A) := by positivity
  have h2 : K * A ^ 2 / T ^ 2 * (1 / (x - A) ^ 2) = K / (T * (|x - A| / A)) ^ 2 := by
    rw [mul_pow, div_pow, sq_abs]
    field_simp
  rw [h2]
  exact div_le_div_of_nonneg_left hK0 (by positivity) (pow_le_pow_left₀ h1.le (by linarith) 2)
theorem T2_far_le {w : Weight} {T K : ℝ} (hT : 0 < T) (hK0 : 0 ≤ K)
    (hK : ∀ lam : ℝ, ‖G0 w T lam‖ ≤ K / (1 + T * |lam|) ^ 2) {k₁ k₂ m : ℕ}
    (hA : 0 < Am k₁ k₂ m) (n : ℤ) :
    (if |(n : ℝ) - Am k₁ k₂ m| ≤ Am k₁ k₂ m / 2 then 0 else ‖T2 w T k₁ k₂ m n‖)
      ≤ |dco (Xtr T) m * Real.log (Am k₁ k₂ m) * vcut (Am k₁ k₂ m / Xtr T)
            / ((k₂ : ℝ) * Am k₁ k₂ m)| * (K * Am k₁ k₂ m ^ 2 / T ^ 2)
          * (if |(n : ℝ) - Am k₁ k₂ m| ≤ Am k₁ k₂ m / 2 then 0
              else 1 / ((n : ℝ) - Am k₁ k₂ m) ^ 2) := by
  by_cases hn : |(n : ℝ) - Am k₁ k₂ m| ≤ Am k₁ k₂ m / 2
  · rw [if_pos hn, if_pos hn, mul_zero]
  · rw [if_neg hn, if_neg hn]
    have hne : (n : ℝ) ≠ Am k₁ k₂ m := by
      intro h0
      apply hn
      rw [h0, sub_self, abs_zero]
      linarith
    unfold T2
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    refine (mul_le_mul_of_nonneg_left (norm_G0_far_le hT hK0 hK hA hne) (abs_nonneg _)).trans
      (le_of_eq ?_)
    ring
theorem summable_T2 (w : Weight) : ∃ T₀ : ℝ, ∀ T : ℝ, T₀ ≤ T → ∀ k₁ k₂ m : ℕ, 1 ≤ k₁ → 1 ≤ k₂ →
    1 ≤ m → Summable (fun n : ℤ => ‖T2 w T k₁ k₂ m n‖) := by
  obtain ⟨C₁, T₁, h₁⟩ := norm_G0_le w
  refine ⟨max T₁ 1, fun T hT k₁ k₂ m h1 h2 hm => ?_⟩
  have hT1 : T₁ ≤ T := (le_max_left _ _).trans hT
  have hT0 : 0 < T := lt_of_lt_of_le one_pos ((le_max_right _ _).trans hT)
  have hA := Am_pos (k₁ := k₁) (k₂ := k₂) h1 h2 hm
  have hK : ∀ lam : ℝ, ‖G0 w T lam‖ ≤ |C₁ * Real.log T * T| / (1 + T * |lam|) ^ 2 :=
    fun lam => (h₁ T hT1 lam).trans
      (div_le_div_of_nonneg_right (le_abs_self _) (by positivity))
  obtain ⟨hsum, -⟩ := tsum_far_inv_sq_le hA
  have hpt := T2_far_le (k₁ := k₁) (k₂ := k₂) (m := m) hT0 (abs_nonneg _) hK hA
  refine Summable.of_norm_bounded_eventually (hsum.mul_left
    (|dco (Xtr T) m * Real.log (Am k₁ k₂ m) * vcut (Am k₁ k₂ m / Xtr T)
        / ((k₂ : ℝ) * Am k₁ k₂ m)| * (|C₁ * Real.log T * T| * Am k₁ k₂ m ^ 2 / T ^ 2))) ?_
  rw [Filter.eventually_cofinite]
  refine (finite_near (Am k₁ k₂ m)).subset ?_
  intro n hn
  by_contra hfar
  have hfar' : ¬ |(n : ℝ) - Am k₁ k₂ m| ≤ Am k₁ k₂ m / 2 := hfar
  apply hn
  have h := hpt n
  rw [if_neg hfar', if_neg hfar'] at h
  show ‖‖T2 w T k₁ k₂ m n‖‖ ≤ _ * (if |(n : ℝ) - Am k₁ k₂ m| ≤ Am k₁ k₂ m / 2 then 0
    else 1 / ((n : ℝ) - Am k₁ k₂ m) ^ 2)
  rw [norm_norm, if_neg hfar']
  exact h
theorem tsum_far_T2_le (w : Weight) : ∃ C T₀ : ℝ, ∀ T : ℝ, T₀ ≤ T → ∀ k₁ k₂ : ℕ, 1 ≤ k₁ →
    (k₁ : ℝ) ≤ T → 1 ≤ k₂ → (k₂ : ℝ) ≤ T → ∀ m ∈ Mrange (Xtr T),
      ∑' n : ℤ, (if |(n : ℝ) - Am k₁ k₂ m| ≤ Am k₁ k₂ m / 2 then 0 else ‖T2 w T k₁ k₂ m n‖)
        ≤ C * Real.log T ^ 3 * (1 / ((m : ℝ) * k₁) + 1 / (k₂ : ℝ)) / T := by
  obtain ⟨C₁, T₁, h₁⟩ := norm_G0_le w
  refine ⟨96 * |C₁|, max T₁ 3, fun T hT k₁ k₂ h1 h1T h2 h2T m hm => ?_⟩
  have hT1 : T₁ ≤ T := (le_max_left _ _).trans hT
  have hT3 : 3 ≤ T := (le_max_right _ _).trans hT
  have hT0 : 0 < T := by linarith
  have hL : 1 ≤ Real.log T := one_le_log hT3
  have hL0 : 0 ≤ Real.log T := by linarith
  have hm1 : 1 ≤ m := (Finset.mem_Icc.mp hm).1
  have a1 : (0 : ℝ) < k₁ := by exact_mod_cast h1
  have a2 : (0 : ℝ) < k₂ := by exact_mod_cast h2
  have a3 : (0 : ℝ) < m := by exact_mod_cast hm1
  obtain ⟨hA, hlA, -⟩ := Am_mem hT3 h1 h1T h2 h2T hm
  have hkA := k2_mul_Am (k₁ := k₁) (m := m) h2
  have hK0 : 0 ≤ |C₁| * Real.log T * T := by positivity
  have hK : ∀ lam : ℝ, ‖G0 w T lam‖ ≤ |C₁| * Real.log T * T / (1 + T * |lam|) ^ 2 :=
    fun lam => (h₁ T hT1 lam).trans (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_abs_self C₁) hL0) hT0.le)
      (by positivity))
  obtain ⟨hsum, htsum⟩ := tsum_far_inv_sq_le hA
  have hpt := T2_far_le (k₁ := k₁) (k₂ := k₂) (m := m) hT0 hK0 hK hA
  have hdm0 := dco_nonneg (Xtr T) m
  have hdm := dco_le_three_log hT3 hm
  have hv0 := vcut_nonneg (Am k₁ k₂ m / Xtr T)
  have hv1 := vcut_le_one (Am k₁ k₂ m / Xtr T)
  have hcoef : |dco (Xtr T) m * Real.log (Am k₁ k₂ m) * vcut (Am k₁ k₂ m / Xtr T)
      / ((k₂ : ℝ) * Am k₁ k₂ m)| ≤ 12 * Real.log T ^ 2 / ((k₂ : ℝ) * Am k₁ k₂ m) := by
    rw [abs_div, abs_of_pos (show 0 < (k₂ : ℝ) * Am k₁ k₂ m by positivity), abs_mul, abs_mul,
      abs_of_nonneg hdm0, abs_of_nonneg hv0]
    apply div_le_div_of_nonneg_right _ (by positivity)
    calc dco (Xtr T) m * |Real.log (Am k₁ k₂ m)| * vcut (Am k₁ k₂ m / Xtr T)
        ≤ 3 * Real.log T * (4 * Real.log T) * 1 :=
          mul_le_mul (mul_le_mul hdm hlA (abs_nonneg _) (by positivity)) hv1 hv0
            (by positivity)
      _ = 12 * Real.log T ^ 2 := by ring
  have hfar0 : ∀ n : ℤ, 0 ≤ (if |(n : ℝ) - Am k₁ k₂ m| ≤ Am k₁ k₂ m / 2 then (0 : ℝ)
      else ‖T2 w T k₁ k₂ m n‖) := by
    intro n
    split_ifs
    · exact le_rfl
    · exact norm_nonneg _
  have hfar_sum := far_nonneg (Am k₁ k₂ m)
  generalize Am k₁ k₂ m = A at *
  have htsum0 : 0 ≤ ∑' n : ℤ, (if |(n : ℝ) - A| ≤ A / 2 then (0 : ℝ)
      else 1 / ((n : ℝ) - A) ^ 2) := tsum_nonneg hfar_sum
  calc ∑' n : ℤ, (if |(n : ℝ) - A| ≤ A / 2 then 0 else ‖T2 w T k₁ k₂ m n‖)
      ≤ ∑' n : ℤ, |dco (Xtr T) m * Real.log A * vcut (A / Xtr T) / ((k₂ : ℝ) * A)|
          * (|C₁| * Real.log T * T * A ^ 2 / T ^ 2)
          * (if |(n : ℝ) - A| ≤ A / 2 then 0 else 1 / ((n : ℝ) - A) ^ 2) :=
        Summable.tsum_le_tsum hpt
          (Summable.of_nonneg_of_le hfar0 hpt (hsum.mul_left _)) (hsum.mul_left _)
    _ = |dco (Xtr T) m * Real.log A * vcut (A / Xtr T) / ((k₂ : ℝ) * A)|
          * (|C₁| * Real.log T * T * A ^ 2 / T ^ 2)
          * ∑' n : ℤ, (if |(n : ℝ) - A| ≤ A / 2 then 0 else 1 / ((n : ℝ) - A) ^ 2) :=
        tsum_mul_left
    _ ≤ 12 * Real.log T ^ 2 / ((k₂ : ℝ) * A) * (|C₁| * Real.log T * T * A ^ 2 / T ^ 2)
          * (8 / A ^ 2 + 8 / A) :=
        mul_le_mul (mul_le_mul_of_nonneg_right hcoef (by positivity)) htsum htsum0
          (by positivity)
    _ = 96 * |C₁| * Real.log T ^ 3 * (1 / ((k₂ : ℝ) * A) + 1 / (k₂ : ℝ)) / T := by
        field_simp
        ring
    _ = 96 * |C₁| * Real.log T ^ 3 * (1 / ((m : ℝ) * k₁) + 1 / (k₂ : ℝ)) / T := by
        rw [hkA]
end BHB.M2.LI
end
end Src_BHB_MainT2_LinearAux3
section Src_BHB_MainT2_Linear
open MeasureTheory Complex Filter
open scoped BigOperators Real
noncomputable section
namespace BHB.M2
open BHB.Red
theorem psiL_le_quarter (u : ℝ) : psiL u ≤ 1 / 4 := LI.psiL_le_quarter u
theorem psiL_le_inv {u : ℝ} (hu : u ≠ 0) : psiL u ≤ 1 / |u| := LI.psiL_le_inv hu
theorem mem_nearSet {A : ℝ} (hA : 0 < A) {n : ℕ} :
    n ∈ nearSet A ↔ |(n : ℝ) - A| ≤ A / 2 := LI.mem_nearSet hA
theorem Am_mem {T : ℝ} (hT : 3 ≤ T) {k₁ k₂ m : ℕ} (h1 : 1 ≤ k₁) (h1T : (k₁ : ℝ) ≤ T)
    (h2 : 1 ≤ k₂) (h2T : (k₂ : ℝ) ≤ T) (hm : m ∈ Mrange (Xtr T)) :
    0 < Am k₁ k₂ m ∧ |Real.log (Am k₁ k₂ m)| ≤ 4 * Real.log T ∧
    Real.log (1 + Am k₁ k₂ m) ≤ 4 * Real.log T :=
  LI.Am_mem hT h1 h1T h2 h2T hm
theorem dco_le_three_log {T : ℝ} (hT : 3 ≤ T) {m : ℕ} (hm : m ∈ Mrange (Xtr T)) :
    dco (Xtr T) m ≤ 3 * Real.log T :=
  LI.dco_le_three_log hT hm
theorem T1_eq {w : Weight} {T : ℝ} {k₁ k₂ m n : ℕ} (h1 : 1 ≤ k₁) (h2 : 1 ≤ k₂) (hm : 1 ≤ m)
    (hn : 1 ≤ n) :
    T1 w T k₁ k₂ m n
      = ((dco (Xtr T) m / ((k₂ : ℝ) * Am k₁ k₂ m)
          * (Real.log n * vcut ((n : ℝ) / Xtr T) / Real.sqrt ((n : ℝ) / Am k₁ k₂ m)) : ℝ) : ℂ)
        * G0 w T (-Real.log ((n : ℝ) / Am k₁ k₂ m)) :=
  LI.T1_eq h1 h2 hm hn
theorem phi_lipschitz : ∃ C T₀ : ℝ, ∀ T : ℝ, T₀ ≤ T → ∀ A : ℝ, 0 < A →
    |Real.log A| ≤ 4 * Real.log T → ∀ n : ℕ, |(n : ℝ) - A| ≤ A / 2 →
      |Real.log n * vcut ((n : ℝ) / Xtr T) / Real.sqrt ((n : ℝ) / A)
          - Real.log A * vcut (A / Xtr T)| ≤ C * Real.log T * (|(n : ℝ) - A| / A) :=
  LI.phi_lipschitz
theorem G0_log_sub_le (w : Weight) : ∃ C T₀ : ℝ, ∀ T : ℝ, T₀ ≤ T → ∀ ε : ℝ, |ε| ≤ 1 / 2 →
    ‖G0 w T (-Real.log (1 + ε)) - G0 w T (-ε)‖
        ≤ C * Real.log T * T ^ 2 * ε ^ 2 / (1 + 2 / 3 * T * |ε|) ^ 3 ∧
    ‖G0 w T (-Real.log (1 + ε))‖ ≤ C * Real.log T * T / (1 + 2 / 3 * T * |ε|) ^ 2 :=
  LI.G0_log_sub_le w
theorem T1_sub_T2_le (w : Weight) : ∃ C T₀ : ℝ, ∀ T : ℝ, T₀ ≤ T → ∀ k₁ k₂ : ℕ, 1 ≤ k₁ →
    (k₁ : ℝ) ≤ T → 1 ≤ k₂ → (k₂ : ℝ) ≤ T → ∀ m ∈ Mrange (Xtr T), ∀ n ∈ nearSet (Am k₁ k₂ m),
      ‖T1 w T k₁ k₂ m n - T2 w T k₁ k₂ m (n : ℤ)‖
        ≤ C * Real.log T ^ 3 / ((k₂ : ℝ) * Am k₁ k₂ m)
          * psiL (T * (((n : ℝ) - Am k₁ k₂ m) / Am k₁ k₂ m)) :=
  LI.T1_sub_T2_le w
theorem sum_psiL_le {T A : ℝ} (hT : 0 < T) (hA : 0 < A) :
    ∑ n ∈ nearSet A, psiL (T * (((n : ℝ) - A) / A))
      ≤ 1 / 2 + 2 * A / T * (1 + Real.log (1 + A)) :=
  LI.sum_psiL_le hT hA
theorem sum_near_le (w : Weight) : ∃ C T₀ : ℝ, ∀ T : ℝ, T₀ ≤ T → ∀ k₁ k₂ : ℕ, 1 ≤ k₁ →
    (k₁ : ℝ) ≤ T → 1 ≤ k₂ → (k₂ : ℝ) ≤ T → ∀ m ∈ Mrange (Xtr T),
      ∑ n ∈ nearSet (Am k₁ k₂ m), ‖T1 w T k₁ k₂ m n - T2 w T k₁ k₂ m (n : ℤ)‖
        ≤ C * (Real.log T ^ 3 / ((m : ℝ) * k₁) + Real.log T ^ 4 / ((k₂ : ℝ) * T)) :=
  LI.sum_near_le w
theorem sum_far_T1_le (w : Weight) : ∃ C T₀ : ℝ, ∀ T : ℝ, T₀ ≤ T → ∀ k₁ k₂ : ℕ, 1 ≤ k₁ →
    (k₁ : ℝ) ≤ T → 1 ≤ k₂ → (k₂ : ℝ) ≤ T → ∀ m ∈ Mrange (Xtr T),
      ∑ n ∈ (Mrange (Xtr T)).filter (fun n => n ∉ nearSet (Am k₁ k₂ m)), ‖T1 w T k₁ k₂ m n‖
        ≤ C * Real.log T ^ 3 * Real.sqrt (Xtr T)
          / (T * Real.sqrt ((m : ℝ) * k₁ * k₂)) :=
  LI.sum_far_T1_le w
theorem tsum_far_inv_sq_le {A : ℝ} (hA : 0 < A) :
    Summable (fun n : ℤ => if |(n : ℝ) - A| ≤ A / 2 then 0 else 1 / ((n : ℝ) - A) ^ 2) ∧
    ∑' n : ℤ, (if |(n : ℝ) - A| ≤ A / 2 then 0 else 1 / ((n : ℝ) - A) ^ 2)
      ≤ 8 / A ^ 2 + 8 / A :=
  LI.tsum_far_inv_sq_le hA
theorem summable_T2 (w : Weight) : ∃ T₀ : ℝ, ∀ T : ℝ, T₀ ≤ T → ∀ k₁ k₂ m : ℕ, 1 ≤ k₁ → 1 ≤ k₂ →
    1 ≤ m → Summable (fun n : ℤ => ‖T2 w T k₁ k₂ m n‖) :=
  LI.summable_T2 w
theorem tsum_far_T2_le (w : Weight) : ∃ C T₀ : ℝ, ∀ T : ℝ, T₀ ≤ T → ∀ k₁ k₂ : ℕ, 1 ≤ k₁ →
    (k₁ : ℝ) ≤ T → 1 ≤ k₂ → (k₂ : ℝ) ≤ T → ∀ m ∈ Mrange (Xtr T),
      ∑' n : ℤ, (if |(n : ℝ) - Am k₁ k₂ m| ≤ Am k₁ k₂ m / 2 then 0 else ‖T2 w T k₁ k₂ m n‖)
        ≤ C * Real.log T ^ 3 * (1 / ((m : ℝ) * k₁) + 1 / (k₂ : ℝ)) / T :=
  LI.tsum_far_T2_le w
namespace LI
theorem T1_eq_zero_of_notMem (w : Weight) {T : ℝ} (hT : 0 < T) (k₁ k₂ m : ℕ) {n : ℕ}
    (hn : n ∉ Mrange (Xtr T)) : T1 w T k₁ k₂ m n = 0 := by
  unfold T1
  rw [dco_eq_zero_of_notMem (Xtr_pos hT) hn]
  simp
theorem sum_T1_split (w : Weight) {T : ℝ} (hT : 0 < T) (k₁ k₂ m : ℕ) (A : ℝ) :
    ∑ n ∈ Mrange (Xtr T), T1 w T k₁ k₂ m n
      = ∑ n ∈ nearSet A, T1 w T k₁ k₂ m n
        + ∑ n ∈ (Mrange (Xtr T)).filter (fun n => n ∉ nearSet A), T1 w T k₁ k₂ m n := by
  rw [← Finset.sum_filter_add_sum_filter_not (Mrange (Xtr T)) (fun n => n ∈ nearSet A)]
  congr 1
  apply Finset.sum_subset
  · intro n hn
    exact (Finset.mem_filter.mp hn).2
  · intro n hn hn'
    apply T1_eq_zero_of_notMem w hT
    intro hM
    exact hn' (Finset.mem_filter.mpr ⟨hM, hn⟩)
theorem tsum_T2_split (w : Weight) {T : ℝ} {k₁ k₂ m : ℕ} (hA : 0 < Am k₁ k₂ m)
    (hs : Summable (fun n : ℤ => ‖T2 w T k₁ k₂ m n‖)) :
    ∑' n : ℤ, T2 w T k₁ k₂ m n
      = ∑ n ∈ nearSet (Am k₁ k₂ m), T2 w T k₁ k₂ m (n : ℤ)
        + ∑' n : ℤ, (if |(n : ℝ) - Am k₁ k₂ m| ≤ Am k₁ k₂ m / 2 then 0 else T2 w T k₁ k₂ m n) ∧
    ‖∑' n : ℤ, (if |(n : ℝ) - Am k₁ k₂ m| ≤ Am k₁ k₂ m / 2 then 0 else T2 w T k₁ k₂ m n)‖
      ≤ ∑' n : ℤ, (if |(n : ℝ) - Am k₁ k₂ m| ≤ Am k₁ k₂ m / 2 then 0
          else ‖T2 w T k₁ k₂ m n‖) := by
  generalize Am k₁ k₂ m = A at *
  set g : ℤ → ℂ := fun n => if |(n : ℝ) - A| ≤ A / 2 then T2 w T k₁ k₂ m n else 0 with hg
  set h : ℤ → ℂ := fun n => if |(n : ℝ) - A| ≤ A / 2 then 0 else T2 w T k₁ k₂ m n with hh
  have hgs : ∀ n : ℤ, n ∉ (nearSet A).map Nat.castEmbedding → g n = 0 := by
    intro n hn
    rw [hg]
    simp only
    rw [if_neg]
    intro hnear
    apply hn
    have h1 := (abs_le.mp hnear).1
    have hn0 : 0 ≤ n := by
      have : (0 : ℝ) ≤ n := by linarith
      exact_mod_cast this
    rw [Finset.mem_map]
    refine ⟨n.toNat, ?_, ?_⟩
    · rw [LI.mem_nearSet hA]
      have e : ((n.toNat : ℕ) : ℝ) = (n : ℝ) := by
        have : ((n.toNat : ℤ) : ℝ) = (n : ℝ) := by rw [Int.toNat_of_nonneg hn0]
        exact_mod_cast this
      rw [e]
      exact hnear
    · show ((n.toNat : ℕ) : ℤ) = n
      exact Int.toNat_of_nonneg hn0
  have hgsum : Summable g := summable_of_ne_finset_zero hgs
  have hnh : ∀ n : ℤ, ‖h n‖ = if |(n : ℝ) - A| ≤ A / 2 then 0 else ‖T2 w T k₁ k₂ m n‖ := by
    intro n
    rw [hh]
    simp only
    split_ifs
    · exact norm_zero
    · rfl
  have hnle : ∀ n : ℤ, ‖h n‖ ≤ ‖T2 w T k₁ k₂ m n‖ := by
    intro n
    rw [hnh]
    split_ifs
    · exact norm_nonneg _
    · exact le_rfl
  have hhnorm : Summable (fun n : ℤ => ‖h n‖) :=
    Summable.of_nonneg_of_le (fun n => norm_nonneg _) hnle hs
  have hhsum : Summable h := hhnorm.of_norm
  have hfun : (fun n : ℤ => T2 w T k₁ k₂ m n) = fun n => g n + h n := by
    funext n
    rw [hg, hh]
    simp only
    split_ifs
    · rw [add_zero]
    · rw [zero_add]
  have hgt : ∑' n : ℤ, g n = ∑ n ∈ nearSet A, T2 w T k₁ k₂ m (n : ℤ) := by
    rw [tsum_eq_sum hgs, Finset.sum_map]
    apply Finset.sum_congr rfl
    intro n hn
    rw [hg]
    simp only
    rw [if_pos]
    · rfl
    · have := (LI.mem_nearSet hA).mp hn
      show |(((n : ℕ) : ℤ) : ℝ) - A| ≤ A / 2
      rw [Int.cast_natCast]
      exact this
  constructor
  · rw [hfun, hgsum.tsum_add hhsum, hgt]
  · refine (norm_tsum_le_tsum_norm hhnorm).trans (le_of_eq ?_)
    exact tsum_congr hnh
end LI
theorem row_diff_le (w : Weight) : ∃ C T₀ : ℝ, ∀ T : ℝ, T₀ ≤ T → ∀ k₁ k₂ : ℕ, 1 ≤ k₁ →
    (k₁ : ℝ) ≤ T → 1 ≤ k₂ → (k₂ : ℝ) ≤ T → ∀ m ∈ Mrange (Xtr T),
      ‖∑ n ∈ Mrange (Xtr T), T1 w T k₁ k₂ m n - ∑' n : ℤ, T2 w T k₁ k₂ m n‖
        ≤ C * (Real.log T ^ 3 / ((m : ℝ) * k₁) + Real.log T ^ 4 / ((k₂ : ℝ) * T)
          + Real.log T ^ 3 * Real.sqrt (Xtr T) / (T * Real.sqrt ((m : ℝ) * k₁ * k₂))) := by
  obtain ⟨Cn, Tn, hn⟩ := sum_near_le w
  obtain ⟨Cf, Tf, hf⟩ := sum_far_T1_le w
  obtain ⟨Ct, Tt, ht⟩ := tsum_far_T2_le w
  obtain ⟨Ts, hs⟩ := summable_T2 w
  refine ⟨|Cn| + |Cf| + |Ct|, max (max (max Tn Tf) (max Tt Ts)) 3, ?_⟩
  intro T hT k₁ k₂ h1 h1T h2 h2T m hm
  have hTn : Tn ≤ T :=
    (le_max_left _ _).trans ((le_max_left _ _).trans ((le_max_left _ _).trans hT))
  have hTf : Tf ≤ T :=
    (le_max_right _ _).trans ((le_max_left _ _).trans ((le_max_left _ _).trans hT))
  have hTt : Tt ≤ T :=
    (le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_left _ _).trans hT))
  have hTs : Ts ≤ T :=
    (le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_left _ _).trans hT))
  have hT3 : 3 ≤ T := (le_max_right _ _).trans hT
  have hT0 : 0 < T := by linarith
  have hL : 1 ≤ Real.log T := one_le_log hT3
  have hL0 : 0 ≤ Real.log T := by linarith
  have hm1 : 1 ≤ m := (Finset.mem_Icc.mp hm).1
  have a1 : (0 : ℝ) < k₁ := by exact_mod_cast h1
  have a2 : (0 : ℝ) < k₂ := by exact_mod_cast h2
  have a3 : (0 : ℝ) < m := by exact_mod_cast hm1
  have hA := LI.Am_pos (k₁ := k₁) (k₂ := k₂) h1 h2 hm1
  have hX := Xtr_pos hT0
  obtain ⟨hsplit, hfarnorm⟩ := LI.tsum_T2_split w hA (hs T hTs k₁ k₂ m h1 h2 hm1)
  have hnear := hn T hTn k₁ k₂ h1 h1T h2 h2T m hm
  have hfar1 := hf T hTf k₁ k₂ h1 h1T h2 h2T m hm
  have hfar2 := ht T hTt k₁ k₂ h1 h1T h2 h2T m hm
  rw [LI.sum_T1_split w hT0 k₁ k₂ m (Am k₁ k₂ m), hsplit]
  set a : ℝ := Real.log T ^ 3 / ((m : ℝ) * k₁) with ha
  set b : ℝ := Real.log T ^ 4 / ((k₂ : ℝ) * T) with hb
  set c : ℝ := Real.log T ^ 3 * Real.sqrt (Xtr T) / (T * Real.sqrt ((m : ℝ) * k₁ * k₂)) with hc
  have ha0 : 0 ≤ a := by positivity
  have hb0 : 0 ≤ b := by positivity
  have hc0 : 0 ≤ c := by positivity
  have e1 : ∑ n ∈ nearSet (Am k₁ k₂ m), T1 w T k₁ k₂ m n
        + ∑ n ∈ (Mrange (Xtr T)).filter (fun n => n ∉ nearSet (Am k₁ k₂ m)), T1 w T k₁ k₂ m n
        - (∑ n ∈ nearSet (Am k₁ k₂ m), T2 w T k₁ k₂ m (n : ℤ)
          + ∑' n : ℤ, (if |(n : ℝ) - Am k₁ k₂ m| ≤ Am k₁ k₂ m / 2 then 0
              else T2 w T k₁ k₂ m n))
      = ∑ n ∈ nearSet (Am k₁ k₂ m), (T1 w T k₁ k₂ m n - T2 w T k₁ k₂ m (n : ℤ))
        + ∑ n ∈ (Mrange (Xtr T)).filter (fun n => n ∉ nearSet (Am k₁ k₂ m)), T1 w T k₁ k₂ m n
        - ∑' n : ℤ, (if |(n : ℝ) - Am k₁ k₂ m| ≤ Am k₁ k₂ m / 2 then 0
              else T2 w T k₁ k₂ m n) := by
    rw [Finset.sum_sub_distrib]
    ring
  rw [e1]
  have n1 : ‖∑ n ∈ nearSet (Am k₁ k₂ m), (T1 w T k₁ k₂ m n - T2 w T k₁ k₂ m (n : ℤ))‖
      ≤ |Cn| * (a + b) :=
    (norm_sum_le _ _).trans (hnear.trans
      (mul_le_mul_of_nonneg_right (le_abs_self Cn) (by positivity)))
  have n2 : ‖∑ n ∈ (Mrange (Xtr T)).filter (fun n => n ∉ nearSet (Am k₁ k₂ m)),
      T1 w T k₁ k₂ m n‖ ≤ |Cf| * c := by
    refine (norm_sum_le _ _).trans (hfar1.trans ?_)
    have e : Cf * Real.log T ^ 3 * Real.sqrt (Xtr T) / (T * Real.sqrt ((m : ℝ) * k₁ * k₂))
        = Cf * c := by
      rw [hc]
      ring
    rw [e]
    exact mul_le_mul_of_nonneg_right (le_abs_self Cf) hc0
  have n3 : ‖∑' n : ℤ, (if |(n : ℝ) - Am k₁ k₂ m| ≤ Am k₁ k₂ m / 2 then 0
      else T2 w T k₁ k₂ m n)‖ ≤ |Ct| * (a + b) := by
    refine hfarnorm.trans (hfar2.trans ?_)
    have h3 : Real.log T ^ 3 * (1 / ((m : ℝ) * k₁) + 1 / (k₂ : ℝ)) / T ≤ a + b := by
      have h4 : Real.log T ^ 3 * (1 / ((m : ℝ) * k₁) + 1 / (k₂ : ℝ)) / T
          = a / T + Real.log T ^ 3 / ((k₂ : ℝ) * T) := by
        rw [ha]
        field_simp
      have h5 : a / T ≤ a := div_le_self ha0 (by linarith)
      have h6 : Real.log T ^ 3 / ((k₂ : ℝ) * T) ≤ b := by
        rw [hb]
        apply div_le_div_of_nonneg_right _ (by positivity)
        calc Real.log T ^ 3 = Real.log T ^ 3 * 1 := (mul_one _).symm
          _ ≤ Real.log T ^ 3 * Real.log T := mul_le_mul_of_nonneg_left hL (by positivity)
          _ = Real.log T ^ 4 := by ring
      linarith
    have h7 : Ct * Real.log T ^ 3 * (1 / ((m : ℝ) * k₁) + 1 / (k₂ : ℝ)) / T
        = Ct * (Real.log T ^ 3 * (1 / ((m : ℝ) * k₁) + 1 / (k₂ : ℝ)) / T) := by ring
    rw [h7]
    have h8 : 0 ≤ Real.log T ^ 3 * (1 / ((m : ℝ) * k₁) + 1 / (k₂ : ℝ)) / T := by positivity
    calc Ct * (Real.log T ^ 3 * (1 / ((m : ℝ) * k₁) + 1 / (k₂ : ℝ)) / T)
        ≤ |Ct| * (Real.log T ^ 3 * (1 / ((m : ℝ) * k₁) + 1 / (k₂ : ℝ)) / T) :=
          mul_le_mul_of_nonneg_right (le_abs_self Ct) h8
      _ ≤ |Ct| * (a + b) := mul_le_mul_of_nonneg_left h3 (abs_nonneg _)
  refine (norm_sub_le _ _).trans ?_
  refine (add_le_add ((norm_add_le _ _).trans (add_le_add n1 n2)) n3).trans ?_
  have p1 : 0 ≤ |Cn| * c := by positivity
  have p2 : 0 ≤ |Cf| * (a + b) := by positivity
  have p3 : 0 ≤ |Ct| * c := by positivity
  nlinarith
theorem sum_Mrange_le {T : ℝ} (hT : 4 ≤ T) :
    ∑ m ∈ Mrange (Xtr T), 1 / (m : ℝ) ≤ 3 * Real.log T ∧
    ((Mrange (Xtr T)).card : ℝ) ≤ 2 * Xtr T ∧
    ∑ m ∈ Mrange (Xtr T), 1 / Real.sqrt m ≤ 3 * Real.sqrt (Xtr T) :=
  LI.sum_Mrange_le hT
theorem MM0_sub_Ut_le (w : Weight) : ∃ C T₀ : ℝ, ∀ T : ℝ, T₀ ≤ T → ∀ k₁ k₂ : ℕ, 1 ≤ k₁ →
    (k₁ : ℝ) ≤ T → 1 ≤ k₂ → (k₂ : ℝ) ≤ T →
      ‖MM0 w T k₁ k₂ - Ut w T k₁ k₂‖
        ≤ C * Real.log T ^ 4 * (1 / (k₁ : ℝ) + Xtr T / ((k₂ : ℝ) * T)
          + Xtr T / (T * Real.sqrt ((k₁ : ℝ) * k₂))) := by
  obtain ⟨C, T₀, h⟩ := row_diff_le w
  refine ⟨3 * |C|, max T₀ 4, fun T hT k₁ k₂ h1 h1T h2 h2T => ?_⟩
  have hT0' : T₀ ≤ T := (le_max_left _ _).trans hT
  have hT4 : 4 ≤ T := (le_max_right _ _).trans hT
  have hT0 : 0 < T := by linarith
  have hL : 1 ≤ Real.log T := one_le_log (by linarith)
  have hL0 : 0 ≤ Real.log T := by linarith
  have a1 : (0 : ℝ) < k₁ := by exact_mod_cast h1
  have a2 : (0 : ℝ) < k₂ := by exact_mod_cast h2
  have hX := Xtr_pos hT0
  have hK : 0 < Real.sqrt ((k₁ : ℝ) * k₂) := Real.sqrt_pos.mpr (by positivity)
  obtain ⟨hs1, hs2, hs3⟩ := sum_Mrange_le hT4
  have hsX : Real.sqrt (Xtr T) * Real.sqrt (Xtr T) = Xtr T := Real.mul_self_sqrt hX.le
  have S1 : ∑ m ∈ Mrange (Xtr T), Real.log T ^ 3 / ((m : ℝ) * k₁)
      ≤ Real.log T ^ 3 / (k₁ : ℝ) * (3 * Real.log T) := by
    have e : ∑ m ∈ Mrange (Xtr T), Real.log T ^ 3 / ((m : ℝ) * k₁)
        = Real.log T ^ 3 / (k₁ : ℝ) * ∑ m ∈ Mrange (Xtr T), 1 / (m : ℝ) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro m _
      rw [div_mul_div_comm, mul_one, mul_comm (k₁ : ℝ)]
    rw [e]
    exact mul_le_mul_of_nonneg_left hs1 (by positivity)
  have S2 : ∑ _m ∈ Mrange (Xtr T), Real.log T ^ 4 / ((k₂ : ℝ) * T)
      ≤ 2 * Xtr T * (Real.log T ^ 4 / ((k₂ : ℝ) * T)) := by
    rw [Finset.sum_const, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right hs2 (by positivity)
  have S3 : ∑ m ∈ Mrange (Xtr T),
      Real.log T ^ 3 * Real.sqrt (Xtr T) / (T * Real.sqrt ((m : ℝ) * k₁ * k₂))
      ≤ Real.log T ^ 3 * Real.sqrt (Xtr T) / (T * Real.sqrt ((k₁ : ℝ) * k₂))
        * (3 * Real.sqrt (Xtr T)) := by
    have e : ∑ m ∈ Mrange (Xtr T),
        Real.log T ^ 3 * Real.sqrt (Xtr T) / (T * Real.sqrt ((m : ℝ) * k₁ * k₂))
        = Real.log T ^ 3 * Real.sqrt (Xtr T) / (T * Real.sqrt ((k₁ : ℝ) * k₂))
          * ∑ m ∈ Mrange (Xtr T), 1 / Real.sqrt m := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro m _
      rw [mul_assoc (m : ℝ), Real.sqrt_mul (Nat.cast_nonneg m), div_mul_div_comm, mul_one]
      congr 1
      ring
    rw [e]
    exact mul_le_mul_of_nonneg_left hs3 (by positivity)
  unfold MM0 Ut
  rw [← Finset.sum_sub_distrib]
  calc ‖∑ m ∈ Mrange (Xtr T),
        (∑ n ∈ Mrange (Xtr T), T1 w T k₁ k₂ m n - ∑' n : ℤ, T2 w T k₁ k₂ m n)‖
      ≤ ∑ m ∈ Mrange (Xtr T),
          ‖∑ n ∈ Mrange (Xtr T), T1 w T k₁ k₂ m n - ∑' n : ℤ, T2 w T k₁ k₂ m n‖ :=
        norm_sum_le _ _
    _ ≤ ∑ m ∈ Mrange (Xtr T), |C| * (Real.log T ^ 3 / ((m : ℝ) * k₁)
          + Real.log T ^ 4 / ((k₂ : ℝ) * T)
          + Real.log T ^ 3 * Real.sqrt (Xtr T) / (T * Real.sqrt ((m : ℝ) * k₁ * k₂))) := by
        apply Finset.sum_le_sum
        intro m hm
        refine (h T hT0' k₁ k₂ h1 h1T h2 h2T m hm).trans
          (mul_le_mul_of_nonneg_right (le_abs_self C) ?_)
        have hm1 : 1 ≤ m := (Finset.mem_Icc.mp hm).1
        have a3 : (0 : ℝ) < m := by exact_mod_cast hm1
        positivity
    _ = |C| * (∑ m ∈ Mrange (Xtr T), Real.log T ^ 3 / ((m : ℝ) * k₁)
          + ∑ _m ∈ Mrange (Xtr T), Real.log T ^ 4 / ((k₂ : ℝ) * T)
          + ∑ m ∈ Mrange (Xtr T),
            Real.log T ^ 3 * Real.sqrt (Xtr T) / (T * Real.sqrt ((m : ℝ) * k₁ * k₂))) := by
        rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_add_distrib]
    _ ≤ |C| * (Real.log T ^ 3 / (k₁ : ℝ) * (3 * Real.log T)
          + 2 * Xtr T * (Real.log T ^ 4 / ((k₂ : ℝ) * T))
          + Real.log T ^ 3 * Real.sqrt (Xtr T) / (T * Real.sqrt ((k₁ : ℝ) * k₂))
            * (3 * Real.sqrt (Xtr T))) :=
        mul_le_mul_of_nonneg_left (add_le_add (add_le_add S1 S2) S3) (abs_nonneg _)
    _ = |C| * (3 * Real.log T ^ 4 * (1 / (k₁ : ℝ))
          + 2 * Real.log T ^ 4 * (Xtr T / ((k₂ : ℝ) * T))
          + 3 * Real.log T ^ 3 * (Xtr T / (T * Real.sqrt ((k₁ : ℝ) * k₂)))) := by
        have e3 : Real.log T ^ 3 * Real.sqrt (Xtr T) / (T * Real.sqrt ((k₁ : ℝ) * k₂))
            * (3 * Real.sqrt (Xtr T))
            = 3 * Real.log T ^ 3 * (Real.sqrt (Xtr T) * Real.sqrt (Xtr T)
              / (T * Real.sqrt ((k₁ : ℝ) * k₂))) := by ring
        rw [e3, hsX]
        ring
    _ ≤ 3 * |C| * Real.log T ^ 4 * (1 / (k₁ : ℝ) + Xtr T / ((k₂ : ℝ) * T)
          + Xtr T / (T * Real.sqrt ((k₁ : ℝ) * k₂))) := by
        have q1 : 0 ≤ 1 / (k₁ : ℝ) := by positivity
        have q2 : 0 ≤ Xtr T / ((k₂ : ℝ) * T) := by positivity
        have q3 : 0 ≤ Xtr T / (T * Real.sqrt ((k₁ : ℝ) * k₂)) := by positivity
        have q4 : Real.log T ^ 3 ≤ Real.log T ^ 4 := by
          calc Real.log T ^ 3 = Real.log T ^ 3 * 1 := (mul_one _).symm
            _ ≤ Real.log T ^ 3 * Real.log T := mul_le_mul_of_nonneg_left hL (by positivity)
            _ = Real.log T ^ 4 := by ring
        have q5 : 0 ≤ Real.log T ^ 4 := by positivity
        have r2 : 2 * Real.log T ^ 4 * (Xtr T / ((k₂ : ℝ) * T))
            ≤ 3 * Real.log T ^ 4 * (Xtr T / ((k₂ : ℝ) * T)) :=
          mul_le_mul_of_nonneg_right (by linarith) q2
        have r3 : 3 * Real.log T ^ 3 * (Xtr T / (T * Real.sqrt ((k₁ : ℝ) * k₂)))
            ≤ 3 * Real.log T ^ 4 * (Xtr T / (T * Real.sqrt ((k₁ : ℝ) * k₂))) :=
          mul_le_mul_of_nonneg_right (by linarith) q3
        have r4 := mul_le_mul_of_nonneg_left (add_le_add (add_le_add (le_refl
          (3 * Real.log T ^ 4 * (1 / (k₁ : ℝ)))) r2) r3) (abs_nonneg C)
        refine r4.trans (le_of_eq ?_)
        ring
end BHB.M2
end
end Src_BHB_MainT2_Linear
section Src_BHB_MainT2_PoissonLin
open MeasureTheory Complex Filter
open scoped BigOperators Real FourierTransform
noncomputable section
namespace BHB.M2
open BHB.Red
def phiP (w : Weight) (T A : ℝ) (x : ℝ) : ℂ :=
  ((2 * π * A : ℝ) : ℂ) * (e (-(x * A)) * (H0 w T (2 * π * A * x) : ℂ))
theorem continuous_phiP (w : Weight) (T A : ℝ) : Continuous (phiP w T A) := by
  unfold phiP
  refine continuous_const.mul (Continuous.mul ?_ ?_)
  · unfold e
    fun_prop
  · exact Complex.continuous_ofReal.comp ((continuous_H0 w T).comp (by fun_prop))
set_option linter.unusedVariables false in
theorem fourier_phiP (w : Weight) {T A : ℝ} (hT : 0 < T) (hA : 0 < A) (ξ : ℝ) :
    𝓕 (phiP w T A) ξ = G0 w T ((A + ξ) / A) := by
  rw [Real.fourier_real_eq_integral_exp_smul]
  have hc : 0 < 2 * π * A := by positivity
  have hAc : (A : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hA.ne'
  set g : ℝ → ℂ := fun t => ((2 * π * A : ℝ) : ℂ)
    * ((H0 w T t : ℂ) * cexp (-(I * (t : ℂ) * (((A + ξ) / A : ℝ) : ℂ)))) with hg
  have h1 : ∀ x : ℝ, cexp (((-2 * π * x * ξ : ℝ) : ℂ) * I) • phiP w T A x
      = g (2 * π * A * x) := by
    intro x
    have h2 : cexp (((-2 * π * x * ξ : ℝ) : ℂ) * I) * cexp (2 * π * I * ((-(x * A) : ℝ) : ℂ))
        = cexp (-(I * ((2 * π * A * x : ℝ) : ℂ) * (((A + ξ) / A : ℝ) : ℂ))) := by
      rw [← Complex.exp_add]
      congr 1
      push_cast
      field_simp
      ring
    rw [hg]
    simp only
    rw [← h2]
    unfold phiP e
    rw [smul_eq_mul]
    ring
  rw [integral_congr_ae (Filter.Eventually.of_forall h1),
    MeasureTheory.Measure.integral_comp_mul_left g (2 * π * A), hg, integral_const_mul,
    abs_of_pos (inv_pos.mpr hc), Complex.real_smul]
  unfold G0
  rw [← mul_assoc, ← Complex.ofReal_mul, inv_mul_cancel₀ hc.ne', Complex.ofReal_one, one_mul]
theorem isBigO_phiP (w : Weight) : ∃ T₀ : ℝ, ∀ T : ℝ, T₀ ≤ T → ∀ A : ℝ, 0 < A →
    (phiP w T A) =O[cocompact ℝ] (fun x : ℝ => |x| ^ (-(2 : ℝ))) ∧
    (𝓕 (phiP w T A)) =O[cocompact ℝ] (fun x : ℝ => |x| ^ (-(2 : ℝ))) := by
  obtain ⟨C₁, T₁, hC₁, h₁⟩ := H0_decay w 2
  obtain ⟨C₂, T₂, h₂⟩ := norm_G0_le w
  refine ⟨max (max T₁ T₂) 3, fun T hT A hA => ?_⟩
  have hT1 : T₁ ≤ T := (le_max_left _ _).trans ((le_max_left _ _).trans hT)
  have hT2 : T₂ ≤ T := (le_max_right _ _).trans ((le_max_left _ _).trans hT)
  have hT3 : (3 : ℝ) ≤ T := (le_max_right _ _).trans hT
  have hT0 : 0 < T := by linarith
  have hL : 0 < Real.log T := Real.log_pos (by linarith)
  have hpow : ∀ x : ℝ, ‖|x| ^ (-(2 : ℝ))‖ = (|x| ^ 2)⁻¹ := by
    intro x
    rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg x) _),
      Real.rpow_neg (abs_nonneg x), Real.rpow_two]
  constructor
  · refine Asymptotics.IsBigO.of_bound (C₁ * Real.log T * T ^ 2 / (2 * π * A))
      (Filter.Eventually.of_forall fun x => ?_)
    rw [hpow]
    have hn : ‖phiP w T A x‖ = 2 * π * A * |H0 w T (2 * π * A * x)| := by
      unfold phiP
      rw [norm_mul, norm_mul, norm_e, one_mul, Complex.norm_real, Complex.norm_real,
        Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (by positivity)]
    rw [hn]
    rcases eq_or_ne x 0 with rfl | hx
    · rw [mul_zero, H0_zero, abs_zero, mul_zero]
      positivity
    · have hx' : 0 < |x| := abs_pos.mpr hx
      have h := h₁ T hT1 (2 * π * A * x)
      have habs : |2 * π * A * x| = 2 * π * A * |x| := by
        rw [abs_mul, abs_of_pos (by positivity)]
      rw [habs] at h
      have hu : (2 * π * A * |x| / T) ^ 2 ≤ (1 + 2 * π * A * |x| / T) ^ 2 :=
        pow_le_pow_left₀ (by positivity) (by linarith) 2
      have h3 : C₁ * Real.log T / (1 + 2 * π * A * |x| / T) ^ 2
          ≤ C₁ * Real.log T / (2 * π * A * |x| / T) ^ 2 :=
        div_le_div_of_nonneg_left (by positivity) (by positivity) hu
      calc 2 * π * A * |H0 w T (2 * π * A * x)|
          ≤ 2 * π * A * (C₁ * Real.log T / (2 * π * A * |x| / T) ^ 2) :=
            mul_le_mul_of_nonneg_left (h.trans h3) (by positivity)
        _ = C₁ * Real.log T * T ^ 2 / (2 * π * A) * (|x| ^ 2)⁻¹ := by
            field_simp
  · have hF : 𝓕 (phiP w T A) = fun ξ => G0 w T ((A + ξ) / A) :=
      funext fun ξ => fourier_phiP w hT0 hA ξ
    rw [hF]
    refine Asymptotics.IsBigO.of_bound (|C₂| * Real.log T * (4 * A ^ 2) / T) ?_
    have key : ∀ ξ : ℝ, 2 * A ≤ |ξ| → ‖G0 w T ((A + ξ) / A)‖
        ≤ |C₂| * Real.log T * (4 * A ^ 2) / T * ‖|ξ| ^ (-(2 : ℝ))‖ := by
      intro ξ hξ
      rw [hpow]
      have hξ0 : 0 < |ξ| := by linarith
      have h := h₂ T hT2 ((A + ξ) / A)
      have hlam : |ξ| / (2 * A) ≤ |(A + ξ) / A| := by
        rw [abs_div, abs_of_pos hA, div_le_div_iff₀ (by positivity) hA]
        have h4 := abs_add_le (A + ξ) (-A)
        rw [show A + ξ + -A = ξ by ring, abs_neg, abs_of_pos hA] at h4
        nlinarith
      have hu : (T * (|ξ| / (2 * A))) ^ 2 ≤ (1 + T * |(A + ξ) / A|) ^ 2 := by
        apply pow_le_pow_left₀ (by positivity)
        have := mul_le_mul_of_nonneg_left hlam hT0.le
        linarith
      have h5 : C₂ * Real.log T * T ≤ |C₂| * Real.log T * T :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_abs_self C₂) hL.le) hT0.le
      calc ‖G0 w T ((A + ξ) / A)‖ ≤ C₂ * Real.log T * T / (1 + T * |(A + ξ) / A|) ^ 2 := h
        _ ≤ |C₂| * Real.log T * T / (1 + T * |(A + ξ) / A|) ^ 2 :=
            div_le_div_of_nonneg_right h5 (by positivity)
        _ ≤ |C₂| * Real.log T * T / (T * (|ξ| / (2 * A))) ^ 2 :=
            div_le_div_of_nonneg_left (by positivity) (by positivity) hu
        _ = |C₂| * Real.log T * (4 * A ^ 2) / T * (|ξ| ^ 2)⁻¹ := by
            field_simp
            ring
    rw [cocompact_eq_atBot_atTop, Filter.eventually_sup]
    constructor
    · filter_upwards [Filter.eventually_le_atBot (-(2 * A))] with ξ hξ
      apply key
      rw [abs_of_nonpos (by linarith)]
      linarith
    · filter_upwards [Filter.eventually_ge_atTop (2 * A)] with ξ hξ
      apply key
      rw [abs_of_nonneg (by linarith)]
      exact hξ
theorem poisson_G0 (w : Weight) : ∃ T₀ : ℝ, ∀ T : ℝ, T₀ ≤ T → ∀ A : ℝ, 0 < A →
    Summable (fun n : ℤ => G0 w T ((A - (n : ℝ)) / A)) ∧
    Summable (fun j : ℤ => e (-((j : ℝ) * A)) * (H0 w T (2 * π * A * j) : ℂ)) ∧
    ∑' n : ℤ, G0 w T ((A - (n : ℝ)) / A)
      = ((2 * π * A : ℝ) : ℂ) * ∑' j : ℤ, e (-((j : ℝ) * A)) * (H0 w T (2 * π * A * j) : ℂ) := by
  obtain ⟨T₀, h₀⟩ := isBigO_phiP w
  refine ⟨max T₀ 1, fun T hT A hA => ?_⟩
  have hT0 : 0 < T := lt_of_lt_of_le one_pos ((le_max_right _ _).trans hT)
  obtain ⟨hO1, hO2⟩ := h₀ T ((le_max_left _ _).trans hT) A hA
  have hb : (1 : ℝ) < 2 := by norm_num
  have hc : (((2 * π * A : ℝ) : ℂ)) ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
  have hs1 : Summable (fun n : ℤ => phiP w T A (n : ℝ)) :=
    summable_of_isBigO (Real.summable_abs_int_rpow hb) (hO1.comp_tendsto Int.tendsto_coe_cofinite)
  have hs2 : Summable (fun n : ℤ => 𝓕 (phiP w T A) (n : ℝ)) :=
    summable_of_isBigO (Real.summable_abs_int_rpow hb) (hO2.comp_tendsto Int.tendsto_coe_cofinite)
  have hP := Real.tsum_eq_tsum_fourier_of_rpow_decay (continuous_phiP w T A) hb hO1 hO2 0
  simp only [zero_add, QuotientAddGroup.mk_zero, fourier_eval_zero, mul_one] at hP
  have hF : ∀ n : ℤ, 𝓕 (phiP w T A) (n : ℝ) = G0 w T ((A + (n : ℝ)) / A) :=
    fun n => fourier_phiP w hT0 hA n
  have hneg : ∀ n : ℤ, G0 w T ((A - (n : ℝ)) / A)
      = (fun n : ℤ => 𝓕 (phiP w T A) (n : ℝ)) (Equiv.neg ℤ n) := by
    intro n
    simp only [Equiv.neg_apply]
    rw [hF, Int.cast_neg, ← sub_eq_add_neg]
  have hsG : Summable (fun n : ℤ => G0 w T ((A - (n : ℝ)) / A)) := by
    rw [funext hneg]
    exact (Equiv.neg ℤ).summable_iff.mpr hs2
  have hsH : Summable (fun j : ℤ => e (-((j : ℝ) * A)) * (H0 w T (2 * π * A * j) : ℂ)) := by
    have := hs1.mul_left (((2 * π * A : ℝ) : ℂ))⁻¹
    refine this.congr fun j => ?_
    unfold phiP
    rw [← mul_assoc, inv_mul_cancel₀ hc, one_mul]
  refine ⟨hsG, hsH, ?_⟩
  rw [funext hneg, (Equiv.neg ℤ).tsum_eq (fun n : ℤ => 𝓕 (phiP w T A) (n : ℝ)), ← hP,
    ← tsum_mul_left]
  rfl
theorem Ut_eq (w : Weight) : ∃ T₀ : ℝ, ∀ T : ℝ, T₀ ≤ T → ∀ k₁ k₂ : ℕ, 1 ≤ k₁ → 1 ≤ k₂ →
    Ut w T k₁ k₂ = ((2 * π / (k₂ : ℝ) : ℝ) : ℂ) * ∑ m ∈ Mrange (Xtr T),
      ((dco (Xtr T) m * Real.log (Am k₁ k₂ m) * vcut (Am k₁ k₂ m / Xtr T) : ℝ) : ℂ)
        * ∑' j : ℤ, e (-((j : ℝ) * Am k₁ k₂ m)) * (H0 w T (2 * π * Am k₁ k₂ m * j) : ℂ) := by
  obtain ⟨T₀, h₀⟩ := poisson_G0 w
  refine ⟨T₀, fun T hT k₁ k₂ h1 h2 => ?_⟩
  unfold Ut
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun m hm => ?_
  have hm1 : 1 ≤ m := by
    unfold Mrange at hm
    exact (Finset.mem_Icc.mp hm).1
  have hk1 : (0 : ℝ) < k₁ := by exact_mod_cast h1
  have hk2 : (0 : ℝ) < k₂ := by exact_mod_cast h2
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm1
  have hA : 0 < Am k₁ k₂ m := by unfold Am; positivity
  obtain ⟨_, _, hP⟩ := h₀ T hT (Am k₁ k₂ m) hA
  unfold T2
  rw [tsum_mul_left, hP]
  have hk2c : (k₂ : ℂ) ≠ 0 := by exact_mod_cast hk2.ne'
  have hAc : (Am k₁ k₂ m : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hA.ne'
  generalize ∑' j : ℤ, e (-((j : ℝ) * Am k₁ k₂ m)) * (H0 w T (2 * π * Am k₁ k₂ m * j) : ℂ) = S
  push_cast
  field_simp
namespace PL
theorem abs_al_le {c B : ℝ} {m : ℕ} (hm : 1 ≤ m) (hc : |c| ≤ B) :
    |al c m| ≤ (1 + B) * (m : ℝ) ^ 2 := by
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hl0 : 0 ≤ Real.log (m : ℝ) := Real.log_nonneg hm1
  have hl1 : Real.log (m : ℝ) ≤ m := Real.log_le_self (by linarith)
  have hB : 0 ≤ B := (abs_nonneg c).trans hc
  have h2 : |Real.log (m : ℝ) + c| ≤ (1 + B) * m := by
    calc |Real.log (m : ℝ) + c| ≤ |Real.log (m : ℝ)| + |c| := abs_add_le _ _
      _ ≤ m + B := by rw [abs_of_nonneg hl0]; linarith
      _ ≤ (1 + B) * m := by nlinarith
  unfold al
  rw [abs_mul, abs_of_nonneg hl0]
  calc Real.log (m : ℝ) * |Real.log (m : ℝ) + c| ≤ (m : ℝ) * ((1 + B) * m) :=
        mul_le_mul hl1 h2 (abs_nonneg _) (by linarith)
    _ = (1 + B) * (m : ℝ) ^ 2 := by ring
theorem al_zero (c : ℝ) : al c ((0 : ℕ) : ℝ) = 0 := by
  unfold al
  simp
theorem tsum_H0_aux (w : Weight) (N : ℕ) (hN : 2 ≤ N) : ∃ C T₀ : ℝ, 0 ≤ C ∧ ∀ T : ℝ, T₀ ≤ T →
    ∀ x : ℝ, 0 < x → Summable (fun j : ℤ => |H0 w T (2 * π * x * j)|) ∧
      ∑' j : ℤ, |H0 w T (2 * π * x * j)| ≤ C * Real.log T * (T / x) ^ N := by
  obtain ⟨C₁, T₁, hC₁, h₁⟩ := H0_decay w N
  have hS : Summable (fun j : ℤ => 1 / (j : ℝ) ^ 2) :=
    Real.summable_one_div_int_pow.mpr (by norm_num)
  have hS0 : 0 ≤ ∑' j : ℤ, 1 / (j : ℝ) ^ 2 := tsum_nonneg fun j => by positivity
  refine ⟨C₁ * ∑' j : ℤ, 1 / (j : ℝ) ^ 2, max T₁ 3, mul_nonneg hC₁ hS0, fun T hT x hx => ?_⟩
  have hT1 : T₁ ≤ T := (le_max_left _ _).trans hT
  have hT3 : (3 : ℝ) ≤ T := (le_max_right _ _).trans hT
  have hT0 : 0 < T := by linarith
  have hL : 0 < Real.log T := Real.log_pos (by linarith)
  have hterm : ∀ j : ℤ, |H0 w T (2 * π * x * j)|
      ≤ C₁ * Real.log T * (T / x) ^ N * (1 / (j : ℝ) ^ 2) := by
    intro j
    rcases eq_or_ne j 0 with rfl | hj
    · rw [Int.cast_zero, mul_zero, H0_zero, abs_zero]
      positivity
    · have ha : 1 ≤ |(j : ℝ)| := by
        rw [← Int.cast_abs]
        exact_mod_cast Int.one_le_abs hj
      have h := h₁ T hT1 (2 * π * x * j)
      have habs : |2 * π * x * (j : ℝ)| = 2 * π * x * |(j : ℝ)| := by
        rw [abs_mul, abs_of_pos (by positivity)]
      rw [habs] at h
      have hj2 : (j : ℝ) ^ 2 = |(j : ℝ)| ^ 2 := (sq_abs _).symm
      rw [hj2]
      generalize |(j : ℝ)| = a at ha h ⊢
      have ha0 : 0 < a := by linarith
      have hu : (x * a / T) ^ N ≤ (1 + 2 * π * x * a / T) ^ N := by
        apply pow_le_pow_left₀ (by positivity)
        have : x * a / T ≤ 2 * π * x * a / T := by
          apply div_le_div_of_nonneg_right _ hT0.le
          nlinarith [Real.pi_gt_three, mul_pos hx ha0]
        linarith
      have h3 : C₁ * Real.log T / (1 + 2 * π * x * a / T) ^ N
          ≤ C₁ * Real.log T / (x * a / T) ^ N :=
        div_le_div_of_nonneg_left (by positivity) (by positivity) hu
      have h4 : a ^ 2 ≤ a ^ N := pow_le_pow_right₀ ha hN
      calc |H0 w T (2 * π * x * j)| ≤ C₁ * Real.log T / (x * a / T) ^ N := h.trans h3
        _ = C₁ * Real.log T * (T / x) ^ N * (1 / a ^ N) := by
            rw [div_pow, div_pow, mul_pow]
            field_simp
        _ ≤ C₁ * Real.log T * (T / x) ^ N * (1 / a ^ 2) := by
            apply mul_le_mul_of_nonneg_left _ (by positivity)
            exact one_div_le_one_div_of_le (by positivity) h4
  have hsum : Summable (fun j : ℤ => |H0 w T (2 * π * x * j)|) :=
    Summable.of_nonneg_of_le (fun j => abs_nonneg _) hterm (hS.mul_left _)
  refine ⟨hsum, ?_⟩
  calc ∑' j : ℤ, |H0 w T (2 * π * x * j)|
      ≤ ∑' j : ℤ, C₁ * Real.log T * (T / x) ^ N * (1 / (j : ℝ) ^ 2) :=
        Summable.tsum_le_tsum hterm hsum (hS.mul_left _)
    _ = C₁ * (∑' j : ℤ, 1 / (j : ℝ) ^ 2) * Real.log T * (T / x) ^ N := by
        rw [tsum_mul_left]
        ring
end PL
theorem summable_Vsum (w : Weight) : ∃ T₀ : ℝ, ∀ T : ℝ, T₀ ≤ T → ∀ β : ℝ, 0 < β →
    (∀ m : ℕ, Summable (fun j : ℤ => (al (Real.log β) m : ℂ) * e (-((j : ℝ) * m * β))
      * (H0 w T (2 * π * β * m * j) : ℂ))) ∧
    Summable (fun m : ℕ => ∑' j : ℤ, (al (Real.log β) m : ℂ) * e (-((j : ℝ) * m * β))
      * (H0 w T (2 * π * β * m * j) : ℂ)) := by
  obtain ⟨C, T₀, hC, h⟩ := PL.tsum_H0_aux w 4 (by norm_num)
  refine ⟨max T₀ 3, fun T hT β hβ => ?_⟩
  have hT1 : T₀ ≤ T := (le_max_left _ _).trans hT
  have hT3 : (3 : ℝ) ≤ T := (le_max_right _ _).trans hT
  have hT0 : 0 < T := by linarith
  have hL : 0 < Real.log T := Real.log_pos (by linarith)
  generalize Real.log β = c
  have hnorm : ∀ (m : ℕ) (j : ℤ), ‖(al c m : ℂ) * e (-((j : ℝ) * m * β))
      * (H0 w T (2 * π * β * m * j) : ℂ)‖ = |al c m| * |H0 w T (2 * π * (β * m) * j)| := by
    intro m j
    rw [norm_mul, norm_mul, norm_e, mul_one, Complex.norm_real, Complex.norm_real,
      Real.norm_eq_abs, Real.norm_eq_abs,
      show 2 * π * β * (m : ℝ) * (j : ℝ) = 2 * π * (β * m) * j by ring]
  have hin : ∀ m : ℕ, 1 ≤ m →
      Summable (fun j : ℤ => |al c m| * |H0 w T (2 * π * (β * m) * j)|) := by
    intro m hm
    have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
    exact ((h T hT1 (β * m) (by positivity)).1).mul_left _
  have hinner : ∀ m : ℕ, Summable (fun j : ℤ => (al c m : ℂ) * e (-((j : ℝ) * m * β))
      * (H0 w T (2 * π * β * m * j) : ℂ)) := by
    intro m
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · simp only [PL.al_zero, Complex.ofReal_zero, zero_mul]
      exact summable_zero
    · exact Summable.of_norm ((hin m hm).congr fun j => (hnorm m j).symm)
  refine ⟨hinner, ?_⟩
  have hS : Summable (fun m : ℕ => (1 + |c|) * (C * Real.log T * (T / β) ^ 4)
      * (1 / (m : ℝ) ^ 2)) :=
    (Real.summable_one_div_nat_pow.mpr (by norm_num)).mul_left _
  refine Summable.of_norm_bounded hS fun m => ?_
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp only [PL.al_zero, Complex.ofReal_zero, zero_mul, tsum_zero, norm_zero]
    positivity
  · have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
    have h1 := norm_tsum_le_tsum_norm ((hin m hm).congr fun j => (hnorm m j).symm)
    rw [tsum_congr (hnorm m), tsum_mul_left] at h1
    have h2 := (h T hT1 (β * m) (by positivity)).2
    have hal : |al c m| ≤ (1 + |c|) * (m : ℝ) ^ 2 := PL.abs_al_le hm le_rfl
    calc ‖∑' j : ℤ, (al c m : ℂ) * e (-((j : ℝ) * m * β)) * (H0 w T (2 * π * β * m * j) : ℂ)‖
        ≤ |al c m| * ∑' j : ℤ, |H0 w T (2 * π * (β * m) * j)| := h1
      _ ≤ (1 + |c|) * (m : ℝ) ^ 2 * (C * Real.log T * (T / (β * m)) ^ 4) :=
          mul_le_mul hal h2 (tsum_nonneg fun j => abs_nonneg _) (by positivity)
      _ = (1 + |c|) * (C * Real.log T * (T / β) ^ 4) * (1 / (m : ℝ) ^ 2) := by
          field_simp
theorem coeff_eq {T : ℝ} {k₁ k₂ m : ℕ} (h1 : 1 ≤ k₁) (h2 : 1 ≤ k₂) (hm : 1 ≤ m) :
    dco (Xtr T) m * Real.log (Am k₁ k₂ m) * vcut (Am k₁ k₂ m / Xtr T)
      = al (Real.log ((k₁ : ℝ) / k₂)) m
        * (vcut ((m : ℝ) / Xtr T) * vcut ((m : ℝ) * ((k₁ : ℝ) / k₂) / Xtr T)) := by
  have hk1 : (0 : ℝ) < k₁ := by exact_mod_cast h1
  have hk2 : (0 : ℝ) < k₂ := by exact_mod_cast h2
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
  have e1 : Am k₁ k₂ m = (m : ℝ) * ((k₁ : ℝ) / k₂) := by unfold Am; ring
  rw [e1, Real.log_mul hm0.ne' (div_pos hk1 hk2).ne']
  unfold dco al
  ring
namespace PL
theorem rpow_facts {θ T : ℝ} (hθ : 0 < θ) (hθ' : θ < 1 / 2) (hT : 1 ≤ T) {n : ℕ}
    (hdn : 10 ≤ (1 / 2 - θ) * n) :
    1 ≤ ymol θ T ∧ ymol θ T ^ 2 ≤ T ∧ 1 ≤ T ^ (1 / 2 - θ)
      ∧ Xtr T = ymol θ T * (T * T ^ (1 / 2 - θ)) ∧ T ^ 10 ≤ (T ^ (1 / 2 - θ)) ^ n := by
  have hT0 : 0 < T := by linarith
  have hd0 : 0 < 1 / 2 - θ := by linarith
  refine ⟨Real.one_le_rpow hT hθ.le, ?_, Real.one_le_rpow hT hd0.le, ?_, ?_⟩
  · unfold ymol
    rw [← Real.rpow_natCast, ← Real.rpow_mul hT0.le]
    calc T ^ (θ * ((2 : ℕ) : ℝ)) ≤ T ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le hT (by push_cast; linarith)
      _ = T := Real.rpow_one T
  · have h1 : T ^ (θ + 1 + (1 / 2 - θ)) = T ^ θ * T ^ (1 : ℝ) * T ^ (1 / 2 - θ) := by
      rw [Real.rpow_add hT0, Real.rpow_add hT0]
    rw [Real.rpow_one] at h1
    unfold Xtr ymol
    rw [← mul_assoc, ← h1]
    congr 1
    ring
  · rw [← Real.rpow_natCast (T ^ (1 / 2 - θ)) n, ← Real.rpow_mul hT0.le]
    calc T ^ 10 = T ^ ((10 : ℕ) : ℝ) := (Real.rpow_natCast T 10).symm
      _ ≤ T ^ ((1 / 2 - θ) * (n : ℝ)) :=
          Real.rpow_le_rpow_of_exponent_le hT (by push_cast; linarith)
theorem mem_Krange {θ T : ℝ} {k : ℕ} (hk : k ∈ Krange θ T) :
    (1 : ℝ) ≤ k ∧ (k : ℝ) ≤ ymol θ T := by
  unfold Krange at hk
  obtain ⟨h1, h2⟩ := Finset.mem_Icc.mp hk
  refine ⟨by exact_mod_cast h1, ?_⟩
  have h0 : 0 ≤ ymol θ T := by
    by_contra h
    rw [Nat.floor_of_nonpos (not_le.mp h).le] at h2
    omega
  exact (Nat.cast_le.mpr h2).trans (Nat.floor_le h0)
theorem beta_facts {y a b : ℝ} (ha : 1 ≤ a) (hay : a ≤ y) (hb : 1 ≤ b) (hby : b ≤ y) :
    0 < a / b ∧ a / b ≤ y ∧ 1 / (a / b) ≤ y := by
  have hy0 : 0 ≤ y := by linarith
  refine ⟨by positivity, ?_, ?_⟩
  · rw [div_le_iff₀ (by linarith)]
    calc a ≤ y * 1 := by linarith
      _ ≤ y * b := mul_le_mul_of_nonneg_left hb hy0
  · rw [one_div_div, div_le_iff₀ (by linarith)]
    calc b ≤ y * 1 := by linarith
      _ ≤ y * a := mul_le_mul_of_nonneg_left ha hy0
theorem abs_log_beta_le {y β T : ℝ} (hβ0 : 0 < β) (hβy : β ≤ y) (hinv : 1 / β ≤ y)
    (hyT : y ≤ T) : |Real.log β| ≤ T := by
  rw [abs_le]
  constructor
  · have h1 := Real.log_le_self (show (0 : ℝ) ≤ 1 / β by positivity)
    rw [one_div, Real.log_inv] at h1
    rw [one_div] at hinv
    linarith
  · have h1 := Real.log_le_self hβ0.le
    linarith
theorem TD_le {X y T D β μ : ℝ} (hX : X = y * (T * D)) (hy1 : 1 ≤ y) (hTD0 : 0 ≤ T * D)
    (hβ0 : 0 < β) (hinv : 1 / β ≤ y) (hμ : 0 ≤ μ) (hcond : ¬(μ ≤ X ∧ μ * β ≤ X)) :
    T * D ≤ β * μ := by
  have hyβ : 1 ≤ y * β := (div_le_iff₀ hβ0).mp hinv
  rw [not_and_or, not_le, not_le, hX] at hcond
  rcases hcond with h | h
  · have h2 : μ ≤ y * (β * μ) := by
      calc μ = 1 * μ := (one_mul μ).symm
        _ ≤ (y * β) * μ := mul_le_mul_of_nonneg_right hyβ hμ
        _ = y * (β * μ) := by ring
    have h3 : y * (T * D) ≤ y * (β * μ) := by linarith
    exact le_of_mul_le_mul_left h3 (by linarith)
  · have h2 : 1 * (T * D) ≤ y * (T * D) := mul_le_mul_of_nonneg_right hy1 hTD0
    linarith
theorem tail_term_le {T y D β μ C₁ Lg A S : ℝ} {n : ℕ} (hT : 1 ≤ T) (hy2 : y ^ 2 ≤ T)
    (hD0 : 0 < D) (hDn : T ^ 10 ≤ D ^ n) (hβ0 : 0 < β) (hinv : 1 / β ≤ y) (hμ : 1 ≤ μ)
    (hTD : T * D ≤ β * μ) (hC₁ : 0 ≤ C₁) (hLT : Lg ≤ T)
    (hA : A ≤ 2 * T * μ ^ 2) (hS0 : 0 ≤ S) (hS : S ≤ C₁ * Lg * (T / (β * μ)) ^ (n + 4)) :
    A * S ≤ 2 * C₁ / T ^ 2 * (1 / μ ^ 2) := by
  have hT0 : 0 < T := by linarith
  have hμ0 : 0 < μ := by linarith
  have hx0 : 0 < β * μ := by positivity
  have hr0 : 0 < T / (β * μ) := by positivity
  have hr1 : T / (β * μ) ≤ 1 / D := by
    rw [div_le_div_iff₀ hx0 hD0]
    linarith
  have hrn : (T / (β * μ)) ^ n ≤ 1 / T ^ 10 := by
    calc (T / (β * μ)) ^ n ≤ (1 / D) ^ n := pow_le_pow_left₀ hr0.le hr1 n
      _ = 1 / D ^ n := by rw [one_div_pow]
      _ ≤ 1 / T ^ 10 := one_div_le_one_div_of_le (by positivity) hDn
  have hr2 : T / (β * μ) ≤ T * y / μ := by
    have h1 : T / (β * μ) = T * (1 / β) / μ := by field_simp
    rw [h1]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hinv hT0.le) hμ0.le
  have hy4 : y ^ 4 ≤ T ^ 2 := by
    have h0 : 0 ≤ y ^ 2 := by positivity
    calc y ^ 4 = y ^ 2 * y ^ 2 := by ring
      _ ≤ T * T := mul_le_mul hy2 hy2 h0 hT0.le
      _ = T ^ 2 := by ring
  have hr4 : (T / (β * μ)) ^ 4 ≤ T ^ 6 / μ ^ 4 := by
    calc (T / (β * μ)) ^ 4 ≤ (T * y / μ) ^ 4 := pow_le_pow_left₀ hr0.le hr2 4
      _ = T ^ 4 * y ^ 4 / μ ^ 4 := by rw [div_pow, mul_pow]
      _ ≤ T ^ 4 * T ^ 2 / μ ^ 4 :=
          div_le_div_of_nonneg_right
            (mul_le_mul_of_nonneg_left hy4 (by positivity)) (by positivity)
      _ = T ^ 6 / μ ^ 4 := by ring
  have hpn : 0 ≤ (T / (β * μ)) ^ n * (T / (β * μ)) ^ 4 := by positivity
  have hB : S ≤ C₁ * T * (1 / T ^ 10 * (T ^ 6 / μ ^ 4)) := by
    calc S ≤ C₁ * Lg * (T / (β * μ)) ^ (n + 4) := hS
      _ = C₁ * Lg * ((T / (β * μ)) ^ n * (T / (β * μ)) ^ 4) := by rw [pow_add]
      _ ≤ C₁ * T * ((T / (β * μ)) ^ n * (T / (β * μ)) ^ 4) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hLT hC₁) hpn
      _ ≤ C₁ * T * (1 / T ^ 10 * (T ^ 6 / μ ^ 4)) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul hrn hr4 (by positivity) (by positivity)) (by positivity)
  calc A * S ≤ 2 * T * μ ^ 2 * (C₁ * T * (1 / T ^ 10 * (T ^ 6 / μ ^ 4))) :=
        mul_le_mul hA hB hS0 (by positivity)
    _ = 2 * C₁ / T ^ 2 * (1 / μ ^ 2) := by
        field_simp
end PL
theorem PL.tail_V_aux (w : Weight) {θ : ℝ} (hθ : 0 < θ) (hθ' : θ < 1 / 2) : ∃ C T₀ : ℝ,
    ∀ T : ℝ, T₀ ≤ T → ∀ k₁ ∈ Krange θ T, ∀ k₂ ∈ Krange θ T,
      Summable (fun m : ℕ => if (m : ℝ) ≤ Xtr T ∧ (m : ℝ) * ((k₁ : ℝ) / k₂) ≤ Xtr T then 0
        else |al (Real.log ((k₁ : ℝ) / k₂)) m|
          * ∑' j : ℤ, |H0 w T (2 * π * ((k₁ : ℝ) / k₂) * m * j)|) ∧
      ∑' m : ℕ, (if (m : ℝ) ≤ Xtr T ∧ (m : ℝ) * ((k₁ : ℝ) / k₂) ≤ Xtr T then 0
        else |al (Real.log ((k₁ : ℝ) / k₂)) m|
          * ∑' j : ℤ, |H0 w T (2 * π * ((k₁ : ℝ) / k₂) * m * j)|) ≤ C / T ^ 2 := by
  have hd0 : 0 < 1 / 2 - θ := by linarith
  obtain ⟨n, hn⟩ : ∃ n : ℕ, n = ⌈10 / (1 / 2 - θ)⌉₊ := ⟨_, rfl⟩
  have hdn : 10 ≤ (1 / 2 - θ) * n := by
    have h1 := Nat.le_ceil (10 / (1 / 2 - θ))
    rw [← hn, div_le_iff₀ hd0] at h1
    linarith
  obtain ⟨C₁, T₁, hC₁, h₁⟩ := PL.tsum_H0_aux w (n + 4) (by omega)
  have hS : Summable (fun m : ℕ => 1 / (m : ℝ) ^ 2) :=
    Real.summable_one_div_nat_pow.mpr (by norm_num)
  refine ⟨2 * C₁ * ∑' m : ℕ, 1 / (m : ℝ) ^ 2, max T₁ 3, fun T hT k₁ hk₁ k₂ hk₂ => ?_⟩
  have hT1 : T₁ ≤ T := (le_max_left _ _).trans hT
  have hT3 : (3 : ℝ) ≤ T := (le_max_right _ _).trans hT
  have hT0 : 0 < T := by linarith
  have hTone : 1 ≤ T := by linarith
  have hLT : Real.log T ≤ T := Real.log_le_self hT0.le
  obtain ⟨hy1, hy2, hD1, hX, hDn⟩ := PL.rpow_facts hθ hθ' hTone hdn
  obtain ⟨hk1, hk1y⟩ := PL.mem_Krange hk₁
  obtain ⟨hk2, hk2y⟩ := PL.mem_Krange hk₂
  obtain ⟨hβ0, hβy, hinv⟩ := PL.beta_facts hk1 hk1y hk2 hk2y
  generalize ymol θ T = y at hy1 hy2 hX hβy hinv
  generalize T ^ (1 / 2 - θ) = D at hD1 hX hDn
  generalize (k₁ : ℝ) / k₂ = β at hβ0 hβy hinv ⊢
  have hyT : y ≤ T := by
    calc y = y * 1 := (mul_one y).symm
      _ ≤ y * y := mul_le_mul_of_nonneg_left hy1 (by linarith)
      _ = y ^ 2 := by ring
      _ ≤ T := hy2
  have hc : |Real.log β| ≤ T := PL.abs_log_beta_le hβ0 hβy hinv hyT
  generalize Real.log β = c at hc ⊢
  have hD0 : 0 < D := by linarith
  have hTD0 : 0 ≤ T * D := by positivity
  have hterm : ∀ m : ℕ,
      0 ≤ (if (m : ℝ) ≤ Xtr T ∧ (m : ℝ) * β ≤ Xtr T then 0
        else |al c m| * ∑' j : ℤ, |H0 w T (2 * π * β * m * j)|) ∧
      (if (m : ℝ) ≤ Xtr T ∧ (m : ℝ) * β ≤ Xtr T then 0
        else |al c m| * ∑' j : ℤ, |H0 w T (2 * π * β * m * j)|)
        ≤ 2 * C₁ / T ^ 2 * (1 / (m : ℝ) ^ 2) := by
    intro m
    split_ifs with hcond
    · exact ⟨le_rfl, by positivity⟩
    · have hS0 : 0 ≤ ∑' j : ℤ, |H0 w T (2 * π * β * m * j)| :=
        tsum_nonneg fun j => abs_nonneg _
      refine ⟨mul_nonneg (abs_nonneg _) hS0, ?_⟩
      rcases Nat.eq_zero_or_pos m with rfl | hm
      · rw [PL.al_zero, abs_zero, zero_mul]
        positivity
      · have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
        have hx0 : 0 < β * m := by positivity
        have hTD : T * D ≤ β * m := PL.TD_le hX hy1 hTD0 hβ0 hinv (by linarith) hcond
        have hSle : ∑' j : ℤ, |H0 w T (2 * π * β * m * j)|
            ≤ C₁ * Real.log T * (T / (β * m)) ^ (n + 4) := by
          have h2 := (h₁ T hT1 (β * m) hx0).2
          refine le_trans (le_of_eq (tsum_congr fun j => ?_)) h2
          rw [show 2 * π * β * (m : ℝ) * (j : ℝ) = 2 * π * (β * m) * j by ring]
        have hA : |al c m| ≤ 2 * T * (m : ℝ) ^ 2 := by
          refine (PL.abs_al_le hm hc).trans ?_
          have h0 : 0 ≤ (m : ℝ) ^ 2 := by positivity
          exact mul_le_mul_of_nonneg_right (by linarith) h0
        exact PL.tail_term_le hTone hy2 hD0 hDn hβ0 hinv hm1 hTD hC₁ hLT hA hS0 hSle
  have hsum := Summable.of_nonneg_of_le (fun m => (hterm m).1) (fun m => (hterm m).2)
    (hS.mul_left (2 * C₁ / T ^ 2))
  refine ⟨hsum, ?_⟩
  calc ∑' m : ℕ, (if (m : ℝ) ≤ Xtr T ∧ (m : ℝ) * β ≤ Xtr T then 0
        else |al c m| * ∑' j : ℤ, |H0 w T (2 * π * β * m * j)|)
      ≤ ∑' m : ℕ, 2 * C₁ / T ^ 2 * (1 / (m : ℝ) ^ 2) :=
        Summable.tsum_le_tsum (fun m => (hterm m).2) hsum (hS.mul_left (2 * C₁ / T ^ 2))
    _ = 2 * C₁ * (∑' m : ℕ, 1 / (m : ℝ) ^ 2) / T ^ 2 := by
        rw [tsum_mul_left]
        ring
namespace PL
def Sin (w : Weight) (T β : ℝ) (m : ℕ) : ℂ :=
  ∑' j : ℤ, e (-((j : ℝ) * m * β)) * (H0 w T (2 * π * β * m * j) : ℂ)
def vv (T β : ℝ) (m : ℕ) : ℝ := vcut ((m : ℝ) / Xtr T) * vcut ((m : ℝ) * β / Xtr T)
theorem inner_eq (w : Weight) (T β c : ℝ) (m : ℕ) :
    ∑' j : ℤ, (al c m : ℂ) * e (-((j : ℝ) * m * β)) * (H0 w T (2 * π * β * m * j) : ℂ)
      = (al c m : ℂ) * Sin w T β m := by
  unfold Sin
  rw [← tsum_mul_left]
  exact tsum_congr fun j => by ring
theorem norm_Sin_le (w : Weight) : ∃ T₀ : ℝ, ∀ T : ℝ, T₀ ≤ T → ∀ β : ℝ, 0 < β → ∀ m : ℕ, 1 ≤ m →
    ‖Sin w T β m‖ ≤ ∑' j : ℤ, |H0 w T (2 * π * β * m * j)| := by
  obtain ⟨C, T₀, _, h⟩ := tsum_H0_aux w 2 le_rfl
  refine ⟨T₀, fun T hT β hβ m hm => ?_⟩
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
  have hn : ∀ j : ℤ, ‖e (-((j : ℝ) * m * β)) * (H0 w T (2 * π * β * m * j) : ℂ)‖
      = |H0 w T (2 * π * β * m * j)| := by
    intro j
    rw [norm_mul, norm_e, one_mul, Complex.norm_real, Real.norm_eq_abs]
  have hs : Summable (fun j : ℤ => ‖e (-((j : ℝ) * m * β))
      * (H0 w T (2 * π * β * m * j) : ℂ)‖) := by
    refine ((h T hT (β * m) (by positivity)).1).congr fun j => ?_
    rw [hn, show 2 * π * β * (m : ℝ) * (j : ℝ) = 2 * π * (β * m) * j by ring]
  unfold Sin
  exact (norm_tsum_le_tsum_norm hs).trans (le_of_eq (tsum_congr hn))
theorem coeff_zero {T : ℝ} (hT : 0 < T) (β c : ℝ) {m : ℕ} (hm : m ∉ Mrange (Xtr T)) :
    al c m * vv T β m = 0 := by
  have h0 := dco_eq_zero_of_notMem (Xtr_pos hT) hm
  unfold dco at h0
  unfold al vv
  calc Real.log (m : ℝ) * (Real.log (m : ℝ) + c)
        * (vcut ((m : ℝ) / Xtr T) * vcut ((m : ℝ) * β / Xtr T))
      = (Real.log (m : ℝ) * vcut ((m : ℝ) / Xtr T))
        * ((Real.log (m : ℝ) + c) * vcut ((m : ℝ) * β / Xtr T)) := by ring
    _ = 0 := by rw [h0, zero_mul]
theorem Ut_eq_tsum (w : Weight) : ∃ T₀ : ℝ, ∀ T : ℝ, T₀ ≤ T → ∀ k₁ k₂ : ℕ, 1 ≤ k₁ → 1 ≤ k₂ →
    Ut w T k₁ k₂ = ((2 * π / (k₂ : ℝ) : ℝ) : ℂ) * ∑' m : ℕ,
      ((al (Real.log ((k₁ : ℝ) / k₂)) m * vv T ((k₁ : ℝ) / k₂) m : ℝ) : ℂ)
        * Sin w T ((k₁ : ℝ) / k₂) m := by
  obtain ⟨T₀, hUt⟩ := Ut_eq w
  refine ⟨max T₀ 1, fun T hT k₁ k₂ hk1 hk2 => ?_⟩
  have hT0 : 0 < T := lt_of_lt_of_le one_pos ((le_max_right _ _).trans hT)
  rw [hUt T ((le_max_left _ _).trans hT) k₁ k₂ hk1 hk2]
  congr 1
  rw [tsum_eq_sum (s := Mrange (Xtr T))]
  · refine Finset.sum_congr rfl fun m hm => ?_
    have hm1 : 1 ≤ m := by
      unfold Mrange at hm
      exact (Finset.mem_Icc.mp hm).1
    have hAm : Am k₁ k₂ m = (m : ℝ) * ((k₁ : ℝ) / k₂) := by unfold Am; ring
    rw [coeff_eq hk1 hk2 hm1]
    congr 1
    unfold Sin
    refine tsum_congr fun j => ?_
    rw [hAm, show (j : ℝ) * ((m : ℝ) * ((k₁ : ℝ) / k₂)) = (j : ℝ) * m * ((k₁ : ℝ) / k₂) by ring,
      show 2 * π * ((m : ℝ) * ((k₁ : ℝ) / k₂)) * (j : ℝ)
        = 2 * π * ((k₁ : ℝ) / k₂) * m * j by ring]
  · intro m hm
    rw [coeff_zero hT0 _ _ hm, Complex.ofReal_zero, zero_mul]
theorem term_le {T β : ℝ} (hT : 0 < T) (hβ : 0 < β) (c : ℝ) {m : ℕ} {S : ℂ} {B : ℝ}
    (hS : 1 ≤ m → ‖S‖ ≤ B) :
    ‖((al c m * vv T β m : ℝ) : ℂ) * S - (al c m : ℂ) * S‖
      ≤ if (m : ℝ) ≤ Xtr T ∧ (m : ℝ) * β ≤ Xtr T then 0 else |al c m| * B := by
  have hX0 : 0 < Xtr T := Xtr_pos hT
  have hfac : ((al c m * vv T β m : ℝ) : ℂ) * S - (al c m : ℂ) * S
      = ((al c m * (vv T β m - 1) : ℝ) : ℂ) * S := by
    push_cast
    ring
  rw [hfac, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_mul]
  split_ifs with hcond
  · have h1 : vcut ((m : ℝ) / Xtr T) = 1 :=
      vcut_of_abs_le_one (by
        rw [abs_of_nonneg (by positivity), div_le_one hX0]
        exact hcond.1)
    have h2 : vcut ((m : ℝ) * β / Xtr T) = 1 :=
      vcut_of_abs_le_one (by
        rw [abs_of_nonneg (by positivity), div_le_one hX0]
        exact hcond.2)
    unfold vv
    rw [h1, h2]
    simp
  · rcases Nat.eq_zero_or_pos m with rfl | hm
    · rw [al_zero, abs_zero, zero_mul, zero_mul, zero_mul]
    · have h1 := vcut_nonneg ((m : ℝ) / Xtr T)
      have h1' := vcut_le_one ((m : ℝ) / Xtr T)
      have h2 := vcut_nonneg ((m : ℝ) * β / Xtr T)
      have h2' := vcut_le_one ((m : ℝ) * β / Xtr T)
      have hv01 : |vv T β m - 1| ≤ 1 := by
        unfold vv
        have h3 : 0 ≤ vcut ((m : ℝ) / Xtr T) * vcut ((m : ℝ) * β / Xtr T) := mul_nonneg h1 h2
        have h4 : vcut ((m : ℝ) / Xtr T) * vcut ((m : ℝ) * β / Xtr T) ≤ 1 * 1 :=
          mul_le_mul h1' h2' h2 zero_le_one
        rw [abs_le]
        constructor <;> linarith
      have hB := hS hm
      calc |al c m| * |vv T β m - 1| * ‖S‖ ≤ |al c m| * 1 * B :=
            mul_le_mul (mul_le_mul_of_nonneg_left hv01 (abs_nonneg _)) hB (norm_nonneg _)
              (by positivity)
        _ = |al c m| * B := by ring
end PL
theorem Ut_sub_V_le (w : Weight) {θ : ℝ} (hθ : 0 < θ) (hθ' : θ < 1 / 2) : ∃ C T₀ : ℝ,
    ∀ T : ℝ, T₀ ≤ T → ∀ k₁ ∈ Krange θ T, ∀ k₂ ∈ Krange θ T,
      ‖Ut w T k₁ k₂ - ((2 * π / (k₂ : ℝ) : ℝ) : ℂ) * Vsum w T ((k₁ : ℝ) / k₂)‖ ≤ C / T ^ 2 := by
  obtain ⟨T₁, hUt⟩ := PL.Ut_eq_tsum w
  obtain ⟨T₂, hV⟩ := summable_Vsum w
  obtain ⟨C₃, T₃, htail⟩ := PL.tail_V_aux w hθ hθ'
  obtain ⟨T₄, hSin⟩ := PL.norm_Sin_le w
  refine ⟨2 * π * C₃, max (max T₁ T₂) (max (max T₃ T₄) 3), fun T hT k₁ hk₁ k₂ hk₂ => ?_⟩
  have hT1 : T₁ ≤ T := (le_max_left _ _).trans ((le_max_left _ _).trans hT)
  have hT2 : T₂ ≤ T := (le_max_right _ _).trans ((le_max_left _ _).trans hT)
  have hT3 : T₃ ≤ T :=
    (le_max_left _ _).trans ((le_max_left _ _).trans ((le_max_right _ _).trans hT))
  have hT4 : T₄ ≤ T :=
    (le_max_right _ _).trans ((le_max_left _ _).trans ((le_max_right _ _).trans hT))
  have hT5 : (3 : ℝ) ≤ T := (le_max_right _ _).trans ((le_max_right _ _).trans hT)
  have hT0 : 0 < T := by linarith
  have hk1 : 1 ≤ k₁ := by
    unfold Krange at hk₁
    exact (Finset.mem_Icc.mp hk₁).1
  have hk2 : 1 ≤ k₂ := by
    unfold Krange at hk₂
    exact (Finset.mem_Icc.mp hk₂).1
  have hk1r : (0 : ℝ) < k₁ := by exact_mod_cast hk1
  have hk2r : (1 : ℝ) ≤ k₂ := by exact_mod_cast hk2
  have hβ0 : 0 < (k₁ : ℝ) / k₂ := by positivity
  obtain ⟨htS, htB⟩ := htail T hT3 k₁ hk₁ k₂ hk₂
  obtain ⟨-, hVout⟩ := hV T hT2 ((k₁ : ℝ) / k₂) hβ0
  have hUteq := hUt T hT1 k₁ k₂ hk1 hk2
  have hSle := hSin T hT4 ((k₁ : ℝ) / k₂) hβ0
  have hVeq : Vsum w T ((k₁ : ℝ) / k₂) = ∑' m : ℕ, (al (Real.log ((k₁ : ℝ) / k₂)) m : ℂ)
      * PL.Sin w T ((k₁ : ℝ) / k₂) m := by
    unfold Vsum
    exact tsum_congr fun m => PL.inner_eq w T _ _ m
  generalize (k₁ : ℝ) / k₂ = β at hβ0 htS htB hVout hUteq hSle hVeq ⊢
  generalize Real.log β = c at htS htB hVout hUteq hVeq ⊢
  have hVs : Summable (fun m : ℕ => (al c m : ℂ) * PL.Sin w T β m) :=
    hVout.congr fun m => PL.inner_eq w T β c m
  have hfs : Summable (fun m : ℕ => ((al c m * PL.vv T β m : ℝ) : ℂ) * PL.Sin w T β m) :=
    summable_of_ne_finset_zero (s := Mrange (Xtr T)) fun m hm => by
      rw [PL.coeff_zero hT0 _ _ hm, Complex.ofReal_zero, zero_mul]
  have hbound : ∀ m : ℕ, ‖((al c m * PL.vv T β m : ℝ) : ℂ) * PL.Sin w T β m
      - (al c m : ℂ) * PL.Sin w T β m‖
      ≤ if (m : ℝ) ≤ Xtr T ∧ (m : ℝ) * β ≤ Xtr T then 0
        else |al c m| * ∑' j : ℤ, |H0 w T (2 * π * β * m * j)| :=
    fun m => PL.term_le hT0 hβ0 c (hSle m)
  have h5 := tsum_of_norm_bounded htS.hasSum hbound
  have h6 : ‖((2 * π / (k₂ : ℝ) : ℝ) : ℂ)‖ ≤ 2 * π := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity),
      div_le_iff₀ (by linarith)]
    have : 0 < 2 * π := by positivity
    nlinarith
  rw [hUteq, hVeq, ← mul_sub, ← Summable.tsum_sub hfs hVs, norm_mul]
  calc ‖((2 * π / (k₂ : ℝ) : ℝ) : ℂ)‖ * ‖∑' m : ℕ, (((al c m * PL.vv T β m : ℝ) : ℂ)
          * PL.Sin w T β m - (al c m : ℂ) * PL.Sin w T β m)‖
      ≤ 2 * π * (C₃ / T ^ 2) :=
        mul_le_mul h6 (h5.trans htB) (norm_nonneg _) (by positivity)
    _ = 2 * π * C₃ / T ^ 2 := by ring
end BHB.M2
end
end Src_BHB_MainT2_PoissonLin
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
