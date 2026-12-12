/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import Submission.PublicKnausgard.Part49e
section Src_Distinct67_WPD_Short_Reduction
noncomputable section
open Filter Complex
open scoped BigOperators ArithmeticFunction Real
namespace Distinct67.WPD
open LowBand BHB BHB.Red
namespace ShortRed
variable (D : NData)
theorem norm_PoleV_le (w : Weight) (hD : D.h < 1 / 2) : ∃ C T₀ : ℝ, ∀ T ≥ T₀,
    ‖PoleV D w T‖ ≤ C * T ^ (1/2 + D.L.θ) * Real.log T := by
  obtain ⟨CH, TH, hH⟩ := norm_Hc_le w
  obtain ⟨Ck, hk⟩ := (sums_k' D)
  obtain ⟨Cp, Tp, hCp, hTp2, hp⟩ := sums_v D 1 one_pos
  refine ⟨54 * (CH * Cp * Ck), max (max TH Tp) 3, fun T hT => ?_⟩
  have hTH : TH ≤ T := (le_max_left _ _).trans ((le_max_left _ _).trans hT)
  have hTp : Tp ≤ T := (le_max_right _ _).trans ((le_max_left _ _).trans hT)
  have hT3 : 3 ≤ T := (le_max_right _ _).trans hT
  have hT2 : (2 : ℝ) ≤ T := by linarith
  have hT0 : 0 < T := by linarith
  have hT1 : (1 : ℝ) ≤ T := by linarith
  have hL0 : 0 ≤ Real.log T := Real.log_nonneg hT1
  have hL1 : 1 ≤ Real.log T := by
    have he : Real.exp 1 ≤ T := by linarith [Real.exp_one_lt_d9]
    calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
      _ ≤ Real.log T := Real.log_le_log (Real.exp_pos 1) he
  obtain ⟨hH1, hH2⟩ := hH T hTH
  obtain ⟨hk1, hk2⟩ := hk T hT2
  obtain ⟨hp1, -, hp3⟩ := hp T hTp
  have hCHT : 0 ≤ CH / T := (norm_nonneg _).trans hH1
  have hCH : 0 ≤ CH := by
    by_contra hneg
    push Not at hneg
    have := div_neg_of_neg_of_pos hneg hT0
    linarith
  have hCk : 0 ≤ Ck := by
    have h0 : 0 ≤ Ck * T ^ D.L.θ := (Finset.sum_nonneg fun k _ => abs_nonneg _).trans hk1
    by_contra hneg
    push Not at hneg
    have := mul_neg_of_neg_of_pos hneg (Real.rpow_pos_of_pos hT0 D.L.θ)
    linarith
  have hS : ‖PoleV D w T‖ ≤ ∑ p ∈ D.S T, ∑ k ∈ Krange D.L.θ T, ∑ m ∈ Mrange (Xtr T),
      (|D.v T p| / p * |bcoefP D.L.P D.L.θ T k| * dco (Xtr T) m
        + |D.v T p| * (|bcoefP D.L.P D.L.θ T k| / k) * (dco (Xtr T) m / m)) * (CH / T) := by
    unfold PoleV tri
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun p hp => ?_)
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k hk => ?_)
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun m hm => ?_)
    have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast (Finset.mem_Icc.mp hk).1
    have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast (Finset.mem_Icc.mp hm).1
    have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast (mem_S D hT2 hp).1
    have hcc : |cc D T k m p| = |bcoefP D.L.P D.L.θ T k| * dco (Xtr T) m * |D.v T p| := by
      unfold cc
      rw [abs_mul, abs_mul, abs_of_nonneg (dco_nonneg _ m)]
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, hcc]
    have e1 : ‖Hc w (I / (2 * T)) / (p : ℂ)‖ ≤ (CH / T) / p := by
      rw [norm_div, Complex.norm_natCast]
      exact div_le_div_of_nonneg_right hH1 (by positivity)
    have e2 : ‖Hc w (-I / (2 * T)) / ((m : ℂ) * k)‖ ≤ (CH / T) / (m * k) := by
      rw [norm_div, norm_mul, Complex.norm_natCast, Complex.norm_natCast]
      exact div_le_div_of_nonneg_right hH2 (by positivity)
    have h0 : 0 ≤ |bcoefP D.L.P D.L.θ T k| * dco (Xtr T) m * |D.v T p| :=
      mul_nonneg (mul_nonneg (abs_nonneg _) (dco_nonneg _ m)) (abs_nonneg _)
    calc |bcoefP D.L.P D.L.θ T k| * dco (Xtr T) m * |D.v T p|
          * ‖Hc w (I / (2 * T)) / (p : ℂ) + Hc w (-I / (2 * T)) / ((m : ℂ) * k)‖
        ≤ |bcoefP D.L.P D.L.θ T k| * dco (Xtr T) m * |D.v T p| * ((CH / T) / p + (CH / T) / (m * k)) :=
          mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans (add_le_add e1 e2)) h0
      _ = (|D.v T p| / p * |bcoefP D.L.P D.L.θ T k| * dco (Xtr T) m
            + |D.v T p| * (|bcoefP D.L.P D.L.θ T k| / k) * (dco (Xtr T) m / m)) * (CH / T) := by ring
  rw [SplitAux.triple_two] at hS
  have hl := S1Aux.log_two_Xtr_le hT2
  have hl0 := S1Aux.log_two_Xtr_nonneg hT1
  have hX0 := Xtr_pos hT0
  have hd1 : ∑ m ∈ Mrange (Xtr T), dco (Xtr T) m ≤ 6 * Xtr T * Real.log T := by
    refine (sum_dco_le (one_le_Xtr hT1)).trans ?_
    nlinarith
  have hd2 : ∑ m ∈ Mrange (Xtr T), dco (Xtr T) m / m ≤ 12 * Real.log T ^ 2 := by
    refine (sum_dco_div_le (one_le_Xtr hT1)).trans ?_
    nlinarith
  have hdn1 : 0 ≤ ∑ m ∈ Mrange (Xtr T), dco (Xtr T) m :=
    Finset.sum_nonneg fun m _ => dco_nonneg _ m
  have hdn2 : 0 ≤ ∑ m ∈ Mrange (Xtr T), dco (Xtr T) m / m :=
    Finset.sum_nonneg fun m _ => div_nonneg (dco_nonneg _ m) (Nat.cast_nonneg _)
  have hbn1 : 0 ≤ ∑ k ∈ Krange D.L.θ T, |bcoefP D.L.P D.L.θ T k| := Finset.sum_nonneg fun k _ => abs_nonneg _
  have hbn2 : 0 ≤ ∑ k ∈ Krange D.L.θ T, |bcoefP D.L.P D.L.θ T k| / k :=
    Finset.sum_nonneg fun k _ => div_nonneg (abs_nonneg _) (Nat.cast_nonneg _)
  have hA : (∑ p ∈ D.S T, |D.v T p| / p) * (∑ k ∈ Krange D.L.θ T, |bcoefP D.L.P D.L.θ T k|)
        * (∑ m ∈ Mrange (Xtr T), dco (Xtr T) m)
      ≤ Cp * (Ck * T ^ D.L.θ) * (6 * Xtr T * Real.log T) :=
    mul_le_mul (mul_le_mul hp1 hk1 hbn1 hCp) hd1 hdn1 (by positivity)
  have hB : (∑ p ∈ D.S T, |D.v T p|) * (∑ k ∈ Krange D.L.θ T, |bcoefP D.L.P D.L.θ T k| / k)
        * (∑ m ∈ Mrange (Xtr T), dco (Xtr T) m / m)
      ≤ (Cp * T ^ D.h) * (Ck * Real.log T) * (12 * Real.log T ^ 2) :=
    mul_le_mul (mul_le_mul hp3 hk2 hbn2 (by positivity)) hd2 hdn2 (by positivity)
  have hXe : Xtr T = T ^ (1 / 2 : ℝ) * T := by
    unfold Xtr
    rw [← Real.rpow_add_one hT0.ne']
    norm_num
  have key : (Cp * (Ck * T ^ D.L.θ) * (6 * Xtr T * Real.log T)
        + (Cp * T ^ D.h) * (Ck * Real.log T) * (12 * Real.log T ^ 2)) * (CH / T)
      = 6 * (CH * Cp * Ck) * (T ^ (1 / 2 : ℝ) * T ^ D.L.θ) * Real.log T
        + 12 * (CH * Cp * Ck) * Real.log T * (T ^ D.h * (Real.log T ^ 2 / T)) := by
    rw [hXe]
    field_simp
  have hsec : T ^ D.h * (Real.log T ^ 2 / T) ≤ 4 * (T ^ (1 / 2 : ℝ) * T ^ D.L.θ) := by
    have h1 : Real.log T ^ 2 / T ≤ 4 := by
      rw [div_le_iff₀ hT0]
      linarith [SplitAux.log_sq_le hT1]
    have h2 : T ^ D.h ≤ T ^ (1 / 2 : ℝ) * T ^ D.L.θ := by
      rw [← Real.rpow_add hT0]
      exact Real.rpow_le_rpow_of_exponent_le hT1 (by linarith [D.L.hθ])
    calc T ^ D.h * (Real.log T ^ 2 / T) ≤ (T ^ (1 / 2 : ℝ) * T ^ D.L.θ) * 4 :=
          mul_le_mul h2 h1 (by positivity) (by positivity)
      _ = 4 * (T ^ (1 / 2 : ℝ) * T ^ D.L.θ) := by ring
  have hQ : 0 ≤ CH * Cp * Ck := by positivity
  calc ‖PoleV D w T‖
      ≤ ((∑ p ∈ D.S T, |D.v T p| / p) * (∑ k ∈ Krange D.L.θ T, |bcoefP D.L.P D.L.θ T k|)
          * (∑ m ∈ Mrange (Xtr T), dco (Xtr T) m)
        + (∑ p ∈ D.S T, |D.v T p|) * (∑ k ∈ Krange D.L.θ T, |bcoefP D.L.P D.L.θ T k| / k)
          * (∑ m ∈ Mrange (Xtr T), dco (Xtr T) m / m)) * (CH / T) := hS
    _ ≤ (Cp * (Ck * T ^ D.L.θ) * (6 * Xtr T * Real.log T)
        + (Cp * T ^ D.h) * (Ck * Real.log T) * (12 * Real.log T ^ 2)) * (CH / T) :=
        mul_le_mul_of_nonneg_right (add_le_add hA hB) hCHT
    _ = 6 * (CH * Cp * Ck) * (T ^ (1 / 2 : ℝ) * T ^ D.L.θ) * Real.log T
        + 12 * (CH * Cp * Ck) * Real.log T * (T ^ D.h * (Real.log T ^ 2 / T)) := key
    _ ≤ 6 * (CH * Cp * Ck) * (T ^ (1 / 2 : ℝ) * T ^ D.L.θ) * Real.log T
        + 12 * (CH * Cp * Ck) * Real.log T * (4 * (T ^ (1 / 2 : ℝ) * T ^ D.L.θ)) :=
        add_le_add le_rfl (mul_le_mul_of_nonneg_left hsec (mul_nonneg (mul_nonneg (by norm_num) hQ) hL0))
    _ = 54 * (CH * Cp * Ck) * T ^ (1/2 + D.L.θ) * Real.log T := by
        rw [Real.rpow_add hT0]
        ring
end ShortRed
namespace NData
variable (D : NData)
theorem reduction_short (hRH : RiemannHypothesis) (w : BHB.Weight) (hD : D.h < 1 / 2) :
    ∃ C η T₀ : ℝ, 0 < η ∧ ∀ T ≥ T₀,
      ‖D.ZV w T - (D.LinVp w T - D.Gdiag w T + D.Forw w T)‖ ≤ C * T ^ (1 - η) := by
  obtain ⟨η, hη⟩ : ∃ η : ℝ, η = (1/2 - D.L.θ) / 8 := ⟨_, rfl⟩
  have hηpos : 0 < η := by rw [hη]; linarith [D.L.hθ, D.L.hθ']
  have hη1 : η < 1 / 4 := by rw [hη]; linarith [D.L.hθ, D.L.hθ']
  have hθh : D.L.θ + D.h < 1 := by
    calc D.L.θ + D.h < 1 / 2 + 1 / 2 := add_lt_add D.L.hθ' hD
      _ = 1 := by norm_num
  have hU5 : 3/4 + (D.L.θ + D.h)/2 - 2 < 1 - η := by
    have h1 : (D.L.θ + D.h) / 2 < 1 := by rw [div_lt_one two_pos]; exact hθh.trans one_lt_two
    generalize (D.L.θ + D.h) / 2 = X at h1 ⊢
    linarith
  obtain ⟨C1, T1, h1⟩ := ShortRed.norm_PoleV_le D w hD
  obtain ⟨C2, T2, h2⟩ := ShortRed.norm_GoffV_le D w hD
  obtain ⟨C3, T3, h3⟩ := ShortRed.norm_J0V_le D w hD
  obtain ⟨C4, T4, h4⟩ := ShortRed.norm_JneV_sub_LsumV_le D w hD
  obtain ⟨C5, T5, h5⟩ := ShortRed.norm_Zp_le D hRH w
  obtain ⟨C6, T6, h6⟩ := ShortRed.norm_ZE_le D hRH w
  obtain ⟨T7, h7⟩ := ShortRed.PsV_eq D w hD
  obtain ⟨T8, h8⟩ := ShortRed.ReflV_eq D w
  obtain ⟨U1, u1⟩ := eventually_rpow_log_le (a := 1/2 + D.L.θ) (c := 1 - η)
    (by rw [hη]; linarith [D.L.hθ, D.L.hθ']) 1
  obtain ⟨U2, u2⟩ := eventually_rpow_log_le (a := 1/4) (c := 1 - η)
    (by rw [hη]; linarith [D.L.hθ, D.L.hθ']) 3
  obtain ⟨U3, u3⟩ := eventually_rpow_log_le (a := 1/2 + D.L.θ) (c := 1 - η)
    (by rw [hη]; linarith [D.L.hθ, D.L.hθ']) 2
  obtain ⟨U4, u4⟩ := eventually_rpow_log_le (a := 7/8 + D.L.θ/4) (c := 1 - η)
    (by rw [hη]; linarith [D.L.hθ, D.L.hθ']) 2
  obtain ⟨U5, u5⟩ := eventually_rpow_log_le (a := 3/4 + (D.L.θ + D.h)/2 - 2) (c := 1 - η) hU5 1
  have ev : ∀ᶠ T in atTop, 2 ≤ T ∧ ‖ShortRed.PoleV D w T‖ ≤ C1 * T ^ (1/2 + D.L.θ) * Real.log T ∧
      ‖ShortRed.GoffV D w T‖ ≤ C2 * T ^ (1/4 : ℝ) * Real.log T ^ 3 ∧
      ‖ShortRed.J0V D w T‖ ≤ C3 * T ^ (1/2 + D.L.θ) * Real.log T ^ 2 ∧
      ‖ShortRed.JneV D w T - ShortRed.LsumV D w T‖ ≤ C4 * T ^ (7/8 + D.L.θ/4) * Real.log T ^ 2 ∧
      ‖ShortRed.Zp D w T‖ ≤ C5 * T ^ (3/4 + (D.L.θ + D.h)/2 - 2) * Real.log T ∧ ‖ShortRed.ZE D w T‖ ≤ C6 ∧
      ShortRed.PsV D w T = ShortRed.ReflV D w T + D.Forw w T ∧
      ShortRed.ReflV D w T = ShortRed.J0V D w T + ShortRed.JneV D w T ∧
      T ^ (1/2 + D.L.θ) * Real.log T ^ 1 ≤ T ^ (1 - η) ∧ T ^ (1/4 : ℝ) * Real.log T ^ 3 ≤ T ^ (1 - η) ∧
      T ^ (1/2 + D.L.θ) * Real.log T ^ 2 ≤ T ^ (1 - η) ∧ T ^ (7/8 + D.L.θ/4) * Real.log T ^ 2 ≤ T ^ (1 - η) ∧
      T ^ (3/4 + (D.L.θ + D.h)/2 - 2) * Real.log T ^ 1 ≤ T ^ (1 - η) := by
    refine (eventually_ge_atTop 2).and ?_
    refine (eventually_atTop.mpr ⟨T1, h1⟩).and ?_
    refine (eventually_atTop.mpr ⟨T2, h2⟩).and ?_
    refine (eventually_atTop.mpr ⟨T3, h3⟩).and ?_
    refine (eventually_atTop.mpr ⟨T4, h4⟩).and ?_
    refine (eventually_atTop.mpr ⟨T5, h5⟩).and ?_
    refine (eventually_atTop.mpr ⟨T6, h6⟩).and ?_
    refine (eventually_atTop.mpr ⟨T7, h7⟩).and ?_
    refine (eventually_atTop.mpr ⟨T8, h8⟩).and ?_
    refine (eventually_atTop.mpr ⟨U1, u1⟩).and ?_
    refine (eventually_atTop.mpr ⟨U2, u2⟩).and ?_
    refine (eventually_atTop.mpr ⟨U3, u3⟩).and ?_
    refine (eventually_atTop.mpr ⟨U4, u4⟩).and ?_
    exact eventually_atTop.mpr ⟨U5, u5⟩
  obtain ⟨T₀, hT₀⟩ := eventually_atTop.mp ev
  refine ⟨|C1| + |C2| + |C3| + |C4| + |C5| + |C6|, η, T₀, hηpos, fun T hT => ?_⟩
  obtain ⟨hT2, e1, e2, e3, e4, e5, e6, q7, q8, v1, v2, v3, v4, v5⟩ := hT₀ T hT
  have hT0 : 0 < T := by linarith
  have hL : 0 ≤ Real.log T := Real.log_nonneg (by linarith)
  have hR : 1 ≤ T ^ (1 - η) := Real.one_le_rpow (by linarith) (by linarith)
  rw [pow_one] at v1 v5
  have hid : D.ZV w T - (D.LinVp w T - D.Gdiag w T + D.Forw w T) =
      -ShortRed.PoleV D w T - ShortRed.GoffV D w T + ShortRed.J0V D w T
        + (ShortRed.JneV D w T - ShortRed.LsumV D w T) + ShortRed.Zp D w T + ShortRed.ZE D w T := by
    rw [ShortRed.ZV_split D hRH w hT2, ShortRed.ZD_eq D hRH w hT2, q7, ShortRed.GamV_eq D w hT2, q8,
      ← ShortRed.LsumV_eq_LinVp D w hT2]
    ring
  rw [hid]
  refine (norm_six_le _ _ _ _ _ _).trans ?_
  have b1 : ‖ShortRed.PoleV D w T‖ ≤ |C1| * T ^ (1 - η) := by
    rw [mul_assoc] at e1; exact e1.trans (mul_le_abs_mul (by positivity) v1)
  have b2 : ‖ShortRed.GoffV D w T‖ ≤ |C2| * T ^ (1 - η) := by
    rw [mul_assoc] at e2; exact e2.trans (mul_le_abs_mul (by positivity) v2)
  have b3 : ‖ShortRed.J0V D w T‖ ≤ |C3| * T ^ (1 - η) := by
    rw [mul_assoc] at e3; exact e3.trans (mul_le_abs_mul (by positivity) v3)
  have b4 : ‖ShortRed.JneV D w T - ShortRed.LsumV D w T‖ ≤ |C4| * T ^ (1 - η) := by
    rw [mul_assoc] at e4; exact e4.trans (mul_le_abs_mul (by positivity) v4)
  have b5 : ‖ShortRed.Zp D w T‖ ≤ |C5| * T ^ (1 - η) := by
    rw [mul_assoc] at e5; exact e5.trans (mul_le_abs_mul (by positivity) v5)
  have b6 : ‖ShortRed.ZE D w T‖ ≤ |C6| * T ^ (1 - η) := by
    refine e6.trans ((le_abs_self C6).trans ?_)
    exact le_mul_of_one_le_right (abs_nonneg _) hR
  have hsum : (|C1| + |C2| + |C3| + |C4| + |C5| + |C6|) * T ^ (1 - η) = |C1| * T ^ (1 - η) +
      |C2| * T ^ (1 - η) + |C3| * T ^ (1 - η) + |C4| * T ^ (1 - η) + |C5| * T ^ (1 - η) +
      |C6| * T ^ (1 - η) := by ring
  rw [hsum]
  linarith
end NData
end Distinct67.WPD
end
end Src_Distinct67_WPD_Short_Reduction
section Src_Distinct67_WPD_Short_Main
namespace Distinct67.WPD.NData
example : ∀ (D : NData) (hRH : RiemannHypothesis) (w : BHB.Weight) (hD : D.h < 1 / 2),
    ∃ C η T₀ : ℝ, 0 < η ∧ ∀ T ≥ T₀,
      ‖D.ZV w T - (D.LinVp w T - D.Gdiag w T + D.Forw w T)‖ ≤ C * T ^ (1 - η) :=
  fun D => reduction_short D
example : ∀ (D : NData) (w : BHB.Weight) {T : ℝ} (hT : 1 < T), D.LinVp w T = D.LinV w T :=
  fun D => LinVp_eq_LinV D
example : ∀ (D : NData) (w : BHB.Weight) (hD : D.h < 1 / 2),
    ∃ C T₀ : ℝ, ∀ T ≥ T₀, ‖D.LinV w T - D.MainV w T‖ ≤ C * T :=
  fun D => dev_short D
end Distinct67.WPD.NData
end Src_Distinct67_WPD_Short_Main
section Src_Distinct67_WPD_LongRed_Rows
noncomputable section
open Filter Complex
open scoped BigOperators ArithmeticFunction Real
namespace Distinct67.WPD
open LowBand BHB BHB.Red
def sumRowsG (F : ℝ → ℝ) (T y : ℝ) (S : Finset ℕ) (c : ℕ → ℝ) (row : ℕ → ℕ → ℂ) : ℂ :=
  ∑ k ∈ Krange y T, ∑ n ∈ S, ((PrincipalBand.mollifier F (Real.log T) k * c n : ℝ) : ℂ) * row k n
def recipRow (w : BHB.Weight) (T : ℝ) (k n : ℕ) : ℂ :=
  ((T : ℂ) * w.k 0) * (((∑ m ∈ Mrange (Xtr T),
    if m * k ∣ n then dco (Xtr T) m * Λ (n / (m * k)) else 0) / n : ℝ) : ℂ)
def Fm (L : LowBand.Data) (t : ℝ) : ℝ := L.P (1 - t / L.θ)
theorem bcoefP_eq_mollifier (L : LowBand.Data) {T : ℝ} (hT : 1 < T) {k : ℕ} (hk : 1 ≤ k) :
    bcoefP L.P L.θ T k = PrincipalBand.mollifier (Fm L) (Real.log T) k := by
  have hk₁ : (0:ℝ) < k := by exact_mod_cast hk
  have ht₀ : 0 < T := by linarith
  have ht : Real.log T ≠ 0 := (Real.log_pos hT).ne'
  have hθ : L.θ ≠ 0 := L.hθ.ne'
  have hid : Real.log (ymol L.θ T / k) / Real.log (ymol L.θ T) = 1 - Real.log k / Real.log T / L.θ := by
    rw [ymol, Real.log_div (Real.rpow_pos_of_pos ht₀ _).ne' hk₁.ne', Real.log_rpow ht₀]
    field_simp
  rw [PrincipalBand.mollifier, bcoefP, hid, Fm]
namespace L1
theorem Fm_bound (D : NData) : ∀ u ∈ Set.Icc 0 D.L.θ, |Fm D.L u| ≤ 1 := by
  intro u hu
  have hθ := D.L.hθ
  apply D.hPb
  constructor
  · have : u / D.L.θ ≤ 1 := (div_le_one hθ).mpr hu.2
    linarith
  · have : 0 ≤ u / D.L.θ := div_nonneg hu.1 hθ.le
    linarith
theorem abs_mollifier_le (D : NData) {T : ℝ} (hT : 1 < T) {k : ℕ} (hk : k ∈ Krange D.L.θ T) :
    |PrincipalBand.mollifier (Fm D.L) (Real.log T) k| ≤ 1 := by
  have hT₀ : 0 < T := by linarith
  have hL := Real.log_pos hT
  obtain ⟨hk₁, hk₂⟩ := Finset.mem_Icc.mp hk
  have hk₀ : (0:ℝ) < k := by exact_mod_cast hk₁
  have hkT : (k:ℝ) ≤ T ^ D.L.θ := by
    have h := (Nat.le_floor_iff (by unfold ymol; positivity)).mp hk₂
    rwa [ymol] at h
  have h₀ : 0 ≤ Real.log k / Real.log T := div_nonneg (Real.log_natCast_nonneg k) hL.le
  have h₁ : Real.log k / Real.log T ≤ D.L.θ := by
    rw [div_le_iff₀ hL]
    have h := Real.log_le_log hk₀ hkT
    rw [Real.log_rpow hT₀] at h
    linarith
  rw [PrincipalBand.mollifier, abs_mul]
  exact mul_le_one₀ (by exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n:=k)) (abs_nonneg _)
    (Fm_bound D _ ⟨h₀, h₁⟩)
theorem abs_bcoef_le (D : NData) {T : ℝ} (hT : 1 < T) {k : ℕ} (hk : k ∈ Krange D.L.θ T) :
    |bcoefP D.L.P D.L.θ T k| ≤ 1 := by
  rw [bcoefP_eq_mollifier D.L hT (Finset.mem_Icc.mp hk).1]
  exact abs_mollifier_le D hT hk
theorem sumRowsG_add (F : ℝ → ℝ) (T y : ℝ) (S : Finset ℕ) (c : ℕ → ℝ) (r₁ r₂ : ℕ → ℕ → ℂ) :
    sumRowsG F T y S c (fun k n => r₁ k n + r₂ k n) = sumRowsG F T y S c r₁ + sumRowsG F T y S c r₂ := by
  simp only [sumRowsG, mul_add, Finset.sum_add_distrib]
theorem sumRowsG_sub (F : ℝ → ℝ) (T y : ℝ) (S : Finset ℕ) (c : ℕ → ℝ) (r₁ r₂ : ℕ → ℕ → ℂ) :
    sumRowsG F T y S c (fun k n => r₁ k n - r₂ k n) = sumRowsG F T y S c r₁ - sumRowsG F T y S c r₂ := by
  simp only [sumRowsG, mul_sub, Finset.sum_sub_distrib]
theorem sumRowsG_neg (F : ℝ → ℝ) (T y : ℝ) (S : Finset ℕ) (c : ℕ → ℝ) (r : ℕ → ℕ → ℂ) :
    sumRowsG F T y S c (fun k n => -r k n) = -sumRowsG F T y S c r := by
  simp only [sumRowsG, mul_neg, Finset.sum_neg_distrib]
theorem sumRowsG_congr (F : ℝ → ℝ) (T y : ℝ) (S : Finset ℕ) (c : ℕ → ℝ) {r₁ r₂ : ℕ → ℕ → ℂ}
    (h : ∀ k ∈ Krange y T, ∀ n ∈ S, r₁ k n = r₂ k n) :
    sumRowsG F T y S c r₁ = sumRowsG F T y S c r₂ :=
  Finset.sum_congr rfl fun k hk => Finset.sum_congr rfl fun n hn => by rw [h k hk n hn]
theorem norm_sumRowsG_le (D : NData) {T : ℝ} (hT : 2 ≤ T) (r : ℕ → ℕ → ℂ) {g : ℕ → ℕ → ℝ}
    (hr : ∀ k ∈ Krange D.L.θ T, ∀ n ∈ D.S T, ‖r k n‖ ≤ g k n) :
    ‖sumRowsG (Fm D.L) T D.L.θ (D.S T) (D.v T) r‖ ≤ D.M * ∑ k ∈ Krange D.L.θ T, ∑ n ∈ D.S T, g k n := by
  have hT₁ : 1 < T := by linarith
  rw [Finset.mul_sum]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k hk => ?_)
  rw [Finset.mul_sum]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun n hn => ?_)
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_mul]
  have hm := abs_mollifier_le D hT₁ hk
  have hv := D.hM.2 T hT n
  have hc : |PrincipalBand.mollifier (Fm D.L) (Real.log T) k| * |D.v T n| ≤ D.M :=
    (mul_le_mul hm hv (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
  exact mul_le_mul hc (hr k hk n hn) (norm_nonneg _) D.hM.1
theorem sum_inv_S_le (D : NData) {T : ℝ} (hT : 2 ≤ T) :
    ∑ n ∈ D.S T, (1:ℝ) / n ≤ 1 + Real.log ⌊T ^ D.h⌋₊ := by
  have hS : D.S T ⊆ Finset.Icc 1 ⌊T ^ D.h⌋₊ := by
    have h := D.hS T hT
    simpa only [Krange, ymol] using h
  exact (Finset.sum_le_sum_of_subset_of_nonneg hS (fun _ _ _ => by positivity)).trans
    (BHB.Arith.sum_Icc_one_div_le_one_add_log _)
theorem card_Krange_le {θ T : ℝ} (hT : 0 < T) : ((Krange θ T).card : ℝ) ≤ T ^ θ := by
  simp only [Krange, ymol, Nat.card_Icc, Nat.add_sub_cancel]
  exact Nat.floor_le (Real.rpow_pos_of_pos hT _).le
theorem n_le_rpow (D : NData) {T : ℝ} (hT : 2 ≤ T) {n : ℕ} (hn : n ∈ D.S T) : (n:ℝ) ≤ T ^ D.h := by
  have h := (Finset.mem_Icc.mp (D.hS T hT hn)).2
  have h' := (Nat.le_floor_iff (by unfold ymol; positivity)).mp h
  rwa [ymol] at h'
theorem one_le_n (D : NData) {T : ℝ} (hT : 2 ≤ T) {n : ℕ} (hn : n ∈ D.S T) : 1 ≤ n :=
  (Finset.mem_Icc.mp (D.hS T hT hn)).1
theorem k_lt_n {θ T : ℝ} (hT : 0 < T) {k n : ℕ} (hk : k ∈ Krange θ T) (hn : T ^ θ < (n:ℝ)) : k < n := by
  have hkT : (k:ℝ) ≤ T ^ θ := by
    have h := (Nat.le_floor_iff (by unfold ymol; positivity)).mp (Finset.mem_Icc.mp hk).2
    rwa [ymol] at h
  exact_mod_cast hkT.trans_lt hn
theorem log_floor_le (D : NData) {T : ℝ} (hT : 1 ≤ T) (hL : 1 ≤ Real.log T) :
    1 + Real.log ⌊T ^ D.h⌋₊ ≤ 2 * Real.log T := by
  have hT₀ : 0 < T := by linarith
  have hMT : (⌊T ^ D.h⌋₊ : ℝ) ≤ T := (Nat.floor_le (Real.rpow_pos_of_pos hT₀ _).le).trans
    ((Real.rpow_le_rpow_of_exponent_le hT D.hh₁.le).trans_eq (Real.rpow_one T))
  by_cases hm : ⌊T ^ D.h⌋₊ = 0
  · rw [hm, Nat.cast_zero, Real.log_zero]; linarith
  · have := Real.log_le_log (by exact_mod_cast Nat.pos_of_ne_zero hm) hMT
    linarith
theorem band_boundG (D : NData) {T B : ℝ} (hT : 2 ≤ T) (hB : 0 ≤ B) (r : ℕ → ℕ → ℂ)
    (hr : ∀ k ∈ Krange D.L.θ T, ∀ n ∈ D.S T, ‖r k n‖ ≤ B / n) :
    ‖sumRowsG (Fm D.L) T D.L.θ (D.S T) (D.v T) r‖ ≤ T ^ D.L.θ * D.M * B * (1 + Real.log ⌊T ^ D.h⌋₊) := by
  have hT₀ : 0 < T := by linarith
  apply (norm_sumRowsG_le D hT r hr).trans
  have hin : ∀ k ∈ Krange D.L.θ T, ∑ n ∈ D.S T, B / (n:ℝ) ≤ B * (1 + Real.log ⌊T ^ D.h⌋₊) := by
    intro k _
    simp_rw [div_eq_mul_one_div B]
    rw [← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (sum_inv_S_le D hT) hB
  have hlog : 0 ≤ 1 + Real.log ⌊T ^ D.h⌋₊ := by positivity [Real.log_natCast_nonneg ⌊T ^ D.h⌋₊]
  calc D.M * ∑ k ∈ Krange D.L.θ T, ∑ n ∈ D.S T, B / (n:ℝ)
      ≤ D.M * ∑ _k ∈ Krange D.L.θ T, B * (1 + Real.log ⌊T ^ D.h⌋₊) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum hin) D.hM.1
    _ = D.M * ((Krange D.L.θ T).card * (B * (1 + Real.log ⌊T ^ D.h⌋₊))) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ D.M * (T ^ D.L.θ * (B * (1 + Real.log ⌊T ^ D.h⌋₊))) := by
        gcongr
        · exact D.hM.1
        · exact card_Krange_le hT₀
    _ = _ := by ring
theorem sumRowsG_recip (w : BHB.Weight) {T : ℝ} (hT : 1 < T) (D : NData) :
    sumRowsG (Fm D.L) T D.L.θ (D.S T) (D.v T) (recipRow w T) = D.Forw w T := by
  let A : ℂ := (T : ℂ) * w.k 0
  let f : ℕ → ℕ → ℕ → ℝ := fun k m n => if m * k ∣ n then dco (Xtr T) m * Λ (n / (m * k)) else 0
  have hterm : ∀ k ∈ Krange D.L.θ T, ∀ n ∈ D.S T,
      ((PrincipalBand.mollifier (Fm D.L) (Real.log T) k * D.v T n : ℝ) : ℂ) * recipRow w T k n =
        A * ((D.v T n / n * ∑ m ∈ Mrange (Xtr T),
          (if m * k ∣ n then bcoefP D.L.P D.L.θ T k * dco (Xtr T) m * Λ (n / (m * k)) else 0) : ℝ) : ℂ) := by
    intro k hk n _
    have hb := bcoefP_eq_mollifier D.L hT (Finset.mem_Icc.mp hk).1
    have hs : (∑ m ∈ Mrange (Xtr T),
        (if m * k ∣ n then bcoefP D.L.P D.L.θ T k * dco (Xtr T) m * Λ (n / (m * k)) else 0)) =
        bcoefP D.L.P D.L.θ T k * ∑ m ∈ Mrange (Xtr T), f k m n := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun m _ => ?_
      simp only [f]
      split_ifs <;> ring
    rw [hs, ← hb]
    unfold recipRow
    simp only [f]
    push_cast
    ring
  unfold NData.Forw
  rw [sumRowsG, Finset.sum_congr rfl fun k hk => Finset.sum_congr rfl fun n hn => hterm k hk n hn]
  simp_rw [← Finset.mul_sum]
  rw [Finset.sum_comm]
  congr 1
  unfold forwCoef
  push_cast
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [Finset.mul_sum]
end L1
end Distinct67.WPD
end
end Src_Distinct67_WPD_LongRed_Rows
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
