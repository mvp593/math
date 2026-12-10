/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
-- Public proof by Kristian Muri Knausgård, adapted to this package. See NOTICE.
import Submission.PublicKnausgard.Part4
import Lean
section Src_BHB_Red_Limit

open MeasureTheory Complex Filter Topology
open scoped BigOperators Real

noncomputable section

namespace BHB.Red

def Psharp (s : ℂ) (x : ℝ) : ℂ :=
  (Real.log x : ℂ) * (x : ℂ) ^ (1 - s) / (1 - s) - (x : ℂ) ^ (1 - s) / (1 - s) ^ 2

def Asharp (s : ℂ) (x : ℝ) : ℂ := ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, (Real.log n : ℂ) * (n : ℂ) ^ (-s)

theorem hasDerivAt_Psharp {s : ℂ} (hs : s ≠ 1) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (fun y : ℝ => Psharp s y) ((Real.log x : ℂ) * (x : ℂ) ^ (-s)) x := by
  have h1s : (1 - s) ≠ 0 := sub_ne_zero.mpr (Ne.symm hs)
  have hpow : HasDerivAt (fun y : ℝ => (y : ℂ) ^ (1 - s)) ((1 - s) * (x : ℂ) ^ (-s)) x := by
    have := hasDerivAt_ofReal_cpow_const (x := x) hx.ne' h1s
    simpa [show (1 - s - 1) = -s by ring] using this
  have hlog : HasDerivAt (fun y : ℝ => (Real.log y : ℂ)) ((x⁻¹ : ℝ) : ℂ) x :=
    (Real.hasDerivAt_log hx.ne').ofReal_comp
  have h := ((hlog.mul hpow).div_const (1 - s)).sub (hpow.div_const ((1 - s) ^ 2))
  have h2 : HasDerivAt (fun y : ℝ => Psharp s y)
      ((((x⁻¹ : ℝ) : ℂ) * (x : ℂ) ^ (1 - s) + (Real.log x : ℂ) * ((1 - s) * (x : ℂ) ^ (-s)))
          / (1 - s)
        - (1 - s) * (x : ℂ) ^ (-s) / (1 - s) ^ 2) x := h
  refine h2.congr_deriv ?_
  have hxc : (x : ℂ) ≠ 0 := by exact_mod_cast hx.ne'
  have : (x : ℂ) ^ (1 - s) = (x : ℂ) * (x : ℂ) ^ (-s) := by
    rw [sub_eq_add_neg, Complex.cpow_add _ _ hxc, Complex.cpow_one]
  rw [this]
  push_cast
  field_simp
  ring

theorem norm_Psharp_le (t : ℝ) : ∃ C : ℝ, ∀ x : ℝ, 0 < x →
    ‖Psharp (1 / 2 + (t : ℂ) * I) x‖ ≤ C * Real.sqrt x * (1 + |Real.log x|) := by
  set s : ℂ := 1 / 2 + (t : ℂ) * I with hs
  refine ⟨1 / ‖1 - s‖ + 1 / ‖1 - s‖ ^ 2, fun x hx => ?_⟩
  have hnorm : ‖(x : ℂ) ^ (1 - s)‖ = Real.sqrt x := by
    rw [Complex.norm_cpow_eq_rpow_re_of_pos hx, Real.sqrt_eq_rpow]
    congr 1
    simp [hs]; norm_num
  unfold Psharp
  calc ‖(Real.log x : ℂ) * (x : ℂ) ^ (1 - s) / (1 - s) - (x : ℂ) ^ (1 - s) / (1 - s) ^ 2‖
      ≤ ‖(Real.log x : ℂ) * (x : ℂ) ^ (1 - s) / (1 - s)‖ + ‖(x : ℂ) ^ (1 - s) / (1 - s) ^ 2‖ :=
        norm_sub_le _ _
    _ = |Real.log x| * Real.sqrt x / ‖1 - s‖ + Real.sqrt x / ‖1 - s‖ ^ 2 := by
      rw [norm_div, norm_mul, norm_div, norm_pow, hnorm, Complex.norm_real, Real.norm_eq_abs]
    _ ≤ (1 / ‖1 - s‖ + 1 / ‖1 - s‖ ^ 2) * Real.sqrt x * (1 + |Real.log x|) := by
      have e : (1 / ‖1 - s‖ + 1 / ‖1 - s‖ ^ 2) * Real.sqrt x * (1 + |Real.log x|)
          = (|Real.log x| * Real.sqrt x / ‖1 - s‖ + Real.sqrt x / ‖1 - s‖ ^ 2)
            + (Real.sqrt x / ‖1 - s‖ + |Real.log x| * Real.sqrt x / ‖1 - s‖ ^ 2) := by ring
      rw [e]
      have : 0 ≤ Real.sqrt x / ‖1 - s‖ + |Real.log x| * Real.sqrt x / ‖1 - s‖ ^ 2 := by positivity
      linarith

theorem TRL.integral_log_rpow_Ioi {a : ℝ} (ha : 1 ≤ a) :
    IntegrableOn (fun x : ℝ => x ^ (-(3 / 2) : ℝ) * Real.log x) (Set.Ioi a) ∧
    ∫ x in Set.Ioi a, x ^ (-(3 / 2) : ℝ) * Real.log x = (2 * Real.log a + 4) / Real.sqrt a := by
  set g : ℝ → ℝ := fun x => -((2 * Real.log x + 4) * x ^ (-(1 / 2) : ℝ)) with hg
  have hderiv : ∀ x ∈ Set.Ici a, HasDerivAt g (x ^ (-(3 / 2) : ℝ) * Real.log x) x := by
    intro x hx
    have hx0 : 0 < x := lt_of_lt_of_le one_pos (ha.trans hx)
    have h1 := ((Real.hasDerivAt_log hx0.ne').const_mul 2).add_const 4
    have h2 := Real.hasDerivAt_rpow_const (x := x) (p := -(1 / 2)) (Or.inl hx0.ne')
    have h3 := (h1.mul h2).neg
    refine h3.congr_deriv ?_
    have e1 : x ^ (-(1 / 2) - 1 : ℝ) = x ^ (-(3 / 2) : ℝ) := by norm_num
    have e2 : x ^ (-(1 / 2) : ℝ) = x ^ (-(3 / 2) : ℝ) * x := by
      rw [← Real.rpow_add_one hx0.ne']; norm_num
    rw [e1, e2]
    field_simp
    ring
  have hpos : ∀ x ∈ Set.Ioi a, 0 ≤ x ^ (-(3 / 2) : ℝ) * Real.log x := by
    intro x hx
    have hx1 : 1 ≤ x := ha.trans (le_of_lt hx)
    exact mul_nonneg (Real.rpow_nonneg (by linarith) _) (Real.log_nonneg hx1)
  have hlim : Tendsto g atTop (𝓝 0) := by
    have t1 : Tendsto (fun x : ℝ => Real.log x / x ^ (1 / 2 : ℝ)) atTop (𝓝 0) :=
      (isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2)).tendsto_div_nhds_zero
    have t2 : Tendsto (fun x : ℝ => x ^ (-(1 / 2) : ℝ)) atTop (𝓝 0) :=
      tendsto_rpow_neg_atTop (by norm_num)
    have t3 := ((t1.const_mul 2).add (t2.const_mul 4)).neg
    simp only [mul_zero, add_zero, neg_zero] at t3
    refine t3.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with x hx
    simp only [hg]
    rw [Real.rpow_neg hx.le]
    field_simp
  refine ⟨integrableOn_Ioi_deriv_of_nonneg' hderiv hpos hlim, ?_⟩
  rw [integral_Ioi_of_hasDerivAt_of_nonneg' hderiv hpos hlim]
  have ha0 : 0 < a := by linarith
  simp only [hg]
  rw [Real.rpow_neg ha0.le, ← Real.sqrt_eq_rpow]
  field_simp
  ring

theorem norm_zeta0_remainders_le (t : ℝ) (N : ℕ) (hN : 1 ≤ N) :
    ‖∫ x in Set.Ioi (N : ℝ), ((⌊x⌋ : ℂ) + 1 / 2 - (x : ℂ))
        * (x : ℂ) ^ (-(1 / 2 + (t : ℂ) * I) - 1)‖ ≤ 2 / Real.sqrt N ∧
    ‖∫ x in Set.Ioi (N : ℝ), ((⌊x⌋ : ℂ) + 1 / 2 - (x : ℂ))
        * (x : ℂ) ^ (-(1 / 2 + (t : ℂ) * I) - 1) * (-(Real.log x : ℂ))‖
      ≤ (Real.log N + 2) / Real.sqrt N := by
  have hN0 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hNpos : (0 : ℝ) < N := by linarith
  constructor
  · have h1 := ZetaBnd_aux1b N hN (σ := 1 / 2) (t := t) (by norm_num)
    have e : (N : ℝ) ^ (-(1 / 2) : ℝ) / (1 / 2) = 2 / Real.sqrt N := by
      rw [Real.rpow_neg hNpos.le, ← Real.sqrt_eq_rpow]
      field_simp
    rw [e] at h1
    refine le_of_eq_of_le ?_ h1
    congr 1
    refine setIntegral_congr_fun measurableSet_Ioi fun x _ => ?_
    rw [div_cpow_eq_cpow_neg]
    congr 2
    push_cast
    ring
  · obtain ⟨hint, hval⟩ := TRL.integral_log_rpow_Ioi hN0
    calc ‖∫ x in Set.Ioi (N : ℝ), ((⌊x⌋ : ℂ) + 1 / 2 - (x : ℂ))
            * (x : ℂ) ^ (-(1 / 2 + (t : ℂ) * I) - 1) * (-(Real.log x : ℂ))‖
        ≤ ∫ x in Set.Ioi (N : ℝ), 1 / 2 * (x ^ (-(3 / 2) : ℝ) * Real.log x) := by
          refine norm_integral_le_of_norm_le (hint.const_mul (1 / 2)) ?_
          refine (ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun x hx => ?_)
          have hx1 : (1 : ℝ) < x := lt_of_le_of_lt hN0 hx
          have hx0 : (0 : ℝ) < x := by linarith
          have ha : ‖(⌊x⌋ : ℂ) + 1 / 2 - (x : ℂ)‖ ≤ 1 / 2 := by
            have := ZetaSum_aux1_3 x
            have e : (⌊x⌋ : ℂ) + 1 / 2 - (x : ℂ) = (((⌊x⌋ : ℝ) + 1 / 2 - x : ℝ) : ℂ) := by
              push_cast; ring
            rw [e, Complex.norm_real]
            exact this
          have hb : ‖(x : ℂ) ^ (-(1 / 2 + (t : ℂ) * I) - 1)‖ = x ^ (-(3 / 2) : ℝ) := by
            rw [Complex.norm_cpow_eq_rpow_re_of_pos hx0]
            congr 1
            simp; norm_num
          have hc : ‖-(Real.log x : ℂ)‖ = Real.log x := by
            rw [norm_neg, Complex.norm_real, Real.norm_eq_abs,
              abs_of_nonneg (Real.log_nonneg hx1.le)]
          rw [norm_mul, norm_mul, hb, hc, mul_assoc]
          exact mul_le_mul_of_nonneg_right ha
            (mul_nonneg (Real.rpow_nonneg hx0.le _) (Real.log_nonneg hx1.le))
      _ = 1 / 2 * ((2 * Real.log N + 4) / Real.sqrt N) := by
          rw [integral_const_mul, hval]
      _ = (Real.log N + 2) / Real.sqrt N := by ring

theorem deriv_zeta_sharp_nat (t : ℝ) : ∃ C : ℝ, ∀ N : ℕ, 1 ≤ N →
    ‖deriv riemannZeta (1 / 2 + (t : ℂ) * I) + Asharp (1 / 2 + (t : ℂ) * I) N
        - Psharp (1 / 2 + (t : ℂ) * I) N‖
      ≤ C * (1 + Real.log N) / Real.sqrt N := by
  refine ⟨3 + 2 * ‖(1 / 2 + (t : ℂ) * I : ℂ)‖, fun N hN => ?_⟩
  obtain ⟨hI1, hI2⟩ := norm_zeta0_remainders_le t N hN
  set s : ℂ := 1 / 2 + (t : ℂ) * I with hs
  have hre : 0 < s.re := by simp [hs]
  have hne : s ≠ 1 := by
    intro h
    have := congrArg Complex.re h
    simp [hs] at this
  have hN0 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hNpos : (0 : ℝ) < N := by linarith
  have hd : deriv riemannZeta s = ζ₀' N s := by
    rw [← DerivZeta0EqDerivZeta hN hre hne, (HasDerivAtZeta0 hN hre hne).deriv]
  have hA : Asharp s N = -∑ n ∈ Finset.range (N + 1), -1 / (n : ℂ) ^ s * (Real.log n : ℂ) := by
    unfold Asharp
    rw [Nat.floor_natCast, ← Finset.sum_neg_distrib]
    have hsub : Finset.Icc 1 N ⊆ Finset.range (N + 1) := by
      intro n hn; rw [Finset.mem_Icc] at hn; rw [Finset.mem_range]; omega
    rw [← Finset.sum_subset hsub]
    · refine Finset.sum_congr rfl fun n _ => ?_
      rw [Complex.cpow_neg]; ring
    · intro n hn hn'
      have : n = 0 := by rw [Finset.mem_range] at hn; rw [Finset.mem_Icc] at hn'; omega
      subst this; simp
  have key : deriv riemannZeta s + Asharp s N - Psharp s N
      = (Real.log N : ℂ) * (N : ℂ) ^ (-s) / 2
        + ((∫ x in Set.Ioi (N : ℝ), ((⌊x⌋ : ℂ) + 1 / 2 - (x : ℂ)) * (x : ℂ) ^ (-s - 1))
          + s * ∫ x in Set.Ioi (N : ℝ), ((⌊x⌋ : ℂ) + 1 / 2 - (x : ℂ)) * (x : ℂ) ^ (-s - 1)
              * (-(Real.log x : ℂ))) := by
    rw [hd, hA]
    unfold ζ₀' Psharp
    rw [Complex.ofReal_natCast]
    ring
  have hlogN : 0 ≤ Real.log N := Real.log_nonneg hN0
  have hsq : 0 < Real.sqrt N := Real.sqrt_pos.mpr hNpos
  have hn1 : ‖(Real.log N : ℂ) * (N : ℂ) ^ (-s) / 2‖ = Real.log N / 2 / Real.sqrt N := by
    rw [norm_div, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hlogN,
      Complex.norm_natCast_cpow_of_pos (by omega)]
    have : (-s).re = -(1 / 2 : ℝ) := by simp [hs]
    rw [this, Real.rpow_neg hNpos.le, ← Real.sqrt_eq_rpow]
    simp only [Complex.norm_ofNat]
    field_simp
  rw [key]
  calc _ ≤ ‖(Real.log N : ℂ) * (N : ℂ) ^ (-s) / 2‖
        + (‖∫ x in Set.Ioi (N : ℝ), ((⌊x⌋ : ℂ) + 1 / 2 - (x : ℂ)) * (x : ℂ) ^ (-s - 1)‖
          + ‖s‖ * ‖∫ x in Set.Ioi (N : ℝ), ((⌊x⌋ : ℂ) + 1 / 2 - (x : ℂ)) * (x : ℂ) ^ (-s - 1)
              * (-(Real.log x : ℂ))‖) := by
        refine (norm_add_le _ _).trans (add_le_add le_rfl ((norm_add_le _ _).trans ?_))
        rw [norm_mul]
    _ ≤ Real.log N / 2 / Real.sqrt N + (2 / Real.sqrt N
          + ‖s‖ * ((Real.log N + 2) / Real.sqrt N)) := by
        rw [hn1]
        exact add_le_add le_rfl (add_le_add hI1 (mul_le_mul_of_nonneg_left hI2 (norm_nonneg _)))
    _ = (Real.log N / 2 + 2 + ‖s‖ * (Real.log N + 2)) / Real.sqrt N := by ring
    _ ≤ (3 + 2 * ‖s‖) * (1 + Real.log N) / Real.sqrt N := by
        apply div_le_div_of_nonneg_right _ hsq.le
        nlinarith [norm_nonneg s, mul_nonneg (norm_nonneg s) hlogN]

theorem deriv_zeta_sharp (t : ℝ) : ∃ C : ℝ, ∀ x : ℝ, 1 ≤ x →
    ‖deriv riemannZeta (1 / 2 + (t : ℂ) * I) + Asharp (1 / 2 + (t : ℂ) * I) x
        - Psharp (1 / 2 + (t : ℂ) * I) x‖
      ≤ C * (1 + Real.log x) / Real.sqrt x := by
  obtain ⟨C₀, hC₀⟩ := deriv_zeta_sharp_nat t
  refine ⟨2 * (|C₀| + 1), fun x hx => ?_⟩
  set s : ℂ := 1 / 2 + (t : ℂ) * I with hs
  have hne : s ≠ 1 := by
    intro h
    have := congrArg Complex.re h
    simp [hs] at this
  set N : ℕ := ⌊x⌋₊ with hNdef
  have hx0 : 0 < x := by linarith
  have hN : 1 ≤ N := (Nat.one_le_floor_iff x).mpr hx
  have hN0 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hNpos : (0 : ℝ) < N := by linarith
  have hNx : (N : ℝ) ≤ x := Nat.floor_le hx0.le
  have hxN : x < N + 1 := Nat.lt_floor_add_one x
  have hA : Asharp s x = Asharp s N := by unfold Asharp; rw [Nat.floor_natCast]
  have hsqN : 0 < Real.sqrt N := Real.sqrt_pos.mpr hNpos
  have hsqx : 0 < Real.sqrt x := Real.sqrt_pos.mpr hx0
  have hlogx : 0 ≤ Real.log x := Real.log_nonneg hx
  have hP : ‖Psharp s x - Psharp s N‖ ≤ Real.log x / Real.sqrt N * ‖x - N‖ := by
    refine Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (f := fun y : ℝ => Psharp s y)
      (s := Set.Icc (N : ℝ) x)
      (fun y hy => (hasDerivAt_Psharp hne (lt_of_lt_of_le hNpos hy.1)).hasDerivWithinAt) ?_
      (convex_Icc _ _) (Set.left_mem_Icc.mpr hNx) (Set.right_mem_Icc.mpr hNx)
    intro y hy
    have hy1 : 1 ≤ y := hN0.trans hy.1
    have hy0 : 0 < y := by linarith
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.log_nonneg hy1),
      Complex.norm_cpow_eq_rpow_re_of_pos hy0]
    have : (-s).re = -(1 / 2 : ℝ) := by simp [hs]
    rw [this, Real.rpow_neg hy0.le, ← Real.sqrt_eq_rpow, ← div_eq_mul_inv]
    exact div_le_div₀ hlogx (Real.log_le_log hy0 hy.2) hsqN (Real.sqrt_le_sqrt hy.1)
  have hnat := hC₀ N hN
  have hlogN : Real.log N ≤ Real.log x := Real.log_le_log hNpos hNx
  have hlogN0 : 0 ≤ Real.log N := Real.log_nonneg hN0
  have hxN' : ‖x - N‖ ≤ 1 := by
    rw [Real.norm_eq_abs, abs_of_nonneg (by linarith)]; linarith
  have h1 : ‖deriv riemannZeta s + Asharp s x - Psharp s x‖
      ≤ (|C₀| + 1) * (1 + Real.log x) / Real.sqrt N := by
    have e : deriv riemannZeta s + Asharp s x - Psharp s x
        = (deriv riemannZeta s + Asharp s N - Psharp s N) - (Psharp s x - Psharp s N) := by
      rw [hA]; ring
    rw [e]
    calc _ ≤ ‖deriv riemannZeta s + Asharp s N - Psharp s N‖ + ‖Psharp s x - Psharp s N‖ :=
          norm_sub_le _ _
      _ ≤ C₀ * (1 + Real.log N) / Real.sqrt N + Real.log x / Real.sqrt N * ‖x - N‖ :=
          add_le_add hnat hP
      _ ≤ |C₀| * (1 + Real.log x) / Real.sqrt N + Real.log x / Real.sqrt N * 1 := by
          apply add_le_add
          · apply div_le_div_of_nonneg_right _ hsqN.le
            calc C₀ * (1 + Real.log N) ≤ |C₀| * (1 + Real.log N) :=
                  mul_le_mul_of_nonneg_right (le_abs_self _) (by linarith)
              _ ≤ |C₀| * (1 + Real.log x) :=
                  mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg _)
          · exact mul_le_mul_of_nonneg_left hxN' (div_nonneg hlogx hsqN.le)
      _ ≤ (|C₀| + 1) * (1 + Real.log x) / Real.sqrt N := by
          rw [mul_one, ← add_div]
          apply div_le_div_of_nonneg_right _ hsqN.le
          nlinarith [abs_nonneg C₀]
  have hsq : Real.sqrt x ≤ 2 * Real.sqrt N := by
    rw [Real.sqrt_le_iff]
    refine ⟨by positivity, ?_⟩
    rw [mul_pow, Real.sq_sqrt hNpos.le]
    linarith
  refine h1.trans ?_
  rw [div_le_div_iff₀ hsqN hsqx]
  have hA0 : 0 ≤ (|C₀| + 1) * (1 + Real.log x) := by positivity
  calc (|C₀| + 1) * (1 + Real.log x) * Real.sqrt x
      ≤ (|C₀| + 1) * (1 + Real.log x) * (2 * Real.sqrt N) := mul_le_mul_of_nonneg_left hsq hA0
    _ = 2 * (|C₀| + 1) * (1 + Real.log x) * Real.sqrt N := by ring

theorem TRL.deriv_vcut_eq_zero_of_abs_lt_one {y : ℝ} (hy : |y| < 1) : deriv vcut y = 0 := by
  have h1 : vcut =ᶠ[𝓝 y] fun _ => (1 : ℝ) := by
    have : {z : ℝ | |z| < 1} ∈ 𝓝 y := (isOpen_lt continuous_abs continuous_const).mem_nhds hy
    filter_upwards [this] with z hz
    exact vcut_of_abs_le_one (le_of_lt hz)
  rw [h1.deriv_eq, deriv_const]

theorem TRL.deriv_vcut_eq_zero_of_two_lt_abs {y : ℝ} (hy : 2 < |y|) : deriv vcut y = 0 := by
  have h1 : vcut =ᶠ[𝓝 y] fun _ => (0 : ℝ) := by
    have : {z : ℝ | 2 < |z|} ∈ 𝓝 y := (isOpen_lt continuous_const continuous_abs).mem_nhds hy
    filter_upwards [this] with z hz
    exact vcut_of_two_le_abs (le_of_lt hz)
  rw [h1.deriv_eq, deriv_const]

theorem TRL.deriv_vcut_scale_eq_zero {X : ℝ} (hX : 0 < X) {μ : ℝ} (hμ : 0 ≤ μ)
    (h : μ < X ∨ 2 * X < μ) : deriv vcut (μ / X) = 0 := by
  rcases h with h | h
  · apply TRL.deriv_vcut_eq_zero_of_abs_lt_one
    rw [abs_of_nonneg (div_nonneg hμ hX.le), div_lt_one hX]
    exact h
  · apply TRL.deriv_vcut_eq_zero_of_two_lt_abs
    rw [abs_of_nonneg (div_nonneg hμ hX.le), lt_div_iff₀ hX]
    exact h

theorem TRL.continuous_deriv_vcut : Continuous (deriv vcut) :=
  (contDiff_vcut 1).continuous_deriv (by norm_num)

theorem TRL.hasDerivAt_vcut_scale (X μ : ℝ) :
    HasDerivAt (fun ν : ℝ => vcut (ν / X)) (deriv vcut (μ / X) / X) μ := by
  have h1 : HasDerivAt vcut (deriv vcut (μ / X)) (μ / X) :=
    ((contDiff_vcut 1).differentiable (by norm_num) (μ / X)).hasDerivAt
  have h2 : HasDerivAt (fun ν : ℝ => ν / X) (1 / X) μ := (hasDerivAt_id μ).div_const X
  have h3 := h1.comp μ h2
  refine h3.congr_deriv ?_
  ring

theorem TRL.continuous_deriv_vcut_scale (X : ℝ) :
    Continuous (fun μ : ℝ => deriv vcut (μ / X) / X) :=
  (TRL.continuous_deriv_vcut.comp (continuous_id.div_const X)).div_const X

theorem TRL.integrable_deriv_vcut_scale {X : ℝ} (hX : 0 < X) :
    Integrable (fun μ : ℝ => deriv vcut (μ / X) / X) := by
  refine (TRL.continuous_deriv_vcut_scale X).integrable_of_hasCompactSupport ?_
  refine HasCompactSupport.intro (isCompact_Icc (a := -(2 * X)) (b := 2 * X)) fun μ hμ => ?_
  have h2 : 2 < |μ / X| := by
    rw [abs_div, abs_of_pos hX, lt_div_iff₀ hX]
    by_contra hcon
    exact hμ (abs_le.mp (not_lt.mp hcon))
  rw [TRL.deriv_vcut_eq_zero_of_two_lt_abs h2, zero_div]

theorem integral_deriv_vcut {X : ℝ} (hX : 0 < X) :
    ∫ μ in Set.Ioi (0 : ℝ), deriv vcut (μ / X) / X = -1 := by
  have hlim : Tendsto (fun μ : ℝ => vcut (μ / X)) atTop (𝓝 0) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop (2 * X)] with μ hμ
    symm
    apply vcut_of_two_le_abs
    rw [abs_of_nonneg (div_nonneg (by nlinarith) hX.le), le_div_iff₀ hX]
    exact hμ
  rw [integral_Ioi_of_hasDerivAt_of_tendsto' (fun μ _ => TRL.hasDerivAt_vcut_scale X μ)
    (TRL.integrable_deriv_vcut_scale hX).integrableOn hlim]
  rw [zero_div, vcut_of_abs_le_one (by simp)]
  norm_num

theorem integral_abs_deriv_vcut : ∃ C : ℝ, ∀ X : ℝ, 0 < X →
    (∀ μ : ℝ, 0 < μ → (μ < X ∨ 2 * X < μ) → deriv vcut (μ / X) = 0) ∧
    ∫ μ in Set.Ioi (0 : ℝ), |deriv vcut (μ / X) / X| ≤ C := by
  obtain ⟨C₀, hC₀⟩ := deriv_vcut_bdd
  refine ⟨C₀, fun X hX => ⟨fun μ hμ h => TRL.deriv_vcut_scale_eq_zero hX hμ.le h, ?_⟩⟩
  have hsub : Set.Icc X (2 * X) ⊆ Set.Ioi (0 : ℝ) := fun μ hμ => lt_of_lt_of_le hX hμ.1
  rw [setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioi hsub]
  · have h1 := norm_setIntegral_le_of_norm_le_const (μ := volume) (s := Set.Icc X (2 * X))
      (f := fun μ : ℝ => |deriv vcut (μ / X) / X|) (C := C₀ / X)
      (by rw [Real.volume_Icc]; exact ENNReal.ofReal_lt_top) (fun μ _ => by
        rw [Real.norm_eq_abs, abs_abs, abs_div, abs_of_pos hX]
        exact div_le_div_of_nonneg_right (hC₀ _) hX.le)
    rw [Real.volume_real_Icc_of_le (by linarith)] at h1
    have e : C₀ / X * (2 * X - X) = C₀ := by field_simp; ring
    rw [e] at h1
    exact (le_abs_self _).trans h1
  · intro μ hμ
    have hμ0 : 0 < μ := hμ.1
    have : μ < X ∨ 2 * X < μ := by
      by_contra hcon
      rw [not_or, not_lt, not_lt] at hcon
      exact hμ.2 ⟨hcon.1, hcon.2⟩
    rw [TRL.deriv_vcut_scale_eq_zero hX hμ0.le this, zero_div, abs_zero]

theorem Dtr_eq_integral {X : ℝ} (hX : 1 ≤ X) (s : ℂ) :
    Dtr X s = -∫ μ in Set.Ioi (0 : ℝ), Asharp s μ * ((deriv vcut (μ / X) / X : ℝ) : ℂ) := by
  have hX0 : 0 < X := by linarith
  set c : ℕ → ℂ := fun n => (Real.log n : ℂ) * (n : ℂ) ^ (-s) with hc
  set f : ℝ → ℂ := fun μ => ((vcut (μ / X) : ℝ) : ℂ) with hf
  have hfd : ∀ μ, HasDerivAt f ((deriv vcut (μ / X) / X : ℝ) : ℂ) μ := fun μ =>
    (TRL.hasDerivAt_vcut_scale X μ).ofReal_comp
  have hderiv : deriv f = fun μ => ((deriv vcut (μ / X) / X : ℝ) : ℂ) :=
    funext fun μ => (hfd μ).deriv
  have hc0 : c 0 = 0 := by simp [hc]
  have hsum : ∀ n : ℕ, ∑ k ∈ Finset.Icc 0 n, c k = ∑ k ∈ Finset.Icc 1 n, c k := by
    intro n
    symm
    apply Finset.sum_subset
    · intro k hk; rw [Finset.mem_Icc] at hk ⊢; omega
    · intro k hk hk'
      have : k = 0 := by rw [Finset.mem_Icc] at hk hk'; omega
      rw [this, hc0]
  have habel := sum_mul_eq_sub_integral_mul c (f := f) (b := 2 * X) (by positivity)
    (fun t _ => (hfd t).differentiableAt)
    (by rw [hderiv]; exact (TRL.integrable_deriv_vcut_scale hX0).ofReal.integrableOn)
  have hf2 : f (2 * X) = 0 := by
    simp only [hf]
    rw [vcut_of_two_le_abs, Complex.ofReal_zero]
    rw [mul_div_assoc, div_self hX0.ne', mul_one]
    simp
  rw [hf2, zero_mul, zero_sub] at habel
  have hD : Dtr X s = ∑ k ∈ Finset.Icc 0 ⌊2 * X⌋₊, f k * c k := by
    unfold Dtr Mrange
    symm
    rw [← Finset.sum_subset (s₁ := Finset.Icc 1 ⌊2 * X⌋₊)]
    · refine Finset.sum_congr rfl fun m _ => ?_
      simp only [hf, hc, dco]
      push_cast
      ring
    · intro k hk; rw [Finset.mem_Icc] at hk ⊢; omega
    · intro k hk hk'
      have : k = 0 := by rw [Finset.mem_Icc] at hk hk'; omega
      rw [this, hc0, mul_zero]
  rw [hD, habel]
  congr 1
  rw [setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioi
    (Set.Ioc_subset_Ioi_self : Set.Ioc (0 : ℝ) (2 * X) ⊆ Set.Ioi 0)]
  · refine setIntegral_congr_fun measurableSet_Ioc fun μ _ => ?_
    simp only [hderiv]
    rw [hsum, mul_comm]
    rfl
  · intro μ hμ
    have hμ0 : (0 : ℝ) < μ := hμ.1
    have : 2 * X < μ := by
      by_contra hcon
      exact hμ.2 ⟨hμ0, not_lt.mp hcon⟩
    rw [TRL.deriv_vcut_scale_eq_zero hX0 hμ0.le (Or.inr this), zero_div, Complex.ofReal_zero,
      mul_zero]

theorem TRL.integrableOn_Asharp_mul {X : ℝ} (hX : 0 < X) (s : ℂ) :
    IntegrableOn (fun μ : ℝ => Asharp s μ * ((deriv vcut (μ / X) / X : ℝ) : ℂ))
      (Set.Ioi (0 : ℝ)) := by
  have h1 := integrableOn_mul_sum_Icc (fun n : ℕ => (Real.log n : ℂ) * (n : ℂ) ^ (-s)) (m := 1)
    (a := 0) (b := 2 * X) le_rfl
    (g := fun μ : ℝ => ((deriv vcut (μ / X) / X : ℝ) : ℂ))
    (TRL.integrable_deriv_vcut_scale hX).ofReal.integrableOn
  have h2 : IntegrableOn (fun μ : ℝ => Asharp s μ * ((deriv vcut (μ / X) / X : ℝ) : ℂ))
      (Set.Icc 0 (2 * X)) := by
    refine h1.congr_fun (fun μ _ => ?_) measurableSet_Icc
    simp only [Asharp]
    rw [mul_comm]
  refine h2.of_forall_sdiff_eq_zero measurableSet_Ioi fun μ hμ => ?_
  have hμ0 : (0 : ℝ) < μ := hμ.1
  have : 2 * X < μ := by
    by_contra hcon
    exact hμ.2 ⟨hμ0.le, not_lt.mp hcon⟩
  rw [TRL.deriv_vcut_scale_eq_zero hX hμ0.le (Or.inr this), zero_div, Complex.ofReal_zero,
    mul_zero]

theorem TRL.integrableOn_Psharp_mul {X : ℝ} (hX : 0 < X) {s : ℂ} (hs : s ≠ 1) :
    IntegrableOn (fun μ : ℝ => Psharp s μ * ((deriv vcut (μ / X) / X : ℝ) : ℂ))
      (Set.Ioi (0 : ℝ)) := by
  have h2 : IntegrableOn (fun μ : ℝ => Psharp s μ * ((deriv vcut (μ / X) / X : ℝ) : ℂ))
      (Set.Icc X (2 * X)) := by
    apply ContinuousOn.integrableOn_compact isCompact_Icc
    apply ContinuousOn.mul
    · intro μ hμ
      exact (hasDerivAt_Psharp hs (lt_of_lt_of_le hX hμ.1)).continuousAt.continuousWithinAt
    · exact (Complex.continuous_ofReal.comp (TRL.continuous_deriv_vcut_scale X)).continuousOn
  refine h2.of_forall_sdiff_eq_zero measurableSet_Ioi fun μ hμ => ?_
  have hμ0 : (0 : ℝ) < μ := hμ.1
  have : μ < X ∨ 2 * X < μ := by
    by_contra hcon
    rw [not_or, not_lt, not_lt] at hcon
    exact hμ.2 ⟨hcon.1, hcon.2⟩
  rw [TRL.deriv_vcut_scale_eq_zero hX hμ0.le this, zero_div, Complex.ofReal_zero, mul_zero]

theorem ptr_eq_integral {X : ℝ} (hX : 0 < X) (t : ℝ) :
    ptr X (1 / 2 + (t : ℂ) * I)
      = -∫ μ in Set.Ioi (0 : ℝ), Psharp (1 / 2 + (t : ℂ) * I) μ
          * ((deriv vcut (μ / X) / X : ℝ) : ℂ) := by
  obtain ⟨CP, hCP⟩ := norm_Psharp_le t
  set s : ℂ := 1 / 2 + (t : ℂ) * I with hs
  have hre : s.re < 1 := by simp [hs]; norm_num
  have hne : s ≠ 1 := by
    intro h
    have := congrArg Complex.re h
    simp [hs] at this
  set u : ℝ → ℂ := fun μ => Psharp s μ with hu
  set u' : ℝ → ℂ := fun μ => (Real.log μ : ℂ) * (μ : ℂ) ^ (-s) with hu'
  set v : ℝ → ℂ := fun μ => ((vcut (μ / X) : ℝ) : ℂ) with hv
  set v' : ℝ → ℂ := fun μ => ((deriv vcut (μ / X) / X : ℝ) : ℂ) with hv'
  have hud : ∀ x ∈ Set.Ioi (0 : ℝ), HasDerivAt u (u' x) x := fun x hx => hasDerivAt_Psharp hne hx
  have hvd : ∀ x ∈ Set.Ioi (0 : ℝ), HasDerivAt v (v' x) x := fun x _ =>
    (TRL.hasDerivAt_vcut_scale X x).ofReal_comp
  have huv' : IntegrableOn (u * v') (Set.Ioi (0 : ℝ)) := TRL.integrableOn_Psharp_mul hX hne
  have hu'v : IntegrableOn (u' * v) (Set.Ioi (0 : ℝ)) := by
    refine (integrableOn_ptr hX hre).congr_fun (fun μ _ => ?_) measurableSet_Ioi
    simp only [hu', hv, Pi.mul_apply]
    push_cast
    ring
  have h_zero : Tendsto (u * v) (𝓝[>] 0) (𝓝 0) := by
    have hb : Tendsto (fun μ : ℝ => CP * (Real.sqrt μ + |Real.log μ * μ ^ (1 / 2 : ℝ)|))
        (𝓝[>] 0) (𝓝 0) := by
      have t1 : Tendsto (fun μ : ℝ => Real.sqrt μ) (𝓝[>] 0) (𝓝 0) := by
        have := (Real.continuous_sqrt.tendsto 0).mono_left
          (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
        rwa [Real.sqrt_zero] at this
      have t2 := (tendsto_log_mul_rpow_nhdsGT_zero (by norm_num : (0 : ℝ) < 1 / 2)).abs
      have t3 := (t1.add t2).const_mul CP
      simpa using t3
    refine squeeze_zero_norm' ?_ hb
    filter_upwards [self_mem_nhdsWithin] with μ hμ
    have hμ0 : (0 : ℝ) < μ := hμ
    have h1 := hCP μ hμ0
    have hv1 : ‖v μ‖ ≤ 1 := by
      simp only [hv]
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (vcut_nonneg _)]
      exact vcut_le_one _
    calc ‖(u * v) μ‖ = ‖u μ‖ * ‖v μ‖ := by rw [Pi.mul_apply, norm_mul]
      _ ≤ ‖u μ‖ * 1 := mul_le_mul_of_nonneg_left hv1 (norm_nonneg _)
      _ ≤ CP * Real.sqrt μ * (1 + |Real.log μ|) := by rw [mul_one]; exact h1
      _ = CP * (Real.sqrt μ + |Real.log μ * μ ^ (1 / 2 : ℝ)|) := by
          rw [abs_mul, ← Real.sqrt_eq_rpow, abs_of_nonneg (Real.sqrt_nonneg μ)]
          ring
  have h_infty : Tendsto (u * v) atTop (𝓝 0) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop (2 * X)] with μ hμ
    have : vcut (μ / X) = 0 := by
      apply vcut_of_two_le_abs
      rw [abs_of_nonneg (div_nonneg (by nlinarith) hX.le), le_div_iff₀ hX]
      exact hμ
    simp only [Pi.mul_apply, hv, this, Complex.ofReal_zero, mul_zero]
  have h := integral_Ioi_mul_deriv_eq_deriv_mul hud hvd huv' hu'v h_zero h_infty
  simp only [hu, hv'] at h
  rw [h, sub_zero, zero_sub, neg_neg]
  unfold ptr
  refine setIntegral_congr_fun measurableSet_Ioi fun μ _ => ?_
  simp only [hu', hv]
  push_cast
  ring

theorem trunc_limit_bound (t : ℝ) : ∃ C : ℝ, ∀ X : ℝ, 2 ≤ X →
    ‖(-Dtr X (1 / 2 + (t : ℂ) * I) + ptr X (1 / 2 + (t : ℂ) * I))
        - deriv riemannZeta (1 / 2 + (t : ℂ) * I)‖
      ≤ C * (1 + Real.log X) / Real.sqrt X := by
  obtain ⟨C₁, hC₁⟩ := deriv_zeta_sharp t
  obtain ⟨C₂, hC₂⟩ := integral_abs_deriv_vcut
  have hC₂0 : 0 ≤ C₂ :=
    (integral_nonneg fun μ => abs_nonneg _).trans (hC₂ 1 one_pos).2
  refine ⟨2 * |C₁| * C₂, fun X hX => ?_⟩
  set s : ℂ := 1 / 2 + (t : ℂ) * I with hs
  have hne : s ≠ 1 := by
    intro h
    have := congrArg Complex.re h
    simp [hs] at this
  have hX0 : 0 < X := by linarith
  have hX1 : 1 ≤ X := by linarith
  have hsqX : 0 < Real.sqrt X := Real.sqrt_pos.mpr hX0
  set g : ℝ → ℂ := fun μ => ((deriv vcut (μ / X) / X : ℝ) : ℂ) with hg
  have hgi : IntegrableOn g (Set.Ioi (0 : ℝ)) :=
    (TRL.integrable_deriv_vcut_scale hX0).ofReal.integrableOn
  have hAi := TRL.integrableOn_Asharp_mul hX0 s
  have hPi := TRL.integrableOn_Psharp_mul hX0 hne
  have hgint : ∫ μ in Set.Ioi (0 : ℝ), g μ = -1 := by
    simp only [hg]
    rw [integral_complex_ofReal, integral_deriv_vcut hX0]
    norm_num
  have key : (-Dtr X s + ptr X s) - deriv riemannZeta s
      = ∫ μ in Set.Ioi (0 : ℝ), (deriv riemannZeta s + Asharp s μ - Psharp s μ) * g μ := by
    have e : ∀ μ : ℝ, (deriv riemannZeta s + Asharp s μ - Psharp s μ) * g μ
        = deriv riemannZeta s * g μ + Asharp s μ * g μ - Psharp s μ * g μ := fun μ => by ring
    simp only [e]
    have i1 : ∫ μ in Set.Ioi (0 : ℝ),
          (deriv riemannZeta s * g μ + Asharp s μ * g μ - Psharp s μ * g μ)
        = (∫ μ in Set.Ioi (0 : ℝ), (deriv riemannZeta s * g μ + Asharp s μ * g μ))
          - ∫ μ in Set.Ioi (0 : ℝ), Psharp s μ * g μ :=
      integral_sub ((hgi.const_mul _).add hAi) hPi
    have i2 : ∫ μ in Set.Ioi (0 : ℝ), (deriv riemannZeta s * g μ + Asharp s μ * g μ)
        = (∫ μ in Set.Ioi (0 : ℝ), deriv riemannZeta s * g μ)
          + ∫ μ in Set.Ioi (0 : ℝ), Asharp s μ * g μ :=
      integral_add (hgi.const_mul _) hAi
    have i3 : ∫ μ in Set.Ioi (0 : ℝ), deriv riemannZeta s * g μ
        = deriv riemannZeta s * ∫ μ in Set.Ioi (0 : ℝ), g μ := integral_const_mul _ _
    rw [i1, i2, i3, hgint, Dtr_eq_integral hX1 s, ptr_eq_integral hX0 t]
    ring
  rw [key]
  set K : ℝ := |C₁| * (1 + Real.log (2 * X)) / Real.sqrt X with hK
  have hlog2X : 0 ≤ Real.log (2 * X) := Real.log_nonneg (by linarith)
  have hK0 : 0 ≤ K := by positivity
  have hbound : ∀ μ ∈ Set.Ioi (0 : ℝ), ‖(deriv riemannZeta s + Asharp s μ - Psharp s μ) * g μ‖
      ≤ K * |deriv vcut (μ / X) / X| := by
    intro μ hμ
    have hμ0 : (0 : ℝ) < μ := hμ
    rw [norm_mul]
    have hgn : ‖g μ‖ = |deriv vcut (μ / X) / X| := by
      simp only [hg]; rw [Complex.norm_real, Real.norm_eq_abs]
    rw [hgn]
    by_cases hcase : μ < X ∨ 2 * X < μ
    · rw [TRL.deriv_vcut_scale_eq_zero hX0 hμ0.le hcase, zero_div, abs_zero, mul_zero, mul_zero]
    · rw [not_or, not_lt, not_lt] at hcase
      refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
      have hμ1 : 1 ≤ μ := hX1.trans hcase.1
      refine (hC₁ μ hμ1).trans ?_
      have hsqμ : 0 < Real.sqrt μ := Real.sqrt_pos.mpr hμ0
      have hlogμ : 0 ≤ Real.log μ := Real.log_nonneg hμ1
      calc C₁ * (1 + Real.log μ) / Real.sqrt μ
          ≤ |C₁| * (1 + Real.log (2 * X)) / Real.sqrt μ := by
            apply div_le_div_of_nonneg_right _ hsqμ.le
            calc C₁ * (1 + Real.log μ) ≤ |C₁| * (1 + Real.log μ) :=
                  mul_le_mul_of_nonneg_right (le_abs_self _) (by linarith)
              _ ≤ |C₁| * (1 + Real.log (2 * X)) :=
                  mul_le_mul_of_nonneg_left
                    (by linarith [Real.log_le_log hμ0 hcase.2]) (abs_nonneg _)
        _ ≤ K := by
            rw [hK]
            exact div_le_div_of_nonneg_left (by positivity) hsqX (Real.sqrt_le_sqrt hcase.1)
  have habsint : IntegrableOn (fun μ : ℝ => |deriv vcut (μ / X) / X|) (Set.Ioi (0 : ℝ)) :=
    (TRL.integrable_deriv_vcut_scale hX0).abs.integrableOn
  calc ‖∫ μ in Set.Ioi (0 : ℝ), (deriv riemannZeta s + Asharp s μ - Psharp s μ) * g μ‖
      ≤ ∫ μ in Set.Ioi (0 : ℝ), K * |deriv vcut (μ / X) / X| :=
        norm_integral_le_of_norm_le (habsint.const_mul K)
          ((ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall hbound))
    _ = K * ∫ μ in Set.Ioi (0 : ℝ), |deriv vcut (μ / X) / X| := integral_const_mul _ _
    _ ≤ K * C₂ := mul_le_mul_of_nonneg_left (hC₂ X hX0).2 hK0
    _ ≤ 2 * |C₁| * C₂ * (1 + Real.log X) / Real.sqrt X := by
        rw [hK, div_mul_eq_mul_div]
        apply div_le_div_of_nonneg_right _ hsqX.le
        have hl : Real.log (2 * X) ≤ 1 + Real.log X := by
          rw [Real.log_mul (by norm_num) hX0.ne']
          linarith [Real.log_two_lt_d9]
        have hlX : 0 ≤ Real.log X := Real.log_nonneg hX1
        have h3 : 1 + Real.log (2 * X) ≤ 2 * (1 + Real.log X) := by linarith
        calc |C₁| * (1 + Real.log (2 * X)) * C₂
            ≤ |C₁| * (2 * (1 + Real.log X)) * C₂ :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h3 (abs_nonneg _)) hC₂0
          _ = 2 * |C₁| * C₂ * (1 + Real.log X) := by ring

theorem tendsto_trunc (t : ℝ) :
    Tendsto (fun X : ℝ => -Dtr X (1 / 2 + (t : ℂ) * I) + ptr X (1 / 2 + (t : ℂ) * I)) atTop
      (𝓝 (deriv riemannZeta (1 / 2 + (t : ℂ) * I))) := by
  obtain ⟨C, hC⟩ := trunc_limit_bound t
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hlim : Tendsto (fun X : ℝ => C * (1 + Real.log X) / Real.sqrt X) atTop (𝓝 0) := by
    have t1 : Tendsto (fun x : ℝ => Real.log x / x ^ (1 / 2 : ℝ)) atTop (𝓝 0) :=
      (isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2)).tendsto_div_nhds_zero
    have t2 : Tendsto (fun x : ℝ => x ^ (-(1 / 2) : ℝ)) atTop (𝓝 0) :=
      tendsto_rpow_neg_atTop (by norm_num)
    have t3 := (t2.add t1).const_mul C
    simp only [add_zero, mul_zero] at t3
    refine t3.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with x hx
    rw [Real.rpow_neg hx.le, ← Real.sqrt_eq_rpow]
    field_simp
  exact squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _)
    ((eventually_ge_atTop 2).mono fun X hX => hC X hX) hlim

end BHB.Red
end
end Src_BHB_Red_Limit

section Src_BHB_Red_TruncMain

open MeasureTheory Complex Filter Topology
open scoped BigOperators Real

noncomputable section

namespace BHB.Red

theorem Etr_le (A : ℕ) (hA : 2 ≤ A) : ∃ C : ℝ, ∀ X : ℝ, 2 ≤ X → ∀ t : ℝ,
    ‖Etr X (1 / 2 + (t : ℂ) * I)‖ ≤ C * Real.sqrt X * Real.log X * ((1 + |t|) / X) ^ A := by
  obtain ⟨C, hC⟩ := trunc_diff_le A hA
  refine ⟨C, fun X hX t => ?_⟩
  set s : ℂ := 1 / 2 + (t : ℂ) * I with hs
  have h1 := tendsto_trunc t
  rw [← hs] at h1
  have h2 : Tendsto (fun X' : ℝ => (Dtr X' s - ptr X' s) - (Dtr X s - ptr X s)) atTop
      (𝓝 (-(Etr X s))) := by
    have e1 : (fun X' : ℝ => (Dtr X' s - ptr X' s) - (Dtr X s - ptr X s))
        = fun X' : ℝ => -(-Dtr X' s + ptr X' s) - (Dtr X s - ptr X s) := by
      funext X'; ring
    have e2 : -(Etr X s) = -(deriv riemannZeta s) - (Dtr X s - ptr X s) := by
      unfold Etr; ring
    rw [e1, e2]
    exact h1.neg.sub tendsto_const_nhds
  have h4 := h2.norm
  rw [norm_neg] at h4
  exact le_of_tendsto h4 (Filter.eventually_atTop.mpr ⟨X, fun X' hX' => hC X hX X' hX' t⟩)

theorem Etr_poly : ∃ C : ℝ, ∀ T : ℝ, 2 ≤ T → ∀ t : ℝ,
    ‖Etr (Xtr T) (1 / 2 + (t : ℂ) * I)‖ ≤ C * (1 + |t|) ^ 2 := by
  obtain ⟨C, hC⟩ := Etr_le 2 le_rfl
  refine ⟨|C|, fun T hT t => ?_⟩
  have hT1 : (1 : ℝ) ≤ T := by linarith
  have hX : 2 ≤ Xtr T := hT.trans (le_Xtr hT1)
  have hX0 : 0 < Xtr T := by linarith
  have h := hC (Xtr T) hX t
  have hsq : Real.sqrt (Xtr T) ≤ Xtr T := by
    rw [Real.sqrt_le_left hX0.le]
    nlinarith
  have hlog : Real.log (Xtr T) ≤ Xtr T := by
    linarith [Real.log_le_sub_one_of_pos hX0]
  have hlog0 : 0 ≤ Real.log (Xtr T) := Real.log_nonneg (by linarith)
  have ht : 0 ≤ 1 + |t| := by positivity
  have hkey : Real.sqrt (Xtr T) * Real.log (Xtr T) * ((1 + |t|) / Xtr T) ^ 2 ≤ (1 + |t|) ^ 2 := by
    rw [div_pow]
    have h5 : Real.sqrt (Xtr T) * Real.log (Xtr T) ≤ Xtr T ^ 2 := by
      rw [pow_two]
      exact mul_le_mul hsq hlog hlog0 hX0.le
    calc Real.sqrt (Xtr T) * Real.log (Xtr T) * ((1 + |t|) ^ 2 / Xtr T ^ 2)
        ≤ Xtr T ^ 2 * ((1 + |t|) ^ 2 / Xtr T ^ 2) := by gcongr
      _ = (1 + |t|) ^ 2 := by field_simp
  have hpos : 0 ≤ Real.sqrt (Xtr T) * Real.log (Xtr T) * ((1 + |t|) / Xtr T) ^ 2 := by positivity
  calc ‖Etr (Xtr T) (1 / 2 + (t : ℂ) * I)‖
      ≤ C * Real.sqrt (Xtr T) * Real.log (Xtr T) * ((1 + |t|) / Xtr T) ^ 2 := h
    _ = C * (Real.sqrt (Xtr T) * Real.log (Xtr T) * ((1 + |t|) / Xtr T) ^ 2) := by ring
    _ ≤ |C| * (Real.sqrt (Xtr T) * Real.log (Xtr T) * ((1 + |t|) / Xtr T) ^ 2) :=
        mul_le_mul_of_nonneg_right (le_abs_self C) hpos
    _ ≤ |C| * (1 + |t|) ^ 2 := mul_le_mul_of_nonneg_left hkey (abs_nonneg C)

theorem Etr_small (b : ℕ) : ∃ C : ℝ, ∀ T : ℝ, 2 ≤ T → ∀ t : ℝ, |t| ≤ T ^ (5 / 4 : ℝ) →
    ‖Etr (Xtr T) (1 / 2 + (t : ℂ) * I)‖ ≤ C / T ^ b := by
  obtain ⟨C, hC⟩ := Etr_le (4 * b + 8) (by omega)
  refine ⟨|C| * (3 / 2 * 2 ^ (4 * b + 8)), fun T hT t ht => ?_⟩
  have hT0 : 0 < T := by linarith
  have hT1 : (1 : ℝ) ≤ T := by linarith
  have hX : 2 ≤ Xtr T := hT.trans (le_Xtr hT1)
  have hX0 : 0 < Xtr T := by linarith
  have h := hC (Xtr T) hX t
  have hsq : Real.sqrt (Xtr T) ≤ T := by
    rw [sqrt_Xtr hT0]
    calc T ^ (3 / 4 : ℝ) ≤ T ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hT1 (by norm_num)
      _ = T := Real.rpow_one T
  have hlog0 : 0 ≤ Real.log T := Real.log_nonneg hT1
  have hlog : Real.log (Xtr T) ≤ 3 / 2 * T := by
    rw [log_Xtr hT0]
    have : Real.log T ≤ T := by linarith [Real.log_le_sub_one_of_pos hT0]
    linarith
  have hlogX0 : 0 ≤ Real.log (Xtr T) := Real.log_nonneg (by linarith)
  have h54 : (1 : ℝ) ≤ T ^ (5 / 4 : ℝ) := Real.one_le_rpow hT1 (by norm_num)
  have hratio : (1 + |t|) / Xtr T ≤ 2 * T ^ (-(1 / 4) : ℝ) := by
    rw [div_le_iff₀ hX0]
    have e : T ^ (-(1 / 4) : ℝ) * Xtr T = T ^ (5 / 4 : ℝ) := by
      unfold Xtr
      rw [← Real.rpow_add hT0]
      norm_num
    calc 1 + |t| ≤ 2 * T ^ (5 / 4 : ℝ) := by linarith
      _ = 2 * T ^ (-(1 / 4) : ℝ) * Xtr T := by rw [mul_assoc, e]
  have hratio0 : 0 ≤ (1 + |t|) / Xtr T := by positivity
  have hpow : ((1 + |t|) / Xtr T) ^ (4 * b + 8) ≤ 2 ^ (4 * b + 8) / T ^ (b + 2) := by
    have e : (T ^ (-(1 / 4) : ℝ)) ^ (4 * b + 8) = (T ^ (b + 2))⁻¹ := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hT0.le, ← Real.rpow_natCast T (b + 2),
        ← Real.rpow_neg hT0.le]
      congr 1
      push_cast
      ring
    calc ((1 + |t|) / Xtr T) ^ (4 * b + 8) ≤ (2 * T ^ (-(1 / 4) : ℝ)) ^ (4 * b + 8) :=
          pow_le_pow_left₀ hratio0 hratio _
      _ = 2 ^ (4 * b + 8) / T ^ (b + 2) := by rw [mul_pow, e, div_eq_mul_inv]
  have hTb : 0 < T ^ b := pow_pos hT0 b
  have hpos : 0 ≤ Real.sqrt (Xtr T) * Real.log (Xtr T) * ((1 + |t|) / Xtr T) ^ (4 * b + 8) := by
    positivity
  have hkey : Real.sqrt (Xtr T) * Real.log (Xtr T) * ((1 + |t|) / Xtr T) ^ (4 * b + 8)
      ≤ 3 / 2 * 2 ^ (4 * b + 8) / T ^ b := by
    calc Real.sqrt (Xtr T) * Real.log (Xtr T) * ((1 + |t|) / Xtr T) ^ (4 * b + 8)
        ≤ T * (3 / 2 * T) * (2 ^ (4 * b + 8) / T ^ (b + 2)) := by gcongr
      _ = 3 / 2 * 2 ^ (4 * b + 8) / T ^ b := by
          have e2 : T ^ (b + 2) = T ^ b * T ^ 2 := pow_add T b 2
          rw [e2]
          field_simp
  calc ‖Etr (Xtr T) (1 / 2 + (t : ℂ) * I)‖
      ≤ C * Real.sqrt (Xtr T) * Real.log (Xtr T) * ((1 + |t|) / Xtr T) ^ (4 * b + 8) := h
    _ = C * (Real.sqrt (Xtr T) * Real.log (Xtr T) * ((1 + |t|) / Xtr T) ^ (4 * b + 8)) := by ring
    _ ≤ |C| * (Real.sqrt (Xtr T) * Real.log (Xtr T) * ((1 + |t|) / Xtr T) ^ (4 * b + 8)) :=
        mul_le_mul_of_nonneg_right (le_abs_self C) hpos
    _ ≤ |C| * (3 / 2 * 2 ^ (4 * b + 8) / T ^ b) := mul_le_mul_of_nonneg_left hkey (abs_nonneg C)
    _ = |C| * (3 / 2 * 2 ^ (4 * b + 8)) / T ^ b := by ring

end BHB.Red
end
end Src_BHB_Red_TruncMain

section Src_BHB_Red_Explicit

open MeasureTheory Complex
open scoped BigOperators ArithmeticFunction Real

noncomputable section

namespace BHB.Red

theorem Fpk_eq_Fx (w : Weight) {T : ℝ} (hT : 1 < T) (x : ℝ) :
    Fpk w T x = TMA.Kernel.Fx w.toHeightWeight T (-(Real.log x) / Real.log T) 1 := by
  have hL : Real.log T ≠ 0 := (Real.log_pos hT).ne'
  funext u
  unfold Fpk TMA.Kernel.Fx
  congr 2
  field_simp
  ring

theorem Fpk_contDiff (w : Weight) (T x : ℝ) : ContDiff ℝ 2 (Fpk w T x) := by
  unfold Fpk
  exact contDiff_const.mul (w.k_contDiff.comp (by fun_prop))

theorem Fpk_hasCompactSupport (w : Weight) {T : ℝ} (hT : 0 < T) (x : ℝ) :
    HasCompactSupport (Fpk w T x) := by
  have key : ∀ u, Fpk w T x u ≠ 0 → |u| ≤ w.kappa / T + |Real.log x| := by
    intro u hu
    have hk : w.k (T * (u + Real.log x)) ≠ 0 := by
      intro h0; apply hu; unfold Fpk; rw [h0, mul_zero]
    have h1 := w.k_supp _ hk
    rw [abs_mul, abs_of_pos hT] at h1
    have h2 : |u + Real.log x| ≤ w.kappa / T := by
      rw [le_div_iff₀ hT]; linarith [mul_comm T |u + Real.log x|]
    calc |u| = |(u + Real.log x) - Real.log x| := by ring_nf
      _ ≤ |u + Real.log x| + |Real.log x| := abs_sub _ _
      _ ≤ _ := by linarith
  exact Zeta23.hasCompactSupport_of_support_subset_abs key

theorem paperFT_Fpk (w : Weight) {T : ℝ} (hT : 0 < T) (x : ℝ) (z : ℂ) :
    Zeta23.paperFT (Fpk w T x) z
      = cexp (-(I * z * (Real.log x : ℂ))) * Zeta23.paperFT w.k (z / T) := by
  obtain ⟨c, hc⟩ : ∃ c : ℝ, c = -Real.log x := ⟨_, rfl⟩
  have hT0 : (T : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hT.ne'
  obtain ⟨G, hG⟩ : ∃ G : ℝ → ℂ,
      G = fun v => (T : ℂ) * (w.k v * cexp (I * z * ((v / T + c : ℝ) : ℂ))) := ⟨_, rfl⟩
  have h1 : Zeta23.paperFT (Fpk w T x) z = ∫ u : ℝ, G (T * (u - c)) := by
    unfold Zeta23.paperFT Fpk
    congr 1; ext u
    simp only [hG]
    have h2 : T * (u - c) / T + c = u := by field_simp; ring
    have h3 : u - c = u + Real.log x := by rw [hc]; ring
    rw [h2, h3]; ring
  rw [h1, integral_sub_right_eq_self (fun u : ℝ => G (T * u)) c,
    Measure.integral_comp_mul_left G T, abs_of_pos (inv_pos.mpr hT)]
  simp only [hG]
  rw [Zeta23.integral_const_mul_C, Complex.real_smul, ← mul_assoc]
  have h4 : ((T⁻¹ : ℝ) : ℂ) * (T : ℂ) = 1 := by
    rw [Complex.ofReal_inv]; exact inv_mul_cancel₀ hT0
  rw [h4, one_mul]
  unfold Zeta23.paperFT
  rw [← Zeta23.integral_const_mul_C]
  congr 1; ext v
  rw [mul_left_comm, ← Complex.exp_add]
  congr 2
  rw [hc]
  push_cast
  field_simp
  ring

theorem zero_term_Fpk (hRH : RiemannHypothesis) (w : Weight) {T : ℝ} (hT : 0 < T) (x : ℝ)
    (ρ : Zeta23.zetaZeroConfig.carrier) :
    (Zeta23.zetaZeroConfig.mult ρ : ℂ) * Zeta23.paperFT (Fpk w T x) (Zeta23.gammaOf ρ)
      = (Zeta23.zeroMult ρ : ℂ) * (w.h ((ρ : ℂ).im / T) : ℂ)
          * cexp (-(I * (((ρ : ℂ).im : ℝ) : ℂ) * (Real.log x : ℂ))) := by
  have hρ : Zeta23.IsNontrivialZero (ρ : ℂ) := ρ.2
  rw [TMA.Kernel.gammaOf_eq_im hRH hρ, paperFT_Fpk w hT]
  have h1 : (((ρ : ℂ).im : ℝ) : ℂ) / (T : ℂ) = (((ρ : ℂ).im / T : ℝ) : ℂ) := by push_cast; rfl
  rw [h1, w.h_eq, Zeta23.zetaZeroConfig_mult]
  ring

theorem summable_Kx (hRH : RiemannHypothesis) (w : Weight) {T : ℝ} (hT : 0 < T) (x : ℝ) :
    Summable (fun ρ : Zeta23.zetaZeroConfig.carrier =>
      (Zeta23.zeroMult ρ : ℂ) * (w.h ((ρ : ℂ).im / T) : ℂ)
        * cexp (-(I * (((ρ : ℂ).im : ℝ) : ℂ) * (Real.log x : ℂ)))) := by
  have h := (Zeta23.WeilEF.EF_lit_zetaZeroConfig (Fpk w T x) (Fpk_contDiff w T x)
    (Fpk_hasCompactSupport w hT x)).1
  exact h.congr (fun ρ => zero_term_Fpk hRH w hT x ρ)

theorem Kx_eq_literatureRHS (hRH : RiemannHypothesis) (w : Weight) {T : ℝ} (hT : 0 < T) (x : ℝ) :
    Kx w.h T x = Zeta23.EF.literatureRHS (Fpk w T x) := by
  rw [← (Zeta23.WeilEF.EF_lit_zetaZeroConfig (Fpk w T x) (Fpk_contDiff w T x)
    (Fpk_hasCompactSupport w hT x)).2]
  unfold Kx
  exact tsum_congr (fun ρ => (zero_term_Fpk hRH w hT x ρ).symm)

theorem pole_Fpk (w : Weight) {T x : ℝ} (hT : 0 < T) (hx : 0 < x) :
    Zeta23.paperFT (Fpk w T x) (I / 2) = Hc w (I / (2 * T)) * (Real.sqrt x : ℂ) ∧
    Zeta23.paperFT (Fpk w T x) (-I / 2) = Hc w (-I / (2 * T)) / (Real.sqrt x : ℂ) := by
  have hsq : (Real.sqrt x : ℂ) = cexp ((Real.log x : ℂ) / 2) := by
    have h1 : Real.sqrt x = Real.exp (Real.log x / 2) := by
      rw [Real.exp_half, Real.exp_log hx]
    rw [h1, Complex.ofReal_exp]
    push_cast; rfl
  have he1 : -(I * (I / 2) * (Real.log x : ℂ)) = (Real.log x : ℂ) / 2 := by
    have hI : I * I = -1 := Complex.I_mul_I
    linear_combination (-(Real.log x : ℂ) / 2) * hI
  have he2 : -(I * (-I / 2) * (Real.log x : ℂ)) = -((Real.log x : ℂ) / 2) := by
    have hI : I * I = -1 := Complex.I_mul_I
    linear_combination ((Real.log x : ℂ) / 2) * hI
  have hz1 : I / 2 / (T : ℂ) = I / (2 * T) := by rw [div_div]
  have hz2 : -I / 2 / (T : ℂ) = -I / (2 * T) := by rw [div_div]
  constructor
  · rw [paperFT_Fpk w hT, he1, hz1, ← hsq]
    unfold Hc
    ring
  · rw [paperFT_Fpk w hT, he2, hz2, Complex.exp_neg, ← hsq]
    unfold Hc
    exact (div_eq_inv_mul _ _).symm

theorem gamma_Fpk (w : Weight) {T : ℝ} (hT : 0 < T) (x : ℝ) :
    (1 / (2 * π) : ℂ) * ∫ r : ℝ, Zeta23.paperFT (Fpk w T x) r * (Zeta23.EF.gammaBracket r : ℂ)
      = Gam w T x := by
  unfold Gam
  congr 1
  refine integral_congr_ae (Filter.Eventually.of_forall fun r => ?_)
  show Zeta23.paperFT (Fpk w T x) r * (Zeta23.EF.gammaBracket r : ℂ)
    = (w.h (r / T) : ℂ) * cexp (-(I * (r : ℂ) * (Real.log x : ℂ)))
      * (Zeta23.EF.gammaBracket r : ℂ)
  have h1 : (r : ℂ) / (T : ℂ) = ((r / T : ℝ) : ℂ) := by push_cast; rfl
  rw [paperFT_Fpk w hT, h1, w.h_eq]
  ring

theorem Kx_eq (hRH : RiemannHypothesis) (w : Weight) {T x : ℝ} (hT : 0 < T) (hx : 0 < x) :
    Kx w.h T x = Hc w (I / (2 * T)) * (Real.sqrt x : ℂ) + Hc w (-I / (2 * T)) / (Real.sqrt x : ℂ)
      - Pside w T x + Gam w T x := by
  rw [Kx_eq_literatureRHS hRH w hT x]
  unfold Zeta23.EF.literatureRHS
  rw [(pole_Fpk w hT hx).1, (pole_Fpk w hT hx).2, gamma_Fpk w hT x]
  rfl

theorem Pside_of_one_le (w : Weight) {T x : ℝ} (hT : 0 < T) (hκ : w.kappa < T * Real.log 2)
    (hx : 1 ≤ x) :
    Pside w T x = ∑' n : ℕ, ((Λ n / Real.sqrt n : ℝ) : ℂ)
      * ((T : ℂ) * w.k (T * Real.log (x / n))) := by
  unfold Pside
  refine tsum_congr fun n => ?_
  rcases Nat.lt_or_ge n 2 with hn | hn
  · have h0 : (Λ n : ℝ) = 0 := by
      interval_cases n
      · simp
      · exact ArithmeticFunction.vonMangoldt_apply_one
    rw [h0]; simp
  · have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
    have hn0 : (0 : ℝ) < n := by linarith
    have hx0 : 0 < x := by linarith
    have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hlogn : Real.log 2 ≤ Real.log n := Real.log_le_log (by norm_num) hn2
    have hlogx : 0 ≤ Real.log x := Real.log_nonneg hx
    have h1 : Fpk w T x (Real.log n) = 0 := by
      unfold Fpk
      rw [TMA.Kernel.k_eq_zero_of_lt w.toHeightWeight, mul_zero]
      have h3 : T * Real.log 2 ≤ T * (Real.log n + Real.log x) :=
        mul_le_mul_of_nonneg_left (by linarith) hT.le
      exact lt_of_lt_of_le (by linarith) (le_abs_self _)
    have h2 : Fpk w T x (-Real.log n) = (T : ℂ) * w.k (T * Real.log (x / n)) := by
      unfold Fpk
      rw [Real.log_div hx0.ne' hn0.ne', neg_add_eq_sub]
    rw [h1, h2, zero_add]

theorem integrable_Gam (w : Weight) {T : ℝ} (hT : 0 < T) (x : ℝ) :
    Integrable (fun r : ℝ => (w.h (r / T) : ℂ) * cexp (-(I * (r : ℂ) * (Real.log x : ℂ)))
      * (Zeta23.EF.gammaBracket r : ℂ)) := by
  have h := Zeta23.EF.integrable_paperFT_mul_mu (Fpk_contDiff w T x)
    (Fpk_hasCompactSupport w hT x) Zeta23.gammaFacts
  refine (h.const_mul (2 * π : ℂ)).congr (Filter.Eventually.of_forall fun r => ?_)
  show (2 * π : ℂ) * (Zeta23.paperFT (Fpk w T x) r * (Zeta23.mu r : ℂ))
    = (w.h (r / T) : ℂ) * cexp (-(I * (r : ℂ) * (Real.log x : ℂ)))
      * (Zeta23.EF.gammaBracket r : ℂ)
  have h1 : (r : ℂ) / (T : ℂ) = ((r / T : ℝ) : ℂ) := by push_cast; rfl
  rw [paperFT_Fpk w hT, h1, w.h_eq, TMA.Kernel.gammaBracket_eq_mu]
  push_cast; ring

theorem norm_Gam_le (w : Weight) : ∃ C T₀ : ℝ, ∀ T : ℝ, T₀ ≤ T → ∀ x : ℝ, 2 ≤ x →
    ‖Gam w T x‖ ≤ C / T := by
  obtain ⟨Cg, hCg⟩ := w.gammaBound
  obtain ⟨CR, hCR0, hCR⟩ := TMA.Kernel.norm_Rterm_le w.toHeightWeight
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hCg0 : 0 ≤ Cg := by
    have h := hCg 2 le_rfl 0
    have h1 : Cg / (1 + (0 : ℝ) ^ 2) = Cg := by norm_num
    rw [h1] at h
    exact (norm_nonneg _).trans h
  refine ⟨Cg / Real.log 2 ^ 2 + CR, max 2 (w.kappa / Real.log 2 + 1), fun T hT x hx => ?_⟩
  have hT2 : 2 ≤ T := (le_max_left _ _).trans hT
  have hT0 : 0 < T := by linarith
  have hT1 : 1 < T := by linarith
  have hTκ : w.kappa < T * Real.log 2 := by
    have h1 : w.kappa / Real.log 2 + 1 ≤ T := (le_max_right _ _).trans hT
    have h2 : w.kappa / Real.log 2 < T := by linarith
    rwa [div_lt_iff₀ hlog2] at h2
  have hL : Real.log T ≠ 0 := (Real.log_pos hT1).ne'
  have hlogx : Real.log 2 ≤ Real.log x := Real.log_le_log (by norm_num) hx
  have hTlog : T * Real.log 2 ≤ T * Real.log x := mul_le_mul_of_nonneg_left hlogx hT0.le
  obtain ⟨σ, hσ⟩ : ∃ σ : ℝ, σ = -(Real.log x) / Real.log T := ⟨_, rfl⟩
  have hA : TMA.Asc T σ * 1 = -(T * Real.log x) := by
    unfold TMA.Asc; rw [hσ]; field_simp
  rw [← gamma_Fpk w hT0 x, Fpk_eq_Fx w hT1 x, ← hσ,
    TMA.Kernel.gamma_split w.toHeightWeight hT0, hA]
  have hpk : TMA.packet w.k T σ 0 1 = 0 := by
    unfold TMA.packet
    rw [sub_zero, hA, neg_neg, TMA.Kernel.k_eq_zero_of_lt w.toHeightWeight, mul_zero]
    exact lt_of_lt_of_le (by linarith) (le_abs_self _)
  rw [hpk, mul_zero, zero_add]
  have hk : ‖TMA.Kernel.komega w.toHeightWeight T (-(T * Real.log x))‖
      ≤ Cg / (1 + (-(T * Real.log x)) ^ 2) := hCg T hT2 _
  have hR := hCR T hT1.le (-(T * Real.log x))
  have hden : (T * Real.log 2) ^ 2 ≤ 1 + (-(T * Real.log x)) ^ 2 := by
    have h1 : (T * Real.log 2) ^ 2 ≤ (T * Real.log x) ^ 2 :=
      pow_le_pow_left₀ (by positivity) hTlog 2
    have h2 : (-(T * Real.log x)) ^ 2 = (T * Real.log x) ^ 2 := by ring
    rw [h2]; linarith
  have hk' : ‖(T : ℂ) * TMA.Kernel.komega w.toHeightWeight T (-(T * Real.log x))‖
      ≤ Cg / Real.log 2 ^ 2 / T := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hT0]
    calc T * ‖TMA.Kernel.komega w.toHeightWeight T (-(T * Real.log x))‖
        ≤ T * (Cg / (1 + (-(T * Real.log x)) ^ 2)) := by gcongr
      _ ≤ T * (Cg / (T * Real.log 2) ^ 2) := by
          gcongr
      _ = Cg / Real.log 2 ^ 2 / T := by field_simp
  calc ‖(T : ℂ) * TMA.Kernel.komega w.toHeightWeight T (-(T * Real.log x))
          + TMA.Kernel.Rterm w.toHeightWeight T (-(T * Real.log x))‖
      ≤ ‖(T : ℂ) * TMA.Kernel.komega w.toHeightWeight T (-(T * Real.log x))‖
          + ‖TMA.Kernel.Rterm w.toHeightWeight T (-(T * Real.log x))‖ := norm_add_le _ _
    _ ≤ Cg / Real.log 2 ^ 2 / T + CR / T := add_le_add hk' hR
    _ = (Cg / Real.log 2 ^ 2 + CR) / T := by ring

theorem zero_eq_half_add (hRH : RiemannHypothesis) (ρ : Zeta23.zetaZeroConfig.carrier) :
    (ρ : ℂ) = 1 / 2 + (((ρ : ℂ).im : ℝ) : ℂ) * I := by
  have hre := Zeta23.RH_implies_on_line hRH ρ.2
  apply Complex.ext <;> simp [hre]

theorem ofReal_cpow_neg_half_add {x : ℝ} (hx : 0 < x) (γ : ℝ) :
    (x : ℂ) ^ (-(1 / 2 + (γ : ℂ) * I))
      = (((Real.sqrt x)⁻¹ : ℝ) : ℂ) * cexp (-(I * (γ : ℂ) * (Real.log x : ℂ))) := by
  have hx0 : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hx.ne'
  have hsq : (((Real.sqrt x)⁻¹ : ℝ) : ℂ) = cexp (-((Real.log x : ℂ) / 2)) := by
    have h1 : (Real.sqrt x)⁻¹ = Real.exp (-(Real.log x / 2)) := by
      rw [Real.exp_neg, Real.exp_half, Real.exp_log hx]
    rw [h1, Complex.ofReal_exp]
    push_cast; rfl
  rw [Complex.cpow_def_of_ne_zero hx0, ← Complex.ofReal_log hx.le, hsq, ← Complex.exp_add]
  congr 1
  ring

theorem natCast_cpow_neg_zero (hRH : RiemannHypothesis) {N : ℕ} (hN : 1 ≤ N)
    (ρ : Zeta23.zetaZeroConfig.carrier) :
    (N : ℂ) ^ (-(ρ : ℂ)) = (((Real.sqrt N)⁻¹ : ℝ) : ℂ)
      * cexp (-(I * (((ρ : ℂ).im : ℝ) : ℂ) * (Real.log N : ℂ))) := by
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
  have h := ofReal_cpow_neg_half_add hN0 (ρ : ℂ).im
  rw [← zero_eq_half_add hRH ρ, Complex.ofReal_natCast] at h
  exact h

theorem zsum_natCast_cpow (hRH : RiemannHypothesis) (w : Weight) {T : ℝ} (hT : 0 < T) {N : ℕ}
    (hN : 1 ≤ N) :
    Summable (fun ρ : Zeta23.zetaZeroConfig.carrier =>
      (Zeta23.zeroMult ρ : ℂ) * (N : ℂ) ^ (-(ρ : ℂ)) * (w.h ((ρ : ℂ).im / T) : ℂ)) ∧
    zsum w.h T (fun s => (N : ℂ) ^ (-s)) = (((Real.sqrt N)⁻¹ : ℝ) : ℂ) * Kx w.h T N := by
  have hterm : ∀ ρ : Zeta23.zetaZeroConfig.carrier,
      (Zeta23.zeroMult ρ : ℂ) * (N : ℂ) ^ (-(ρ : ℂ)) * (w.h ((ρ : ℂ).im / T) : ℂ)
        = (((Real.sqrt N)⁻¹ : ℝ) : ℂ) * ((Zeta23.zeroMult ρ : ℂ) * (w.h ((ρ : ℂ).im / T) : ℂ)
            * cexp (-(I * (((ρ : ℂ).im : ℝ) : ℂ) * (Real.log N : ℂ)))) := by
    intro ρ
    rw [natCast_cpow_neg_zero hRH hN ρ]
    ring
  constructor
  · exact ((summable_Kx hRH w hT N).mul_left _).congr (fun ρ => (hterm ρ).symm)
  · unfold zsum Kx
    rw [← tsum_mul_left]
    exact tsum_congr hterm

theorem zsum_cpow_mul_conj (hRH : RiemannHypothesis) (w : Weight) {T : ℝ} (hT : 0 < T) {N₁ N₂ : ℕ}
    (h1 : 1 ≤ N₁) (h2 : 1 ≤ N₂) :
    Summable (fun ρ : Zeta23.zetaZeroConfig.carrier =>
      (Zeta23.zeroMult ρ : ℂ) * ((N₁ : ℂ) ^ (-(ρ : ℂ)) * (starRingEnd ℂ) ((N₂ : ℂ) ^ (-(ρ : ℂ))))
        * (w.h ((ρ : ℂ).im / T) : ℂ)) ∧
    zsum w.h T (fun s => (N₁ : ℂ) ^ (-s) * (starRingEnd ℂ) ((N₂ : ℂ) ^ (-s)))
      = (((Real.sqrt ((N₁ : ℝ) * N₂))⁻¹ : ℝ) : ℂ) * Kx w.h T ((N₁ : ℝ) / N₂) := by
  have hN1 : (0 : ℝ) < N₁ := by exact_mod_cast h1
  have hN2 : (0 : ℝ) < N₂ := by exact_mod_cast h2
  have hterm : ∀ ρ : Zeta23.zetaZeroConfig.carrier,
      (Zeta23.zeroMult ρ : ℂ) * ((N₁ : ℂ) ^ (-(ρ : ℂ)) * (starRingEnd ℂ) ((N₂ : ℂ) ^ (-(ρ : ℂ))))
          * (w.h ((ρ : ℂ).im / T) : ℂ)
        = (((Real.sqrt ((N₁ : ℝ) * N₂))⁻¹ : ℝ) : ℂ)
          * ((Zeta23.zeroMult ρ : ℂ) * (w.h ((ρ : ℂ).im / T) : ℂ)
            * cexp (-(I * (((ρ : ℂ).im : ℝ) : ℂ) * (Real.log ((N₁ : ℝ) / N₂) : ℂ)))) := by
    intro ρ
    have hconj : (starRingEnd ℂ) ((N₂ : ℂ) ^ (-(ρ : ℂ)))
        = (((Real.sqrt N₂)⁻¹ : ℝ) : ℂ)
          * cexp (I * (((ρ : ℂ).im : ℝ) : ℂ) * (Real.log N₂ : ℂ)) := by
      rw [natCast_cpow_neg_zero hRH h2 ρ, map_mul, Complex.conj_ofReal, ← Complex.exp_conj]
      congr 2
      simp only [map_neg, map_mul, Complex.conj_I, Complex.conj_ofReal]
      ring
    have hexp : cexp (-(I * (((ρ : ℂ).im : ℝ) : ℂ) * (Real.log ((N₁ : ℝ) / N₂) : ℂ)))
        = cexp (-(I * (((ρ : ℂ).im : ℝ) : ℂ) * (Real.log N₁ : ℂ)))
          * cexp (I * (((ρ : ℂ).im : ℝ) : ℂ) * (Real.log N₂ : ℂ)) := by
      rw [← Complex.exp_add, Real.log_div hN1.ne' hN2.ne']
      congr 1
      push_cast; ring
    have hsqrt : (((Real.sqrt ((N₁ : ℝ) * N₂))⁻¹ : ℝ) : ℂ)
        = (((Real.sqrt N₁)⁻¹ : ℝ) : ℂ) * (((Real.sqrt N₂)⁻¹ : ℝ) : ℂ) := by
      rw [Real.sqrt_mul hN1.le, mul_inv]
      push_cast; rfl
    rw [natCast_cpow_neg_zero hRH h1 ρ, hconj, hexp, hsqrt]
    ring
  constructor
  · exact ((summable_Kx hRH w hT ((N₁ : ℝ) / N₂)).mul_left _).congr (fun ρ => (hterm ρ).symm)
  · unfold zsum Kx
    rw [← tsum_mul_left]
    exact tsum_congr hterm

end BHB.Red

end
end Src_BHB_Red_Explicit

section Src_BHB_Red_S1Decomp

open MeasureTheory Complex
open scoped BigOperators ArithmeticFunction Real

noncomputable section

namespace BHB.Red

namespace S1Aux

theorem zero_re (hRH : RiemannHypothesis) (ρ : Zeta23.zetaZeroConfig.carrier) :
    (ρ : ℂ).re = 1 / 2 :=
  Zeta23.RH_implies_on_line hRH ρ.2

theorem norm_Dtr_le (X : ℝ) {s : ℂ} (hs : s.re = 1 / 2) :
    ‖Dtr X s‖ ≤ ∑ m ∈ Mrange X, dco X m := by
  unfold Dtr
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun m hm => ?_)
  have hm1 : 0 < m := (Finset.mem_Icc.mp hm).1
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (dco_nonneg X m),
    Complex.norm_natCast_cpow_of_pos hm1, Complex.neg_re, hs]
  have h1 : (m : ℝ) ^ (-(1 / 2) : ℝ) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast hm1) (by norm_num)
  exact mul_le_of_le_one_right (dco_nonneg X m) h1

theorem log_two_Xtr_le {T : ℝ} (hT : 2 ≤ T) : Real.log (2 * Xtr T) ≤ 3 * Real.log T := by
  have hT0 : 0 < T := by linarith
  have h2 : Real.log 2 ≤ Real.log T := Real.log_le_log (by norm_num) hT
  rw [Real.log_mul (by norm_num) (Xtr_pos hT0).ne', log_Xtr hT0]
  linarith [log_two_pos]

theorem log_two_Xtr_nonneg {T : ℝ} (hT : 1 ≤ T) : 0 ≤ Real.log (2 * Xtr T) :=
  Real.log_nonneg (by linarith [one_le_Xtr hT])

theorem zsum_finset_sum {ι : Type*} (h : ℝ → ℝ) (T : ℝ) (s : Finset ι) (c : ι → ℂ)
    (F : ι → ℂ → ℂ)
    (hs : ∀ i ∈ s, Summable (fun ρ : Zeta23.zetaZeroConfig.carrier =>
      (Zeta23.zeroMult ρ : ℂ) * F i ρ * (h ((ρ : ℂ).im / T) : ℂ))) :
    zsum h T (fun z => ∑ i ∈ s, c i * F i z) = ∑ i ∈ s, c i * zsum h T (F i) := by
  unfold zsum
  have h1 : ∀ ρ : Zeta23.zetaZeroConfig.carrier,
      (Zeta23.zeroMult ρ : ℂ) * (∑ i ∈ s, c i * F i ρ) * (h ((ρ : ℂ).im / T) : ℂ)
        = ∑ i ∈ s, c i * ((Zeta23.zeroMult ρ : ℂ) * F i ρ * (h ((ρ : ℂ).im / T) : ℂ)) := by
    intro ρ
    rw [Finset.mul_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [tsum_congr h1, Summable.tsum_finsetSum (fun i hi => (hs i hi).mul_left (c i))]
  exact Finset.sum_congr rfl fun i _ => tsum_mul_left

theorem Ztr_eq_sum (θ T : ℝ) (s : ℂ) :
    Ztr θ T s = ∑ p ∈ Krange θ T ×ˢ Mrange (Xtr T),
      (cco θ T p.1 p.2 : ℂ) * ((p.2 * p.1 : ℕ) : ℂ) ^ (-s) := by
  unfold Ztr Dtr Bmol
  rw [Finset.sum_product, Finset.sum_mul_sum, Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun m _ => ?_
  rw [Nat.cast_mul, Complex.natCast_mul_natCast_cpow]
  unfold cco
  push_cast
  ring

end S1Aux

open S1Aux

theorem summable_S1_pieces (hRH : RiemannHypothesis) (w : Weight) {θ T : ℝ} (hθ : 0 < θ)
    (hT : 2 ≤ T) :
    Summable (fun ρ : Zeta23.zetaZeroConfig.carrier =>
      (Zeta23.zeroMult ρ : ℂ) * Ztr θ T ρ * (w.h ((ρ : ℂ).im / T) : ℂ)) ∧
    Summable (fun ρ : Zeta23.zetaZeroConfig.carrier =>
      (Zeta23.zeroMult ρ : ℂ) * (ptr (Xtr T) ρ * Bmol θ T ρ) * (w.h ((ρ : ℂ).im / T) : ℂ)) ∧
    Summable (fun ρ : Zeta23.zetaZeroConfig.carrier =>
      (Zeta23.zeroMult ρ : ℂ) * (Etr (Xtr T) ρ * Bmol θ T ρ) * (w.h ((ρ : ℂ).im / T) : ℂ)) := by
  have hT1 : 1 < T := by linarith
  have hT1' : (1 : ℝ) ≤ T := by linarith
  have hX : 2 ≤ Xtr T := hT.trans (le_Xtr hT1')
  have hB : ∀ ρ : Zeta23.zetaZeroConfig.carrier, ‖Bmol θ T ρ‖ ≤ 2 * T ^ (θ / 2) :=
    fun ρ => norm_Bmol_le hθ hT1 (zero_re hRH ρ)
  refine ⟨?_, ?_, ?_⟩
  · refine summable_zsum_of_poly w hT (F := Ztr θ T)
      (M := (∑ m ∈ Mrange (Xtr T), dco (Xtr T) m) * (2 * T ^ (θ / 2))) 0 fun ρ => ?_
    rw [pow_zero, mul_one]
    unfold Ztr
    rw [norm_mul]
    exact mul_le_mul (norm_Dtr_le (Xtr T) (zero_re hRH ρ)) (hB ρ) (norm_nonneg _)
      (Finset.sum_nonneg fun m _ => dco_nonneg _ m)
  · obtain ⟨C, hC⟩ := norm_ptr_le 0
    refine summable_zsum_of_poly w hT (F := fun s => ptr (Xtr T) s * Bmol θ T s)
      (M := (C * Real.sqrt (Xtr T) * Real.log (Xtr T)) * (2 * T ^ (θ / 2))) 0 fun ρ => ?_
    have h := hC (Xtr T) hX (ρ : ℂ).im
    rw [← zero_eq hRH ρ, pow_zero, div_one] at h
    rw [pow_zero, mul_one]
    change ‖ptr (Xtr T) ρ * Bmol θ T ρ‖ ≤ _
    rw [norm_mul]
    exact mul_le_mul h (hB ρ) (norm_nonneg _) ((norm_nonneg _).trans h)
  · obtain ⟨C, hC⟩ := Etr_poly
    refine summable_zsum_of_poly w hT (F := fun s => Etr (Xtr T) s * Bmol θ T s)
      (M := C * (2 * T ^ (θ / 2))) 2 fun ρ => ?_
    have h := hC T hT (ρ : ℂ).im
    rw [← zero_eq hRH ρ] at h
    change ‖Etr (Xtr T) ρ * Bmol θ T ρ‖ ≤ _
    rw [norm_mul]
    calc ‖Etr (Xtr T) ρ‖ * ‖Bmol θ T ρ‖
        ≤ (C * (1 + |(ρ : ℂ).im|) ^ 2) * (2 * T ^ (θ / 2)) :=
          mul_le_mul h (hB ρ) (norm_nonneg _) ((norm_nonneg _).trans h)
      _ = C * (2 * T ^ (θ / 2)) * (1 + |(ρ : ℂ).im|) ^ 2 := by ring

theorem S1_split (hRH : RiemannHypothesis) (w : Weight) {θ T : ℝ} (hθ : 0 < θ) (hT : 2 ≤ T) :
    S1 w.h θ T = -S1D w.h θ T + Trunc1 w.h θ T + Err1 w.h θ T := by
  obtain ⟨h1, h2, h3⟩ := summable_S1_pieces hRH w hθ hT
  unfold S1 S1D Trunc1 Err1 zsum
  rw [← tsum_neg, ← (h1.neg).tsum_add h2, ← ((h1.neg).add h2).tsum_add h3]
  refine tsum_congr fun ρ => ?_
  rw [deriv_zeta_eq (Xtr T) (ρ : ℂ)]
  unfold Ztr
  ring

theorem S1D_eq_sum_Kx (hRH : RiemannHypothesis) (w : Weight) (θ : ℝ) {T : ℝ} (hT : 0 < T) :
    S1D w.h θ T = ∑ k ∈ Krange θ T, ∑ m ∈ Mrange (Xtr T),
      ((cco θ T k m / Real.sqrt ((m : ℝ) * k) : ℝ) : ℂ) * Kx w.h T ((m : ℝ) * k) := by
  have hfun : Ztr θ T = fun s => ∑ p ∈ Krange θ T ×ˢ Mrange (Xtr T),
      (cco θ T p.1 p.2 : ℂ) * ((p.2 * p.1 : ℕ) : ℂ) ^ (-s) := funext (Ztr_eq_sum θ T)
  have hN : ∀ p ∈ Krange θ T ×ˢ Mrange (Xtr T), 1 ≤ p.2 * p.1 := by
    intro p hp
    obtain ⟨hk, hm⟩ := Finset.mem_product.mp hp
    exact Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero
      (Nat.one_le_iff_ne_zero.mp (Finset.mem_Icc.mp hm).1)
      (Nat.one_le_iff_ne_zero.mp (Finset.mem_Icc.mp hk).1))
  unfold S1D
  rw [hfun, zsum_finset_sum w.h T (Krange θ T ×ˢ Mrange (Xtr T))
    (fun p => (cco θ T p.1 p.2 : ℂ)) (fun p s => ((p.2 * p.1 : ℕ) : ℂ) ^ (-s))
    (fun p hp => (zsum_natCast_cpow hRH w hT (hN p hp)).1), Finset.sum_product]
  refine Finset.sum_congr rfl fun k hk => Finset.sum_congr rfl fun m hm => ?_
  have hN' : 1 ≤ m * k := hN (k, m) (Finset.mem_product.mpr ⟨hk, hm⟩)
  have h2 := (zsum_natCast_cpow hRH w hT hN').2
  dsimp only
  rw [h2, Nat.cast_mul]
  push_cast
  ring

theorem S1D_eq (hRH : RiemannHypothesis) (w : Weight) (θ : ℝ) : ∃ T₀ : ℝ, ∀ T : ℝ, T₀ ≤ T →
    S1D w.h θ T = P1 w θ T + G1 w θ T - S1main w θ T := by
  refine ⟨w.kappa / Real.log 2 + 1, fun T hT => ?_⟩
  have hκ0 : 0 ≤ w.kappa / Real.log 2 := div_nonneg w.kappa_pos.le log_two_pos.le
  have hT0 : 0 < T := by linarith
  have hκ : w.kappa < T * Real.log 2 := by
    have : w.kappa / Real.log 2 < T := by linarith
    exact (div_lt_iff₀ log_two_pos).mp this
  rw [S1D_eq_sum_Kx hRH w θ hT0]
  unfold P1 G1 S1main
  rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun k hk => ?_
  rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun m hm => ?_
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast (Finset.mem_Icc.mp hk).1
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast (Finset.mem_Icc.mp hm).1
  have hx1 : (1 : ℝ) ≤ (m : ℝ) * k := by nlinarith
  have hx0 : (0 : ℝ) < (m : ℝ) * k := by linarith
  rw [Kx_eq hRH w hT0 hx0, Pside_of_one_le w hT0 hκ hx1]
  set s : ℝ := Real.sqrt ((m : ℝ) * k) with hs
  have hs0 : 0 < s := Real.sqrt_pos.mpr hx0
  have hsC : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hs0.ne'
  have hs2 : (m : ℂ) * (k : ℂ) = (s : ℂ) * (s : ℂ) := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt hx0.le]
    push_cast
    ring
  have hsum : ∑' n : ℕ, ((Λ n / Real.sqrt ((m : ℝ) * k * n) : ℝ) : ℂ)
        * ((T : ℂ) * w.k (T * Real.log ((m : ℝ) * k / n)))
      = (s : ℂ)⁻¹ * ∑' n : ℕ, ((Λ n / Real.sqrt n : ℝ) : ℂ)
        * ((T : ℂ) * w.k (T * Real.log ((m : ℝ) * k / n))) := by
    rw [← tsum_mul_left]
    refine tsum_congr fun n => ?_
    rw [Real.sqrt_mul hx0.le, ← hs]
    by_cases hn : Real.sqrt (n : ℝ) = 0
    · rw [hn]; simp
    · have hnC : ((Real.sqrt (n : ℝ) : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hn
      push_cast
      field_simp
  rw [hsum, hs2]
  push_cast
  field_simp
  ring

theorem norm_P1_le (w : Weight) {θ : ℝ} (hθ : 0 < θ) : ∃ C T₀ : ℝ, ∀ T : ℝ, T₀ ≤ T →
    ‖P1 w θ T‖ ≤ C * T ^ (1 / 2 + θ) * Real.log T := by
  obtain ⟨C, T₀, hC⟩ := norm_Hc_le w
  refine ⟨12 * C, max T₀ 2, fun T hT => ?_⟩
  have hT2 : 2 ≤ T := (le_max_right _ _).trans hT
  have hTT : T₀ ≤ T := (le_max_left _ _).trans hT
  have hT0 : 0 < T := by linarith
  have hT1 : 1 < T := by linarith
  obtain ⟨hp, hm⟩ := hC T hTT
  have hCT : 0 ≤ C / T := (norm_nonneg _).trans hp
  have hlog : 0 ≤ Real.log T := Real.log_nonneg hT1.le
  have hterm : ∀ k ∈ Krange θ T, ∀ m ∈ Mrange (Xtr T),
      ‖(cco θ T k m : ℂ) * (Hc w (I / (2 * T)) + Hc w (-I / (2 * T)) / ((m : ℂ) * (k : ℂ)))‖
        ≤ |bcoef θ T k| * dco (Xtr T) m * (2 * (C / T)) := by
    intro k hk m hm'
    have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast (Finset.mem_Icc.mp hk).1
    have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast (Finset.mem_Icc.mp hm').1
    have hx1 : (1 : ℝ) ≤ (m : ℝ) * k := by nlinarith
    have h1 : |cco θ T k m| = |bcoef θ T k| * dco (Xtr T) m := by
      unfold cco
      rw [abs_mul, abs_of_nonneg (dco_nonneg _ m)]
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, h1]
    refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg (abs_nonneg _) (dco_nonneg _ m))
    have h2 : ‖Hc w (-I / (2 * T)) / ((m : ℂ) * (k : ℂ))‖ ≤ C / T := by
      rw [norm_div, norm_mul, Complex.norm_natCast, Complex.norm_natCast]
      exact (div_le_self (norm_nonneg _) hx1).trans hm
    calc ‖Hc w (I / (2 * T)) + Hc w (-I / (2 * T)) / ((m : ℂ) * (k : ℂ))‖
        ≤ ‖Hc w (I / (2 * T))‖ + ‖Hc w (-I / (2 * T)) / ((m : ℂ) * (k : ℂ))‖ := norm_add_le _ _
      _ ≤ C / T + C / T := add_le_add hp h2
      _ = 2 * (C / T) := by ring
  have hsum : ‖P1 w θ T‖ ≤ (∑ k ∈ Krange θ T, |bcoef θ T k|)
      * (∑ m ∈ Mrange (Xtr T), dco (Xtr T) m) * (2 * (C / T)) := by
    unfold P1
    refine (norm_sum_le _ _).trans ?_
    rw [Finset.sum_mul_sum, Finset.sum_mul]
    refine Finset.sum_le_sum fun k hk => (norm_sum_le _ _).trans ?_
    rw [Finset.sum_mul]
    exact Finset.sum_le_sum fun m hm' => hterm k hk m hm'
  have hb := sum_abs_bcoef_le hθ hT1
  have hd := sum_dco_le (one_le_Xtr hT1.le)
  have hl := log_two_Xtr_le hT2
  have hX0 := Xtr_pos hT0
  have hd' : ∑ m ∈ Mrange (Xtr T), dco (Xtr T) m ≤ 2 * Xtr T * (3 * Real.log T) :=
    hd.trans (mul_le_mul_of_nonneg_left hl (by positivity))
  have hTθ : 0 ≤ T ^ θ := Real.rpow_nonneg hT0.le _
  calc ‖P1 w θ T‖ ≤ (∑ k ∈ Krange θ T, |bcoef θ T k|)
        * (∑ m ∈ Mrange (Xtr T), dco (Xtr T) m) * (2 * (C / T)) := hsum
    _ ≤ T ^ θ * (2 * Xtr T * (3 * Real.log T)) * (2 * (C / T)) :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul hb hd' (Finset.sum_nonneg fun m _ => dco_nonneg _ m) hTθ) (by positivity)
    _ = 12 * C * T ^ (1 / 2 + θ) * Real.log T := by
        have e1 : Xtr T = T ^ (1 / 2 : ℝ) * T := by
          unfold Xtr
          rw [← Real.rpow_add_one hT0.ne']
          norm_num
        have e2 : T ^ (1 / 2 + θ) = T ^ (1 / 2 : ℝ) * T ^ θ := Real.rpow_add hT0 _ _
        rw [e1, e2]
        field_simp
        ring

theorem norm_G1_le (w : Weight) {θ : ℝ} (hθ : 0 < θ) : ∃ C T₀ : ℝ, ∀ T : ℝ, T₀ ≤ T →
    ‖G1 w θ T‖ ≤ C * T ^ (θ / 2 - 1 / 4) * Real.log T := by
  obtain ⟨C, T₀, hC⟩ := norm_Gam_le w
  refine ⟨24 * C, max T₀ 2, fun T hT => ?_⟩
  have hT2 : 2 ≤ T := (le_max_right _ _).trans hT
  have hTT : T₀ ≤ T := (le_max_left _ _).trans hT
  have hT0 : 0 < T := by linarith
  have hT1 : 1 < T := by linarith
  have hCT : 0 ≤ C / T := (norm_nonneg _).trans (hC T hTT 2 le_rfl)
  have hlog : 0 ≤ Real.log T := Real.log_nonneg hT1.le
  have hterm : ∀ k ∈ Krange θ T, ∀ m ∈ Mrange (Xtr T),
      ‖((cco θ T k m / Real.sqrt ((m : ℝ) * k) : ℝ) : ℂ) * Gam w T ((m : ℝ) * k)‖
        ≤ (|bcoef θ T k| / Real.sqrt k) * (dco (Xtr T) m / Real.sqrt m) * (C / T) := by
    intro k hk m hm
    have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast (Finset.mem_Icc.mp hk).1
    have hm1n : 1 ≤ m := (Finset.mem_Icc.mp hm).1
    have h1 : |cco θ T k m / Real.sqrt ((m : ℝ) * k)|
        = (|bcoef θ T k| / Real.sqrt k) * (dco (Xtr T) m / Real.sqrt m) := by
      unfold cco
      rw [abs_div, abs_mul, abs_of_nonneg (dco_nonneg _ m), abs_of_nonneg (Real.sqrt_nonneg _),
        Real.sqrt_mul (Nat.cast_nonneg m), mul_comm (Real.sqrt m), mul_div_mul_comm]
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, h1]
    rcases hm1n.eq_or_lt with h | h
    · subst h
      rw [dco_one]
      simp
    · have hm2 : (2 : ℝ) ≤ m := by exact_mod_cast h
      have hx2 : (2 : ℝ) ≤ (m : ℝ) * k := by nlinarith
      exact mul_le_mul_of_nonneg_left (hC T hTT _ hx2)
        (mul_nonneg (div_nonneg (abs_nonneg _) (Real.sqrt_nonneg _))
          (div_nonneg (dco_nonneg _ m) (Real.sqrt_nonneg _)))
  have hsum : ‖G1 w θ T‖ ≤ (∑ k ∈ Krange θ T, |bcoef θ T k| / Real.sqrt k)
      * (∑ m ∈ Mrange (Xtr T), dco (Xtr T) m / Real.sqrt m) * (C / T) := by
    unfold G1
    refine (norm_sum_le _ _).trans ?_
    rw [Finset.sum_mul_sum, Finset.sum_mul]
    refine Finset.sum_le_sum fun k hk => (norm_sum_le _ _).trans ?_
    rw [Finset.sum_mul]
    exact Finset.sum_le_sum fun m hm => hterm k hk m hm
  have hb := sum_abs_bcoef_div_sqrt_le hθ hT1
  have hd := sum_dco_div_sqrt_le (one_le_Xtr hT1.le)
  have hl := log_two_Xtr_le hT2
  have hd' : ∑ m ∈ Mrange (Xtr T), dco (Xtr T) m / Real.sqrt m
      ≤ 4 * T ^ (3 / 4 : ℝ) * (3 * Real.log T) := by
    rw [← sqrt_Xtr hT0]
    exact hd.trans (mul_le_mul_of_nonneg_left hl (by positivity))
  have hTθ : 0 ≤ 2 * T ^ (θ / 2) := by positivity
  calc ‖G1 w θ T‖ ≤ (∑ k ∈ Krange θ T, |bcoef θ T k| / Real.sqrt k)
        * (∑ m ∈ Mrange (Xtr T), dco (Xtr T) m / Real.sqrt m) * (C / T) := hsum
    _ ≤ (2 * T ^ (θ / 2)) * (4 * T ^ (3 / 4 : ℝ) * (3 * Real.log T)) * (C / T) :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul hb hd' (Finset.sum_nonneg fun m _ =>
            div_nonneg (dco_nonneg _ m) (Real.sqrt_nonneg _)) hTθ) hCT
    _ = 24 * C * T ^ (θ / 2 - 1 / 4) * Real.log T := by
        have e1 : T ^ (3 / 4 : ℝ) = T ^ (-(1 / 4) : ℝ) * T := by
          rw [← Real.rpow_add_one hT0.ne']
          norm_num
        have e2 : T ^ (θ / 2 - 1 / 4) = T ^ (θ / 2) * T ^ (-(1 / 4) : ℝ) := by
          rw [← Real.rpow_add hT0, sub_eq_add_neg]
        rw [e1, e2]
        field_simp
        ring

theorem norm_Trunc1_le (hRH : RiemannHypothesis) (w : Weight) {θ : ℝ} (hθ : 0 < θ) :
    ∃ C T₀ : ℝ, ∀ T : ℝ, T₀ ≤ T → ‖Trunc1 w.h θ T‖ ≤ C * T ^ (3 / 4 + θ / 2) * Real.log T := by
  obtain ⟨C, hC⟩ := norm_ptr_le 2
  obtain ⟨Ch, hCh⟩ := h_le w
  have hCh0 : 0 ≤ Ch := (w.h_nonneg 0).trans (hCh 0)
  refine ⟨3 * |C| * Ch * ∑' ρ : Zeta23.zetaZeroConfig.carrier,
    (Zeta23.zeroMult ρ : ℝ) / (1 + |(ρ : ℂ).im|) ^ 2, 2, fun T hT => ?_⟩
  have hT0 : 0 < T := by linarith
  have hT1 : 1 < T := by linarith
  have hX : 2 ≤ Xtr T := hT.trans (le_Xtr hT1.le)
  have hlogX : 0 ≤ Real.log (Xtr T) := Real.log_nonneg (by linarith)
  obtain ⟨K, hK⟩ : ∃ K : ℝ, K = |C| * Real.sqrt (Xtr T) * Real.log (Xtr T) * (2 * T ^ (θ / 2)) :=
    ⟨_, rfl⟩
  have hK0 : 0 ≤ K := by rw [hK]; positivity
  have hF : ∀ ρ : Zeta23.zetaZeroConfig.carrier,
      ‖(fun s => ptr (Xtr T) s * Bmol θ T s) (ρ : ℂ)‖
        ≤ (fun s : ℂ => K / (1 + |s.im|) ^ 2) (ρ : ℂ) := by
    intro ρ
    have h := hC (Xtr T) hX (ρ : ℂ).im
    rw [← zero_eq hRH ρ] at h
    have hB := norm_Bmol_le hθ hT1 (zero_re hRH ρ)
    have h' : ‖ptr (Xtr T) ρ‖
        ≤ |C| * Real.sqrt (Xtr T) * Real.log (Xtr T) / (1 + |(ρ : ℂ).im|) ^ 2 := by
      refine h.trans ?_
      gcongr
      exact le_abs_self C
    dsimp only
    rw [norm_mul]
    calc ‖ptr (Xtr T) ρ‖ * ‖Bmol θ T ρ‖
        ≤ (|C| * Real.sqrt (Xtr T) * Real.log (Xtr T) / (1 + |(ρ : ℂ).im|) ^ 2)
            * (2 * T ^ (θ / 2)) :=
          mul_le_mul h' hB (norm_nonneg _) ((norm_nonneg _).trans h')
      _ = K / (1 + |(ρ : ℂ).im|) ^ 2 := by rw [hK]; ring
  have hle : ∀ ρ : Zeta23.zetaZeroConfig.carrier,
      (Zeta23.zeroMult ρ : ℝ) * (K / (1 + |(ρ : ℂ).im|) ^ 2) * w.h ((ρ : ℂ).im / T)
        ≤ K * Ch * ((Zeta23.zeroMult ρ : ℝ) / (1 + |(ρ : ℂ).im|) ^ 2) := by
    intro ρ
    have h1 : 0 ≤ (Zeta23.zeroMult ρ : ℝ) * (K / (1 + |(ρ : ℂ).im|) ^ 2) := by positivity
    calc (Zeta23.zeroMult ρ : ℝ) * (K / (1 + |(ρ : ℂ).im|) ^ 2) * w.h ((ρ : ℂ).im / T)
        ≤ (Zeta23.zeroMult ρ : ℝ) * (K / (1 + |(ρ : ℂ).im|) ^ 2) * Ch :=
          mul_le_mul_of_nonneg_left (hCh _) h1
      _ = K * Ch * ((Zeta23.zeroMult ρ : ℝ) / (1 + |(ρ : ℂ).im|) ^ 2) := by ring
  have hnn : ∀ ρ : Zeta23.zetaZeroConfig.carrier,
      0 ≤ (Zeta23.zeroMult ρ : ℝ) * (K / (1 + |(ρ : ℂ).im|) ^ 2) * w.h ((ρ : ℂ).im / T) :=
    fun ρ => mul_nonneg (by positivity) (w.h_nonneg _)
  have hsumm0 := summable_zeros_inv_sq.mul_left (K * Ch)
  have hsumm : Summable (fun ρ : Zeta23.zetaZeroConfig.carrier =>
      (Zeta23.zeroMult ρ : ℝ) * (K / (1 + |(ρ : ℂ).im|) ^ 2) * w.h ((ρ : ℂ).im / T)) :=
    Summable.of_nonneg_of_le hnn hle hsumm0
  have h1 := (norm_zsum_le w (F := fun s => ptr (Xtr T) s * Bmol θ T s)
    (g := fun s : ℂ => K / (1 + |s.im|) ^ 2) hF hsumm).2
  have h2 : ∑' ρ : Zeta23.zetaZeroConfig.carrier,
      (Zeta23.zeroMult ρ : ℝ) * (K / (1 + |(ρ : ℂ).im|) ^ 2) * w.h ((ρ : ℂ).im / T)
        ≤ K * Ch * ∑' ρ : Zeta23.zetaZeroConfig.carrier,
          (Zeta23.zeroMult ρ : ℝ) / (1 + |(ρ : ℂ).im|) ^ 2 := by
    rw [← tsum_mul_left]
    exact hsumm.tsum_le_tsum hle hsumm0
  unfold Trunc1
  refine h1.trans (h2.trans (le_of_eq ?_))
  rw [hK, sqrt_Xtr hT0, log_Xtr hT0, Real.rpow_add hT0]
  ring

theorem norm_Err1_le (hRH : RiemannHypothesis) (w : Weight) {θ : ℝ} (hθ : 0 < θ) (hθ' : θ < 1 / 2) :
    ∃ C T₀ : ℝ, ∀ T : ℝ, T₀ ≤ T → ‖Err1 w.h θ T‖ ≤ C := by
  obtain ⟨C₁, hC₁⟩ := Etr_small 3
  obtain ⟨C₂, hC₂⟩ := Etr_poly
  obtain ⟨D₀, hD₀⟩ := zero_sum_poly w 0
  obtain ⟨D₂, hD₂⟩ := zero_sum_poly w 2
  obtain ⟨D₃, hD₃⟩ := zero_sum_tail w 2 1
  refine ⟨2 * |C₁| * |D₀| + 2 * |C₂| * |D₃|, 2, fun T hT => ?_⟩
  have hT0 : 0 < T := by linarith
  have hT1 : 1 < T := by linarith
  have hlog0 : 0 ≤ Real.log T := Real.log_nonneg hT1.le
  have hlogT : Real.log T ≤ T := by linarith [Real.log_le_sub_one_of_pos hT0]
  obtain ⟨u, hu⟩ : ∃ u : ℝ, u = T ^ (θ / 2) := ⟨_, rfl⟩
  have hu0 : 0 ≤ u := by rw [hu]; positivity
  have huT : u ≤ T := by
    rw [hu]
    calc T ^ (θ / 2) ≤ T ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hT1.le (by linarith)
      _ = T := Real.rpow_one T
  obtain ⟨a, ha⟩ : ∃ a : ℝ, a = 2 * u * (|C₁| / T ^ 3) := ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b : ℝ, b = 2 * u * |C₂| := ⟨_, rfl⟩
  have ha0 : 0 ≤ a := by rw [ha]; positivity
  have hb0 : 0 ≤ b := by rw [hb]; positivity

  have hF : ∀ ρ : Zeta23.zetaZeroConfig.carrier,
      ‖(fun s => Etr (Xtr T) s * Bmol θ T s) (ρ : ℂ)‖
        ≤ (fun s : ℂ => a + b * ((1 + |s.im|) ^ 2
            * (if T ^ (5 / 4 : ℝ) < |s.im| then 1 else 0))) (ρ : ℂ) := by
    intro ρ
    have hB : ‖Bmol θ T ρ‖ ≤ 2 * u := by
      rw [hu]
      exact norm_Bmol_le hθ hT1 (zero_re hRH ρ)
    dsimp only
    rw [norm_mul]
    by_cases hγ : T ^ (5 / 4 : ℝ) < |(ρ : ℂ).im|
    · have h := hC₂ T hT (ρ : ℂ).im
      rw [← zero_eq hRH ρ] at h
      have h' : ‖Etr (Xtr T) ρ‖ ≤ |C₂| * (1 + |(ρ : ℂ).im|) ^ 2 :=
        h.trans (mul_le_mul_of_nonneg_right (le_abs_self C₂) (by positivity))
      rw [if_pos hγ, mul_one]
      calc ‖Etr (Xtr T) ρ‖ * ‖Bmol θ T ρ‖
          ≤ (|C₂| * (1 + |(ρ : ℂ).im|) ^ 2) * (2 * u) :=
            mul_le_mul h' hB (norm_nonneg _) ((norm_nonneg _).trans h')
        _ = b * (1 + |(ρ : ℂ).im|) ^ 2 := by rw [hb]; ring
        _ ≤ a + b * (1 + |(ρ : ℂ).im|) ^ 2 := le_add_of_nonneg_left ha0
    · have h := hC₁ T hT (ρ : ℂ).im (not_lt.mp hγ)
      rw [← zero_eq hRH ρ] at h
      have h' : ‖Etr (Xtr T) ρ‖ ≤ |C₁| / T ^ 3 :=
        h.trans (div_le_div_of_nonneg_right (le_abs_self C₁) (by positivity))
      rw [if_neg hγ, mul_zero, mul_zero, add_zero]
      calc ‖Etr (Xtr T) ρ‖ * ‖Bmol θ T ρ‖
          ≤ (|C₁| / T ^ 3) * (2 * u) :=
            mul_le_mul h' hB (norm_nonneg _) ((norm_nonneg _).trans h')
        _ = a := by rw [ha]; ring

  have hs0 := (hD₀ T hT).1
  have hs2 := (hD₂ T hT).1
  have hs3 : Summable (fun ρ : Zeta23.zetaZeroConfig.carrier =>
      (Zeta23.zeroMult ρ : ℝ) * (1 + |(ρ : ℂ).im|) ^ 2 * w.h ((ρ : ℂ).im / T)
        * (if T ^ (5 / 4 : ℝ) < |(ρ : ℂ).im| then 1 else 0)) := by
    refine Summable.of_nonneg_of_le (fun ρ => ?_) (fun ρ => ?_) hs2
    · have := w.h_nonneg ((ρ : ℂ).im / T)
      split_ifs <;> positivity
    · have h1 : 0 ≤ (Zeta23.zeroMult ρ : ℝ) * (1 + |(ρ : ℂ).im|) ^ 2 * w.h ((ρ : ℂ).im / T) :=
        mul_nonneg (by positivity) (w.h_nonneg _)
      split_ifs
      · rw [mul_one]
      · rw [mul_zero]; exact h1
  have heq : ∀ ρ : Zeta23.zetaZeroConfig.carrier,
      (Zeta23.zeroMult ρ : ℝ) * (a + b * ((1 + |(ρ : ℂ).im|) ^ 2
            * (if T ^ (5 / 4 : ℝ) < |(ρ : ℂ).im| then 1 else 0))) * w.h ((ρ : ℂ).im / T)
        = a * ((Zeta23.zeroMult ρ : ℝ) * (1 + |(ρ : ℂ).im|) ^ 0 * w.h ((ρ : ℂ).im / T))
          + b * ((Zeta23.zeroMult ρ : ℝ) * (1 + |(ρ : ℂ).im|) ^ 2 * w.h ((ρ : ℂ).im / T)
            * (if T ^ (5 / 4 : ℝ) < |(ρ : ℂ).im| then 1 else 0)) := by
    intro ρ
    rw [pow_zero]
    ring
  have hsA := hs0.mul_left a
  have hsB := hs3.mul_left b
  have hsumm : Summable (fun ρ : Zeta23.zetaZeroConfig.carrier =>
      (Zeta23.zeroMult ρ : ℝ) * (a + b * ((1 + |(ρ : ℂ).im|) ^ 2
            * (if T ^ (5 / 4 : ℝ) < |(ρ : ℂ).im| then 1 else 0))) * w.h ((ρ : ℂ).im / T)) :=
    (hsA.add hsB).congr fun ρ => (heq ρ).symm
  have h1 := (norm_zsum_le w (F := fun s => Etr (Xtr T) s * Bmol θ T s)
    (g := fun s : ℂ => a + b * ((1 + |s.im|) ^ 2
      * (if T ^ (5 / 4 : ℝ) < |s.im| then 1 else 0))) hF hsumm).2
  rw [tsum_congr heq, hsA.tsum_add hsB, tsum_mul_left, tsum_mul_left] at h1
  have h0 := (hD₀ T hT).2
  have h3 := hD₃ T hT
  have hT3 : 0 < T ^ 3 := by positivity

  have hA : a * ∑' ρ : Zeta23.zetaZeroConfig.carrier,
      (Zeta23.zeroMult ρ : ℝ) * (1 + |(ρ : ℂ).im|) ^ 0 * w.h ((ρ : ℂ).im / T)
        ≤ 2 * |C₁| * |D₀| := by
    have e : D₀ * T ^ (0 + 1) * Real.log T ≤ |D₀| * T * Real.log T := by
      rw [zero_add, pow_one]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_abs_self D₀) hT0.le) hlog0
    have huL : u * Real.log T ≤ T * T := mul_le_mul huT hlogT hlog0 hT0.le
    calc a * ∑' ρ : Zeta23.zetaZeroConfig.carrier,
          (Zeta23.zeroMult ρ : ℝ) * (1 + |(ρ : ℂ).im|) ^ 0 * w.h ((ρ : ℂ).im / T)
        ≤ a * (|D₀| * T * Real.log T) := mul_le_mul_of_nonneg_left (h0.trans e) ha0
      _ = 2 * |C₁| * |D₀| * ((u * Real.log T) / (T * T)) := by
          rw [ha]
          field_simp
      _ ≤ 2 * |C₁| * |D₀| * 1 := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          rw [div_le_one (by positivity)]
          exact huL
      _ = 2 * |C₁| * |D₀| := mul_one _
  have hBd : b * ∑' ρ : Zeta23.zetaZeroConfig.carrier,
      (Zeta23.zeroMult ρ : ℝ) * (1 + |(ρ : ℂ).im|) ^ 2 * w.h ((ρ : ℂ).im / T)
        * (if T ^ (5 / 4 : ℝ) < |(ρ : ℂ).im| then 1 else 0)
        ≤ 2 * |C₂| * |D₃| := by
    have e : D₃ / T ^ 1 ≤ |D₃| / T := by
      rw [pow_one]
      exact div_le_div_of_nonneg_right (le_abs_self D₃) hT0.le
    calc b * ∑' ρ : Zeta23.zetaZeroConfig.carrier,
          (Zeta23.zeroMult ρ : ℝ) * (1 + |(ρ : ℂ).im|) ^ 2 * w.h ((ρ : ℂ).im / T)
            * (if T ^ (5 / 4 : ℝ) < |(ρ : ℂ).im| then 1 else 0)
        ≤ b * (|D₃| / T) := mul_le_mul_of_nonneg_left (h3.trans e) hb0
      _ = 2 * |C₂| * |D₃| * (u / T) := by rw [hb]; ring
      _ ≤ 2 * |C₂| * |D₃| * 1 := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          rw [div_le_one hT0]
          exact huT
      _ = 2 * |C₂| * |D₃| := mul_one _
  unfold Err1
  exact h1.trans (add_le_add hA hBd)

end BHB.Red
end
end Src_BHB_Red_S1Decomp

section Src_BHB_Red_PhaseAux1

open MeasureTheory Complex
open scoped BigOperators Real

noncomputable section

namespace BHB.Red.PH

theorem norm_iteratedDeriv_mul_le_of_bound {A : Type*} [NormedRing A] [NormedAlgebra ℝ A]
    {f g : ℝ → A} {n : ℕ} (hf : ContDiff ℝ n f) (hg : ContDiff ℝ n g) {u Mf Mg : ℝ}
    (hMf : ∀ i : ℕ, i ≤ n → ‖iteratedDeriv i f u‖ ≤ Mf)
    (hMg : ∀ i : ℕ, i ≤ n → ‖iteratedDeriv i g u‖ ≤ Mg) :
    ∀ i : ℕ, i ≤ n → ‖iteratedDeriv i (fun v => f v * g v) u‖ ≤ 2 ^ n * (Mf * Mg) := by
  intro i hi
  have hMf0 : 0 ≤ Mf := (norm_nonneg _).trans (hMf 0 (Nat.zero_le n))
  have hMg0 : 0 ≤ Mg := (norm_nonneg _).trans (hMg 0 (Nat.zero_le n))
  have h1 := norm_iteratedFDeriv_mul_le (𝕜 := ℝ) hf hg u (n := i) (by exact_mod_cast hi)
  rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv] at h1
  refine h1.trans ?_
  calc ∑ j ∈ Finset.range (i + 1),
        (i.choose j : ℝ) * ‖iteratedFDeriv ℝ j f u‖ * ‖iteratedFDeriv ℝ (i - j) g u‖
      ≤ ∑ j ∈ Finset.range (i + 1), (i.choose j : ℝ) * (Mf * Mg) := by
        refine Finset.sum_le_sum fun j hj => ?_
        rw [Finset.mem_range] at hj
        rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv, norm_iteratedFDeriv_eq_norm_iteratedDeriv,
          mul_assoc]
        exact mul_le_mul_of_nonneg_left
          (mul_le_mul (hMf j (by omega)) (hMg (i - j) (by omega)) (norm_nonneg _) hMf0)
          (Nat.cast_nonneg _)
    _ = 2 ^ i * (Mf * Mg) := by
        rw [← Finset.sum_mul]
        congr 1
        exact_mod_cast Nat.sum_range_choose i
    _ ≤ 2 ^ n * (Mf * Mg) :=
        mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hi) (mul_nonneg hMf0 hMg0)

theorem norm_iteratedDeriv_ofReal {f : ℝ → ℝ} {n : ℕ} (hf : ContDiff ℝ n f) {i : ℕ} (hi : i ≤ n)
    (u : ℝ) : ‖iteratedDeriv i (fun v => (f v : ℂ)) u‖ = ‖iteratedDeriv i f u‖ := by
  have h := Complex.ofRealLI.norm_iteratedFDeriv_comp_left (f := f) (x := u) (n := n)
    hf.contDiffAt (i := i) (by exact_mod_cast hi)
  rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv, norm_iteratedFDeriv_eq_norm_iteratedDeriv] at h
  exact h

theorem iteratedDeriv_eq_zero_of_eventuallyEq {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : ℝ → F} {u : ℝ} (h : f =ᶠ[nhds u] fun _ => 0) (i : ℕ) : iteratedDeriv i f u = 0 := by
  rw [h.iteratedDeriv_eq i]
  simp

theorem exists_bound_le (n : ℕ) (F : ℕ → ℝ → ℝ) (h : ∀ i, ∃ C : ℝ, ∀ s, F i s ≤ C) :
    ∃ C : ℝ, ∀ i : ℕ, i ≤ n → ∀ s, F i s ≤ C := by
  choose C hC using h
  refine ⟨∑ i ∈ Finset.range (n + 1), |C i|, fun i hi s => ?_⟩
  exact (hC i s).trans ((le_abs_self _).trans
    (Finset.single_le_sum (f := fun i => |C i|) (fun _ _ => abs_nonneg _)
      (Finset.mem_range.mpr (by omega))))

theorem norm_iteratedDeriv_affine_le {T κ : ℝ} (hT : 1 ≤ T) (l : ℝ) {u : ℝ} (hu : |u| ≤ κ)
    (i : ℕ) : ‖iteratedDeriv i (fun v : ℝ => l + v / T) u‖ ≤ (κ + 1) * (|l| + 1) := by
  have hT0 : 0 < T := by linarith
  have hκ : 0 ≤ κ := (abs_nonneg u).trans hu
  have hl : 0 ≤ |l| := abs_nonneg l
  have hinv : T⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hT
  have hbig : 1 ≤ (κ + 1) * (|l| + 1) := by nlinarith
  rcases i with _ | j
  · rw [iteratedDeriv_zero, Real.norm_eq_abs]
    have h1 : |u / T| ≤ κ := by
      rw [abs_div, abs_of_pos hT0]
      exact (div_le_self (abs_nonneg u) hT).trans hu
    calc |l + u / T| ≤ |l| + |u / T| := abs_add_le _ _
      _ ≤ |l| + κ := by linarith
      _ ≤ (κ + 1) * (|l| + 1) := by nlinarith
  · have hd : deriv (fun v : ℝ => l + v / T) = fun _ => T⁻¹ := by
      funext v
      simp [div_eq_mul_inv]
    rw [iteratedDeriv_succ', hd, iteratedDeriv_const]
    split_ifs
    · rw [Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hT0)]
      linarith
    · rw [norm_zero]
      linarith

theorem norm_iteratedDeriv_exp_le {T κ : ℝ} (hT : 1 ≤ T) {u : ℝ} (hu : |u| ≤ κ) (i : ℕ) :
    ‖iteratedDeriv i (fun v : ℝ => Real.exp (v / (2 * T))) u‖ ≤ Real.exp κ := by
  have hT0 : 0 < T := by linarith
  have hc0 : 0 ≤ (2 * T)⁻¹ := by positivity
  have hc1 : (2 * T)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
  have hf : (fun v : ℝ => Real.exp (v / (2 * T))) = fun v => Real.exp ((2 * T)⁻¹ * v) := by
    funext v
    rw [div_eq_mul_inv, mul_comm]
  rw [hf, iteratedDeriv_exp_const_mul, Real.norm_eq_abs, abs_mul, abs_pow, abs_of_nonneg hc0,
    abs_of_pos (Real.exp_pos _)]
  have h1 : ((2 * T)⁻¹) ^ i ≤ 1 := pow_le_one₀ hc0 hc1
  have h2 : Real.exp ((2 * T)⁻¹ * u) ≤ Real.exp κ := by
    apply Real.exp_le_exp.mpr
    calc (2 * T)⁻¹ * u ≤ (2 * T)⁻¹ * |u| := mul_le_mul_of_nonneg_left (le_abs_self u) hc0
      _ ≤ 1 * |u| := mul_le_mul_of_nonneg_right hc1 (abs_nonneg u)
      _ ≤ κ := by linarith
  calc ((2 * T)⁻¹) ^ i * Real.exp ((2 * T)⁻¹ * u) ≤ 1 * Real.exp κ :=
        mul_le_mul h1 h2 (Real.exp_pos _).le zero_le_one
    _ = Real.exp κ := one_mul _

theorem norm_iteratedDeriv_wcut_comp_le (n : ℕ) : ∃ C : ℝ, ∀ T : ℝ, 1 ≤ T → ∀ c u : ℝ,
    ∀ i : ℕ, i ≤ n → ‖iteratedDeriv i (fun v : ℝ => wcut (c + v / T)) u‖ ≤ C := by
  obtain ⟨C, hC⟩ := exists_bound_le n (fun i s => |iteratedDeriv i wcut s|) iteratedDeriv_wcut_bdd
  refine ⟨C, fun T hT c u i hi => ?_⟩
  have hT0 : 0 < T := by linarith
  have hc0 : 0 ≤ T⁻¹ := by positivity
  have hc1 : T⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hT
  have hf : (fun v : ℝ => wcut (c + v / T)) = fun v => (fun z => wcut (c + z)) (T⁻¹ * v) := by
    funext v
    rw [div_eq_mul_inv, mul_comm]
  have hcd : ContDiff ℝ i (fun z : ℝ => wcut (c + z)) :=
    (contDiff_wcut i).comp (contDiff_const.add contDiff_id)
  rw [hf, iteratedDeriv_comp_const_mul hcd, iteratedDeriv_comp_const_add, Real.norm_eq_abs,
    abs_mul, abs_pow, abs_of_nonneg hc0]
  have h1 : (T⁻¹) ^ i ≤ 1 := pow_le_one₀ hc0 hc1
  have h2 := hC i hi (c + T⁻¹ * u)
  calc (T⁻¹) ^ i * |iteratedDeriv i wcut (c + T⁻¹ * u)| ≤ 1 * C :=
        mul_le_mul h1 h2 (abs_nonneg _) zero_le_one
    _ = C := one_mul _

theorem norm_iteratedDeriv_le_on_Icc {k : ℝ → ℂ} (hk : ∀ n : ℕ, ContDiff ℝ n k) (κ : ℝ) (n : ℕ) :
    ∃ C : ℝ, ∀ i : ℕ, i ≤ n → ∀ u : ℝ, |u| ≤ κ → ‖iteratedDeriv i k u‖ ≤ C := by
  have h : ∀ i : ℕ, ∃ C : ℝ, ∀ u : ℝ,
      (if |u| ≤ κ then ‖iteratedDeriv i k u‖ else 0) ≤ C := by
    intro i
    have hcont : Continuous (iteratedDeriv i k) := (hk i).continuous_iteratedDeriv' i
    obtain ⟨C, hC⟩ := (isCompact_Icc (a := -κ) (b := κ)).exists_bound_of_continuousOn
      hcont.continuousOn
    refine ⟨|C|, fun u => ?_⟩
    split_ifs with hu
    · exact (hC u (abs_le.mp hu)).trans (le_abs_self C)
    · exact abs_nonneg C
  obtain ⟨C, hC⟩ := exists_bound_le n _ h
  refine ⟨C, fun i hi u hu => ?_⟩
  have := hC i hi u
  rwa [if_pos hu] at this

theorem norm_iteratedDeriv_amplitude_le (n : ℕ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ (k : ℝ → ℂ),
    ContDiff ℝ n k → ∀ κ M : ℝ, ∀ T : ℝ, 1 ≤ T → ∀ l c u : ℝ, |u| ≤ κ →
    (∀ i : ℕ, i ≤ n → ‖iteratedDeriv i k u‖ ≤ M) → ∀ i : ℕ, i ≤ n →
    ‖iteratedDeriv i (fun v : ℝ =>
        (((l + v / T) * Real.exp (v / (2 * T)) * wcut (c + v / T) : ℝ) : ℂ) * k v) u‖
      ≤ C * ((κ + 1) * Real.exp κ * M) * (|l| + 1) := by
  obtain ⟨W, hW⟩ := norm_iteratedDeriv_wcut_comp_le n
  have hW0 : 0 ≤ W := (norm_nonneg _).trans (hW 1 le_rfl 0 0 0 (Nat.zero_le n))
  refine ⟨2 ^ n * (2 ^ n * (2 ^ n * W)), by positivity, ?_⟩
  intro k hk κ M T hT l c u hu hM i hi
  have hf1 : ContDiff ℝ n (fun v : ℝ => l + v / T) := contDiff_const.add (contDiff_id.div_const T)
  have hf2 : ContDiff ℝ n (fun v : ℝ => Real.exp (v / (2 * T))) :=
    Real.contDiff_exp.comp (contDiff_id.div_const _)
  have hf3 : ContDiff ℝ n (fun v : ℝ => wcut (c + v / T)) :=
    (contDiff_wcut n).comp (contDiff_const.add (contDiff_id.div_const T))
  have h12 := norm_iteratedDeriv_mul_le_of_bound hf1 hf2 (u := u)
    (fun i _ => norm_iteratedDeriv_affine_le hT l hu i)
    (fun i _ => norm_iteratedDeriv_exp_le hT hu i)
  have h123 := norm_iteratedDeriv_mul_le_of_bound (hf1.mul hf2) hf3 (u := u) h12
    (fun i hi => hW T hT c u i hi)
  have hg : ContDiff ℝ n
      (fun v : ℝ => (l + v / T) * Real.exp (v / (2 * T)) * wcut (c + v / T)) :=
    (hf1.mul hf2).mul hf3
  have hgc : ContDiff ℝ n
      (fun v : ℝ => (((l + v / T) * Real.exp (v / (2 * T)) * wcut (c + v / T) : ℝ) : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp hg
  have h123c : ∀ i : ℕ, i ≤ n → ‖iteratedDeriv i
      (fun v : ℝ => (((l + v / T) * Real.exp (v / (2 * T)) * wcut (c + v / T) : ℝ) : ℂ)) u‖
        ≤ 2 ^ n * (2 ^ n * ((κ + 1) * (|l| + 1) * Real.exp κ) * W) := by
    intro i hi
    rw [norm_iteratedDeriv_ofReal hg hi]
    exact h123 i hi
  have h := norm_iteratedDeriv_mul_le_of_bound hgc hk (u := u) h123c hM i hi
  refine h.trans (le_of_eq ?_)
  ring

end BHB.Red.PH
end
end Src_BHB_Red_PhaseAux1

section Src_BHB_Red_PhaseAux2

open MeasureTheory Complex
open scoped BigOperators Real SchwartzMap ContDiff

noncomputable section

namespace BHB.Red.PH

theorem abs_exp_sub_one_le_mul_exp (t : ℝ) : |Real.exp t - 1| ≤ |t| * Real.exp |t| := by
  have h1 : t + 1 ≤ Real.exp t := Real.add_one_le_exp t
  have h2 : -|t| + 1 ≤ Real.exp (-|t|) := Real.add_one_le_exp _
  have h3 : Real.exp t ≤ Real.exp |t| := Real.exp_le_exp.mpr (le_abs_self t)
  have h4 : 1 ≤ Real.exp |t| := Real.one_le_exp (abs_nonneg t)
  have h5 : Real.exp |t| * Real.exp (-|t|) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  have h6 : 0 ≤ |t| := abs_nonneg t
  have h8 : |t| ≤ |t| * Real.exp |t| := le_mul_of_one_le_right h6 h4
  have h7 : Real.exp |t| - |t| * Real.exp |t| ≤ 1 := by
    have := mul_le_mul_of_nonneg_left h2 (Real.exp_pos |t|).le
    rw [h5] at this
    linarith
  rw [abs_le]
  constructor
  · have : -|t| ≤ t := neg_abs_le t
    linarith
  · linarith

theorem abs_exp_sub_one_sub_id_le_mul_exp (t : ℝ) :
    |Real.exp t - 1 - t| ≤ t ^ 2 * Real.exp |t| := by
  have h4 : 1 ≤ Real.exp |t| := Real.one_le_exp (abs_nonneg t)
  have hsq : 0 ≤ t ^ 2 := sq_nonneg t
  by_cases ht : |t| ≤ 1
  · exact (Real.abs_exp_sub_one_sub_id_le ht).trans (le_mul_of_one_le_right hsq h4)
  · rw [not_le] at ht
    have h1 : t + 1 ≤ Real.exp t := Real.add_one_le_exp t
    rw [abs_of_nonneg (by linarith)]
    rcases le_or_gt 0 t with h0 | h0
    · rw [abs_of_nonneg h0] at ht ⊢
      have hsq1 : 1 ≤ t ^ 2 := by nlinarith
      have : Real.exp t ≤ t ^ 2 * Real.exp t := le_mul_of_one_le_left (Real.exp_pos t).le hsq1
      linarith
    · rw [abs_of_neg h0] at ht
      have h2 : Real.exp t ≤ 1 := Real.exp_le_one_iff.mpr h0.le
      have h3 : t ^ 2 ≤ t ^ 2 * Real.exp |t| := le_mul_of_one_le_right hsq h4
      have h5 : 0 < t * (t + 1) := mul_pos_of_neg_of_neg h0 (by linarith)
      nlinarith

theorem abs_affine_le {T κ : ℝ} (hT : 1 ≤ T) (l : ℝ) {u : ℝ} (hu : |u| ≤ κ) :
    |l + u / T| ≤ (|l| + 1) * (κ + 1) := by
  have hT0 : 0 < T := by linarith
  have hκ : 0 ≤ κ := (abs_nonneg u).trans hu
  have h1 : |u / T| ≤ κ := by
    rw [abs_div, abs_of_pos hT0]
    exact (div_le_self (abs_nonneg u) hT).trans hu
  calc |l + u / T| ≤ |l| + |u / T| := abs_add_le _ _
    _ ≤ |l| + κ := by linarith
    _ ≤ (|l| + 1) * (κ + 1) := by nlinarith [abs_nonneg l]

theorem exp_div_two_le {T κ : ℝ} (hT : 1 ≤ T) {u : ℝ} (hu : |u| ≤ κ) :
    Real.exp (u / (2 * T)) ≤ Real.exp κ := by
  apply Real.exp_le_exp.mpr
  have hT0 : 0 < T := by linarith
  calc u / (2 * T) ≤ |u| / (2 * T) := div_le_div_of_nonneg_right (le_abs_self u) (by positivity)
    _ ≤ |u| := div_le_self (abs_nonneg u) (by linarith)
    _ ≤ κ := hu

theorem abs_affine_exp_sub_le {T κ : ℝ} (hT : 1 ≤ T) (l : ℝ) {u : ℝ} (hu : |u| ≤ κ) :
    |(l + u / T) * Real.exp (u / (2 * T)) - l| ≤ (|l| + 1) * (κ * Real.exp κ) / T := by
  have hT0 : 0 < T := by linarith
  have hκ : 0 ≤ κ := (abs_nonneg u).trans hu
  have htabs : |u / (2 * T)| ≤ κ / (2 * T) := by
    rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 * T)]
    exact div_le_div_of_nonneg_right hu (by positivity)
  have htκ : |u / (2 * T)| ≤ κ := htabs.trans (div_le_self hκ (by linarith))
  have he : Real.exp |u / (2 * T)| ≤ Real.exp κ := Real.exp_le_exp.mpr htκ
  have h1 : |Real.exp (u / (2 * T)) - 1| ≤ κ / (2 * T) * Real.exp κ :=
    (abs_exp_sub_one_le_mul_exp _).trans
      (mul_le_mul htabs he (Real.exp_pos _).le (by positivity))
  have h2 : Real.exp (u / (2 * T)) ≤ Real.exp κ := exp_div_two_le hT hu
  have h3 : |u / T| ≤ κ / T := by
    rw [abs_div, abs_of_pos hT0]
    exact div_le_div_of_nonneg_right hu hT0.le
  have heq : (l + u / T) * Real.exp (u / (2 * T)) - l
      = l * (Real.exp (u / (2 * T)) - 1) + u / T * Real.exp (u / (2 * T)) := by ring
  have hq : 0 ≤ κ * Real.exp κ / T := by positivity
  have e1 : κ / (2 * T) * Real.exp κ = κ * Real.exp κ / T / 2 := by
    field_simp
  have e2 : κ / T * Real.exp κ = κ * Real.exp κ / T := by ring
  rw [heq]
  calc |l * (Real.exp (u / (2 * T)) - 1) + u / T * Real.exp (u / (2 * T))|
      ≤ |l| * |Real.exp (u / (2 * T)) - 1| + |u / T| * Real.exp (u / (2 * T)) := by
        refine (abs_add_le _ _).trans ?_
        rw [abs_mul, abs_mul, abs_of_pos (Real.exp_pos (u / (2 * T)))]
    _ ≤ |l| * (κ / (2 * T) * Real.exp κ) + κ / T * Real.exp κ :=
        add_le_add (mul_le_mul_of_nonneg_left h1 (abs_nonneg l))
          (mul_le_mul h3 h2 (Real.exp_pos _).le (by positivity))
    _ ≤ (|l| + 1) * (κ * Real.exp κ) / T := by
        have e3 : (|l| + 1) * (κ * Real.exp κ) / T = (|l| + 1) * (κ * Real.exp κ / T) := by ring
        rw [e1, e2, e3]
        nlinarith [abs_nonneg l, mul_nonneg (abs_nonneg l) hq]

theorem norm_ephase_sub_le {T κ : ℝ} (hT : 1 ≤ T) (ξ : ℝ) {u : ℝ} (hu : |u| ≤ κ) :
    ‖ephase T ξ u - cexp (I * ((-ξ : ℝ) : ℂ) * (u : ℂ))‖ ≤ |ξ| * (κ ^ 2 * Real.exp κ) / T := by
  have hT0 : 0 < T := by linarith
  have hκ : 0 ≤ κ := (abs_nonneg u).trans hu
  have hfac : ephase T ξ u = cexp (I * ((-ξ : ℝ) : ℂ) * (u : ℂ))
      * cexp (I * ((-(ξ * (T * (Real.exp (u / T) - 1) - u)) : ℝ) : ℂ)) := by
    unfold ephase
    rw [← Complex.exp_add]
    congr 1
    push_cast
    ring
  have hn : ‖cexp (I * ((-ξ : ℝ) : ℂ) * (u : ℂ))‖ = 1 := by
    have : I * ((-ξ : ℝ) : ℂ) * (u : ℂ) = ((-ξ * u : ℝ) : ℂ) * I := by
      push_cast
      ring
    rw [this]
    exact Complex.norm_exp_ofReal_mul_I _
  rw [hfac, ← mul_sub_one, norm_mul, hn, one_mul]
  refine Real.norm_exp_I_mul_ofReal_sub_one_le.trans ?_
  rw [Real.norm_eq_abs, abs_neg, abs_mul]
  have hrb : |T * (Real.exp (u / T) - 1) - u| ≤ κ ^ 2 * Real.exp κ / T := by
    have hs : |u / T| ≤ κ := by
      rw [abs_div, abs_of_pos hT0]
      exact (div_le_self (abs_nonneg u) hT).trans hu
    have h1 := abs_exp_sub_one_sub_id_le_mul_exp (u / T)
    have hreq : T * (Real.exp (u / T) - 1) - u = T * (Real.exp (u / T) - 1 - u / T) := by
      field_simp
    have hu2 : u ^ 2 ≤ κ ^ 2 := sq_le_sq' (abs_le.mp hu).1 (abs_le.mp hu).2
    have he : Real.exp |u / T| ≤ Real.exp κ := Real.exp_le_exp.mpr hs
    rw [hreq, abs_mul, abs_of_pos hT0]
    calc T * |Real.exp (u / T) - 1 - u / T| ≤ T * ((u / T) ^ 2 * Real.exp |u / T|) :=
          mul_le_mul_of_nonneg_left h1 hT0.le
      _ = u ^ 2 / T * Real.exp |u / T| := by
          field_simp
      _ ≤ κ ^ 2 / T * Real.exp κ :=
          mul_le_mul (div_le_div_of_nonneg_right hu2 hT0.le) he (Real.exp_pos _).le
            (by positivity)
      _ = κ ^ 2 * Real.exp κ / T := by ring
  calc |ξ| * |T * (Real.exp (u / T) - 1) - u| ≤ |ξ| * (κ ^ 2 * Real.exp κ / T) :=
        mul_le_mul_of_nonneg_left hrb (abs_nonneg ξ)
    _ = |ξ| * (κ ^ 2 * Real.exp κ) / T := by ring

theorem ephase_zero (T u : ℝ) : ephase T 0 u = 1 := by
  unfold ephase
  simp

theorem continuous_ephase (T ξ : ℝ) : Continuous (ephase T ξ) := by
  show Continuous (fun u : ℝ => cexp (-(I * (ξ : ℂ) * ((T * (Real.exp (u / T) - 1) : ℝ) : ℂ))))
  fun_prop

theorem paperFT_decay_of_smooth {k : ℝ → ℂ} (hk : ∀ n : ℕ, ContDiff ℝ n k)
    (hc : HasCompactSupport k) (n : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ ξ : ℝ, ‖Zeta23.paperFT k (ξ : ℂ)‖ ≤ C / (1 + |ξ|) ^ n := by
  have hsm : ContDiff ℝ ∞ k := contDiff_infty.mpr hk
  refine ⟨2 ^ n * (Finset.Iic ((n, 0) : ℕ × ℕ)).sup
    (fun m => SchwartzMap.seminorm ℝ m.1 m.2) (TMA.WeightAux.PF (hc.toSchwartzMap hsm)),
    by positivity, fun ξ => ?_⟩
  have h := SchwartzMap.one_add_le_sup_seminorm_apply (𝕜 := ℝ) (m := ((n, 0) : ℕ × ℕ))
    (k := n) (n := 0) le_rfl le_rfl (TMA.WeightAux.PF (hc.toSchwartzMap hsm)) ξ
  rw [norm_iteratedFDeriv_zero, Real.norm_eq_abs, TMA.WeightAux.PF_apply] at h
  rw [le_div_iff₀ (by positivity), mul_comm]
  exact h

end BHB.Red.PH
end
end Src_BHB_Red_PhaseAux2

section Src_BHB_Red_Phase

open MeasureTheory Complex
open scoped BigOperators Real

noncomputable section

namespace BHB.Red

def ampl (kk : ℝ → ℂ) (T l x : ℝ) (u : ℝ) : ℂ :=
  (((l + u / T) * Real.exp (u / (2 * T)) * wcut (Real.log x + u / T) : ℝ) : ℂ) * kk u

theorem Iex_eq_integral_ampl (kk : ℝ → ℂ) (T l : ℝ) {x : ℝ} (hx : 0 < x) (ξ : ℝ) :
    Iex kk T l x ξ = ∫ u : ℝ, ampl kk T l x u * ephase T ξ u := by
  unfold Iex ampl ephase
  congr 1
  funext u
  rw [vcut_mul_exp hx]

namespace PH

theorem bump_eq_zero (β : Bump) {u : ℝ} (hu : β.kappa < |u|) : β.k u = 0 := by
  by_contra h
  exact absurd (β.supp u h) (not_le.mpr hu)

theorem bump_hasCompactSupport (β : Bump) : HasCompactSupport β.k :=
  Zeta23.hasCompactSupport_of_support_subset_abs β.supp

theorem bump_continuous (β : Bump) : Continuous β.k := (β.smooth 0).continuous

theorem bump_integrable (β : Bump) : Integrable β.k :=
  (bump_continuous β).integrable_of_hasCompactSupport (bump_hasCompactSupport β)

theorem bump_integrable_norm (β : Bump) : Integrable (fun u => ‖β.k u‖) :=
  (bump_integrable β).norm

theorem bump_integrable_lin (β : Bump) (ξ : ℝ) :
    Integrable (fun u : ℝ => β.k u * cexp (I * ((-ξ : ℝ) : ℂ) * (u : ℂ))) := by
  have hcont : Continuous (fun u : ℝ => β.k u * cexp (I * ((-ξ : ℝ) : ℂ) * (u : ℂ))) :=
    (bump_continuous β).mul (by fun_prop)
  exact hcont.integrable_of_hasCompactSupport (bump_hasCompactSupport β).mul_right

end PH

theorem ampl_contDiff (β : Bump) (T l x : ℝ) (n : ℕ) : ContDiff ℝ n (ampl β.k T l x) := by
  have hf1 : ContDiff ℝ n (fun v : ℝ => l + v / T) := contDiff_const.add (contDiff_id.div_const T)
  have hf2 : ContDiff ℝ n (fun v : ℝ => Real.exp (v / (2 * T))) :=
    Real.contDiff_exp.comp (contDiff_id.div_const _)
  have hf3 : ContDiff ℝ n (fun v : ℝ => wcut (Real.log x + v / T)) :=
    (contDiff_wcut n).comp (contDiff_const.add (contDiff_id.div_const T))
  exact (Complex.ofRealCLM.contDiff.comp ((hf1.mul hf2).mul hf3)).mul (β.smooth n)

theorem ampl_eq_zero (β : Bump) (T l x : ℝ) {u : ℝ} (hu : β.kappa < |u|) :
    ampl β.k T l x u = 0 := by
  unfold ampl
  rw [PH.bump_eq_zero β hu, mul_zero]

namespace PH

theorem ampl_supp (β : Bump) (T l x : ℝ) : ∀ u, ampl β.k T l x u ≠ 0 → |u| ≤ β.kappa :=
  fun _ hu => not_lt.mp fun h => hu (ampl_eq_zero β T l x h)

theorem ampl_hasCompactSupport (β : Bump) (T l x : ℝ) : HasCompactSupport (ampl β.k T l x) :=
  Zeta23.hasCompactSupport_of_support_subset_abs (ampl_supp β T l x)

theorem integrable_ampl_mul_ephase (β : Bump) (T l x ξ : ℝ) :
    Integrable (fun u => ampl β.k T l x u * ephase T ξ u) :=
  (((ampl_contDiff β T l x 0).continuous.mul (continuous_ephase T ξ)).integrable_of_hasCompactSupport
    (ampl_hasCompactSupport β T l x).mul_right)

theorem integrable_ampl (β : Bump) (T l x : ℝ) : Integrable (ampl β.k T l x) :=
  (ampl_contDiff β T l x 0).continuous.integrable_of_hasCompactSupport
    (ampl_hasCompactSupport β T l x)

end PH

theorem norm_iteratedDeriv_ampl_le (β : Bump) (n : ℕ) : ∃ C : ℝ, ∀ T : ℝ, 1 ≤ T → ∀ l x : ℝ,
    ∀ i : ℕ, i ≤ n → ∀ u : ℝ, ‖iteratedDeriv i (ampl β.k T l x) u‖ ≤ C * (|l| + 1) := by
  obtain ⟨C, hC0, hC⟩ := PH.norm_iteratedDeriv_amplitude_le n
  obtain ⟨M, hM⟩ := PH.norm_iteratedDeriv_le_on_Icc β.smooth β.kappa n
  have hκ := β.kappa_pos
  have hM0 : 0 ≤ M :=
    (norm_nonneg _).trans (hM 0 (Nat.zero_le n) 0 (by rw [abs_zero]; exact hκ.le))
  refine ⟨C * ((β.kappa + 1) * Real.exp β.kappa * M), fun T hT l x i hi u => ?_⟩
  by_cases hu : |u| ≤ β.kappa
  · exact hC β.k (β.smooth n) β.kappa M T hT l (Real.log x) u hu (fun i hi => hM i hi u hu) i hi
  · rw [not_le] at hu
    have hev : ampl β.k T l x =ᶠ[nhds u] fun _ => 0 := by
      have hopen : IsOpen {v : ℝ | β.kappa < |v|} := isOpen_lt continuous_const continuous_abs
      filter_upwards [hopen.mem_nhds hu] with v hv
      exact ampl_eq_zero β T l x hv
    rw [PH.iteratedDeriv_eq_zero_of_eventuallyEq hev, norm_zero]
    positivity

theorem norm_Iex_le (β : Bump) : ∃ C : ℝ, ∀ T : ℝ, 1 ≤ T → ∀ l x ξ : ℝ,
    ‖Iex β.k T l x ξ‖ ≤ C * (|l| + 1) := by
  refine ⟨(β.kappa + 1) * Real.exp β.kappa * ∫ u, ‖β.k u‖, fun T hT l x ξ => ?_⟩
  unfold Iex
  have hb : Integrable (fun u => (|l| + 1) * (β.kappa + 1) * Real.exp β.kappa * ‖β.k u‖) :=
    (PH.bump_integrable_norm β).const_mul _
  refine (norm_integral_le_of_norm_le hb (Filter.Eventually.of_forall fun u => ?_)).trans
    (le_of_eq ?_)
  · have hph : ‖cexp (-(I * (ξ : ℂ) * ((T * (Real.exp (u / T) - 1) : ℝ) : ℂ)))‖ = 1 :=
      norm_ephase T ξ u
    rw [norm_mul, norm_mul, hph, mul_one, Complex.norm_real, Real.norm_eq_abs]
    by_cases hu : |u| ≤ β.kappa
    · refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
      rw [abs_mul, abs_mul, abs_of_pos (Real.exp_pos _), abs_of_nonneg (vcut_nonneg _)]
      have h1 := PH.abs_affine_le hT l hu
      have h2 := PH.exp_div_two_le hT hu
      have h3 := vcut_le_one (x * Real.exp (u / T))
      have hA : 0 ≤ (|l| + 1) * (β.kappa + 1) :=
        mul_nonneg (by positivity) (by linarith [β.kappa_pos])
      calc |l + u / T| * Real.exp (u / (2 * T)) * vcut (x * Real.exp (u / T))
          ≤ (|l| + 1) * (β.kappa + 1) * Real.exp β.kappa * 1 :=
            mul_le_mul (mul_le_mul h1 h2 (Real.exp_pos _).le hA) h3 (vcut_nonneg _)
              (mul_nonneg hA (Real.exp_pos _).le)
        _ = (|l| + 1) * (β.kappa + 1) * Real.exp β.kappa := mul_one _
    · rw [PH.bump_eq_zero β (not_le.mp hu), norm_zero, mul_zero, mul_zero]
  · rw [integral_const_mul]
    ring

theorem Iex_decay (β : Bump) (n : ℕ) : ∃ C : ℝ, ∀ T : ℝ, 1 ≤ T → ∀ l x ξ : ℝ, 0 < x →
    ‖Iex β.k T l x ξ‖ ≤ C * (|l| + 1) / (1 + |ξ|) ^ n := by
  obtain ⟨C0, hC0⟩ := norm_Iex_le β
  obtain ⟨Cn, hCn⟩ := norm_iteratedDeriv_ampl_le β n
  have hC0' : 0 ≤ C0 := by
    have h := (norm_nonneg _).trans (hC0 1 le_rfl 0 1 0)
    rw [abs_zero, zero_add, mul_one] at h
    exact h
  have hCn' : 0 ≤ Cn := by
    have h := (norm_nonneg _).trans (hCn 1 le_rfl 0 1 0 (Nat.zero_le n) 0)
    rw [abs_zero, zero_add, mul_one] at h
    exact h
  have hκ := β.kappa_pos
  have hK0 : 0 ≤ 2 * β.kappa * Real.exp (n * β.kappa) * ((n : ℝ) + 1) ^ (n + 1) := by positivity
  refine ⟨2 ^ n * (C0 + 2 * β.kappa * Real.exp (n * β.kappa) * ((n : ℝ) + 1) ^ (n + 1) * Cn),
    fun T hT l x ξ hx => ?_⟩
  have hl : 0 < |l| + 1 := by positivity
  have hξa : 0 ≤ |ξ| := abs_nonneg ξ
  have hden : 0 < (1 + |ξ|) ^ n := by positivity
  rw [le_div_iff₀ hden]
  by_cases hξ : |ξ| ≤ 1
  · have h2 : (1 + |ξ|) ^ n ≤ 2 ^ n := pow_le_pow_left₀ (by linarith) (by linarith) n
    calc ‖Iex β.k T l x ξ‖ * (1 + |ξ|) ^ n ≤ (C0 * (|l| + 1)) * 2 ^ n :=
          mul_le_mul (hC0 T hT l x ξ) h2 hden.le (by positivity)
      _ ≤ 2 ^ n * (C0 + 2 * β.kappa * Real.exp (n * β.kappa) * ((n : ℝ) + 1) ^ (n + 1) * Cn)
            * (|l| + 1) := by
          have h3 : C0 ≤ C0 + 2 * β.kappa * Real.exp (n * β.kappa) * ((n : ℝ) + 1) ^ (n + 1) * Cn :=
            le_add_of_nonneg_right (mul_nonneg hK0 hCn')
          calc (C0 * (|l| + 1)) * 2 ^ n = 2 ^ n * C0 * (|l| + 1) := by ring
            _ ≤ _ := mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left h3 (by positivity)) hl.le
  · rw [not_le] at hξ
    have hξ0 : ξ ≠ 0 := by
      intro h
      rw [h, abs_zero] at hξ
      linarith
    have hξpos : 0 < |ξ| := by linarith
    rw [Iex_eq_integral_ampl β.k T l hx ξ]
    have h := norm_integral_ephase_le_of_bound n (ampl_contDiff β T l x n) hκ.le
      (PH.ampl_supp β T l x) (M := Cn * (|l| + 1)) (fun i hi u => hCn T hT l x i hi u) hT hξ0
    have h2 : (1 + |ξ|) ^ n ≤ (2 * |ξ|) ^ n := pow_le_pow_left₀ (by linarith) (by linarith) n
    calc ‖∫ u : ℝ, ampl β.k T l x u * ephase T ξ u‖ * (1 + |ξ|) ^ n
        ≤ (2 * β.kappa * Real.exp (n * β.kappa) * ((n : ℝ) + 1) ^ (n + 1) * (Cn * (|l| + 1))
            / |ξ| ^ n) * (2 * |ξ|) ^ n :=
          mul_le_mul h h2 hden.le (by positivity)
      _ = 2 ^ n * (2 * β.kappa * Real.exp (n * β.kappa) * ((n : ℝ) + 1) ^ (n + 1) * Cn)
            * (|l| + 1) := by
          rw [mul_pow]
          field_simp
      _ ≤ 2 ^ n * (C0 + 2 * β.kappa * Real.exp (n * β.kappa) * ((n : ℝ) + 1) ^ (n + 1) * Cn)
            * (|l| + 1) :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left hC0') (by positivity)) hl.le

theorem paperFT_decay (β : Bump) (n : ℕ) : ∃ C : ℝ, ∀ ξ : ℝ,
    ‖Zeta23.paperFT β.k (ξ : ℂ)‖ ≤ C / (1 + |ξ|) ^ n := by
  obtain ⟨C, -, hC⟩ := PH.paperFT_decay_of_smooth β.smooth (PH.bump_hasCompactSupport β) n
  exact ⟨C, hC⟩

theorem Iex_linear (β : Bump) : ∃ C : ℝ, ∀ T : ℝ, 1 ≤ T → ∀ l x ξ : ℝ, 0 < x →
    x * Real.exp (β.kappa / T) ≤ 1 →
    ‖Iex β.k T l x ξ - (l : ℂ) * Zeta23.paperFT β.k ((-ξ : ℝ) : ℂ)‖
      ≤ C * (|l| + 1) * (1 + |ξ|) / T := by
  have hκ := β.kappa_pos
  refine ⟨(β.kappa + β.kappa ^ 2) * Real.exp β.kappa * ∫ u, ‖β.k u‖,
    fun T hT l x ξ hx hx1 => ?_⟩
  have hT0 : 0 < T := by linarith
  rw [Iex_eq_integral_ampl β.k T l hx ξ]
  unfold Zeta23.paperFT
  rw [← integral_const_mul, ← integral_sub (PH.integrable_ampl_mul_ephase β T l x ξ)
    ((PH.bump_integrable_lin β ξ).const_mul _)]
  have hb : Integrable (fun u => (|l| + 1) * (1 + |ξ|) / T
      * ((β.kappa + β.kappa ^ 2) * Real.exp β.kappa) * ‖β.k u‖) :=
    (PH.bump_integrable_norm β).const_mul _
  refine (norm_integral_le_of_norm_le hb (Filter.Eventually.of_forall fun u => ?_)).trans
    (le_of_eq ?_)
  · by_cases hu : |u| ≤ β.kappa
    · have hw : wcut (Real.log x + u / T) = 1 := by
        apply wcut_of_nonpos
        have h1 : Real.log (x * Real.exp (β.kappa / T)) ≤ 0 :=
          Real.log_nonpos (by positivity) hx1
        rw [Real.log_mul hx.ne' (Real.exp_pos _).ne', Real.log_exp] at h1
        have h2 : u / T ≤ β.kappa / T :=
          div_le_div_of_nonneg_right ((le_abs_self u).trans hu) hT0.le
        linarith
      have heq : ampl β.k T l x u * ephase T ξ u
            - (l : ℂ) * (β.k u * cexp (I * ((-ξ : ℝ) : ℂ) * (u : ℂ)))
          = β.k u * ((((l + u / T) * Real.exp (u / (2 * T)) - l : ℝ) : ℂ) * ephase T ξ u
              + (l : ℂ) * (ephase T ξ u - cexp (I * ((-ξ : ℝ) : ℂ) * (u : ℂ)))) := by
        unfold ampl
        rw [hw]
        push_cast
        ring
      rw [heq, norm_mul, mul_comm]
      refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
      refine (norm_add_le _ _).trans ?_
      rw [norm_mul, norm_mul, norm_ephase, mul_one, Complex.norm_real, Complex.norm_real,
        Real.norm_eq_abs, Real.norm_eq_abs]
      have h1 := PH.abs_affine_exp_sub_le hT l hu
      have h2 := PH.norm_ephase_sub_le hT ξ hu
      have ha : 0 ≤ |l| := abs_nonneg l
      have hb' : 0 ≤ |ξ| := abs_nonneg ξ
      have hE : 0 < Real.exp β.kappa := Real.exp_pos _
      have h3 : |l| * ‖ephase T ξ u - cexp (I * ((-ξ : ℝ) : ℂ) * (u : ℂ))‖
          ≤ |l| * (|ξ| * (β.kappa ^ 2 * Real.exp β.kappa) / T) :=
        mul_le_mul_of_nonneg_left h2 ha
      have hpoly : (|l| + 1) * β.kappa + |l| * |ξ| * β.kappa ^ 2
          ≤ (|l| + 1) * (1 + |ξ|) * (β.kappa + β.kappa ^ 2) := by
        have : 0 ≤ (|l| + 1) * |ξ| * β.kappa + β.kappa ^ 2 * (|l| + 1 + |ξ|) := by positivity
        linarith
      have e1 : (|l| + 1) * (β.kappa * Real.exp β.kappa) / T
            + |l| * (|ξ| * (β.kappa ^ 2 * Real.exp β.kappa) / T)
          = ((|l| + 1) * β.kappa + |l| * |ξ| * β.kappa ^ 2) * (Real.exp β.kappa / T) := by ring
      have e2 : (|l| + 1) * (1 + |ξ|) / T * ((β.kappa + β.kappa ^ 2) * Real.exp β.kappa)
          = ((|l| + 1) * (1 + |ξ|) * (β.kappa + β.kappa ^ 2)) * (Real.exp β.kappa / T) := by ring
      calc |(l + u / T) * Real.exp (u / (2 * T)) - l|
            + |l| * ‖ephase T ξ u - cexp (I * ((-ξ : ℝ) : ℂ) * (u : ℂ))‖
          ≤ (|l| + 1) * (β.kappa * Real.exp β.kappa) / T
            + |l| * (|ξ| * (β.kappa ^ 2 * Real.exp β.kappa) / T) := add_le_add h1 h3
        _ = ((|l| + 1) * β.kappa + |l| * |ξ| * β.kappa ^ 2) * (Real.exp β.kappa / T) := e1
        _ ≤ ((|l| + 1) * (1 + |ξ|) * (β.kappa + β.kappa ^ 2)) * (Real.exp β.kappa / T) :=
            mul_le_mul_of_nonneg_right hpoly (by positivity)
        _ = _ := e2.symm
    · rw [not_le] at hu
      rw [ampl_eq_zero β T l x hu, PH.bump_eq_zero β hu, zero_mul, zero_mul, mul_zero, sub_zero,
        norm_zero, mul_zero]
  · rw [integral_const_mul]
    ring

theorem Iex_zero (β : Bump) (h0 : ∫ u, β.k u = 0) : ∃ C : ℝ, ∀ T : ℝ, 1 ≤ T → ∀ l x : ℝ, 0 < x →
    ‖Iex β.k T l x 0‖ ≤ C * (|l| + 1) / T := by
  obtain ⟨Lw, hLw0, hLw⟩ := wcut_lipschitz
  have hκ := β.kappa_pos
  refine ⟨(β.kappa * Real.exp β.kappa + Lw * β.kappa) * ∫ u, ‖β.k u‖, fun T hT l x hx => ?_⟩
  have hT0 : 0 < T := by linarith
  rw [Iex_eq_integral_ampl β.k T l hx 0]
  have hz : ∫ u, ((l * wcut (Real.log x) : ℝ) : ℂ) * β.k u = 0 := by
    rw [integral_const_mul, h0, mul_zero]
  have hrew : ∫ u, ampl β.k T l x u * ephase T 0 u
      = ∫ u, (ampl β.k T l x u - ((l * wcut (Real.log x) : ℝ) : ℂ) * β.k u) := by
    rw [integral_sub (PH.integrable_ampl β T l x) ((PH.bump_integrable β).const_mul _), hz,
      sub_zero]
    congr 1
    funext u
    rw [PH.ephase_zero, mul_one]
  rw [hrew]
  have hb : Integrable (fun u => (|l| + 1) / T * (β.kappa * Real.exp β.kappa + Lw * β.kappa)
      * ‖β.k u‖) := (PH.bump_integrable_norm β).const_mul _
  refine (norm_integral_le_of_norm_le hb (Filter.Eventually.of_forall fun u => ?_)).trans
    (le_of_eq ?_)
  · by_cases hu : |u| ≤ β.kappa
    · have heq : ampl β.k T l x u - ((l * wcut (Real.log x) : ℝ) : ℂ) * β.k u
          = ((((l + u / T) * Real.exp (u / (2 * T)) - l) * wcut (Real.log x + u / T)
              + l * (wcut (Real.log x + u / T) - wcut (Real.log x)) : ℝ) : ℂ) * β.k u := by
        unfold ampl
        push_cast
        ring
      rw [heq, norm_mul, Complex.norm_real, Real.norm_eq_abs]
      refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
      have h1 := PH.abs_affine_exp_sub_le hT l hu
      have h2 := hLw (Real.log x + u / T) (Real.log x)
      have h3 : |Real.log x + u / T - Real.log x| ≤ β.kappa / T := by
        rw [add_sub_cancel_left, abs_div, abs_of_pos hT0]
        exact div_le_div_of_nonneg_right hu hT0.le
      have h4 : |wcut (Real.log x + u / T) - wcut (Real.log x)| ≤ Lw * (β.kappa / T) :=
        h2.trans (mul_le_mul_of_nonneg_left h3 hLw0)
      have hw0 : 0 ≤ wcut (Real.log x + u / T) := wcut_nonneg _
      have hw1 : wcut (Real.log x + u / T) ≤ 1 := wcut_le_one _
      have hq : 0 ≤ Lw * β.kappa / T := by positivity
      have e : (|l| + 1) / T * (β.kappa * Real.exp β.kappa + Lw * β.kappa)
          = (|l| + 1) * (β.kappa * Real.exp β.kappa) / T * 1 + |l| * (Lw * (β.kappa / T))
            + Lw * β.kappa / T := by ring
      calc |((l + u / T) * Real.exp (u / (2 * T)) - l) * wcut (Real.log x + u / T)
              + l * (wcut (Real.log x + u / T) - wcut (Real.log x))|
          ≤ |(l + u / T) * Real.exp (u / (2 * T)) - l| * wcut (Real.log x + u / T)
              + |l| * |wcut (Real.log x + u / T) - wcut (Real.log x)| := by
            refine (abs_add_le _ _).trans ?_
            rw [abs_mul, abs_mul, abs_of_nonneg hw0]
        _ ≤ (|l| + 1) * (β.kappa * Real.exp β.kappa) / T * 1 + |l| * (Lw * (β.kappa / T)) :=
            add_le_add (mul_le_mul h1 hw1 hw0 (by positivity))
              (mul_le_mul_of_nonneg_left h4 (abs_nonneg l))
        _ ≤ (|l| + 1) / T * (β.kappa * Real.exp β.kappa + Lw * β.kappa) := by
            rw [e]
            linarith
    · rw [not_le] at hu
      rw [ampl_eq_zero β T l x hu, PH.bump_eq_zero β hu, mul_zero, sub_zero, norm_zero, mul_zero]
  · rw [integral_const_mul]
    ring

theorem Iex_eq_zero (β : Bump) {T x : ℝ} (hT : 0 < T) (hx : 2 * Real.exp (β.kappa / T) ≤ x)
    (l ξ : ℝ) : Iex β.k T l x ξ = 0 := by
  unfold Iex
  have hfun : (fun u : ℝ =>
      (((l + u / T) * Real.exp (u / (2 * T)) * vcut (x * Real.exp (u / T)) : ℝ) : ℂ) * β.k u
        * cexp (-(I * (ξ : ℂ) * ((T * (Real.exp (u / T) - 1) : ℝ) : ℂ)))) = fun _ => 0 := by
    funext u
    by_cases hu : |u| ≤ β.kappa
    · have hv : vcut (x * Real.exp (u / T)) = 0 := by
        apply vcut_of_two_le_abs
        have h1 : -(β.kappa / T) ≤ u / T := by
          rw [← neg_div]
          exact div_le_div_of_nonneg_right (abs_le.mp hu).1 hT.le
        have h2 : Real.exp (-(β.kappa / T)) ≤ Real.exp (u / T) := Real.exp_le_exp.mpr h1
        have h3 : Real.exp (β.kappa / T) * Real.exp (-(β.kappa / T)) = 1 := by
          rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
        have hx0 : 0 < x := lt_of_lt_of_le (by positivity) hx
        rw [abs_of_pos (mul_pos hx0 (Real.exp_pos _))]
        calc (2 : ℝ) = 2 * Real.exp (β.kappa / T) * Real.exp (-(β.kappa / T)) := by
              rw [mul_assoc, h3, mul_one]
          _ ≤ x * Real.exp (u / T) := mul_le_mul hx h2 (Real.exp_pos _).le hx0.le
      rw [hv, mul_zero, Complex.ofReal_zero, zero_mul, zero_mul]
    · rw [PH.bump_eq_zero β (not_le.mp hu), mul_zero, zero_mul]
  rw [hfun, integral_zero]

theorem Iex_sub_lin_far (β : Bump) (n : ℕ) : ∃ C : ℝ, ∀ T : ℝ, 1 ≤ T → ∀ l x ξ : ℝ, 0 < x →
    ‖Iex β.k T l x ξ - (l : ℂ) * Zeta23.paperFT β.k ((-ξ : ℝ) : ℂ)‖
      ≤ C * (|l| + 1) / (1 + |ξ|) ^ n := by
  obtain ⟨C1, hC1⟩ := Iex_decay β n
  obtain ⟨C2, hC2⟩ := paperFT_decay β n
  refine ⟨|C1| + |C2|, fun T hT l x ξ hx => ?_⟩
  have h1 := hC1 T hT l x ξ hx
  have h2 := hC2 (-ξ)
  rw [abs_neg] at h2
  have hden : 0 < (1 + |ξ|) ^ n := by positivity
  have ha : 0 ≤ |l| := abs_nonneg l
  calc ‖Iex β.k T l x ξ - (l : ℂ) * Zeta23.paperFT β.k ((-ξ : ℝ) : ℂ)‖
      ≤ ‖Iex β.k T l x ξ‖ + ‖(l : ℂ) * Zeta23.paperFT β.k ((-ξ : ℝ) : ℂ)‖ := norm_sub_le _ _
    _ ≤ C1 * (|l| + 1) / (1 + |ξ|) ^ n + |l| * (C2 / (1 + |ξ|) ^ n) := by
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
        exact add_le_add h1 (mul_le_mul_of_nonneg_left h2 ha)
    _ = (C1 * (|l| + 1) + |l| * C2) / (1 + |ξ|) ^ n := by ring
    _ ≤ (|C1| + |C2|) * (|l| + 1) / (1 + |ξ|) ^ n := by
        refine div_le_div_of_nonneg_right ?_ hden.le
        have e1 : C1 * (|l| + 1) ≤ |C1| * (|l| + 1) :=
          mul_le_mul_of_nonneg_right (le_abs_self C1) (by positivity)
        have e2 : |l| * C2 ≤ |C2| * (|l| + 1) := by
          have := mul_le_mul_of_nonneg_left (le_abs_self C2) ha
          nlinarith [abs_nonneg C2]
        linarith

theorem Iex_sub_lin_near (β : Bump) : ∃ C : ℝ, ∀ T : ℝ, 1 ≤ T → ∀ l x ξ : ℝ, 0 < x →
    x * Real.exp (β.kappa / T) ≤ 1 →
    ‖Iex β.k T l x ξ - (l : ℂ) * Zeta23.paperFT β.k ((-ξ : ℝ) : ℂ)‖
      ≤ C * (|l| + 1) * T ^ (-(1 / 2) : ℝ) * (1 + |ξ|) ^ (-(3 / 2) : ℝ) := by
  obtain ⟨C1, hC1⟩ := Iex_linear β
  obtain ⟨C2, hC2⟩ := Iex_sub_lin_far β 4
  refine ⟨Real.sqrt (|C1| * |C2|), fun T hT l x ξ hx hx1 => ?_⟩
  have hT0 : 0 < T := by linarith
  have hl : 0 < |l| + 1 := by positivity
  have hξ : 0 < 1 + |ξ| := by positivity
  have h1 : ‖Iex β.k T l x ξ - (l : ℂ) * Zeta23.paperFT β.k ((-ξ : ℝ) : ℂ)‖
      ≤ |C1| * (|l| + 1) * (1 + |ξ|) / T :=
    (hC1 T hT l x ξ hx hx1).trans (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_abs_self C1) hl.le) hξ.le)
      hT0.le)
  have h2 : ‖Iex β.k T l x ξ - (l : ℂ) * Zeta23.paperFT β.k ((-ξ : ℝ) : ℂ)‖
      ≤ |C2| * (|l| + 1) / (1 + |ξ|) ^ 4 :=
    (hC2 T hT l x ξ hx).trans (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_abs_self C2) hl.le) (by positivity))
  have hR0 : 0 ≤ Real.sqrt (|C1| * |C2|) * (|l| + 1) * T ^ (-(1 / 2) : ℝ)
      * (1 + |ξ|) ^ (-(3 / 2) : ℝ) := by positivity
  refine le_of_pow_le_pow_left₀ (two_ne_zero) hR0 ?_
  have hT2 : (T ^ (-(1 / 2) : ℝ)) ^ 2 = T⁻¹ := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hT0.le]
    norm_num
    exact Real.rpow_neg_one T
  have hξ2 : ((1 + |ξ|) ^ (-(3 / 2) : ℝ)) ^ 2 = ((1 + |ξ|) ^ 3)⁻¹ := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hξ.le, ← Real.rpow_natCast, ← Real.rpow_neg hξ.le]
    norm_num
  calc ‖Iex β.k T l x ξ - (l : ℂ) * Zeta23.paperFT β.k ((-ξ : ℝ) : ℂ)‖ ^ 2
      = ‖Iex β.k T l x ξ - (l : ℂ) * Zeta23.paperFT β.k ((-ξ : ℝ) : ℂ)‖
          * ‖Iex β.k T l x ξ - (l : ℂ) * Zeta23.paperFT β.k ((-ξ : ℝ) : ℂ)‖ := sq _
    _ ≤ (|C1| * (|l| + 1) * (1 + |ξ|) / T) * (|C2| * (|l| + 1) / (1 + |ξ|) ^ 4) :=
        mul_le_mul h1 h2 (norm_nonneg _) (by positivity)
    _ = (|C1| * |C2|) * (|l| + 1) ^ 2 * T⁻¹ * ((1 + |ξ|) ^ 3)⁻¹ := by
        field_simp
    _ = (Real.sqrt (|C1| * |C2|) * (|l| + 1) * T ^ (-(1 / 2) : ℝ)
          * (1 + |ξ|) ^ (-(3 / 2) : ℝ)) ^ 2 := by
        rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt (by positivity), hT2, hξ2]

end BHB.Red

end
end Src_BHB_Red_Phase

section Src_BHB_Red_Poisson

open MeasureTheory Complex
open scoped BigOperators ArithmeticFunction Real FourierTransform

noncomputable section

namespace BHB.Red

def fpk (β : Bump) (T X c : ℝ) (μ : ℝ) : ℂ :=
  if 0 < μ then ((Real.log μ * vcut (μ / X) / Real.sqrt μ : ℝ) : ℂ) * β.k (T * Real.log (μ / c))
  else 0

theorem PO.bump_log_eq_zero (β : Bump) {T : ℝ} (hT : 0 < T) {x : ℝ} (hx : 0 < x)
    (h : x < Real.exp (-(β.kappa / T)) ∨ Real.exp (β.kappa / T) < x) :
    β.k (T * Real.log x) = 0 := by
  by_contra hne
  have h1 := β.supp _ hne
  rw [abs_mul, abs_of_pos hT] at h1
  have h2 : |Real.log x| ≤ β.kappa / T := by
    rw [le_div_iff₀ hT]; linarith
  rw [abs_le] at h2
  rcases h with h | h
  · have h4 := Real.log_lt_log hx h
    rw [Real.log_exp] at h4
    linarith [h2.1]
  · have h4 := Real.log_lt_log (Real.exp_pos _) h
    rw [Real.log_exp] at h4
    linarith [h2.2]

theorem PO.image_exp_scale {T c : ℝ} (hT : 0 < T) (hc : 0 < c) :
    (fun u : ℝ => c * Real.exp (u / T)) '' Set.univ = Set.Ioi 0 := by
  ext y
  simp only [Set.image_univ, Set.mem_range, Set.mem_Ioi]
  constructor
  · rintro ⟨u, rfl⟩
    exact mul_pos hc (Real.exp_pos _)
  · intro hy
    refine ⟨T * Real.log (y / c), ?_⟩
    rw [mul_div_cancel_left₀ _ hT.ne', Real.exp_log (div_pos hy hc)]
    field_simp

theorem PO.summable_int_one_add_sq {a : ℝ} (ha : 0 < a) :
    Summable (fun j : ℤ => 1 / (1 + |(j : ℝ)| * a) ^ 2) := by
  have h1 : Summable (fun j : ℤ => 1 / a ^ 2 * (1 / (j : ℝ) ^ 2) + if j = 0 then (1 : ℝ) else 0) :=
    ((Real.summable_one_div_int_pow (p := 2)).mpr one_lt_two).mul_left _ |>.add
      (hasSum_ite_eq (0 : ℤ) (1 : ℝ)).summable
  refine Summable.of_nonneg_of_le (fun j => by positivity) (fun j => ?_) h1
  by_cases hj : j = 0
  · subst hj
    simp
  · rw [if_neg hj, add_zero, one_div_mul_one_div]
    have hj' : 0 < |(j : ℝ)| := abs_pos.mpr (Int.cast_ne_zero.mpr hj)
    have h2 : a ^ 2 * (j : ℝ) ^ 2 = (|(j : ℝ)| * a) ^ 2 := by
      rw [mul_pow, sq_abs]; ring
    rw [h2]
    apply one_div_le_one_div_of_le (by positivity)
    apply pow_le_pow_left₀ (by positivity)
    linarith

theorem PO.sum_tsum_poisson_split {M : Finset ℕ} (d lam : ℕ → ℂ) (G : ℕ → ℕ → ℂ) (I : ℕ → ℤ → ℂ)
    (hG : ∀ m ∈ M, Summable (fun n => lam n * G m n))
    (hI : ∀ n, lam n ≠ 0 → Summable (I n) ∧ ∑ m ∈ M, d m * G m n = ∑' j, I n j)
    (hfin : ∃ N : ℕ, ∀ n, N < n → ∀ j, I n j = 0) :
    ∑ m ∈ M, d m * ∑' n, lam n * G m n
      = ∑' n, lam n * I n 0 + ∑' n, lam n * ∑' j : ℤ, if j = 0 then 0 else I n j := by
  obtain ⟨N, hN⟩ := hfin
  have hs0 : Summable (fun n => lam n * I n 0) := by
    apply summable_of_ne_finset_zero (s := Finset.range (N + 1))
    intro n hn
    rw [Finset.mem_range, not_lt] at hn
    rw [hN n (by omega) 0, mul_zero]
  have hs1 : Summable (fun n => lam n * ∑' j : ℤ, if j = 0 then 0 else I n j) := by
    apply summable_of_ne_finset_zero (s := Finset.range (N + 1))
    intro n hn
    rw [Finset.mem_range, not_lt] at hn
    have h0 : ∀ j : ℤ, (if j = 0 then (0 : ℂ) else I n j) = 0 := fun j => by
      rw [hN n (by omega) j, ite_self]
    simp only [h0, tsum_zero, mul_zero]
  rw [← hs0.tsum_add hs1]
  calc ∑ m ∈ M, d m * ∑' n, lam n * G m n
      = ∑ m ∈ M, ∑' n, d m * (lam n * G m n) :=
        Finset.sum_congr rfl (fun m _ => tsum_mul_left.symm)
    _ = ∑' n, ∑ m ∈ M, d m * (lam n * G m n) :=
        (Summable.tsum_finsetSum (fun m hm => (hG m hm).mul_left _)).symm
    _ = ∑' n, (lam n * I n 0 + lam n * ∑' j : ℤ, if j = 0 then 0 else I n j) := by
        refine tsum_congr (fun n => ?_)
        by_cases hl : lam n = 0
        · simp [hl]
        · obtain ⟨hsum, heq⟩ := hI n hl
          rw [← mul_add, ← hsum.tsum_eq_add_tsum_ite 0, ← heq, Finset.mul_sum]
          refine Finset.sum_congr rfl (fun m _ => ?_)
          ring

theorem PO.Aof_pos {k₁ k₂ m₁ n : ℕ} (hk₁ : 1 ≤ k₁) (hk₂ : 1 ≤ k₂) (hm₁ : 1 ≤ m₁) (hn : 1 ≤ n) :
    0 < Aof k₁ k₂ m₁ n := by
  have h1 : (0 : ℝ) < k₁ := by exact_mod_cast hk₁
  have h2 : (0 : ℝ) < k₂ := by exact_mod_cast hk₂
  have h3 : (0 : ℝ) < m₁ := by exact_mod_cast hm₁
  have h4 : (0 : ℝ) < n := by exact_mod_cast hn
  unfold Aof
  positivity

theorem fpk_eq_zero (β : Bump) {T X c : ℝ} (hT : 0 < T) (hc : 0 < c) {μ : ℝ}
    (hμ : μ < c * Real.exp (-(β.kappa / T)) ∨ c * Real.exp (β.kappa / T) < μ) :
    fpk β T X c μ = 0 := by
  unfold fpk
  split_ifs with h0
  · have hk : β.k (T * Real.log (μ / c)) = 0 := by
      refine PO.bump_log_eq_zero β hT (div_pos h0 hc) ?_
      rcases hμ with hμ | hμ
      · left
        rw [div_lt_iff₀ hc]; linarith
      · right
        rw [lt_div_iff₀ hc]; linarith
    rw [hk, mul_zero]
  · rfl

theorem fpk_contDiff (β : Bump) {T X c : ℝ} (hT : 0 < T) (hc : 0 < c) (n : ℕ) :
    ContDiff ℝ n (fpk β T X c) := by
  rw [contDiff_iff_contDiffAt]
  intro x
  by_cases hx : 0 < x
  · have h1 : fpk β T X c =ᶠ[nhds x] fun μ =>
        ((Real.log μ * vcut (μ / X) / Real.sqrt μ : ℝ) : ℂ) * β.k (T * Real.log (μ / c)) := by
      filter_upwards [Ioi_mem_nhds hx] with μ hμ
      exact if_pos hμ
    refine ContDiffAt.congr_of_eventuallyEq ?_ h1
    have hlog : ContDiffAt ℝ n Real.log x := Real.contDiffAt_log.mpr hx.ne'
    have hv : ContDiffAt ℝ n (fun μ : ℝ => vcut (μ / X)) x :=
      ((contDiff_vcut n).comp (contDiff_id.div_const X)).contDiffAt
    have hsq : ContDiffAt ℝ n Real.sqrt x := Real.contDiffAt_sqrt hx.ne'
    have hreal : ContDiffAt ℝ n (fun μ : ℝ => Real.log μ * vcut (μ / X) / Real.sqrt μ) x :=
      (hlog.mul hv).div hsq (Real.sqrt_pos.mpr hx).ne'
    have hlog2 : ContDiffAt ℝ n (fun μ : ℝ => T * Real.log (μ / c)) x := by
      have h2 : ContDiffAt ℝ n (fun μ : ℝ => μ / c) x := (contDiff_id.div_const c).contDiffAt
      have h3 : ContDiffAt ℝ n (fun μ : ℝ => Real.log (μ / c)) x :=
        ContDiffAt.comp x (g := Real.log) (Real.contDiffAt_log.mpr (div_pos hx hc).ne') h2
      exact contDiffAt_const.mul h3
    have hk : ContDiffAt ℝ n (fun μ : ℝ => β.k (T * Real.log (μ / c))) x :=
      (β.smooth n).contDiffAt.comp x hlog2
    exact (Complex.ofRealCLM.contDiff.contDiffAt.comp x hreal).mul hk
  · have hx' : x < c * Real.exp (-(β.kappa / T)) :=
      lt_of_le_of_lt (not_lt.mp hx) (mul_pos hc (Real.exp_pos _))
    have h1 : fpk β T X c =ᶠ[nhds x] fun _ => (0 : ℂ) := by
      filter_upwards [Iio_mem_nhds hx'] with μ hμ
      exact fpk_eq_zero β hT hc (Or.inl hμ)
    exact contDiffAt_const.congr_of_eventuallyEq h1

theorem fpk_hasCompactSupport (β : Bump) {T X c : ℝ} (hT : 0 < T) (hc : 0 < c) :
    HasCompactSupport (fpk β T X c) := by
  refine HasCompactSupport.intro (K := Set.Icc (c * Real.exp (-(β.kappa / T)))
    (c * Real.exp (β.kappa / T))) isCompact_Icc ?_
  intro μ hμ
  rw [Set.mem_Icc, not_and_or, not_le, not_le] at hμ
  exact fpk_eq_zero β hT hc hμ

set_option linter.unusedVariables false in

theorem tsum_fpk (β : Bump) {T X c : ℝ} (hT : 0 < T) (hX : 0 < X) (hc : 0 < c) :
    ∑' m : ℤ, fpk β T X c m
      = ∑ m ∈ Mrange X, ((dco X m / Real.sqrt m : ℝ) : ℂ) * β.k (T * Real.log ((m : ℝ) / c)) := by
  have hnat : ∀ m : ℕ, fpk β T X c ((m : ℤ) : ℝ)
      = ((dco X m / Real.sqrt m : ℝ) : ℂ) * β.k (T * Real.log ((m : ℝ) / c)) := by
    intro m
    rw [Int.cast_natCast]
    unfold fpk dco
    split_ifs with h0
    · rfl
    · have : (m : ℝ) = 0 := le_antisymm (not_lt.mp h0) (Nat.cast_nonneg m)
      rw [this]; simp
  rw [tsum_eq_sum (s := (Mrange X).map Nat.castEmbedding)]
  · rw [Finset.sum_map]
    exact Finset.sum_congr rfl fun m _ => hnat m
  · intro b hb
    by_cases hb0 : 0 ≤ b
    · obtain ⟨m, rfl⟩ := Int.eq_ofNat_of_zero_le hb0
      have hm : m ∉ Mrange X := by
        intro hm
        exact hb (Finset.mem_map.mpr ⟨m, hm, rfl⟩)
      rw [hnat, dco_eq_zero_of_notMem hX hm]
      simp
    · unfold fpk
      rw [if_neg]
      intro h
      have : (0 : ℝ) < ((b : ℤ) : ℝ) := h
      rw [Int.cast_pos] at this
      omega

theorem fourier_fpk (β : Bump) {T X c : ℝ} (hT : 0 < T) (hc : 0 < c) (j : ℤ) :
    𝓕 (fpk β T X c) (j : ℝ)
      = ((Real.sqrt c / T : ℝ) : ℂ) * (e (-((j : ℝ) * c))
          * Iex β.k T (Real.log c) (c / X) (2 * π * j * c / T)) := by
  rw [Real.fourier_real_eq_integral_exp_smul]

  have h1 : ∫ v : ℝ, cexp (((-2 * π * v * (j : ℝ) : ℝ) : ℂ) * I) • fpk β T X c v
      = ∫ v in Set.Ioi (0 : ℝ), cexp (((-2 * π * v * (j : ℝ) : ℝ) : ℂ) * I) • fpk β T X c v := by
    symm
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro v hv
    have : fpk β T X c v = 0 := by
      unfold fpk
      exact if_neg hv
    rw [this, smul_zero]
  rw [h1, ← PO.image_exp_scale hT hc,
    integral_image_eq_integral_abs_deriv_smul MeasurableSet.univ
      (f' := fun u : ℝ => c / T * Real.exp (u / T))]
  rotate_left
  · intro u _
    have h := ((Real.hasDerivAt_exp (u / T)).comp u ((hasDerivAt_id u).div_const T)).const_mul c
    refine (h.congr_deriv ?_).hasDerivWithinAt
    ring
  · intro u _ u' _ huu
    have huu' : c * Real.exp (u / T) = c * Real.exp (u' / T) := huu
    have h2 : Real.exp (u / T) = Real.exp (u' / T) := mul_left_cancel₀ hc.ne' huu'
    have h3 := Real.exp_injective h2
    field_simp at h3
    exact h3
  rw [Measure.restrict_univ]
  unfold Iex
  rw [← integral_const_mul, ← integral_const_mul]
  congr 1
  funext u

  have hE : 0 < Real.exp (u / T) := Real.exp_pos _
  have hE2 : Real.exp (u / T) = Real.exp (u / (2 * T)) * Real.exp (u / (2 * T)) := by
    rw [← Real.exp_add]; congr 1; field_simp; ring
  have hsq : Real.sqrt (c * Real.exp (u / T)) = Real.sqrt c * Real.exp (u / (2 * T)) := by
    rw [Real.sqrt_mul hc.le, hE2, Real.sqrt_mul_self (Real.exp_pos _).le]
  have hlog : Real.log (c * Real.exp (u / T)) = Real.log c + u / T := by
    rw [Real.log_mul hc.ne' hE.ne', Real.log_exp]
  have harg : T * Real.log (c * Real.exp (u / T) / c) = u := by
    rw [mul_div_cancel_left₀ _ hc.ne', Real.log_exp]; field_simp
  have hv : c * Real.exp (u / T) / X = c / X * Real.exp (u / T) := by ring
  have hfpk : fpk β T X c (c * Real.exp (u / T))
      = (((Real.log c + u / T) * vcut (c / X * Real.exp (u / T))
          / (Real.sqrt c * Real.exp (u / (2 * T))) : ℝ) : ℂ) * β.k u := by
    unfold fpk
    rw [if_pos (mul_pos hc hE), hsq, hlog, harg, hv]
  have hR : c / T * Real.exp (u / T) * ((Real.log c + u / T) * vcut (c / X * Real.exp (u / T))
          / (Real.sqrt c * Real.exp (u / (2 * T))))
      = Real.sqrt c / T * ((Real.log c + u / T) * Real.exp (u / (2 * T))
          * vcut (c / X * Real.exp (u / T))) := by
    have hsc : 0 < Real.sqrt c := Real.sqrt_pos.mpr hc
    have hcc : c = Real.sqrt c * Real.sqrt c := (Real.mul_self_sqrt hc.le).symm
    have hE2' : 0 < Real.exp (u / (2 * T)) := Real.exp_pos _
    rw [hE2]
    generalize Real.exp (u / (2 * T)) = E2 at hE2' ⊢
    generalize vcut (c / X * (E2 * E2)) = V
    field_simp
    nth_rewrite 1 [hcc]
    ring
  have hexp : cexp (((-2 * π * (c * Real.exp (u / T)) * (j : ℝ) : ℝ) : ℂ) * I)
      = e (-((j : ℝ) * c)) * cexp (-(I * ((2 * π * j * c / T : ℝ) : ℂ)
          * ((T * (Real.exp (u / T) - 1) : ℝ) : ℂ))) := by
    unfold e
    rw [← Complex.exp_add]
    congr 1
    have hTc : (T : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hT.ne'
    generalize Real.exp (u / T) = E
    push_cast
    field_simp
    ring
  rw [abs_of_pos (mul_pos (div_pos hc hT) hE), Complex.real_smul, hfpk, smul_eq_mul, hexp]
  have key : ∀ (a r1 b r2 : ℝ) (z1 z2 k : ℂ), a * r1 = b * r2 →
      (a : ℂ) * (z1 * z2 * ((r1 : ℂ) * k)) = (b : ℂ) * (z1 * ((r2 : ℂ) * k * z2)) := by
    intro a r1 b r2 z1 z2 k h
    have h' : (a : ℂ) * r1 = b * r2 := by exact_mod_cast h
    calc (a : ℂ) * (z1 * z2 * ((r1 : ℂ) * k)) = ((a : ℂ) * r1) * (z1 * z2 * k) := by ring
      _ = ((b : ℂ) * r2) * (z1 * z2 * k) := by rw [h']
      _ = _ := by ring
  exact key _ _ _ _ _ _ _ hR

theorem summable_Iex_series (β : Bump) {T X c : ℝ} (hT : 1 ≤ T) (hX : 0 < X) (hc : 0 < c) :
    Summable (fun j : ℤ => e (-((j : ℝ) * c))
      * Iex β.k T (Real.log c) (c / X) (2 * π * j * c / T)) := by
  obtain ⟨C, hC⟩ := Iex_decay β 2
  have hT0 : 0 < T := lt_of_lt_of_le one_pos hT
  have ha0 : 0 < 2 * π * c / T := by positivity
  have hg : Summable (fun j : ℤ => C * (|Real.log c| + 1)
      * (1 / (1 + |(j : ℝ)| * (2 * π * c / T)) ^ 2)) :=
    (PO.summable_int_one_add_sq ha0).mul_left _
  refine Summable.of_norm_bounded hg (fun j => ?_)
  rw [norm_mul, norm_e, one_mul]
  have h := hC T hT (Real.log c) (c / X) (2 * π * j * c / T) (div_pos hc hX)
  have habs : |2 * π * (j : ℝ) * c / T| = |(j : ℝ)| * (2 * π * c / T) := by
    rw [show 2 * π * (j : ℝ) * c / T = (j : ℝ) * (2 * π * c / T) by ring, abs_mul, abs_of_pos ha0]
  rw [habs] at h
  rw [mul_one_div]
  exact h

theorem poisson_packet (β : Bump) {T X c : ℝ} (hT : 1 ≤ T) (hX : 0 < X) (hc : 0 < c) :
    ∑ m ∈ Mrange X, ((dco X m / Real.sqrt m : ℝ) : ℂ) * β.k (T * Real.log ((m : ℝ) / c))
      = ((Real.sqrt c / T : ℝ) : ℂ) * ∑' j : ℤ, e (-((j : ℝ) * c))
          * Iex β.k T (Real.log c) (c / X) (2 * π * j * c / T) := by
  have hT0 : 0 < T := lt_of_lt_of_le one_pos hT
  rw [← tsum_fpk β hT0 hX hc]
  have hsm : ContDiff ℝ (↑(⊤ : ℕ∞)) (fpk β T X c) :=
    contDiff_infty.mpr (fun n => fpk_contDiff β hT0 hc n)

  have hP := SchwartzMap.tsum_eq_tsum_fourier
    ((fpk_hasCompactSupport β hT0 hc (X := X)).toSchwartzMap hsm) 0
  simp only [zero_add, QuotientAddGroup.mk_zero, fourier_eval_zero, mul_one,
    SchwartzMap.fourier_coe, HasCompactSupport.toSchwartzMap_toFun] at hP
  rw [← tsum_mul_left]
  refine Eq.trans ?_ (tsum_congr (fun j => fourier_fpk β hT0 hc j))
  exact hP

theorem S1main_inner (w : Weight) {T : ℝ} (hT : 1 ≤ T) {k n : ℕ} (hk : 1 ≤ k) (hn : 1 ≤ n) :
    Summable (fun j : ℤ => Iterm1 w T k n j) ∧
    ∑ m ∈ Mrange (Xtr T), (dco (Xtr T) m : ℂ)
        * (((1 / Real.sqrt ((m : ℝ) * k * n) : ℝ) : ℂ)
            * ((T : ℂ) * w.k (T * Real.log ((m : ℝ) * k / n))))
      = ∑' j : ℤ, Iterm1 w T k n j := by
  have hT0 : 0 < T := lt_of_lt_of_le one_pos hT
  have hX : 0 < Xtr T := Xtr_pos hT0
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hc : 0 < (n : ℝ) / k := div_pos hn0 hk0
  have hterm : ∀ j : ℤ, Iterm1 w T k n j = ((1 / (k : ℝ) : ℝ) : ℂ)
      * (e (-((j : ℝ) * ((n : ℝ) / k)))
        * Iex w.k T (Real.log ((n : ℝ) / k)) ((n : ℝ) / k / Xtr T)
            (2 * π * j * ((n : ℝ) / k) / T)) := by
    intro j
    unfold Iterm1
    rw [mul_assoc]
    have h1 : -((j : ℝ) * n / k) = -((j : ℝ) * ((n : ℝ) / k)) := by ring
    have h2 : (n : ℝ) / (k * Xtr T) = (n : ℝ) / k / Xtr T := by rw [div_div]
    have h3 : 2 * π * j * n / (k * T) = 2 * π * j * ((n : ℝ) / k) / T := by
      field_simp
    rw [h1, h2, h3]
  have hsum : Summable (fun j : ℤ => e (-((j : ℝ) * ((n : ℝ) / k)))
        * Iex w.k T (Real.log ((n : ℝ) / k)) ((n : ℝ) / k / Xtr T)
            (2 * π * j * ((n : ℝ) / k) / T)) :=
    summable_Iex_series (Bump.ofWeight w) hT hX hc
  have hP : ∑ m ∈ Mrange (Xtr T), ((dco (Xtr T) m / Real.sqrt m : ℝ) : ℂ)
        * w.k (T * Real.log ((m : ℝ) / ((n : ℝ) / k)))
      = ((Real.sqrt ((n : ℝ) / k) / T : ℝ) : ℂ) * ∑' j : ℤ, e (-((j : ℝ) * ((n : ℝ) / k)))
          * Iex w.k T (Real.log ((n : ℝ) / k)) ((n : ℝ) / k / Xtr T)
              (2 * π * j * ((n : ℝ) / k) / T) :=
    poisson_packet (Bump.ofWeight w) hT hX hc
  have hconst : T / Real.sqrt ((k : ℝ) * n) * (Real.sqrt ((n : ℝ) / k) / T) = 1 / k := by
    have h1 : (k : ℝ) * n = (k : ℝ) ^ 2 * ((n : ℝ) / k) := by field_simp
    have h2 : Real.sqrt ((k : ℝ) * n) = k * Real.sqrt ((n : ℝ) / k) := by
      rw [h1, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hk0.le]
    have h3 : 0 < Real.sqrt ((n : ℝ) / k) := Real.sqrt_pos.mpr hc
    rw [h2]
    field_simp
  refine ⟨(hsum.mul_left _).congr (fun j => (hterm j).symm), ?_⟩
  calc ∑ m ∈ Mrange (Xtr T), (dco (Xtr T) m : ℂ)
        * (((1 / Real.sqrt ((m : ℝ) * k * n) : ℝ) : ℂ)
            * ((T : ℂ) * w.k (T * Real.log ((m : ℝ) * k / n))))
      = ((T / Real.sqrt ((k : ℝ) * n) : ℝ) : ℂ)
          * ∑ m ∈ Mrange (Xtr T), ((dco (Xtr T) m / Real.sqrt m : ℝ) : ℂ)
            * w.k (T * Real.log ((m : ℝ) / ((n : ℝ) / k))) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl (fun m _ => ?_)
        have h1 : (m : ℝ) * k / n = (m : ℝ) / ((n : ℝ) / k) := by rw [div_div_eq_mul_div]
        have h2 : Real.sqrt ((m : ℝ) * k * n) = Real.sqrt m * Real.sqrt ((k : ℝ) * n) := by
          rw [mul_assoc, Real.sqrt_mul (Nat.cast_nonneg m)]
        rw [h1, h2]
        push_cast
        ring
    _ = ((1 / (k : ℝ) : ℝ) : ℂ) * ∑' j : ℤ, e (-((j : ℝ) * ((n : ℝ) / k)))
          * Iex w.k T (Real.log ((n : ℝ) / k)) ((n : ℝ) / k / Xtr T)
              (2 * π * j * ((n : ℝ) / k) / T) := by
        rw [hP, ← mul_assoc, ← Complex.ofReal_mul, hconst]
    _ = ∑' j : ℤ, Iterm1 w T k n j := by
        rw [← tsum_mul_left]
        exact (tsum_congr hterm).symm

theorem S1main_eq (w : Weight) (θ : ℝ) : ∃ T₀ : ℝ, ∀ T : ℝ, T₀ ≤ T →
    S1main w θ T = J01 w θ T + Jne1 w θ T := by
  refine ⟨1, fun T hT => ?_⟩
  have hT0 : 0 < T := lt_of_lt_of_le one_pos hT
  have hX : 0 < Xtr T := Xtr_pos hT0
  unfold S1main J01 Jne1
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun k hk => ?_)
  have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk1
  have hcore := PO.sum_tsum_poisson_split (M := Mrange (Xtr T)) (fun m => (dco (Xtr T) m : ℂ))
      (fun n => (Λ n : ℂ))
      (fun m n => ((1 / Real.sqrt ((m : ℝ) * k * n) : ℝ) : ℂ)
        * ((T : ℂ) * w.k (T * Real.log ((m : ℝ) * k / n))))
      (fun n j => Iterm1 w T k n j) ?_ ?_ ?_
  · rw [← mul_add, ← hcore, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun m _ => ?_)
    have h1 : ∑' n : ℕ, ((Λ n / Real.sqrt ((m : ℝ) * k * n) : ℝ) : ℂ)
          * ((T : ℂ) * w.k (T * Real.log ((m : ℝ) * k / n)))
        = ∑' n : ℕ, (Λ n : ℂ) * (((1 / Real.sqrt ((m : ℝ) * k * n) : ℝ) : ℂ)
          * ((T : ℂ) * w.k (T * Real.log ((m : ℝ) * k / n)))) :=
      tsum_congr (fun n => by push_cast; ring)
    rw [h1]
    unfold cco
    rw [Complex.ofReal_mul, mul_assoc]
  ·
    intro m hm
    have hm1 : 1 ≤ m := (Finset.mem_Icc.mp hm).1
    have hm0 : (0 : ℝ) < m := by exact_mod_cast hm1
    apply summable_of_ne_finset_zero
      (s := Finset.range (⌊(m : ℝ) * k * Real.exp (w.kappa / T)⌋₊ + 1))
    intro n hn
    rw [Finset.mem_range, not_lt] at hn
    have hn' : (m : ℝ) * k * Real.exp (w.kappa / T) < n :=
      lt_of_lt_of_le (Nat.lt_floor_add_one _) (by exact_mod_cast hn)
    have hn0 : (0 : ℝ) < n := lt_trans (by positivity) hn'
    have hz : w.k (T * Real.log ((m : ℝ) * k / n)) = 0 := by
      refine PO.bump_log_eq_zero (Bump.ofWeight w) hT0 (by positivity) (Or.inl ?_)
      rw [div_lt_iff₀ hn0, Real.exp_neg, lt_inv_mul_iff₀ (Real.exp_pos _), mul_comm]
      exact hn'
    simp only [hz, mul_zero]
  · intro n hn
    have hn1 : 1 ≤ n := by
      rcases Nat.eq_zero_or_pos n with h | h
      · subst h
        simp at hn
      · exact h
    exact S1main_inner w hT hk1 hn1
  ·
    refine ⟨⌊2 * Real.exp (w.kappa / T) * (k * Xtr T)⌋₊, fun n hn j => ?_⟩
    have hn' : 2 * Real.exp (w.kappa / T) * (k * Xtr T) < n :=
      lt_of_lt_of_le (Nat.lt_floor_add_one _) (by exact_mod_cast hn)
    have h0 : Iex w.k T (Real.log ((n : ℝ) / k)) ((n : ℝ) / (k * Xtr T))
        (2 * π * j * n / (k * T)) = 0 := by
      refine Iex_eq_zero (Bump.ofWeight w) hT0 ?_ _ _
      rw [le_div_iff₀ (by positivity)]
      exact hn'.le
    unfold Iterm1
    rw [h0, mul_zero]

theorem S2main_inner (w : Weight) {T : ℝ} (hT : 1 ≤ T) {k₁ k₂ m₁ n : ℕ} (hk₁ : 1 ≤ k₁)
    (hk₂ : 1 ≤ k₂) (hm₁ : 1 ≤ m₁) (hn : 1 ≤ n) :
    Summable (fun j : ℤ => Iterm2 w T k₁ k₂ m₁ n j) ∧
    ∑ m₂ ∈ Mrange (Xtr T), (dco (Xtr T) m₂ : ℂ)
        * (((1 / Real.sqrt ((m₁ : ℝ) * k₁ * m₂ * k₂ * n) : ℝ) : ℂ)
            * ((T : ℂ) * w.k (T * Real.log ((n : ℝ) * m₁ * k₁ / (m₂ * k₂)))))
      = ∑' j : ℤ, Iterm2 w T k₁ k₂ m₁ n j := by
  have hT0 : 0 < T := lt_of_lt_of_le one_pos hT
  have hX : 0 < Xtr T := Xtr_pos hT0
  have hk₂0 : (0 : ℝ) < k₂ := by exact_mod_cast hk₂
  have hA : 0 < Aof k₁ k₂ m₁ n := PO.Aof_pos hk₁ hk₂ hm₁ hn
  have hAdef : Aof k₁ k₂ m₁ n = (n : ℝ) * m₁ * k₁ / k₂ := rfl
  have hterm : ∀ j : ℤ, Iterm2 w T k₁ k₂ m₁ n j = ((1 / (k₂ : ℝ) : ℝ) : ℂ)
      * (e (-((j : ℝ) * Aof k₁ k₂ m₁ n))
        * Iex (fun u => w.k (-u)) T (Real.log (Aof k₁ k₂ m₁ n)) (Aof k₁ k₂ m₁ n / Xtr T)
            (2 * π * j * Aof k₁ k₂ m₁ n / T)) := by
    intro j
    unfold Iterm2
    rw [mul_assoc]
  have hsum : Summable (fun j : ℤ => e (-((j : ℝ) * Aof k₁ k₂ m₁ n))
        * Iex (fun u => w.k (-u)) T (Real.log (Aof k₁ k₂ m₁ n)) (Aof k₁ k₂ m₁ n / Xtr T)
            (2 * π * j * Aof k₁ k₂ m₁ n / T)) :=
    summable_Iex_series (Bump.ofWeightNeg w) hT hX hA
  have hP : ∑ m ∈ Mrange (Xtr T), ((dco (Xtr T) m / Real.sqrt m : ℝ) : ℂ)
        * w.k (-(T * Real.log ((m : ℝ) / Aof k₁ k₂ m₁ n)))
      = ((Real.sqrt (Aof k₁ k₂ m₁ n) / T : ℝ) : ℂ) * ∑' j : ℤ, e (-((j : ℝ) * Aof k₁ k₂ m₁ n))
        * Iex (fun u => w.k (-u)) T (Real.log (Aof k₁ k₂ m₁ n)) (Aof k₁ k₂ m₁ n / Xtr T)
            (2 * π * j * Aof k₁ k₂ m₁ n / T) :=
    poisson_packet (Bump.ofWeightNeg w) hT hX hA
  have hconst : T / Real.sqrt ((m₁ : ℝ) * k₁ * k₂ * n) * (Real.sqrt (Aof k₁ k₂ m₁ n) / T)
      = 1 / k₂ := by
    have h1 : (m₁ : ℝ) * k₁ * k₂ * n = (k₂ : ℝ) ^ 2 * Aof k₁ k₂ m₁ n := by
      rw [hAdef]; field_simp
    have h2 : Real.sqrt ((m₁ : ℝ) * k₁ * k₂ * n) = k₂ * Real.sqrt (Aof k₁ k₂ m₁ n) := by
      rw [h1, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hk₂0.le]
    have h3 : 0 < Real.sqrt (Aof k₁ k₂ m₁ n) := Real.sqrt_pos.mpr hA
    rw [h2]
    field_simp
  refine ⟨(hsum.mul_left _).congr (fun j => (hterm j).symm), ?_⟩
  calc ∑ m₂ ∈ Mrange (Xtr T), (dco (Xtr T) m₂ : ℂ)
        * (((1 / Real.sqrt ((m₁ : ℝ) * k₁ * m₂ * k₂ * n) : ℝ) : ℂ)
            * ((T : ℂ) * w.k (T * Real.log ((n : ℝ) * m₁ * k₁ / (m₂ * k₂)))))
      = ((T / Real.sqrt ((m₁ : ℝ) * k₁ * k₂ * n) : ℝ) : ℂ)
          * ∑ m ∈ Mrange (Xtr T), ((dco (Xtr T) m / Real.sqrt m : ℝ) : ℂ)
            * w.k (-(T * Real.log ((m : ℝ) / Aof k₁ k₂ m₁ n))) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl (fun m _ => ?_)
        have h1 : -(T * Real.log ((m : ℝ) / Aof k₁ k₂ m₁ n))
            = T * Real.log ((n : ℝ) * m₁ * k₁ / (m * k₂)) := by
          rw [← mul_neg, ← Real.log_inv, inv_div, hAdef, div_div, mul_comm (k₂ : ℝ) (m : ℝ)]
        have h2 : Real.sqrt ((m₁ : ℝ) * k₁ * m * k₂ * n)
            = Real.sqrt m * Real.sqrt ((m₁ : ℝ) * k₁ * k₂ * n) := by
          rw [← Real.sqrt_mul (Nat.cast_nonneg m)]
          congr 1; ring
        rw [h1, h2]
        push_cast
        ring
    _ = ((1 / (k₂ : ℝ) : ℝ) : ℂ) * ∑' j : ℤ, e (-((j : ℝ) * Aof k₁ k₂ m₁ n))
        * Iex (fun u => w.k (-u)) T (Real.log (Aof k₁ k₂ m₁ n)) (Aof k₁ k₂ m₁ n / Xtr T)
            (2 * π * j * Aof k₁ k₂ m₁ n / T) := by
        rw [hP, ← mul_assoc, ← Complex.ofReal_mul, hconst]
    _ = ∑' j : ℤ, Iterm2 w T k₁ k₂ m₁ n j := by
        rw [← tsum_mul_left]
        exact (tsum_congr hterm).symm

theorem S2main_eq (w : Weight) (θ : ℝ) : ∃ T₀ : ℝ, ∀ T : ℝ, T₀ ≤ T →
    S2main w θ T = J02 w θ T + Jne2 w θ T := by
  refine ⟨1, fun T hT => ?_⟩
  have hT0 : 0 < T := lt_of_lt_of_le one_pos hT
  have hX : 0 < Xtr T := Xtr_pos hT0
  unfold S2main J02 Jne2
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun k₁ hk₁ => ?_)
  rw [Finset.sum_comm, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun k₂ hk₂ => ?_)
  rw [← mul_add, ← Finset.sum_add_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun m₁ hm₁ => ?_)
  have hk₁1 : 1 ≤ k₁ := (Finset.mem_Icc.mp hk₁).1
  have hk₂1 : 1 ≤ k₂ := (Finset.mem_Icc.mp hk₂).1
  have hm₁1 : 1 ≤ m₁ := (Finset.mem_Icc.mp hm₁).1
  have hk₁0 : (1 : ℝ) ≤ k₁ := by exact_mod_cast hk₁1
  have hk₂0 : (0 : ℝ) < k₂ := by exact_mod_cast hk₂1
  have hm₁0 : (1 : ℝ) ≤ m₁ := by exact_mod_cast hm₁1
  have hmk : (1 : ℝ) ≤ (m₁ : ℝ) * k₁ := one_le_mul_of_one_le_of_one_le hm₁0 hk₁0
  have hcore := PO.sum_tsum_poisson_split (M := Mrange (Xtr T)) (fun m => (dco (Xtr T) m : ℂ))
      (fun n => (Λ n : ℂ))
      (fun m₂ n => ((1 / Real.sqrt ((m₁ : ℝ) * k₁ * m₂ * k₂ * n) : ℝ) : ℂ)
        * ((T : ℂ) * w.k (T * Real.log ((n : ℝ) * m₁ * k₁ / (m₂ * k₂)))))
      (fun n j => Iterm2 w T k₁ k₂ m₁ n j) ?_ ?_ ?_
  · rw [← mul_add, ← hcore, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun m₂ _ => ?_)
    have h1 : ∑' n : ℕ, ((Λ n / Real.sqrt ((m₁ : ℝ) * k₁ * m₂ * k₂ * n) : ℝ) : ℂ)
          * ((T : ℂ) * w.k (T * Real.log ((n : ℝ) * m₁ * k₁ / (m₂ * k₂))))
        = ∑' n : ℕ, (Λ n : ℂ) * (((1 / Real.sqrt ((m₁ : ℝ) * k₁ * m₂ * k₂ * n) : ℝ) : ℂ)
          * ((T : ℂ) * w.k (T * Real.log ((n : ℝ) * m₁ * k₁ / (m₂ * k₂))))) :=
      tsum_congr (fun n => by push_cast; ring)
    rw [h1]
    generalize (∑' n : ℕ, (Λ n : ℂ) * (((1 / Real.sqrt ((m₁ : ℝ) * k₁ * m₂ * k₂ * n) : ℝ) : ℂ)
          * ((T : ℂ) * w.k (T * Real.log ((n : ℝ) * m₁ * k₁ / (m₂ * k₂)))))) = Sn
    unfold cco
    push_cast
    ring
  ·
    intro m₂ hm₂
    have hm₂1 : 1 ≤ m₂ := (Finset.mem_Icc.mp hm₂).1
    have hm₂0 : (0 : ℝ) < m₂ := by exact_mod_cast hm₂1
    apply summable_of_ne_finset_zero
      (s := Finset.range (⌊(m₂ : ℝ) * k₂ * Real.exp (w.kappa / T)⌋₊ + 1))
    intro n hn
    rw [Finset.mem_range, not_lt] at hn
    have hn' : (m₂ : ℝ) * k₂ * Real.exp (w.kappa / T) < n :=
      lt_of_lt_of_le (Nat.lt_floor_add_one _) (by exact_mod_cast hn)
    have hn0 : (0 : ℝ) < n := lt_trans (by positivity) hn'
    have hz : w.k (T * Real.log ((n : ℝ) * m₁ * k₁ / (m₂ * k₂))) = 0 := by
      refine PO.bump_log_eq_zero (Bump.ofWeight w) hT0 (by positivity) (Or.inr ?_)
      rw [lt_div_iff₀ (by positivity)]
      calc Real.exp ((Bump.ofWeight w).kappa / T) * ((m₂ : ℝ) * k₂)
          = (m₂ : ℝ) * k₂ * Real.exp (w.kappa / T) := by rw [mul_comm]; rfl
        _ < (n : ℝ) * 1 := by rw [mul_one]; exact hn'
        _ ≤ (n : ℝ) * ((m₁ : ℝ) * k₁) := mul_le_mul_of_nonneg_left hmk hn0.le
        _ = (n : ℝ) * m₁ * k₁ := by ring
    simp only [hz, mul_zero]
  · intro n hn
    have hn1 : 1 ≤ n := by
      rcases Nat.eq_zero_or_pos n with h | h
      · subst h
        simp at hn
      · exact h
    exact S2main_inner w hT hk₁1 hk₂1 hm₁1 hn1
  ·
    refine ⟨⌊2 * Real.exp (w.kappa / T) * (k₂ * Xtr T)⌋₊, fun n hn j => ?_⟩
    have hn' : 2 * Real.exp (w.kappa / T) * (k₂ * Xtr T) < n :=
      lt_of_lt_of_le (Nat.lt_floor_add_one _) (by exact_mod_cast hn)
    have hn0 : (0 : ℝ) < n := lt_trans (by positivity) hn'
    have h0 : Iex (fun u => w.k (-u)) T (Real.log (Aof k₁ k₂ m₁ n)) (Aof k₁ k₂ m₁ n / Xtr T)
        (2 * π * j * Aof k₁ k₂ m₁ n / T) = 0 := by
      refine Iex_eq_zero (Bump.ofWeightNeg w) hT0 ?_ _ _
      rw [le_div_iff₀ hX]
      unfold Aof
      rw [le_div_iff₀ hk₂0]
      calc 2 * Real.exp ((Bump.ofWeightNeg w).kappa / T) * Xtr T * k₂
          = 2 * Real.exp (w.kappa / T) * (k₂ * Xtr T) := by
            rw [mul_assoc, mul_comm (Xtr T)]; rfl
        _ ≤ (n : ℝ) * 1 := by rw [mul_one]; exact hn'.le
        _ ≤ (n : ℝ) * ((m₁ : ℝ) * k₁) := mul_le_mul_of_nonneg_left hmk hn0.le
        _ = (n : ℝ) * m₁ * k₁ := by ring
    unfold Iterm2
    rw [h0, mul_zero]

end BHB.Red
end
end Src_BHB_Red_Poisson

section Src_BHB_Red_Lin1Aux1

open MeasureTheory Complex
open scoped BigOperators ArithmeticFunction Real

noncomputable section

namespace BHB.Red.Lin1Aux

def divFiberEquiv (m : ℕ) (hm : m ≠ 0) :
    ((fun p : ℕ × ℕ => (p.2 + 1) * p.1) ⁻¹' {m}) ≃ {n // n ∈ m.divisors} where
  toFun b := ⟨b.1.1, by
    have h : (b.1.2 + 1) * b.1.1 = m := b.2
    rw [Nat.mem_divisors]
    exact ⟨⟨b.1.2 + 1, h.symm.trans (mul_comm _ _)⟩, hm⟩⟩
  invFun n := ⟨(n.1, m / n.1 - 1), by
    have hn := Nat.mem_divisors.mp n.2
    have hpos : 0 < m / n.1 :=
      Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hm) hn.1)
        (Nat.pos_of_dvd_of_pos hn.1 (Nat.pos_of_ne_zero hm))
    change (m / n.1 - 1 + 1) * n.1 = m
    rw [Nat.sub_add_cancel hpos, Nat.div_mul_cancel hn.1]⟩
  left_inv b := by
    obtain ⟨⟨n, i⟩, h⟩ := b
    have h : (i + 1) * n = m := h
    have hb1 : 0 < n := by
      rcases Nat.eq_zero_or_pos n with h0 | h0
      · rw [h0, mul_zero] at h; exact absurd h.symm hm
      · exact h0
    apply Subtype.ext
    apply Prod.ext
    · rfl
    · change m / n - 1 = i
      subst h
      rw [Nat.mul_div_cancel _ hb1, Nat.add_sub_cancel]
  right_inv n := rfl

theorem tsum_divisors_mul_aux {c W : ℕ → ℂ} (hc0 : c 0 = 0)
    (hs : Summable (fun p : ℕ × ℕ => ‖c p.1‖ * ‖W ((p.2 + 1) * p.1)‖)) :
    ∑' m : ℕ, (∑ n ∈ m.divisors, c n) * W m = ∑' n : ℕ, c n * ∑' i : ℕ, W ((i + 1) * n) := by
  set f : ℕ × ℕ → ℂ := fun p => c p.1 * W ((p.2 + 1) * p.1) with hf
  have hfs : Summable f := by
    apply Summable.of_norm
    refine hs.congr fun p => ?_
    rw [hf, norm_mul]
  have h1 : ∑' n : ℕ, c n * ∑' i : ℕ, W ((i + 1) * n) = ∑' p : ℕ × ℕ, f p := by
    rw [hfs.tsum_prod]
    refine tsum_congr fun n => ?_
    rw [← tsum_mul_left]
  rw [h1]
  have h2 := hfs.hasSum.tsum_fiberwise (fun p : ℕ × ℕ => (p.2 + 1) * p.1)
  rw [← h2.tsum_eq]
  refine tsum_congr fun m => ?_
  by_cases hm : m = 0
  · subst hm
    rw [Nat.divisors_zero, Finset.sum_empty, zero_mul]
    symm
    convert tsum_zero with b
    have h : (b.1.2 + 1) * b.1.1 = 0 := b.2
    have h0 : b.1.1 = 0 := by
      rcases Nat.mul_eq_zero.mp h with h | h
      · omega
      · exact h
    rw [hf]
    simp only
    rw [h0, hc0, zero_mul]
  · have h3 : ∀ b : ((fun p : ℕ × ℕ => (p.2 + 1) * p.1) ⁻¹' {m}), f b.1 = c b.1.1 * W m := by
      intro b
      have h : (b.1.2 + 1) * b.1.1 = m := b.2
      rw [hf]
      simp only
      rw [h]
    rw [tsum_congr h3, tsum_mul_right]
    congr 1
    rw [← Finset.tsum_subtype m.divisors c]
    exact ((divFiberEquiv m hm).tsum_eq (fun n : {n // n ∈ m.divisors} => c n.1)).symm

theorem rpow_major_le {ε : ℝ} (hε : 0 < ε) (hε' : ε ≤ 1 / 2) {t : ℝ} (ht : 0 < t) :
    (1 + t) ^ (-(3 / 2) : ℝ) ≤ t ^ (-(1 + ε)) := by
  calc (1 + t) ^ (-(3 / 2) : ℝ) ≤ (1 + t) ^ (-(1 + ε)) :=
        Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
    _ ≤ t ^ (-(1 + ε)) := Real.rpow_le_rpow_of_nonpos ht (by linarith) (by linarith)

theorem tsum_major_j_aux {ε : ℝ} (hε : 0 < ε) (hε' : ε ≤ 1 / 2) : ∃ C : ℝ, ∀ a : ℝ, 0 < a →
    Summable (fun j : ℤ => if j = 0 then (0 : ℝ) else (1 + |(j : ℝ)| * a) ^ (-(3 / 2) : ℝ)) ∧
    ∑' j : ℤ, (if j = 0 then (0 : ℝ) else (1 + |(j : ℝ)| * a) ^ (-(3 / 2) : ℝ))
      ≤ C * a ^ (-(1 + ε)) := by
  have hS : Summable (fun j : ℤ => |(j : ℝ)| ^ (-(1 + ε))) :=
    Real.summable_abs_int_rpow (by linarith)
  refine ⟨∑' j : ℤ, |(j : ℝ)| ^ (-(1 + ε)), fun a ha => ?_⟩
  have hle : ∀ j : ℤ, (if j = 0 then (0 : ℝ) else (1 + |(j : ℝ)| * a) ^ (-(3 / 2) : ℝ))
      ≤ |(j : ℝ)| ^ (-(1 + ε)) * a ^ (-(1 + ε)) := by
    intro j
    split_ifs with hj
    · positivity
    · have hj' : 0 < |(j : ℝ)| := abs_pos.mpr (by exact_mod_cast hj)
      rw [← Real.mul_rpow hj'.le ha.le]
      exact rpow_major_le hε hε' (mul_pos hj' ha)
  have hnn : ∀ j : ℤ, 0 ≤ (if j = 0 then (0 : ℝ) else (1 + |(j : ℝ)| * a) ^ (-(3 / 2) : ℝ)) := by
    intro j
    split_ifs
    · exact le_rfl
    · positivity
  have hS' := hS.mul_right (a ^ (-(1 + ε)))
  have hsum := Summable.of_nonneg_of_le hnn hle hS'
  refine ⟨hsum, ?_⟩
  calc ∑' j : ℤ, (if j = 0 then (0 : ℝ) else (1 + |(j : ℝ)| * a) ^ (-(3 / 2) : ℝ))
      ≤ ∑' j : ℤ, |(j : ℝ)| ^ (-(1 + ε)) * a ^ (-(1 + ε)) := hsum.tsum_le_tsum hle hS'
    _ = (∑' j : ℤ, |(j : ℝ)| ^ (-(1 + ε))) * a ^ (-(1 + ε)) := tsum_mul_right

theorem summable_int_inv_sq {a : ℝ} (ha : 0 < a) :
    Summable (fun j : ℤ => 1 / (1 + |(j : ℝ)| * a) ^ 2) := by
  obtain ⟨C, hC⟩ := tsum_major_j_aux (ε := 1 / 2) (by norm_num) le_rfl
  have h1 := (hC a ha).1
  have h2 : Summable (fun j : ℤ => if j = 0 then (1 : ℝ) else 0) :=
    summable_of_ne_finset_zero (s := {0}) (fun j hj => by
      rw [Finset.mem_singleton] at hj
      rw [if_neg hj])
  refine Summable.of_nonneg_of_le (fun j => by positivity) (fun j => ?_) (h1.add h2)
  by_cases hj : j = 0
  · subst hj
    simp
  · rw [if_neg hj, if_neg hj, add_zero]
    have hb : 1 ≤ 1 + |(j : ℝ)| * a := by
      have : 0 ≤ |(j : ℝ)| * a := by positivity
      linarith
    rw [one_div, ← Real.rpow_natCast, ← Real.rpow_neg (by linarith)]
    exact Real.rpow_le_rpow_of_exponent_le hb (by norm_num)

theorem summable_int_of_decay {G : ℤ → ℂ} {K a : ℝ} (ha : 0 < a)
    (h : ∀ j : ℤ, ‖G j‖ ≤ K / (1 + |(j : ℝ)| * a) ^ 2) : Summable G :=
  Summable.of_norm_bounded ((summable_int_inv_sq ha).mul_left K) (fun j => by
    rw [mul_one_div]
    exact h j)

theorem summable_ite_ne_zero {G : ℤ → ℂ} (h : Summable G) :
    Summable (fun j : ℤ => if j = 0 then (0 : ℂ) else G j) := by
  have hn : Summable (fun j : ℤ => ‖G j‖) := h.norm
  refine Summable.of_norm_bounded hn (fun j => ?_)
  by_cases hj : j = 0
  · rw [if_pos hj, norm_zero]
    exact norm_nonneg _
  · rw [if_neg hj]

theorem tsum_int_ne_zero {G : ℤ → ℂ} (h : Summable G) :
    ∑' j : ℤ, (if j = 0 then (0 : ℂ) else G j)
      = ∑' i : ℕ, (G ((i + 1 : ℕ) : ℤ) + G (-((i + 1 : ℕ) : ℤ))) := by
  have h0 := summable_ite_ne_zero h
  obtain ⟨F, hF⟩ : ∃ F : ℤ → ℂ, F = fun j : ℤ => if j = 0 then (0 : ℂ) else G j := ⟨_, rfl⟩
  rw [← hF] at h0 ⊢
  have h1 : Summable (fun i : ℕ => F (i : ℤ)) := h0.comp_injective Nat.cast_injective
  have hinj : Function.Injective (fun i : ℕ => -((i : ℤ) + 1)) := fun a b hab => by
    have : -((a : ℤ) + 1) = -((b : ℤ) + 1) := hab
    omega
  have h2 : Summable (fun i : ℕ => F (-((i : ℤ) + 1))) := h0.comp_injective hinj
  rw [tsum_of_nat_of_neg_add_one h1 h2, h1.tsum_eq_zero_add]
  have h3 : Summable (fun i : ℕ => F ((i + 1 : ℕ) : ℤ)) := (summable_nat_add_iff 1).mpr h1
  have hF0 : F ((0 : ℕ) : ℤ) = 0 := by rw [hF]; simp
  rw [hF0, zero_add, ← h3.tsum_add h2]
  refine tsum_congr fun i => ?_
  have e1 : ((i + 1 : ℕ) : ℤ) ≠ 0 := by omega
  have e2 : -((i : ℤ) + 1) ≠ 0 := by omega
  rw [hF]
  simp only [if_neg e1, if_neg e2]
  push_cast
  rfl

theorem norm_wtwo_le (h : ℝ → ℝ) (T x : ℝ) :
    ‖wtwo h T x‖ ≤ |h (-(2 * π * x / T))| + |h (2 * π * x / T)| := by
  unfold wtwo
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul, norm_mul, norm_e, norm_e, one_mul, one_mul, Complex.norm_real, Complex.norm_real,
    Real.norm_eq_abs, Real.norm_eq_abs]

theorem abs_log_div_le {n k : ℕ} (hn : 1 ≤ n) (hk : 1 ≤ k) :
    |Real.log ((n : ℝ) / k)| ≤ Real.log n + Real.log k := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  have h1 : 0 ≤ Real.log n := Real.log_natCast_nonneg n
  have h2 : 0 ≤ Real.log k := Real.log_natCast_nonneg k
  rw [Real.log_div hn0.ne' hk0.ne', abs_le]
  constructor <;> linarith

theorem ofWeight_k (w : Weight) : (Bump.ofWeight w).k = w.k := rfl

theorem ofWeight_kappa (w : Weight) : (Bump.ofWeight w).kappa = w.kappa := rfl

theorem abs_freq_eq {T : ℝ} (hT : 0 < T) {k : ℕ} (hk : 1 ≤ k) (n : ℕ) (j : ℤ) :
    |2 * π * (j : ℝ) * n / (k * T)| = |(j : ℝ)| * (2 * π * n / (k * T)) := by
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  rw [abs_div, abs_mul, abs_mul, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < k * T),
    abs_of_pos Real.pi_pos, abs_two, Nat.abs_cast]
  ring

theorem norm_Lterm1 (w : Weight) (T : ℝ) (k n : ℕ) (j : ℤ) :
    ‖Lterm1 w T k n j‖
      = |Real.log ((n : ℝ) / k) / k| * |w.h (-(2 * π * j * n / (k * T)))| := by
  unfold Lterm1
  rw [norm_mul, norm_mul, norm_e, mul_one, Complex.norm_real, Complex.norm_real,
    Real.norm_eq_abs, Real.norm_eq_abs]

theorem summable_Lterm1 (w : Weight) {T : ℝ} (hT : 0 < T) {k n : ℕ} (hk : 1 ≤ k) (hn : 1 ≤ n) :
    Summable (fun j : ℤ => Lterm1 w T k n j) := by
  obtain ⟨C, hC0, hC⟩ := w.h_decay' 2
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have ha : (0 : ℝ) < 2 * π * n / (k * T) := by positivity
  refine summable_int_of_decay (K := |Real.log ((n : ℝ) / k) / k| * C) ha (fun j => ?_)
  rw [norm_Lterm1, mul_div_assoc (|Real.log ((n : ℝ) / k) / k|)]
  refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
  have := hC (-(2 * π * j * n / (k * T)))
  rwa [abs_neg, abs_freq_eq hT hk] at this

theorem norm_Iterm1 (w : Weight) (T : ℝ) (k n : ℕ) (j : ℤ) :
    ‖Iterm1 w T k n j‖ = 1 / (k : ℝ) * ‖Iex w.k T (Real.log ((n : ℝ) / k))
      ((n : ℝ) / (k * Xtr T)) (2 * π * j * n / (k * T))‖ := by
  unfold Iterm1
  rw [norm_mul, norm_mul, norm_e, mul_one, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (by positivity)]

theorem exp_kappa_le_two (w : Weight) {T : ℝ} (hT : max 1 (w.kappa / Real.log 2) ≤ T) :
    Real.exp (w.kappa / T) ≤ 2 := by
  have hT1 : 1 ≤ T := (le_max_left _ _).trans hT
  have hT0 : 0 < T := by linarith
  have h2 := (le_max_right _ _).trans hT
  rw [div_le_iff₀ log_two_pos] at h2
  have h3 : w.kappa / T ≤ Real.log 2 := by
    rw [div_le_iff₀ hT0]
    linarith
  calc Real.exp (w.kappa / T) ≤ Real.exp (Real.log 2) := Real.exp_le_exp.mpr h3
    _ = 2 := Real.exp_log (by norm_num)

theorem Xtr_eq {T : ℝ} (hT : 0 < T) : Xtr T = T ^ (1 / 2 : ℝ) * T := by
  unfold Xtr
  rw [show (3 / 2 : ℝ) = 1 / 2 + 1 by norm_num, Real.rpow_add hT, Real.rpow_one]

theorem far_decay {T t u : ℝ} (hT : 0 < T) (ht : 0 ≤ t) (htu : t ≤ u) (hTu : T ^ (1 / 2 : ℝ) ≤ u) :
    1 / (1 + u) ^ 4 ≤ T ^ (-(1 / 2) : ℝ) * (1 + t) ^ (-(3 / 2) : ℝ) := by
  have hu : 0 ≤ u := ht.trans htu
  have hT2 : 0 < T ^ (1 / 2 : ℝ) := Real.rpow_pos_of_pos hT _
  have h1 : (1 + t) ^ (3 / 2 : ℝ) ≤ (1 + u) ^ (3 / 2 : ℝ) :=
    Real.rpow_le_rpow (by linarith) (by linarith) (by norm_num)
  have h2 : T ^ (1 / 2 : ℝ) ≤ (1 + u) ^ (5 / 2 : ℝ) := by
    calc T ^ (1 / 2 : ℝ) ≤ 1 + u := by linarith
      _ = (1 + u) ^ (1 : ℝ) := (Real.rpow_one _).symm
      _ ≤ (1 + u) ^ (5 / 2 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
  have h3 : (1 + u) ^ 4 = (1 + u) ^ (5 / 2 : ℝ) * (1 + u) ^ (3 / 2 : ℝ) := by
    rw [← Real.rpow_add (by linarith), ← Real.rpow_natCast]
    norm_num
  have h4 : 0 < (1 + t) ^ (3 / 2 : ℝ) := Real.rpow_pos_of_pos (by linarith) _
  rw [Real.rpow_neg hT.le, Real.rpow_neg (by linarith), ← mul_inv, one_div]
  apply inv_anti₀ (by positivity)
  rw [h3]
  exact mul_le_mul h2 h1 h4.le (by positivity)

theorem summable_major_j {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    Summable (fun j : ℤ => if j = 0 then (0 : ℝ) else (1 + |(j : ℝ)| * a / b) ^ (-(3 / 2) : ℝ)) := by
  obtain ⟨C, hC⟩ := tsum_major_j_aux (ε := 1 / 2) (by norm_num) le_rfl
  refine (hC (a / b) (div_pos ha hb)).1.congr fun j => ?_
  rw [mul_div_assoc]

theorem major_j_nonneg {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (j : ℤ) :
    0 ≤ (if j = 0 then (0 : ℝ) else (1 + |(j : ℝ)| * a / b) ^ (-(3 / 2) : ℝ)) := by
  split_ifs
  · exact le_rfl
  · positivity

theorem tsum_major_j_nonneg {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    0 ≤ ∑' j : ℤ, (if j = 0 then (0 : ℝ) else (1 + |(j : ℝ)| * a / b) ^ (-(3 / 2) : ℝ)) :=
  tsum_nonneg fun j => major_j_nonneg ha hb j

end BHB.Red.Lin1Aux
end
end Src_BHB_Red_Lin1Aux1

section Src_BHB_Red_Lin1

open MeasureTheory Complex
open scoped BigOperators ArithmeticFunction Real

noncomputable section

namespace BHB.Red

theorem tsum_divisors_mul {c W : ℕ → ℂ} (hc0 : c 0 = 0)
    (hs : Summable (fun p : ℕ × ℕ => ‖c p.1‖ * ‖W ((p.2 + 1) * p.1)‖)) :
    ∑' m : ℕ, (∑ n ∈ m.divisors, c n) * W m = ∑' n : ℕ, c n * ∑' i : ℕ, W ((i + 1) * n) :=
  Lin1Aux.tsum_divisors_mul_aux hc0 hs

theorem summable_Lin1_double (w : Weight) {T : ℝ} (hT : 0 < T) {k : ℕ} (hk : 1 ≤ k) :
    Summable (fun p : ℕ × ℕ => ‖((Λ p.1 * Real.log ((p.1 : ℝ) / k) : ℝ) : ℂ)‖
      * ‖wtwo w.h T ((((p.2 + 1) * p.1 : ℕ) : ℝ) / k)‖) := by
  obtain ⟨C, hC0, hC⟩ := w.h_decay' 4
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  have hlk : 0 ≤ Real.log k := Real.log_natCast_nonneg k
  set a : ℝ := 2 * π / (k * T) with ha
  have ha0 : 0 < a := by positivity
  set K : ℝ := 2 * C * (1 + Real.log k) / a ^ 4 with hK
  have hK0 : 0 ≤ K := by positivity
  have hF : Summable (fun n : ℕ => ((n : ℝ) ^ 2)⁻¹) := Real.summable_nat_pow_inv.mpr (by norm_num)
  have hG : Summable (fun i : ℕ => (((i + 1 : ℕ) : ℝ) ^ 2)⁻¹) :=
    (summable_nat_add_iff 1).mpr hF
  have hFG := (hF.mul_of_nonneg hG (fun n => by positivity) (fun i => by positivity)).mul_left K
  refine Summable.of_nonneg_of_le (fun p => by positivity) (fun p => ?_) hFG
  obtain ⟨n, i⟩ := p
  simp only
  rcases Nat.eq_zero_or_pos n with hn | hn
  · subst hn
    simp only [ArithmeticFunction.map_zero, zero_mul, Complex.ofReal_zero, norm_zero]
    positivity
  · have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
    have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
    have hi0 : (0 : ℝ) < ((i + 1 : ℕ) : ℝ) := by positivity
    have hi1 : (1 : ℝ) ≤ ((i + 1 : ℕ) : ℝ) := by
      have : 1 ≤ i + 1 := by omega
      exact_mod_cast this

    have h1 : ‖((Λ n * Real.log ((n : ℝ) / k) : ℝ) : ℂ)‖ ≤ (n : ℝ) ^ 2 * (1 + Real.log k) := by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_mul,
        abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
      have e1 : Λ n ≤ n := ArithmeticFunction.vonMangoldt_le_log.trans (Real.log_le_self hn0.le)
      have e2 : |Real.log ((n : ℝ) / k)| ≤ n * (1 + Real.log k) := by
        refine (Lin1Aux.abs_log_div_le hn hk).trans ?_
        have := Real.log_le_self hn0.le
        nlinarith
      calc Λ n * |Real.log ((n : ℝ) / k)| ≤ n * (n * (1 + Real.log k)) :=
            mul_le_mul e1 e2 (abs_nonneg _) hn0.le
        _ = (n : ℝ) ^ 2 * (1 + Real.log k) := by ring

    have hx : 2 * π * ((((i + 1) * n : ℕ) : ℝ) / k) / T = a * (((i + 1 : ℕ) : ℝ) * n) := by
      rw [ha]
      push_cast
      field_simp
    have hpos : 0 < a * (((i + 1 : ℕ) : ℝ) * n) := by positivity
    have hdec : ∀ s : ℝ, |s| = a * (((i + 1 : ℕ) : ℝ) * n) →
        |w.h s| ≤ C / (a ^ 4 * ((i + 1 : ℕ) : ℝ) ^ 2 * (n : ℝ) ^ 4) := by
      intro s hs
      refine (hC s).trans ?_
      rw [hs]
      apply div_le_div_of_nonneg_left hC0 (by positivity)
      calc a ^ 4 * ((i + 1 : ℕ) : ℝ) ^ 2 * (n : ℝ) ^ 4
          ≤ a ^ 4 * ((i + 1 : ℕ) : ℝ) ^ 4 * (n : ℝ) ^ 4 := by
            have e : ((i + 1 : ℕ) : ℝ) ^ 2 ≤ ((i + 1 : ℕ) : ℝ) ^ 4 :=
              pow_le_pow_right₀ hi1 (by norm_num)
            gcongr
        _ = (a * (((i + 1 : ℕ) : ℝ) * n)) ^ 4 := by ring
        _ ≤ (1 + a * (((i + 1 : ℕ) : ℝ) * n)) ^ 4 := by
            gcongr
            linarith
    have h2 : ‖wtwo w.h T ((((i + 1) * n : ℕ) : ℝ) / k)‖
        ≤ 2 * (C / (a ^ 4 * ((i + 1 : ℕ) : ℝ) ^ 2 * (n : ℝ) ^ 4)) := by
      refine (Lin1Aux.norm_wtwo_le _ _ _).trans ?_
      have e1 := hdec (-(2 * π * ((((i + 1) * n : ℕ) : ℝ) / k) / T))
        (by rw [abs_neg, hx, abs_of_pos hpos])
      have e2 := hdec (2 * π * ((((i + 1) * n : ℕ) : ℝ) / k) / T)
        (by rw [hx, abs_of_pos hpos])
      linarith
    calc ‖((Λ n * Real.log ((n : ℝ) / k) : ℝ) : ℂ)‖ * ‖wtwo w.h T ((((i + 1) * n : ℕ) : ℝ) / k)‖
        ≤ ((n : ℝ) ^ 2 * (1 + Real.log k))
          * (2 * (C / (a ^ 4 * ((i + 1 : ℕ) : ℝ) ^ 2 * (n : ℝ) ^ 4))) :=
          mul_le_mul h1 h2 (norm_nonneg _) (by positivity)
      _ = K * (((n : ℝ) ^ 2)⁻¹ * (((i + 1 : ℕ) : ℝ) ^ 2)⁻¹) := by
          rw [hK]
          field_simp

theorem tsum_Lterm1 (w : Weight) {T : ℝ} (hT : 0 < T) {k n : ℕ} (hk : 1 ≤ k) (hn : 1 ≤ n) :
    Summable (fun j : ℤ => if j = 0 then 0 else Lterm1 w T k n j) ∧
    ∑' j : ℤ, (if j = 0 then 0 else Lterm1 w T k n j)
      = ((Real.log ((n : ℝ) / k) / k : ℝ) : ℂ)
        * ∑' i : ℕ, wtwo w.h T ((((i + 1) * n : ℕ) : ℝ) / k) := by
  have hL := Lin1Aux.summable_Lterm1 w hT hk hn
  refine ⟨Lin1Aux.summable_ite_ne_zero hL, ?_⟩
  rw [Lin1Aux.tsum_int_ne_zero hL, ← tsum_mul_left]
  refine tsum_congr fun i => ?_
  have hk0 : (k : ℝ) ≠ 0 := by positivity
  have hx1 : (((i + 1 : ℕ) : ℤ) : ℝ) * n / k = (((i + 1) * n : ℕ) : ℝ) / k := by
    push_cast; ring
  have hx2 : 2 * π * (((i + 1 : ℕ) : ℤ) : ℝ) * n / (k * T)
      = 2 * π * ((((i + 1) * n : ℕ) : ℝ) / k) / T := by
    push_cast; field_simp
  have hx3 : -(((-((i + 1 : ℕ) : ℤ) : ℤ) : ℝ) * n / k) = (((i + 1) * n : ℕ) : ℝ) / k := by
    push_cast; ring
  have hx4 : -(2 * π * ((-((i + 1 : ℕ) : ℤ) : ℤ) : ℝ) * n / (k * T))
      = 2 * π * ((((i + 1) * n : ℕ) : ℝ) / k) / T := by
    push_cast; field_simp
  unfold Lterm1 wtwo
  rw [hx1, hx2, hx3, hx4]
  ring

theorem Lin1_eq_Lsum1 (w : Weight) (θ : ℝ) {T : ℝ} (hT : 0 < T) : Lin1 w.h θ T = Lsum1 w θ T := by
  unfold Lin1 Lsum1
  refine Finset.sum_congr rfl fun k hk => ?_
  have hk1 : 1 ≤ k := one_le_of_mem_Krange hk
  have hk0 : (k : ℝ) ≠ 0 := by positivity
  have hc0 : (fun n : ℕ => ((Λ n * Real.log ((n : ℝ) / k) : ℝ) : ℂ)) 0 = 0 := by
    simp
  have h1 : ∑' m : ℕ, (acoef k m : ℂ) * wtwo w.h T ((m : ℝ) / k)
      = ∑' n : ℕ, ((Λ n * Real.log ((n : ℝ) / k) : ℝ) : ℂ)
          * ∑' i : ℕ, wtwo w.h T ((((i + 1) * n : ℕ) : ℝ) / k) := by
    rw [← tsum_divisors_mul (c := fun n : ℕ => ((Λ n * Real.log ((n : ℝ) / k) : ℝ) : ℂ))
      (W := fun m : ℕ => wtwo w.h T ((m : ℝ) / k)) hc0 (summable_Lin1_double w hT hk1)]
    refine tsum_congr fun m => ?_
    unfold acoef
    rw [Complex.ofReal_sum]
  have h2 : ∀ n : ℕ, (Λ n : ℂ) * ∑' j : ℤ, (if j = 0 then 0 else Lterm1 w T k n j)
      = ((1 / (k : ℝ) : ℝ) : ℂ) * (((Λ n * Real.log ((n : ℝ) / k) : ℝ) : ℂ)
          * ∑' i : ℕ, wtwo w.h T ((((i + 1) * n : ℕ) : ℝ) / k)) := by
    intro n
    rcases Nat.eq_zero_or_pos n with hn | hn
    · subst hn
      simp
    · rw [(tsum_Lterm1 w hT hk1 hn).2]
      push_cast
      ring
  rw [h1, tsum_congr h2, tsum_mul_left]
  push_cast
  ring

theorem summable_Iterm1 (w : Weight) {T : ℝ} (hT : 1 ≤ T) {k n : ℕ} (hk : 1 ≤ k) (hn : 1 ≤ n) :
    Summable (fun j : ℤ => Iterm1 w T k n j) := by
  obtain ⟨C, hC⟩ := Iex_decay (Bump.ofWeight w) 2
  have hT0 : 0 < T := by linarith
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hX : 0 < Xtr T := Xtr_pos hT0
  have ha : (0 : ℝ) < 2 * π * n / (k * T) := by positivity
  have hx : (0 : ℝ) < (n : ℝ) / (k * Xtr T) := by positivity
  refine Lin1Aux.summable_int_of_decay
    (K := 1 / (k : ℝ) * (C * (|Real.log ((n : ℝ) / k)| + 1))) ha (fun j => ?_)
  rw [Lin1Aux.norm_Iterm1, mul_div_assoc (1 / (k : ℝ))]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  have := hC T hT (Real.log ((n : ℝ) / k)) ((n : ℝ) / (k * Xtr T)) (2 * π * j * n / (k * T)) hx
  rwa [Lin1Aux.abs_freq_eq hT0 hk, Lin1Aux.ofWeight_k] at this

theorem Iterm1_eq_zero (w : Weight) : ∃ T₀ : ℝ, ∀ T : ℝ, T₀ ≤ T → ∀ k n : ℕ, 1 ≤ k →
    4 * (k : ℝ) * Xtr T < n → ∀ j : ℤ, Iterm1 w T k n j = 0 := by
  refine ⟨max 1 (w.kappa / Real.log 2), fun T hT k n hk hn j => ?_⟩
  have hT1 : 1 ≤ T := (le_max_left _ _).trans hT
  have hT0 : 0 < T := by linarith
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  have hX : 0 < Xtr T := Xtr_pos hT0
  have hx : 2 * Real.exp ((Bump.ofWeight w).kappa / T) ≤ (n : ℝ) / (k * Xtr T) := by
    rw [Lin1Aux.ofWeight_kappa, le_div_iff₀ (by positivity)]
    have := Lin1Aux.exp_kappa_le_two w hT
    have h4 : 2 * Real.exp (w.kappa / T) * (k * Xtr T) ≤ 4 * (k * Xtr T) :=
      mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    linarith
  have h0 := Iex_eq_zero (Bump.ofWeight w) hT0 hx (Real.log ((n : ℝ) / k))
    (2 * π * j * n / (k * T))
  rw [Lin1Aux.ofWeight_k] at h0
  unfold Iterm1
  rw [h0, mul_zero]

theorem norm_Iterm1_zero_le (w : Weight) : ∃ C T₀ : ℝ, ∀ T : ℝ, T₀ ≤ T → ∀ k n : ℕ, 1 ≤ k → 1 ≤ n →
    ‖Iterm1 w T k n 0‖ ≤ C / (k * T) * (|Real.log ((n : ℝ) / k)| + 1) := by
  obtain ⟨C, hC⟩ := Iex_zero (Bump.ofWeight w) (integral_ofWeight w)
  refine ⟨C, 1, fun T hT k n hk hn => ?_⟩
  have hT0 : 0 < T := by linarith
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hX : 0 < Xtr T := Xtr_pos hT0
  have hx : (0 : ℝ) < (n : ℝ) / (k * Xtr T) := by positivity
  have h0 := hC T hT (Real.log ((n : ℝ) / k)) ((n : ℝ) / (k * Xtr T)) hx
  rw [Lin1Aux.ofWeight_k] at h0
  have hz : 2 * π * ((0 : ℤ) : ℝ) * n / (k * T) = 0 := by
    rw [Int.cast_zero, mul_zero, zero_mul, zero_div]
  rw [Lin1Aux.norm_Iterm1, hz]
  calc 1 / (k : ℝ) * ‖Iex w.k T (Real.log ((n : ℝ) / k)) ((n : ℝ) / (k * Xtr T)) 0‖
      ≤ 1 / (k : ℝ) * (C * (|Real.log ((n : ℝ) / k)| + 1) / T) :=
        mul_le_mul_of_nonneg_left h0 (by positivity)
    _ = C / (k * T) * (|Real.log ((n : ℝ) / k)| + 1) := by
        field_simp

theorem Iterm1_sub_Lterm1_le (w : Weight) : ∃ C T₀ : ℝ, ∀ T : ℝ, T₀ ≤ T → ∀ k n : ℕ, 1 ≤ k →
    1 ≤ n → ∀ j : ℤ, j ≠ 0 →
    ‖Iterm1 w T k n j - Lterm1 w T k n j‖
      ≤ C / k * (|Real.log ((n : ℝ) / k)| + 1) * T ^ (-(1 / 2) : ℝ)
        * (1 + |(j : ℝ)| * n / (k * T)) ^ (-(3 / 2) : ℝ) := by
  obtain ⟨C₁, hC₁⟩ := Iex_sub_lin_near (Bump.ofWeight w)
  obtain ⟨C₂, hC₂⟩ := Iex_sub_lin_far (Bump.ofWeight w) 4
  refine ⟨max C₁ 0 + max C₂ 0, max 1 (w.kappa / Real.log 2), fun T hT k n hk hn j hj => ?_⟩
  have hT1 : 1 ≤ T := (le_max_left _ _).trans hT
  have hT0 : 0 < T := by linarith
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hX : 0 < Xtr T := Xtr_pos hT0
  have hj1 : 1 ≤ |(j : ℝ)| := by
    have : (1 : ℤ) ≤ |j| := Int.one_le_abs hj
    exact_mod_cast this
  obtain ⟨l, hl⟩ : ∃ l : ℝ, l = Real.log ((n : ℝ) / k) := ⟨_, rfl⟩
  obtain ⟨x, hx⟩ : ∃ x : ℝ, x = (n : ℝ) / (k * Xtr T) := ⟨_, rfl⟩
  obtain ⟨ξ, hξ⟩ : ∃ ξ : ℝ, ξ = 2 * π * j * n / (k * T) := ⟨_, rfl⟩
  obtain ⟨t, ht⟩ : ∃ t : ℝ, t = |(j : ℝ)| * n / (k * T) := ⟨_, rfl⟩
  have hx0 : 0 < x := by rw [hx]; positivity
  have ht0 : 0 < t := by rw [ht]; positivity
  have hξt : |ξ| = 2 * π * t := by
    rw [hξ, ht, Lin1Aux.abs_freq_eq hT0 hk]
    ring
  have htξ : t ≤ |ξ| := by
    rw [hξt]
    nlinarith [Real.pi_gt_three]
  have hl0 : 0 ≤ |l| + 1 := by positivity
  have hT2 : 0 < T ^ (-(1 / 2) : ℝ) := Real.rpow_pos_of_pos hT0 _
  have ht2 : 0 < (1 + t) ^ (-(3 / 2) : ℝ) := Real.rpow_pos_of_pos (by linarith) _

  have hdiff : Iterm1 w T k n j - Lterm1 w T k n j
      = ((1 / (k : ℝ) : ℝ) : ℂ) * e (-((j : ℝ) * n / k))
        * (Iex w.k T l x ξ - (l : ℂ) * Zeta23.paperFT w.k ((-ξ : ℝ) : ℂ)) := by
    unfold Iterm1 Lterm1
    rw [w.h_eq (-ξ), hl, hx, hξ]
    push_cast
    ring
  have hnorm : ‖Iterm1 w T k n j - Lterm1 w T k n j‖
      = 1 / k * ‖Iex w.k T l x ξ - (l : ℂ) * Zeta23.paperFT w.k ((-ξ : ℝ) : ℂ)‖ := by
    rw [hdiff, norm_mul, norm_mul, norm_e, mul_one, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (by positivity)]
  have hmain : ‖Iex w.k T l x ξ - (l : ℂ) * Zeta23.paperFT w.k ((-ξ : ℝ) : ℂ)‖
      ≤ (max C₁ 0 + max C₂ 0) * (|l| + 1) * T ^ (-(1 / 2) : ℝ) * (1 + t) ^ (-(3 / 2) : ℝ) := by
    by_cases hnear : x * Real.exp (w.kappa / T) ≤ 1
    · have h := hC₁ T hT1 l x ξ hx0 hnear
      rw [Lin1Aux.ofWeight_k] at h
      have hmono : (1 + |ξ|) ^ (-(3 / 2) : ℝ) ≤ (1 + t) ^ (-(3 / 2) : ℝ) :=
        Real.rpow_le_rpow_of_nonpos (by linarith) (by linarith) (by norm_num)
      calc ‖Iex w.k T l x ξ - (l : ℂ) * Zeta23.paperFT w.k ((-ξ : ℝ) : ℂ)‖
          ≤ C₁ * (|l| + 1) * T ^ (-(1 / 2) : ℝ) * (1 + |ξ|) ^ (-(3 / 2) : ℝ) := h
        _ ≤ (max C₁ 0 + max C₂ 0) * (|l| + 1) * T ^ (-(1 / 2) : ℝ)
              * (1 + t) ^ (-(3 / 2) : ℝ) := by
            have hc : C₁ ≤ max C₁ 0 + max C₂ 0 := by
              have := le_max_left C₁ 0
              have := le_max_right C₂ 0
              linarith
            have hc0 : 0 ≤ max C₁ 0 + max C₂ 0 :=
              add_nonneg (le_max_right _ _) (le_max_right _ _)
            have h5 : 0 ≤ (1 + |ξ|) ^ (-(3 / 2) : ℝ) := Real.rpow_nonneg (by positivity) _
            calc C₁ * (|l| + 1) * T ^ (-(1 / 2) : ℝ) * (1 + |ξ|) ^ (-(3 / 2) : ℝ)
                ≤ (max C₁ 0 + max C₂ 0) * (|l| + 1) * T ^ (-(1 / 2) : ℝ)
                    * (1 + |ξ|) ^ (-(3 / 2) : ℝ) := by
                  gcongr
              _ ≤ (max C₁ 0 + max C₂ 0) * (|l| + 1) * T ^ (-(1 / 2) : ℝ)
                    * (1 + t) ^ (-(3 / 2) : ℝ) := by
                  gcongr
    · have h := hC₂ T hT1 l x ξ hx0
      rw [Lin1Aux.ofWeight_k] at h
      have hexp := Lin1Aux.exp_kappa_le_two w hT
      have hfar : 1 < x * 2 := by
        have h6 : x * Real.exp (w.kappa / T) ≤ x * 2 := mul_le_mul_of_nonneg_left hexp hx0.le
        linarith [not_le.mp hnear]

      have hnk : (n : ℝ) / (k * T) = x * T ^ (1 / 2 : ℝ) := by
        rw [hx, Lin1Aux.Xtr_eq hT0]
        have := (Real.rpow_pos_of_pos hT0 (1 / 2 : ℝ)).ne'
        field_simp
      have hTξ : T ^ (1 / 2 : ℝ) ≤ |ξ| := by
        have hTh : 0 < T ^ (1 / 2 : ℝ) := Real.rpow_pos_of_pos hT0 _
        have h7 : x * T ^ (1 / 2 : ℝ) ≤ t := by
          rw [← hnk, ht, mul_div_assoc]
          exact le_mul_of_one_le_left (by positivity) hj1
        rw [hξt]
        have h8 : T ^ (1 / 2 : ℝ) ≤ 2 * (x * T ^ (1 / 2 : ℝ)) := by nlinarith
        nlinarith [Real.pi_gt_three]
      have hfd := Lin1Aux.far_decay hT0 ht0.le htξ hTξ
      have hc : C₂ ≤ max C₁ 0 + max C₂ 0 := by
        have := le_max_right C₁ 0
        have := le_max_left C₂ 0
        linarith
      have hc0 : 0 ≤ max C₁ 0 + max C₂ 0 :=
        add_nonneg (le_max_right _ _) (le_max_right _ _)
      calc ‖Iex w.k T l x ξ - (l : ℂ) * Zeta23.paperFT w.k ((-ξ : ℝ) : ℂ)‖
          ≤ C₂ * (|l| + 1) / (1 + |ξ|) ^ 4 := h
        _ = C₂ * (|l| + 1) * (1 / (1 + |ξ|) ^ 4) := by ring
        _ ≤ (max C₁ 0 + max C₂ 0) * (|l| + 1)
              * (T ^ (-(1 / 2) : ℝ) * (1 + t) ^ (-(3 / 2) : ℝ)) := by
            gcongr
        _ = (max C₁ 0 + max C₂ 0) * (|l| + 1) * T ^ (-(1 / 2) : ℝ)
              * (1 + t) ^ (-(3 / 2) : ℝ) := by ring
  rw [hnorm, ← hl, ← ht]
  calc 1 / (k : ℝ) * ‖Iex w.k T l x ξ - (l : ℂ) * Zeta23.paperFT w.k ((-ξ : ℝ) : ℂ)‖
      ≤ 1 / (k : ℝ) * ((max C₁ 0 + max C₂ 0) * (|l| + 1) * T ^ (-(1 / 2) : ℝ)
          * (1 + t) ^ (-(3 / 2) : ℝ)) := mul_le_mul_of_nonneg_left hmain (by positivity)
    _ = (max C₁ 0 + max C₂ 0) / k * (|l| + 1) * T ^ (-(1 / 2) : ℝ)
          * (1 + t) ^ (-(3 / 2) : ℝ) := by ring

theorem tsum_major_j {ε : ℝ} (hε : 0 < ε) (hε' : ε ≤ 1 / 2) : ∃ C : ℝ, ∀ a : ℝ, 0 < a →
    Summable (fun j : ℤ => if j = 0 then (0 : ℝ) else (1 + |(j : ℝ)| * a) ^ (-(3 / 2) : ℝ)) ∧
    ∑' j : ℤ, (if j = 0 then (0 : ℝ) else (1 + |(j : ℝ)| * a) ^ (-(3 / 2) : ℝ))
      ≤ C * a ^ (-(1 + ε)) :=
  Lin1Aux.tsum_major_j_aux hε hε'

theorem summable_vonMangoldt_log {ε : ℝ} (hε : 0 < ε) :
    Summable (fun n : ℕ => Λ n * (1 + Real.log n) * (n : ℝ) ^ (-(1 + ε))) := by
  have hS : Summable (fun n : ℕ => (n : ℝ) ^ (-(1 + ε / 2))) :=
    Real.summable_nat_rpow.mpr (by linarith)
  refine Summable.of_nonneg_of_le (fun n => ?_) (fun n => ?_)
    (hS.mul_left (4 / ε * (1 + 4 / ε)))
  · have := Real.log_natCast_nonneg n
    exact mul_nonneg (mul_nonneg ArithmeticFunction.vonMangoldt_nonneg (by linarith))
      (Real.rpow_nonneg (Nat.cast_nonneg n) _)
  · rcases Nat.eq_zero_or_pos n with hn | hn
    · subst hn
      rw [ArithmeticFunction.map_zero, zero_mul, zero_mul]
      positivity
    · have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
      have hn0 : (0 : ℝ) < n := by linarith
      have hln : 0 ≤ Real.log n := Real.log_natCast_nonneg n
      have h1 : Real.log n ≤ 4 / ε * (n : ℝ) ^ (ε / 4) := by
        have := Real.log_le_rpow_div hn0.le (show 0 < ε / 4 by positivity)
        calc Real.log n ≤ (n : ℝ) ^ (ε / 4) / (ε / 4) := this
          _ = 4 / ε * (n : ℝ) ^ (ε / 4) := by field_simp
      have h2 : 1 ≤ (n : ℝ) ^ (ε / 4) := Real.one_le_rpow hn1 (by positivity)
      have h3 : Λ n ≤ 4 / ε * (n : ℝ) ^ (ε / 4) := ArithmeticFunction.vonMangoldt_le_log.trans h1
      have h4 : 1 + Real.log n ≤ (1 + 4 / ε) * (n : ℝ) ^ (ε / 4) := by
        have : 0 ≤ 4 / ε := by positivity
        nlinarith
      have h5 : (n : ℝ) ^ (-(1 + ε / 2))
          = (n : ℝ) ^ (ε / 4) * (n : ℝ) ^ (ε / 4) * (n : ℝ) ^ (-(1 + ε)) := by
        rw [← Real.rpow_add hn0, ← Real.rpow_add hn0]
        congr 1
        ring
      have h6 : 0 ≤ (n : ℝ) ^ (-(1 + ε)) := Real.rpow_nonneg hn0.le _
      calc Λ n * (1 + Real.log n) * (n : ℝ) ^ (-(1 + ε))
          ≤ (4 / ε * (n : ℝ) ^ (ε / 4)) * ((1 + 4 / ε) * (n : ℝ) ^ (ε / 4))
              * (n : ℝ) ^ (-(1 + ε)) := by
            refine mul_le_mul_of_nonneg_right ?_ h6
            exact mul_le_mul h3 h4 (by linarith) (by positivity)
        _ = 4 / ε * (1 + 4 / ε) * (n : ℝ) ^ (-(1 + ε / 2)) := by
            rw [h5]
            ring

theorem major1_le {ε : ℝ} (hε : 0 < ε) (hε' : ε ≤ 1 / 2) : ∃ C : ℝ, ∀ T : ℝ, 2 ≤ T → ∀ k : ℕ,
    1 ≤ k → (k : ℝ) ≤ T →
    Summable (fun n : ℕ => Λ n * (|Real.log ((n : ℝ) / k)| + 1)
      * ∑' j : ℤ, (if j = 0 then (0 : ℝ) else (1 + |(j : ℝ)| * n / (k * T)) ^ (-(3 / 2) : ℝ))) ∧
    ∑' n : ℕ, Λ n * (|Real.log ((n : ℝ) / k)| + 1)
      * ∑' j : ℤ, (if j = 0 then (0 : ℝ) else (1 + |(j : ℝ)| * n / (k * T)) ^ (-(3 / 2) : ℝ))
      ≤ C * ((k : ℝ) * T) ^ (1 + ε) * Real.log T := by
  obtain ⟨C₀, hC₀⟩ := Lin1Aux.tsum_major_j_aux hε hε'
  have hS := summable_vonMangoldt_log hε
  refine ⟨3 * max C₀ 0 * ∑' n : ℕ, Λ n * (1 + Real.log n) * (n : ℝ) ^ (-(1 + ε)),
    fun T hT k hk hkT => ?_⟩
  have hT0 : 0 < T := by linarith
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  have hkT0 : (0 : ℝ) < k * T := by positivity
  have hlT : 1 / 2 ≤ Real.log T := by
    have h1 : Real.log 2 ≤ Real.log T := Real.log_le_log (by norm_num) hT
    have h2 := Real.log_two_gt_d9
    linarith
  have hlk : Real.log k ≤ Real.log T := Real.log_le_log hk0 hkT
  have hle : ∀ n : ℕ, Λ n * (|Real.log ((n : ℝ) / k)| + 1)
      * ∑' j : ℤ, (if j = 0 then (0 : ℝ) else (1 + |(j : ℝ)| * n / (k * T)) ^ (-(3 / 2) : ℝ))
      ≤ Λ n * (1 + Real.log n) * (n : ℝ) ^ (-(1 + ε))
        * (3 * max C₀ 0 * ((k : ℝ) * T) ^ (1 + ε) * Real.log T) := by
    intro n
    rcases Nat.eq_zero_or_pos n with hn | hn
    · subst hn
      rw [ArithmeticFunction.map_zero, zero_mul, zero_mul, zero_mul, zero_mul, zero_mul]
    · have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
      have hln : 0 ≤ Real.log n := Real.log_natCast_nonneg n
      have h1 : |Real.log ((n : ℝ) / k)| + 1 ≤ (1 + Real.log n) * (3 * Real.log T) := by
        have := Lin1Aux.abs_log_div_le hn hk
        nlinarith
      have h2 : ∑' j : ℤ, (if j = 0 then (0 : ℝ)
            else (1 + |(j : ℝ)| * n / (k * T)) ^ (-(3 / 2) : ℝ))
          ≤ max C₀ 0 * ((n : ℝ) ^ (-(1 + ε)) * ((k : ℝ) * T) ^ (1 + ε)) := by
        have h3 := (hC₀ ((n : ℝ) / (k * T)) (div_pos hn0 hkT0)).2
        have h4 : (fun j : ℤ => if j = 0 then (0 : ℝ)
              else (1 + |(j : ℝ)| * n / (k * T)) ^ (-(3 / 2) : ℝ))
            = fun j : ℤ => if j = 0 then (0 : ℝ)
              else (1 + |(j : ℝ)| * (n / (k * T))) ^ (-(3 / 2) : ℝ) := by
          funext j
          rw [mul_div_assoc]
        have h5 : ((n : ℝ) / (k * T)) ^ (-(1 + ε))
            = (n : ℝ) ^ (-(1 + ε)) * ((k : ℝ) * T) ^ (1 + ε) := by
          rw [Real.div_rpow hn0.le hkT0.le, Real.rpow_neg hkT0.le, div_inv_eq_mul]
        rw [h4]
        refine h3.trans ?_
        rw [h5]
        exact mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
      calc Λ n * (|Real.log ((n : ℝ) / k)| + 1)
            * ∑' j : ℤ, (if j = 0 then (0 : ℝ)
                else (1 + |(j : ℝ)| * n / (k * T)) ^ (-(3 / 2) : ℝ))
          ≤ Λ n * ((1 + Real.log n) * (3 * Real.log T))
            * (max C₀ 0 * ((n : ℝ) ^ (-(1 + ε)) * ((k : ℝ) * T) ^ (1 + ε))) := by
            refine mul_le_mul (mul_le_mul_of_nonneg_left h1 ArithmeticFunction.vonMangoldt_nonneg)
              h2 (Lin1Aux.tsum_major_j_nonneg hn0.le hkT0.le) ?_
            exact mul_nonneg ArithmeticFunction.vonMangoldt_nonneg (by positivity)
        _ = Λ n * (1 + Real.log n) * (n : ℝ) ^ (-(1 + ε))
              * (3 * max C₀ 0 * ((k : ℝ) * T) ^ (1 + ε) * Real.log T) := by ring
  have hnn : ∀ n : ℕ, 0 ≤ Λ n * (|Real.log ((n : ℝ) / k)| + 1)
      * ∑' j : ℤ, (if j = 0 then (0 : ℝ)
          else (1 + |(j : ℝ)| * n / (k * T)) ^ (-(3 / 2) : ℝ)) := fun n =>
    mul_nonneg (mul_nonneg ArithmeticFunction.vonMangoldt_nonneg (by positivity))
      (Lin1Aux.tsum_major_j_nonneg (Nat.cast_nonneg n) hkT0.le)
  have hS' := hS.mul_right (3 * max C₀ 0 * ((k : ℝ) * T) ^ (1 + ε) * Real.log T)
  have hsum := Summable.of_nonneg_of_le hnn hle hS'
  refine ⟨hsum, ?_⟩
  calc ∑' n : ℕ, Λ n * (|Real.log ((n : ℝ) / k)| + 1)
        * ∑' j : ℤ, (if j = 0 then (0 : ℝ) else (1 + |(j : ℝ)| * n / (k * T)) ^ (-(3 / 2) : ℝ))
      ≤ ∑' n : ℕ, Λ n * (1 + Real.log n) * (n : ℝ) ^ (-(1 + ε))
          * (3 * max C₀ 0 * ((k : ℝ) * T) ^ (1 + ε) * Real.log T) :=
        hsum.tsum_le_tsum hle hS'
    _ = (∑' n : ℕ, Λ n * (1 + Real.log n) * (n : ℝ) ^ (-(1 + ε)))
          * (3 * max C₀ 0 * ((k : ℝ) * T) ^ (1 + ε) * Real.log T) := tsum_mul_right
    _ = 3 * max C₀ 0 * (∑' n : ℕ, Λ n * (1 + Real.log n) * (n : ℝ) ^ (-(1 + ε)))
          * ((k : ℝ) * T) ^ (1 + ε) * Real.log T := by ring

namespace Lin1Aux

theorem log_four_mul_le {θ T : ℝ} (hT : 2 ≤ T) {k : ℕ} (hk : 1 ≤ k) (hkT : (k : ℝ) ≤ T ^ θ) :
    Real.log (4 * (k : ℝ) * Xtr T) ≤ (θ + 4) * Real.log T := by
  have hT0 : 0 < T := by linarith
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  have hX : 0 < Xtr T := Xtr_pos hT0
  have hlT : 0 ≤ Real.log T := Real.log_nonneg (by linarith)
  have h4 : Real.log 4 ≤ 2 * Real.log T := by
    rw [show (4 : ℝ) = 2 * 2 by norm_num, Real.log_mul (by norm_num) (by norm_num)]
    have := Real.log_le_log (by norm_num : (0 : ℝ) < 2) hT
    linarith
  have hlk : Real.log k ≤ θ * Real.log T := by
    rw [← Real.log_rpow hT0]
    exact Real.log_le_log hk0 hkT
  rw [Real.log_mul (by positivity) hX.ne', Real.log_mul (by norm_num) hk0.ne', log_Xtr hT0]
  linarith

theorem norm_tsum_Iterm1_zero_le {w : Weight} {θ T T₁ T₂ C₁ : ℝ}
    (hT₁ : ∀ T : ℝ, T₁ ≤ T → ∀ k n : ℕ, 1 ≤ k →
      4 * (k : ℝ) * Xtr T < n → ∀ j : ℤ, Iterm1 w T k n j = 0)
    (hC₁ : ∀ T : ℝ, T₂ ≤ T → ∀ k n : ℕ, 1 ≤ k → 1 ≤ n →
      ‖Iterm1 w T k n 0‖ ≤ C₁ / (k * T) * (|Real.log ((n : ℝ) / k)| + 1))
    (hT : 2 ≤ T) (hTT₁ : T₁ ≤ T) (hTT₂ : T₂ ≤ T) {k : ℕ} (hk : 1 ≤ k)
    (hkT : (k : ℝ) ≤ T ^ θ) :
    ‖∑' n : ℕ, (Λ n : ℂ) * Iterm1 w T k n 0‖
      ≤ 4 * max C₁ 0 * (θ + 4) * (θ + 6) * T ^ (1 / 2 : ℝ) * Real.log T ^ 2 := by
  have hT0 : 0 < T := by linarith
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  have hX : 0 < Xtr T := Xtr_pos hT0
  have hX1 : 1 ≤ Xtr T := one_le_Xtr (by linarith)
  have hlT : 1 / 2 ≤ Real.log T := by
    have h1 : Real.log 2 ≤ Real.log T := Real.log_le_log (by norm_num) hT
    have h2 := Real.log_two_gt_d9
    linarith
  obtain ⟨Y, hY⟩ : ∃ Y : ℝ, Y = 4 * (k : ℝ) * Xtr T := ⟨_, rfl⟩
  have hY0 : 0 < Y := by rw [hY]; positivity
  have hkY : (k : ℝ) ≤ Y := by rw [hY]; nlinarith
  have hLY : Real.log Y ≤ (θ + 4) * Real.log T := by rw [hY]; exact log_four_mul_le hT hk hkT
  have hLY0 : 0 ≤ Real.log Y := Real.log_nonneg (by linarith [show (1 : ℝ) ≤ k by exact_mod_cast hk])

  have hzero : ∀ n ∉ Finset.Icc 1 ⌊Y⌋₊, (Λ n : ℂ) * Iterm1 w T k n 0 = 0 := by
    intro n hn
    rw [Finset.mem_Icc, not_and_or, not_le, not_le] at hn
    rcases hn with hn | hn
    · have : n = 0 := by omega
      subst this
      simp
    · have h1 : Y < (n : ℝ) := Nat.lt_of_floor_lt hn
      rw [hT₁ T hTT₁ k n hk (by rw [← hY]; exact h1) 0, mul_zero]
  rw [tsum_eq_sum hzero]

  have hterm : ∀ n ∈ Finset.Icc 1 ⌊Y⌋₊, ‖(Λ n : ℂ) * Iterm1 w T k n 0‖
      ≤ Real.log Y * (max C₁ 0 / (k * T) * (Real.log Y + 1)) := by
    intro n hn
    obtain ⟨hn1, hn2⟩ := Finset.mem_Icc.mp hn
    have hn0 : (0 : ℝ) < n := by exact_mod_cast hn1
    have hnY : (n : ℝ) ≤ Y := (Nat.cast_le.mpr hn2).trans (Nat.floor_le hY0.le)
    have hln : Real.log n ≤ Real.log Y := Real.log_le_log hn0 hnY
    have hlk : Real.log k ≤ Real.log Y := Real.log_le_log hk0 hkY
    have hln0 : 0 ≤ Real.log n := Real.log_natCast_nonneg n
    have hlk0 : 0 ≤ Real.log k := Real.log_natCast_nonneg k
    have habs : |Real.log ((n : ℝ) / k)| ≤ Real.log Y := by
      rw [Real.log_div hn0.ne' hk0.ne', abs_le]
      constructor <;> linarith
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
    have h1 : Λ n ≤ Real.log Y := ArithmeticFunction.vonMangoldt_le_log.trans hln
    have h2 : ‖Iterm1 w T k n 0‖ ≤ max C₁ 0 / (k * T) * (Real.log Y + 1) := by
      refine (hC₁ T hTT₂ k n hk hn1).trans ?_
      have h3 : C₁ / (k * T) ≤ max C₁ 0 / (k * T) :=
        div_le_div_of_nonneg_right (le_max_left _ _) (by positivity)
      have h4 : 0 ≤ max C₁ 0 / (k * T) := div_nonneg (le_max_right _ _) (by positivity)
      exact mul_le_mul h3 (by linarith) (by positivity) h4
    exact mul_le_mul h1 h2 (norm_nonneg _) hLY0
  have hC0 : 0 ≤ max C₁ 0 := le_max_right _ _
  have hXT : Xtr T / T = T ^ (1 / 2 : ℝ) := by
    rw [Xtr_eq hT0]
    field_simp
  calc ‖∑ n ∈ Finset.Icc 1 ⌊Y⌋₊, (Λ n : ℂ) * Iterm1 w T k n 0‖
      ≤ ∑ n ∈ Finset.Icc 1 ⌊Y⌋₊, ‖(Λ n : ℂ) * Iterm1 w T k n 0‖ := norm_sum_le _ _
    _ ≤ ∑ _n ∈ Finset.Icc 1 ⌊Y⌋₊, Real.log Y * (max C₁ 0 / (k * T) * (Real.log Y + 1)) :=
        Finset.sum_le_sum hterm
    _ = (⌊Y⌋₊ : ℝ) * (Real.log Y * (max C₁ 0 / (k * T) * (Real.log Y + 1))) := by
        rw [Finset.sum_const, nsmul_eq_mul, Nat.card_Icc, Nat.add_sub_cancel]
    _ ≤ Y * (Real.log Y * (max C₁ 0 / (k * T) * (Real.log Y + 1))) := by
        refine mul_le_mul_of_nonneg_right (Nat.floor_le hY0.le) ?_
        have : 0 ≤ max C₁ 0 / (k * T) := div_nonneg hC0 (by positivity)
        positivity
    _ = 4 * max C₁ 0 * (Xtr T / T) * (Real.log Y * (Real.log Y + 1)) := by
        rw [hY]
        field_simp
    _ ≤ 4 * max C₁ 0 * T ^ (1 / 2 : ℝ)
          * (((θ + 4) * Real.log T) * ((θ + 6) * Real.log T)) := by
        rw [hXT]
        have hT2 : 0 ≤ T ^ (1 / 2 : ℝ) := Real.rpow_nonneg hT0.le _
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        refine mul_le_mul hLY (by linarith) (by linarith) ?_
        exact hLY0.trans hLY
    _ = 4 * max C₁ 0 * (θ + 4) * (θ + 6) * T ^ (1 / 2 : ℝ) * Real.log T ^ 2 := by ring

theorem norm_tsum_sub_le {w : Weight} {T T₁ T₂ C₁ M : ℝ}
    (hT₁ : ∀ T : ℝ, T₁ ≤ T → ∀ k n : ℕ, 1 ≤ k →
      4 * (k : ℝ) * Xtr T < n → ∀ j : ℤ, Iterm1 w T k n j = 0)
    (hC₁ : ∀ T : ℝ, T₂ ≤ T → ∀ k n : ℕ, 1 ≤ k → 1 ≤ n → ∀ j : ℤ, j ≠ 0 →
      ‖Iterm1 w T k n j - Lterm1 w T k n j‖
        ≤ C₁ / k * (|Real.log ((n : ℝ) / k)| + 1) * T ^ (-(1 / 2) : ℝ)
          * (1 + |(j : ℝ)| * n / (k * T)) ^ (-(3 / 2) : ℝ))
    (hT : 1 ≤ T) (hTT₁ : T₁ ≤ T) (hTT₂ : T₂ ≤ T) {k : ℕ} (hk : 1 ≤ k)
    (hM : Summable (fun n : ℕ => Λ n * (|Real.log ((n : ℝ) / k)| + 1)
        * ∑' j : ℤ, (if j = 0 then (0 : ℝ) else (1 + |(j : ℝ)| * n / (k * T)) ^ (-(3 / 2) : ℝ))))
    (hM' : ∑' n : ℕ, Λ n * (|Real.log ((n : ℝ) / k)| + 1)
        * ∑' j : ℤ, (if j = 0 then (0 : ℝ) else (1 + |(j : ℝ)| * n / (k * T)) ^ (-(3 / 2) : ℝ))
        ≤ M) :
    ‖(∑' n : ℕ, (Λ n : ℂ) * ∑' j : ℤ, if j = 0 then 0 else Iterm1 w T k n j)
        - ∑' n : ℕ, (Λ n : ℂ) * ∑' j : ℤ, if j = 0 then 0 else Lterm1 w T k n j‖
      ≤ max C₁ 0 / k * T ^ (-(1 / 2) : ℝ) * M := by
  have hT0 : 0 < T := by linarith
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  have hkT0 : (0 : ℝ) < k * T := by positivity
  have hC0 : 0 ≤ max C₁ 0 := le_max_right _ _
  have hTh : 0 < T ^ (-(1 / 2) : ℝ) := Real.rpow_pos_of_pos hT0 _
  have hc0 : 0 ≤ max C₁ 0 / k * T ^ (-(1 / 2) : ℝ) := by positivity
  obtain ⟨a, ha⟩ : ∃ a : ℕ → ℂ, a = fun n : ℕ =>
      (Λ n : ℂ) * ∑' j : ℤ, if j = 0 then 0 else Iterm1 w T k n j := ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b : ℕ → ℂ, b = fun n : ℕ =>
      (Λ n : ℂ) * ∑' j : ℤ, if j = 0 then 0 else Lterm1 w T k n j := ⟨_, rfl⟩
  obtain ⟨m, hm⟩ : ∃ m : ℕ → ℝ, m = fun n : ℕ => Λ n * (|Real.log ((n : ℝ) / k)| + 1)
      * ∑' j : ℤ, (if j = 0 then (0 : ℝ) else (1 + |(j : ℝ)| * n / (k * T)) ^ (-(3 / 2) : ℝ)) :=
    ⟨_, rfl⟩
  have hmn : ∀ n : ℕ, 0 ≤ m n := by
    intro n
    rw [hm]
    exact mul_nonneg (mul_nonneg ArithmeticFunction.vonMangoldt_nonneg (by positivity))
      (tsum_major_j_nonneg (Nat.cast_nonneg n) hkT0.le)

  have hterm : ∀ n : ℕ, ‖a n - b n‖ ≤ max C₁ 0 / k * T ^ (-(1 / 2) : ℝ) * m n := by
    intro n
    rcases Nat.eq_zero_or_pos n with hn | hn
    · subst hn
      have h0 : a 0 - b 0 = 0 := by
        rw [ha, hb]
        simp
      rw [h0, norm_zero]
      exact mul_nonneg hc0 (hmn 0)
    · have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
      have hI := summable_ite_ne_zero (summable_Iterm1 w hT hk hn)
      have hL := (tsum_Lterm1 w hT0 hk hn).1
      have hJ := summable_major_j (a := (n : ℝ)) (b := (k : ℝ) * T) hn0 hkT0
      have hsub : a n - b n = (Λ n : ℂ) * ∑' j : ℤ,
          ((if j = 0 then 0 else Iterm1 w T k n j) - (if j = 0 then 0 else Lterm1 w T k n j)) := by
        rw [ha, hb, hI.tsum_sub hL]
        ring
      have hj : ∀ j : ℤ, ‖(if j = 0 then 0 else Iterm1 w T k n j)
            - (if j = 0 then 0 else Lterm1 w T k n j)‖
          ≤ (max C₁ 0 / k * (|Real.log ((n : ℝ) / k)| + 1) * T ^ (-(1 / 2) : ℝ))
            * (if j = 0 then (0 : ℝ) else (1 + |(j : ℝ)| * n / (k * T)) ^ (-(3 / 2) : ℝ)) := by
        intro j
        by_cases hj0 : j = 0
        · rw [if_pos hj0, if_pos hj0, if_pos hj0, sub_zero, norm_zero, mul_zero]
        · rw [if_neg hj0, if_neg hj0, if_neg hj0]
          refine (hC₁ T hTT₂ k n hk hn j hj0).trans ?_
          have h1 : C₁ / k ≤ max C₁ 0 / k :=
            div_le_div_of_nonneg_right (le_max_left _ _) hk0.le
          have h2 : 0 ≤ (1 + |(j : ℝ)| * n / (k * T)) ^ (-(3 / 2) : ℝ) := by positivity
          gcongr
      have hbd := tsum_of_norm_bounded (hJ.mul_left
        (max C₁ 0 / k * (|Real.log ((n : ℝ) / k)| + 1) * T ^ (-(1 / 2) : ℝ))).hasSum hj
      rw [tsum_mul_left] at hbd
      rw [hsub, norm_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
      calc Λ n * ‖∑' j : ℤ, ((if j = 0 then 0 else Iterm1 w T k n j)
              - (if j = 0 then 0 else Lterm1 w T k n j))‖
          ≤ Λ n * ((max C₁ 0 / k * (|Real.log ((n : ℝ) / k)| + 1) * T ^ (-(1 / 2) : ℝ))
              * ∑' j : ℤ, (if j = 0 then (0 : ℝ)
                  else (1 + |(j : ℝ)| * n / (k * T)) ^ (-(3 / 2) : ℝ))) :=
            mul_le_mul_of_nonneg_left hbd ArithmeticFunction.vonMangoldt_nonneg
        _ = max C₁ 0 / k * T ^ (-(1 / 2) : ℝ) * m n := by
            rw [hm]
            ring

  have hm' : Summable m := by rw [hm]; exact hM
  have hmc := hm'.mul_left (max C₁ 0 / k * T ^ (-(1 / 2) : ℝ))
  have hab : Summable (fun n : ℕ => a n - b n) := Summable.of_norm_bounded hmc hterm
  have hsa : Summable a := by
    refine summable_of_ne_finset_zero (s := Finset.range (⌊4 * (k : ℝ) * Xtr T⌋₊ + 1))
      (fun n hn => ?_)
    rw [Finset.mem_range, not_lt] at hn
    have h1 : 4 * (k : ℝ) * Xtr T < (n : ℝ) := Nat.lt_of_floor_lt (by omega)
    have h2 : ∀ j : ℤ, (if j = 0 then (0 : ℂ) else Iterm1 w T k n j) = 0 := by
      intro j
      rw [hT₁ T hTT₁ k n hk h1 j, ite_self]
    rw [ha]
    simp only
    rw [tsum_congr h2, tsum_zero, mul_zero]
  have hsb : Summable b := by
    have := hsa.sub hab
    refine this.congr fun n => ?_
    ring
  have hfin : ‖∑' n : ℕ, (a n - b n)‖ ≤ ∑' n : ℕ, max C₁ 0 / k * T ^ (-(1 / 2) : ℝ) * m n :=
    tsum_of_norm_bounded hmc.hasSum hterm
  rw [tsum_mul_left, hsa.tsum_sub hsb] at hfin
  have hM'' : ∑' n : ℕ, m n ≤ M := by rw [hm]; exact hM'
  have hgoal : (∑' n : ℕ, (Λ n : ℂ) * ∑' j : ℤ, if j = 0 then 0 else Iterm1 w T k n j)
      - ∑' n : ℕ, (Λ n : ℂ) * ∑' j : ℤ, (if j = 0 then 0 else Lterm1 w T k n j)
      = ∑' n : ℕ, a n - ∑' n : ℕ, b n := by rw [ha, hb]
  rw [hgoal]
  exact hfin.trans (mul_le_mul_of_nonneg_left hM'' hc0)

end Lin1Aux

theorem norm_J01_le (w : Weight) {θ : ℝ} (hθ : 0 < θ) : ∃ C T₀ : ℝ, ∀ T : ℝ, T₀ ≤ T →
    ‖J01 w θ T‖ ≤ C * T ^ (1 / 2 + θ) * Real.log T ^ 2 := by
  obtain ⟨T₁, hT₁⟩ := Iterm1_eq_zero w
  obtain ⟨C₁, T₂, hC₁⟩ := norm_Iterm1_zero_le w
  refine ⟨4 * max C₁ 0 * (θ + 4) * (θ + 6), max 2 (max T₁ T₂), fun T hT => ?_⟩
  have hT2 : 2 ≤ T := (le_max_left _ _).trans hT
  have hTT₁ : T₁ ≤ T := ((le_max_left _ _).trans (le_max_right _ _)).trans hT
  have hTT₂ : T₂ ≤ T := ((le_max_right _ _).trans (le_max_right _ _)).trans hT
  have hT0 : 0 < T := by linarith
  have hT1 : 1 < T := by linarith
  have hB : 0 ≤ 4 * max C₁ 0 * (θ + 4) * (θ + 6) * T ^ (1 / 2 : ℝ) * Real.log T ^ 2 := by
    have : 0 ≤ max C₁ 0 := le_max_right _ _
    have : 0 ≤ T ^ (1 / 2 : ℝ) := Real.rpow_nonneg hT0.le _
    positivity
  unfold J01
  calc ‖∑ k ∈ Krange θ T, (bcoef θ T k : ℂ) * ∑' n : ℕ, (Λ n : ℂ) * Iterm1 w T k n 0‖
      ≤ ∑ k ∈ Krange θ T, ‖(bcoef θ T k : ℂ) * ∑' n : ℕ, (Λ n : ℂ) * Iterm1 w T k n 0‖ :=
        norm_sum_le _ _
    _ ≤ ∑ k ∈ Krange θ T, |bcoef θ T k|
          * (4 * max C₁ 0 * (θ + 4) * (θ + 6) * T ^ (1 / 2 : ℝ) * Real.log T ^ 2) := by
        refine Finset.sum_le_sum fun k hk => ?_
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_left
          (Lin1Aux.norm_tsum_Iterm1_zero_le hT₁ hC₁ hT2 hTT₁ hTT₂ (one_le_of_mem_Krange hk)
            (le_of_mem_Krange hT0.le hk)) (abs_nonneg _)
    _ = (∑ k ∈ Krange θ T, |bcoef θ T k|)
          * (4 * max C₁ 0 * (θ + 4) * (θ + 6) * T ^ (1 / 2 : ℝ) * Real.log T ^ 2) := by
        rw [Finset.sum_mul]
    _ ≤ T ^ θ * (4 * max C₁ 0 * (θ + 4) * (θ + 6) * T ^ (1 / 2 : ℝ) * Real.log T ^ 2) :=
        mul_le_mul_of_nonneg_right (sum_abs_bcoef_le hθ hT1) hB
    _ = 4 * max C₁ 0 * (θ + 4) * (θ + 6) * T ^ (1 / 2 + θ) * Real.log T ^ 2 := by
        rw [Real.rpow_add hT0]
        ring

theorem norm_Jne1_sub_Lsum1_le (w : Weight) {θ : ℝ} (hθ : 0 < θ) (hθ' : θ < 1 / 2) :
    ∃ C T₀ : ℝ, ∀ T : ℝ, T₀ ≤ T →
      ‖Jne1 w θ T - Lsum1 w θ T‖ ≤ C * T ^ (7 / 8 + θ / 4) * Real.log T := by
  obtain ⟨ε, hε⟩ : ∃ ε : ℝ, ε = (1 / 2 - θ) / 2 := ⟨_, rfl⟩
  have hε0 : 0 < ε := by rw [hε]; linarith
  have hε1 : ε ≤ 1 / 2 := by rw [hε]; linarith
  obtain ⟨T₁, hT₁⟩ := Iterm1_eq_zero w
  obtain ⟨C₁, T₂, hC₁⟩ := Iterm1_sub_Lterm1_le w
  obtain ⟨C₂, hC₂⟩ := major1_le hε0 hε1
  refine ⟨max C₁ 0 * max C₂ 0, max 2 (max T₁ T₂), fun T hT => ?_⟩
  have hT2 : 2 ≤ T := (le_max_left _ _).trans hT
  have hTT₁ : T₁ ≤ T := ((le_max_left _ _).trans (le_max_right _ _)).trans hT
  have hTT₂ : T₂ ≤ T := ((le_max_right _ _).trans (le_max_right _ _)).trans hT
  have hT0 : 0 < T := by linarith
  have hT1 : 1 < T := by linarith
  have hlT : 0 ≤ Real.log T := Real.log_nonneg hT1.le
  have hC10 : 0 ≤ max C₁ 0 := le_max_right _ _
  have hC20 : 0 ≤ max C₂ 0 := le_max_right _ _
  obtain ⟨D, hD⟩ : ∃ D : ℝ,
      D = max C₁ 0 * max C₂ 0 * T ^ (θ * ε + (1 / 2 + ε)) * Real.log T := ⟨_, rfl⟩
  have hD0 : 0 ≤ D := by
    rw [hD]
    have : 0 ≤ T ^ (θ * ε + (1 / 2 + ε)) := Real.rpow_nonneg hT0.le _
    positivity

  have hk : ∀ k ∈ Krange θ T,
      ‖(∑' n : ℕ, (Λ n : ℂ) * ∑' j : ℤ, if j = 0 then 0 else Iterm1 w T k n j)
        - ∑' n : ℕ, (Λ n : ℂ) * ∑' j : ℤ, if j = 0 then 0 else Lterm1 w T k n j‖ ≤ D := by
    intro k hk
    have hk1 := one_le_of_mem_Krange hk
    have hkθ := le_of_mem_Krange hT0.le hk
    have hk0 : (0 : ℝ) < k := by exact_mod_cast hk1
    have hkT : (k : ℝ) ≤ T := hkθ.trans (by
      calc T ^ θ ≤ T ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hT1.le (by linarith)
        _ = T := Real.rpow_one T)
    obtain ⟨hM, hM'⟩ := hC₂ T hT2 k hk1 hkT
    refine (Lin1Aux.norm_tsum_sub_le hT₁ hC₁ hT1.le hTT₁ hTT₂ hk1 hM hM').trans ?_
    have hkε : 0 < (k : ℝ) ^ ε := Real.rpow_pos_of_pos hk0 _
    have hTε : 0 < T ^ ε := Real.rpow_pos_of_pos hT0 _
    have hTh : 0 < T ^ (-(1 / 2) : ℝ) := Real.rpow_pos_of_pos hT0 _
    have h2 : C₂ * ((k : ℝ) * T) ^ (1 + ε) * Real.log T
        ≤ max C₂ 0 * ((k : ℝ) * T) ^ (1 + ε) * Real.log T := by
      have : 0 ≤ ((k : ℝ) * T) ^ (1 + ε) := Real.rpow_nonneg (by positivity) _
      have := le_max_left C₂ 0
      gcongr
    have h3 : ((k : ℝ) * T) ^ (1 + ε) = k * (k : ℝ) ^ ε * (T * T ^ ε) := by
      rw [Real.mul_rpow hk0.le hT0.le, Real.rpow_add hk0, Real.rpow_add hT0, Real.rpow_one,
        Real.rpow_one]
    have h4 : (k : ℝ) ^ ε ≤ T ^ (θ * ε) := by
      rw [Real.rpow_mul hT0.le]
      exact Real.rpow_le_rpow hk0.le hkθ hε0.le
    have h5 : T ^ (-(1 / 2) : ℝ) * (T * T ^ ε) = T ^ (1 / 2 + ε) := by
      have : T ^ (1 / 2 + ε) = T ^ (-(1 / 2) : ℝ) * T ^ (1 : ℝ) * T ^ ε := by
        rw [← Real.rpow_add hT0, ← Real.rpow_add hT0]
        congr 1
        ring
      rw [this, Real.rpow_one]
      ring
    calc max C₁ 0 / k * T ^ (-(1 / 2) : ℝ) * (C₂ * ((k : ℝ) * T) ^ (1 + ε) * Real.log T)
        ≤ max C₁ 0 / k * T ^ (-(1 / 2) : ℝ)
            * (max C₂ 0 * ((k : ℝ) * T) ^ (1 + ε) * Real.log T) :=
          mul_le_mul_of_nonneg_left h2 (by positivity)
      _ = max C₁ 0 * max C₂ 0 * (k : ℝ) ^ ε * (T ^ (-(1 / 2) : ℝ) * (T * T ^ ε))
            * Real.log T := by
          rw [h3]
          field_simp
      _ ≤ max C₁ 0 * max C₂ 0 * T ^ (θ * ε) * (T ^ (-(1 / 2) : ℝ) * (T * T ^ ε))
            * Real.log T := by
          gcongr
      _ = D := by
          rw [hD, h5, Real.rpow_add hT0 (θ * ε) (1 / 2 + ε)]
          ring
  have hsum : ‖Jne1 w θ T - Lsum1 w θ T‖ ≤ ∑ k ∈ Krange θ T, |bcoef θ T k| * D := by
    unfold Jne1 Lsum1
    rw [← Finset.sum_sub_distrib]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k hk' => ?_)
    rw [← mul_sub, norm_mul, Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (hk k hk') (abs_nonneg _)
  have hexp : θ + (θ * ε + (1 / 2 + ε)) ≤ 7 / 8 + θ / 4 := by
    rw [hε]
    nlinarith [sq_nonneg (θ - 1 / 2)]
  calc ‖Jne1 w θ T - Lsum1 w θ T‖ ≤ ∑ k ∈ Krange θ T, |bcoef θ T k| * D := hsum
    _ = (∑ k ∈ Krange θ T, |bcoef θ T k|) * D := by rw [Finset.sum_mul]
    _ ≤ T ^ θ * D := mul_le_mul_of_nonneg_right (sum_abs_bcoef_le hθ hT1) hD0
    _ = max C₁ 0 * max C₂ 0 * T ^ (θ + (θ * ε + (1 / 2 + ε))) * Real.log T := by
        rw [hD, Real.rpow_add hT0 θ]
        ring
    _ ≤ max C₁ 0 * max C₂ 0 * T ^ (7 / 8 + θ / 4) * Real.log T := by
        have := Real.rpow_le_rpow_of_exponent_le hT1.le hexp
        gcongr

end BHB.Red
end
end Src_BHB_Red_Lin1

section Src_BHB_Red_S2DecompAux1

open MeasureTheory Complex
open scoped BigOperators ArithmeticFunction Real

noncomputable section

namespace BHB.Red.S2DAux

theorem sum4_swap {α : Type*} [AddCommMonoid α] (A B : Finset ℕ) (G : ℕ → ℕ → ℕ → ℕ → α) :
    ∑ a ∈ A, ∑ b ∈ B, ∑ c ∈ A, ∑ d ∈ B, G a b c d
      = ∑ a ∈ A, ∑ b ∈ B, ∑ c ∈ A, ∑ d ∈ B, G c d a b := by
  calc ∑ a ∈ A, ∑ b ∈ B, ∑ c ∈ A, ∑ d ∈ B, G a b c d
      = ∑ a ∈ A, ∑ c ∈ A, ∑ b ∈ B, ∑ d ∈ B, G a b c d :=
        Finset.sum_congr rfl fun a _ => Finset.sum_comm
    _ = ∑ c ∈ A, ∑ a ∈ A, ∑ b ∈ B, ∑ d ∈ B, G a b c d := Finset.sum_comm
    _ = ∑ c ∈ A, ∑ a ∈ A, ∑ d ∈ B, ∑ b ∈ B, G a b c d :=
        Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun a _ => Finset.sum_comm
    _ = ∑ c ∈ A, ∑ d ∈ B, ∑ a ∈ A, ∑ b ∈ B, G a b c d :=
        Finset.sum_congr rfl fun c _ => Finset.sum_comm

theorem sum4_congr {α : Type*} [AddCommMonoid α] {A B : Finset ℕ} {F G : ℕ → ℕ → ℕ → ℕ → α}
    (h : ∀ a ∈ A, ∀ b ∈ B, ∀ c ∈ A, ∀ d ∈ B, F a b c d = G a b c d) :
    ∑ a ∈ A, ∑ b ∈ B, ∑ c ∈ A, ∑ d ∈ B, F a b c d
      = ∑ a ∈ A, ∑ b ∈ B, ∑ c ∈ A, ∑ d ∈ B, G a b c d :=
  Finset.sum_congr rfl fun a ha => Finset.sum_congr rfl fun b hb =>
    Finset.sum_congr rfl fun c hc => Finset.sum_congr rfl fun d hd => h a ha b hb c hc d hd

theorem sum2_mul_sum2 {α : Type*} [NonUnitalNonAssocSemiring α] (A B : Finset ℕ)
    (f g : ℕ → ℕ → α) :
    (∑ a ∈ A, ∑ b ∈ B, f a b) * (∑ c ∈ A, ∑ d ∈ B, g c d)
      = ∑ a ∈ A, ∑ b ∈ B, ∑ c ∈ A, ∑ d ∈ B, f a b * g c d := by
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [Finset.mul_sum]

theorem sum4_lin {α : Type*} [NonUnitalNonAssocSemiring α] (A B : Finset ℕ) (x y : α)
    (F G : ℕ → ℕ → ℕ → ℕ → α) :
    ∑ a ∈ A, ∑ b ∈ B, ∑ c ∈ A, ∑ d ∈ B, (x * F a b c d + y * G a b c d)
      = x * ∑ a ∈ A, ∑ b ∈ B, ∑ c ∈ A, ∑ d ∈ B, F a b c d
        + y * ∑ a ∈ A, ∑ b ∈ B, ∑ c ∈ A, ∑ d ∈ B, G a b c d := by
  simp only [Finset.sum_add_distrib, Finset.mul_sum]

theorem one_le_of_mem_Mrange {X : ℝ} {m : ℕ} (hm : m ∈ Mrange X) : 1 ≤ m :=
  (Finset.mem_Icc.mp hm).1

theorem one_le_mul_of_mem {θ T X : ℝ} {k m : ℕ} (hk : k ∈ Krange θ T) (hm : m ∈ Mrange X) :
    1 ≤ m * k :=
  Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero
    (Nat.one_le_iff_ne_zero.mp (one_le_of_mem_Mrange hm))
    (Nat.one_le_iff_ne_zero.mp (one_le_of_mem_Krange hk)))

theorem cast_mul_pos_of_mem {θ T X : ℝ} {k m : ℕ} (hk : k ∈ Krange θ T) (hm : m ∈ Mrange X) :
    (0 : ℝ) < (m : ℝ) * k := by
  have h1 : (0 : ℝ) < m := by exact_mod_cast one_le_of_mem_Mrange hm
  have h2 : (0 : ℝ) < k := by exact_mod_cast one_le_of_mem_Krange hk
  positivity

theorem Ztr_eq_sum (θ T : ℝ) (s : ℂ) :
    Ztr θ T s = ∑ k ∈ Krange θ T, ∑ m ∈ Mrange (Xtr T),
      (cco θ T k m : ℂ) * ((m * k : ℕ) : ℂ) ^ (-s) := by
  unfold Ztr Dtr Bmol
  rw [Finset.sum_mul_sum, Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun m _ => ?_
  unfold cco
  rw [Nat.cast_mul, Complex.natCast_mul_natCast_cpow]
  push_cast
  ring

theorem Ztr_zero (θ T : ℝ) :
    Ztr θ T 0 = ∑ k ∈ Krange θ T, ∑ m ∈ Mrange (Xtr T), (cco θ T k m : ℂ) := by
  rw [Ztr_eq_sum]
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun m _ => ?_
  rw [neg_zero, Complex.cpow_zero, mul_one]

theorem Ztr_one (θ T : ℝ) :
    Ztr θ T 1 = ∑ k ∈ Krange θ T, ∑ m ∈ Mrange (Xtr T),
      (cco θ T k m : ℂ) / ((m : ℂ) * (k : ℂ)) := by
  rw [Ztr_eq_sum]
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun m _ => ?_
  rw [Complex.cpow_neg_one, Nat.cast_mul, div_eq_mul_inv]

theorem normSq_Ztr_eq (θ T : ℝ) (s : ℂ) :
    ((‖Ztr θ T s‖ ^ 2 : ℝ) : ℂ) = ∑ k₁ ∈ Krange θ T, ∑ m₁ ∈ Mrange (Xtr T),
      ∑ k₂ ∈ Krange θ T, ∑ m₂ ∈ Mrange (Xtr T),
        ((cco θ T k₁ m₁ * cco θ T k₂ m₂ : ℝ) : ℂ) *
          (((m₁ * k₁ : ℕ) : ℂ) ^ (-s) * (starRingEnd ℂ) (((m₂ * k₂ : ℕ) : ℂ) ^ (-s))) := by
  have h : ((‖Ztr θ T s‖ ^ 2 : ℝ) : ℂ) = Ztr θ T s * (starRingEnd ℂ) (Ztr θ T s) := by
    rw [Complex.mul_conj']
    push_cast
    rfl
  rw [h, Ztr_eq_sum]
  simp only [map_sum, map_mul, Complex.conj_ofReal]
  rw [sum2_mul_sum2]
  refine Finset.sum_congr rfl fun k₁ _ => Finset.sum_congr rfl fun m₁ _ =>
    Finset.sum_congr rfl fun k₂ _ => Finset.sum_congr rfl fun m₂ _ => ?_
  push_cast
  ring

theorem cpow_mul_conj_line {N₁ N₂ : ℕ} (h1 : 1 ≤ N₁) (h2 : 1 ≤ N₂) (r : ℝ) :
    (N₁ : ℂ) ^ (-(1 / 2 + (r : ℂ) * I)) * (starRingEnd ℂ) ((N₂ : ℂ) ^ (-(1 / 2 + (r : ℂ) * I)))
      = (((Real.sqrt ((N₁ : ℝ) * N₂))⁻¹ : ℝ) : ℂ)
        * cexp (-(I * (r : ℂ) * (Real.log ((N₁ : ℝ) / N₂) : ℂ))) := by
  have hN1 : (0 : ℝ) < N₁ := by exact_mod_cast h1
  have hN2 : (0 : ℝ) < N₂ := by exact_mod_cast h2
  have hc1 : (N₁ : ℂ) ≠ 0 := by exact_mod_cast hN1.ne'
  have hc2 : (N₂ : ℂ) ≠ 0 := by exact_mod_cast hN2.ne'
  have hs : (Real.sqrt ((N₁ : ℝ) * N₂))⁻¹ = Real.exp (-((Real.log N₁ + Real.log N₂) / 2)) := by
    rw [← Real.log_mul hN1.ne' hN2.ne', Real.exp_neg, Real.exp_half,
      Real.exp_log (by positivity)]
  rw [Complex.cpow_def_of_ne_zero hc1, Complex.cpow_def_of_ne_zero hc2, ← Complex.exp_conj,
    ← Complex.exp_add, ← Complex.natCast_log, ← Complex.natCast_log, hs, Complex.ofReal_exp,
    ← Complex.exp_add, Real.log_div hN1.ne' hN2.ne']
  congr 1
  simp only [map_mul, map_neg, map_add, map_div₀, map_one, map_ofNat, Complex.conj_ofReal,
    Complex.conj_I]
  push_cast
  ring

theorem S2D_eq_sum (hRH : RiemannHypothesis) (w : Weight) (θ : ℝ) {T : ℝ} (hT : 0 < T) :
    (S2D w.h θ T : ℂ) = ∑ k₁ ∈ Krange θ T, ∑ m₁ ∈ Mrange (Xtr T),
      ∑ k₂ ∈ Krange θ T, ∑ m₂ ∈ Mrange (Xtr T),
        ((cco θ T k₁ m₁ * cco θ T k₂ m₂ / Real.sqrt (((m₁ : ℝ) * k₁) * ((m₂ : ℝ) * k₂)) : ℝ) : ℂ)
          * Kx w.h T (((m₁ * k₁ : ℕ) : ℝ) / ((m₂ * k₂ : ℕ) : ℝ)) := by
  unfold S2D
  rw [Complex.ofReal_tsum]
  have hq : ∀ k₁ ∈ Krange θ T, ∀ m₁ ∈ Mrange (Xtr T), ∀ k₂ ∈ Krange θ T,
      ∀ m₂ ∈ Mrange (Xtr T),
      HasSum (fun ρ : Zeta23.zetaZeroConfig.carrier =>
        ((cco θ T k₁ m₁ * cco θ T k₂ m₂ : ℝ) : ℂ) *
          ((Zeta23.zeroMult ρ : ℂ) * (((m₁ * k₁ : ℕ) : ℂ) ^ (-(ρ : ℂ))
            * (starRingEnd ℂ) (((m₂ * k₂ : ℕ) : ℂ) ^ (-(ρ : ℂ))))
            * (w.h ((ρ : ℂ).im / T) : ℂ)))
        (((cco θ T k₁ m₁ * cco θ T k₂ m₂ / Real.sqrt (((m₁ : ℝ) * k₁) * ((m₂ : ℝ) * k₂)) : ℝ) : ℂ)
          * Kx w.h T (((m₁ * k₁ : ℕ) : ℝ) / ((m₂ * k₂ : ℕ) : ℝ))) := by
    intro k₁ hk₁ m₁ hm₁ k₂ hk₂ m₂ hm₂
    obtain ⟨hs, he⟩ := zsum_cpow_mul_conj hRH w hT (one_le_mul_of_mem hk₁ hm₁)
      (one_le_mul_of_mem hk₂ hm₂)
    have he' : ∑' ρ : Zeta23.zetaZeroConfig.carrier,
        (Zeta23.zeroMult ρ : ℂ) * (((m₁ * k₁ : ℕ) : ℂ) ^ (-(ρ : ℂ))
            * (starRingEnd ℂ) (((m₂ * k₂ : ℕ) : ℂ) ^ (-(ρ : ℂ))))
            * (w.h ((ρ : ℂ).im / T) : ℂ)
        = (((Real.sqrt (((m₁ * k₁ : ℕ) : ℝ) * ((m₂ * k₂ : ℕ) : ℝ)))⁻¹ : ℝ) : ℂ)
          * Kx w.h T (((m₁ * k₁ : ℕ) : ℝ) / ((m₂ * k₂ : ℕ) : ℝ)) := he
    have h3 := hs.hasSum.mul_left ((cco θ T k₁ m₁ * cco θ T k₂ m₂ : ℝ) : ℂ)
    rw [he'] at h3
    have e : ((cco θ T k₁ m₁ * cco θ T k₂ m₂ / Real.sqrt (((m₁ : ℝ) * k₁) * ((m₂ : ℝ) * k₂)) : ℝ) : ℂ)
          * Kx w.h T (((m₁ * k₁ : ℕ) : ℝ) / ((m₂ * k₂ : ℕ) : ℝ))
        = ((cco θ T k₁ m₁ * cco θ T k₂ m₂ : ℝ) : ℂ)
          * ((((Real.sqrt (((m₁ * k₁ : ℕ) : ℝ) * ((m₂ * k₂ : ℕ) : ℝ)))⁻¹ : ℝ) : ℂ)
            * Kx w.h T (((m₁ * k₁ : ℕ) : ℝ) / ((m₂ * k₂ : ℕ) : ℝ))) := by
      rw [div_eq_mul_inv, Complex.ofReal_mul, mul_assoc, Nat.cast_mul, Nat.cast_mul]
    rw [e]
    exact h3
  have hsum := hasSum_sum (fun k₁ hk₁ => hasSum_sum (fun m₁ hm₁ => hasSum_sum (fun k₂ hk₂ =>
    hasSum_sum (fun m₂ hm₂ => hq k₁ hk₁ m₁ hm₁ k₂ hk₂ m₂ hm₂))))
  rw [← hsum.tsum_eq]
  refine tsum_congr fun ρ => ?_
  rw [Complex.ofReal_mul, Complex.ofReal_mul, normSq_Ztr_eq]
  simp only [Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun k₁ _ => Finset.sum_congr rfl fun m₁ _ =>
    Finset.sum_congr rfl fun k₂ _ => Finset.sum_congr rfl fun m₂ _ => ?_
  push_cast
  ring

theorem sqrt_div_div_sqrt_mul {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    (Real.sqrt (a * b))⁻¹ * Real.sqrt (a / b) = b⁻¹ := by
  have hsa : 0 < Real.sqrt a := Real.sqrt_pos.mpr ha
  have hsb : 0 < Real.sqrt b := Real.sqrt_pos.mpr hb
  have e : b = Real.sqrt b * Real.sqrt b := (Real.mul_self_sqrt hb.le).symm
  rw [Real.sqrt_div ha.le, Real.sqrt_mul ha.le]
  nth_rewrite 3 [e]
  field_simp

theorem inv_sqrt_mul_div_sqrt_div {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    (Real.sqrt (a * b))⁻¹ / Real.sqrt (a / b) = a⁻¹ := by
  have hsa : 0 < Real.sqrt a := Real.sqrt_pos.mpr ha
  have hsb : 0 < Real.sqrt b := Real.sqrt_pos.mpr hb
  have e : a = Real.sqrt a * Real.sqrt a := (Real.mul_self_sqrt ha.le).symm
  rw [Real.sqrt_div ha.le, Real.sqrt_mul ha.le]
  nth_rewrite 3 [e]
  field_simp

theorem pole_sum (w : Weight) (θ T : ℝ) :
    ∑ k₁ ∈ Krange θ T, ∑ m₁ ∈ Mrange (Xtr T), ∑ k₂ ∈ Krange θ T, ∑ m₂ ∈ Mrange (Xtr T),
        ((cco θ T k₁ m₁ * cco θ T k₂ m₂ / Real.sqrt (((m₁ : ℝ) * k₁) * ((m₂ : ℝ) * k₂)) : ℝ) : ℂ)
          * (Hc w (I / (2 * T))
              * (Real.sqrt (((m₁ * k₁ : ℕ) : ℝ) / ((m₂ * k₂ : ℕ) : ℝ)) : ℂ)
            + Hc w (-I / (2 * T))
              / (Real.sqrt (((m₁ * k₁ : ℕ) : ℝ) / ((m₂ * k₂ : ℕ) : ℝ)) : ℂ))
      = P2 w θ T := by
  have hterm : ∀ k₁ ∈ Krange θ T, ∀ m₁ ∈ Mrange (Xtr T), ∀ k₂ ∈ Krange θ T,
      ∀ m₂ ∈ Mrange (Xtr T),
      ((cco θ T k₁ m₁ * cco θ T k₂ m₂ / Real.sqrt (((m₁ : ℝ) * k₁) * ((m₂ : ℝ) * k₂)) : ℝ) : ℂ)
          * (Hc w (I / (2 * T))
              * (Real.sqrt (((m₁ * k₁ : ℕ) : ℝ) / ((m₂ * k₂ : ℕ) : ℝ)) : ℂ)
            + Hc w (-I / (2 * T))
              / (Real.sqrt (((m₁ * k₁ : ℕ) : ℝ) / ((m₂ * k₂ : ℕ) : ℝ)) : ℂ))
        = Hc w (I / (2 * T))
            * ((cco θ T k₁ m₁ : ℂ) * ((cco θ T k₂ m₂ : ℂ) / ((m₂ : ℂ) * (k₂ : ℂ))))
          + Hc w (-I / (2 * T))
            * ((cco θ T k₂ m₂ : ℂ) * ((cco θ T k₁ m₁ : ℂ) / ((m₁ : ℂ) * (k₁ : ℂ)))) := by
    intro k₁ hk₁ m₁ hm₁ k₂ hk₂ m₂ hm₂
    have ha := cast_mul_pos_of_mem hk₁ hm₁
    have hb := cast_mul_pos_of_mem hk₂ hm₂
    have e1 := sqrt_div_div_sqrt_mul ha hb
    have e2 := inv_sqrt_mul_div_sqrt_div ha hb
    have e1c : (((Real.sqrt (((m₁ : ℝ) * k₁) * ((m₂ : ℝ) * k₂)))⁻¹ : ℝ) : ℂ)
        * (Real.sqrt (((m₁ : ℝ) * k₁) / ((m₂ : ℝ) * k₂)) : ℂ) = ((m₂ : ℂ) * (k₂ : ℂ))⁻¹ := by
      rw [← Complex.ofReal_mul, e1]
      push_cast
      rfl
    have e2c : (((Real.sqrt (((m₁ : ℝ) * k₁) * ((m₂ : ℝ) * k₂)))⁻¹ : ℝ) : ℂ)
        / (Real.sqrt (((m₁ : ℝ) * k₁) / ((m₂ : ℝ) * k₂)) : ℂ) = ((m₁ : ℂ) * (k₁ : ℂ))⁻¹ := by
      rw [← Complex.ofReal_div, e2]
      push_cast
      rfl
    rw [Nat.cast_mul, Nat.cast_mul, div_eq_mul_inv, Complex.ofReal_mul, Complex.ofReal_mul]
    calc (↑(cco θ T k₁ m₁) * ↑(cco θ T k₂ m₂)
            * (((Real.sqrt (((m₁ : ℝ) * k₁) * ((m₂ : ℝ) * k₂)))⁻¹ : ℝ) : ℂ))
          * (Hc w (I / (2 * T)) * (Real.sqrt (((m₁ : ℝ) * k₁) / ((m₂ : ℝ) * k₂)) : ℂ)
            + Hc w (-I / (2 * T)) / (Real.sqrt (((m₁ : ℝ) * k₁) / ((m₂ : ℝ) * k₂)) : ℂ))
        = Hc w (I / (2 * T)) * ((cco θ T k₁ m₁ : ℂ) * ((cco θ T k₂ m₂ : ℂ)
            * ((((Real.sqrt (((m₁ : ℝ) * k₁) * ((m₂ : ℝ) * k₂)))⁻¹ : ℝ) : ℂ)
              * (Real.sqrt (((m₁ : ℝ) * k₁) / ((m₂ : ℝ) * k₂)) : ℂ))))
          + Hc w (-I / (2 * T)) * ((cco θ T k₂ m₂ : ℂ) * ((cco θ T k₁ m₁ : ℂ)
            * ((((Real.sqrt (((m₁ : ℝ) * k₁) * ((m₂ : ℝ) * k₂)))⁻¹ : ℝ) : ℂ)
              / (Real.sqrt (((m₁ : ℝ) * k₁) / ((m₂ : ℝ) * k₂)) : ℂ)))) := by ring
      _ = _ := by
          rw [e1c, e2c]
          ring
  rw [sum4_congr hterm, sum4_lin,
    sum4_swap (Krange θ T) (Mrange (Xtr T))
    (fun k₁ m₁ k₂ m₂ => (cco θ T k₂ m₂ : ℂ) * ((cco θ T k₁ m₁ : ℂ) / ((m₁ : ℂ) * (k₁ : ℂ))))]
  unfold P2
  rw [Ztr_zero, Ztr_one, mul_assoc, sum2_mul_sum2]
  ring

theorem M2tr_integrand_eq (w : Weight) (θ T : ℝ) (r : ℝ) :
    ((w.h (r / T) * Zeta23.EF.gammaBracket r * ‖Ztr θ T (1 / 2 + (r : ℂ) * I)‖ ^ 2 : ℝ) : ℂ)
      = ∑ k₁ ∈ Krange θ T, ∑ m₁ ∈ Mrange (Xtr T), ∑ k₂ ∈ Krange θ T, ∑ m₂ ∈ Mrange (Xtr T),
        ((cco θ T k₁ m₁ * cco θ T k₂ m₂ / Real.sqrt (((m₁ : ℝ) * k₁) * ((m₂ : ℝ) * k₂)) : ℝ) : ℂ)
          * ((w.h (r / T) : ℂ)
            * cexp (-(I * (r : ℂ) * (Real.log (((m₁ * k₁ : ℕ) : ℝ) / ((m₂ * k₂ : ℕ) : ℝ)) : ℂ)))
            * (Zeta23.EF.gammaBracket r : ℂ)) := by
  rw [Complex.ofReal_mul, normSq_Ztr_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k₁ hk₁ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun m₁ hm₁ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun k₂ hk₂ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun m₂ hm₂ => ?_
  rw [cpow_mul_conj_line (one_le_mul_of_mem hk₁ hm₁) (one_le_mul_of_mem hk₂ hm₂)]
  push_cast
  ring

theorem Gam_sum (w : Weight) (θ : ℝ) {T : ℝ} (hT : 0 < T) :
    ∑ k₁ ∈ Krange θ T, ∑ m₁ ∈ Mrange (Xtr T), ∑ k₂ ∈ Krange θ T, ∑ m₂ ∈ Mrange (Xtr T),
        ((cco θ T k₁ m₁ * cco θ T k₂ m₂ / Real.sqrt (((m₁ : ℝ) * k₁) * ((m₂ : ℝ) * k₂)) : ℝ) : ℂ)
          * Gam w T (((m₁ * k₁ : ℕ) : ℝ) / ((m₂ * k₂ : ℕ) : ℝ))
      = (M2tr w.h θ T : ℂ) := by
  unfold M2tr
  rw [Complex.ofReal_mul, ← integral_complex_ofReal]
  simp only [M2tr_integrand_eq]
  have hint : ∀ (c : ℂ) (x : ℝ), Integrable (fun r : ℝ => c * ((w.h (r / T) : ℂ)
      * cexp (-(I * (r : ℂ) * (Real.log x : ℂ))) * (Zeta23.EF.gammaBracket r : ℂ))) :=
    fun c x => (integrable_Gam w hT x).const_mul c
  rw [integral_finsetSum _ fun k₁ _ => integrable_finsetSum _ fun m₁ _ =>
    integrable_finsetSum _ fun k₂ _ => integrable_finsetSum _ fun m₂ _ => hint _ _]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun k₁ _ => ?_
  rw [integral_finsetSum _ fun m₁ _ =>
    integrable_finsetSum _ fun k₂ _ => integrable_finsetSum _ fun m₂ _ => hint _ _]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun m₁ _ => ?_
  rw [integral_finsetSum _ fun k₂ _ => integrable_finsetSum _ fun m₂ _ => hint _ _]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun k₂ _ => ?_
  rw [integral_finsetSum _ fun m₂ _ => hint _ _]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun m₂ _ => ?_
  rw [integral_const_mul]
  unfold Gam
  push_cast
  ring

theorem k_packet_eq_zero (w : Weight) {T : ℝ} (hT : 0 < T) (c : ℝ) {n : ℕ}
    (hn : Real.exp (w.kappa / T + |c|) < n) :
    w.k (T * (Real.log n + c)) = 0 ∧ w.k (T * (-Real.log n + c)) = 0 := by
  have hn0 : (0 : ℝ) < n := (Real.exp_pos _).trans hn
  have hlog : w.kappa / T + |c| < Real.log n := (Real.lt_log_iff_exp_lt hn0).mpr hn
  have hκ : w.kappa < T * (Real.log n - |c|) := by
    have h1 : w.kappa / T < Real.log n - |c| := by linarith
    rw [div_lt_iff₀ hT] at h1
    linarith
  have hc1 := neg_abs_le c
  have hc2 := le_abs_self c
  constructor
  · by_contra hne
    have h1 := w.k_supp _ hne
    rw [abs_mul, abs_of_pos hT] at h1
    have h2 : Real.log n - |c| ≤ |Real.log n + c| := by
      calc Real.log n - |c| ≤ Real.log n + c := by linarith
        _ ≤ |Real.log n + c| := le_abs_self _
    have h3 : T * (Real.log n - |c|) ≤ T * |Real.log n + c| :=
      mul_le_mul_of_nonneg_left h2 hT.le
    linarith
  · by_contra hne
    have h1 := w.k_supp _ hne
    rw [abs_mul, abs_of_pos hT] at h1
    have h2 : Real.log n - |c| ≤ |-Real.log n + c| := by
      calc Real.log n - |c| ≤ -(-Real.log n + c) := by linarith
        _ ≤ |-Real.log n + c| := neg_le_abs _
    have h3 : T * (Real.log n - |c|) ≤ T * |-Real.log n + c| :=
      mul_le_mul_of_nonneg_left h2 hT.le
    linarith

theorem summable_packet_plus (w : Weight) {T : ℝ} (hT : 0 < T) (x : ℝ) (a : ℕ → ℂ) :
    Summable (fun n : ℕ => a n * Fpk w T x (Real.log n)) := by
  refine summable_of_ne_finset_zero
    (s := Finset.range (⌊Real.exp (w.kappa / T + |Real.log x|)⌋₊ + 1)) fun n hn => ?_
  rw [Finset.mem_range, not_lt, Nat.add_one_le_iff] at hn
  have h1 : Real.exp (w.kappa / T + |Real.log x|) < n := (Nat.floor_lt (Real.exp_pos _).le).mp hn
  unfold Fpk
  rw [(k_packet_eq_zero w hT (Real.log x) h1).1, mul_zero, mul_zero]

theorem summable_packet_minus (w : Weight) {T : ℝ} (hT : 0 < T) (x : ℝ) (a : ℕ → ℂ) :
    Summable (fun n : ℕ => a n * Fpk w T x (-Real.log n)) := by
  refine summable_of_ne_finset_zero
    (s := Finset.range (⌊Real.exp (w.kappa / T + |Real.log x|)⌋₊ + 1)) fun n hn => ?_
  rw [Finset.mem_range, not_lt, Nat.add_one_le_iff] at hn
  have h1 : Real.exp (w.kappa / T + |Real.log x|) < n := (Nat.floor_lt (Real.exp_pos _).le).mp hn
  unfold Fpk
  rw [(k_packet_eq_zero w hT (Real.log x) h1).2, mul_zero, mul_zero]

theorem Pside_split (w : Weight) {T : ℝ} (hT : 0 < T) (x : ℝ) :
    Pside w T x = (∑' n : ℕ, ((Λ n / Real.sqrt n : ℝ) : ℂ) * Fpk w T x (Real.log n))
      + ∑' n : ℕ, ((Λ n / Real.sqrt n : ℝ) : ℂ) * Fpk w T x (-Real.log n) := by
  unfold Pside
  rw [← (summable_packet_plus w hT x _).tsum_add (summable_packet_minus w hT x _)]
  refine tsum_congr fun n => ?_
  rw [mul_add]

theorem packet_plus_term (w : Weight) (T : ℝ) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (n : ℕ) :
    (((Real.sqrt (a * b))⁻¹ : ℝ) : ℂ)
        * (((Λ n / Real.sqrt n : ℝ) : ℂ) * Fpk w T (a / b) (Real.log n))
      = ((Λ n / Real.sqrt (a * b * n) : ℝ) : ℂ)
        * ((T : ℂ) * w.k (T * Real.log ((n : ℝ) * a / b))) := by
  rcases Nat.eq_zero_or_pos n with hn | hn
  · subst hn
    simp
  · have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    have e1 : Real.log ((n : ℝ) * a / b) = Real.log n + Real.log (a / b) := by
      rw [mul_div_assoc, Real.log_mul hn'.ne' (div_pos ha hb).ne']
    have e2 : Λ n / Real.sqrt (a * b * n) = (Real.sqrt (a * b))⁻¹ * (Λ n / Real.sqrt n) := by
      rw [Real.sqrt_mul (mul_pos ha hb).le, div_eq_mul_inv, mul_inv, div_eq_mul_inv]
      ring
    unfold Fpk
    rw [e1, e2, Complex.ofReal_mul, mul_assoc]

theorem packet_minus_term (w : Weight) (T : ℝ) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (n : ℕ) :
    (((Real.sqrt (a * b))⁻¹ : ℝ) : ℂ)
        * (((Λ n / Real.sqrt n : ℝ) : ℂ) * Fpk w T (a / b) (-Real.log n))
      = ((Λ n / Real.sqrt (b * a * n) : ℝ) : ℂ)
        * ((T : ℂ) * (starRingEnd ℂ) (w.k (T * Real.log ((n : ℝ) * b / a)))) := by
  rcases Nat.eq_zero_or_pos n with hn | hn
  · subst hn
    simp
  · have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    have e1 : T * (-Real.log n + Real.log (a / b)) = -(T * Real.log ((n : ℝ) * b / a)) := by
      rw [mul_div_assoc, Real.log_mul hn'.ne' (div_pos hb ha).ne', Real.log_div ha.ne' hb.ne',
        Real.log_div hb.ne' ha.ne']
      ring
    have e2 : Λ n / Real.sqrt (b * a * n) = (Real.sqrt (a * b))⁻¹ * (Λ n / Real.sqrt n) := by
      rw [mul_comm b a, Real.sqrt_mul (mul_pos ha hb).le, div_eq_mul_inv, mul_inv,
        div_eq_mul_inv]
      ring
    unfold Fpk
    rw [e1, k_neg, e2, Complex.ofReal_mul, mul_assoc]

def S2term (w : Weight) (θ T : ℝ) (k₁ m₁ k₂ m₂ : ℕ) : ℂ :=
  ((cco θ T k₁ m₁ * cco θ T k₂ m₂ : ℝ) : ℂ) *
    ∑' n : ℕ, ((Λ n / Real.sqrt ((m₁ : ℝ) * k₁ * m₂ * k₂ * n) : ℝ) : ℂ)
      * ((T : ℂ) * w.k (T * Real.log ((n : ℝ) * m₁ * k₁ / (m₂ * k₂))))

theorem S2main_eq_sum_S2term (w : Weight) (θ T : ℝ) :
    S2main w θ T = ∑ k₁ ∈ Krange θ T, ∑ m₁ ∈ Mrange (Xtr T), ∑ k₂ ∈ Krange θ T,
      ∑ m₂ ∈ Mrange (Xtr T), S2term w θ T k₁ m₁ k₂ m₂ := rfl

theorem conj_S2term (w : Weight) (θ T : ℝ) (k₁ m₁ k₂ m₂ : ℕ) :
    (starRingEnd ℂ) (S2term w θ T k₁ m₁ k₂ m₂)
      = ((cco θ T k₁ m₁ * cco θ T k₂ m₂ : ℝ) : ℂ) *
        ∑' n : ℕ, ((Λ n / Real.sqrt ((m₁ : ℝ) * k₁ * m₂ * k₂ * n) : ℝ) : ℂ)
          * ((T : ℂ) * (starRingEnd ℂ) (w.k (T * Real.log ((n : ℝ) * m₁ * k₁ / (m₂ * k₂))))) := by
  unfold S2term
  rw [map_mul, Complex.conj_ofReal, Complex.conj_tsum]
  congr 1
  refine tsum_congr fun n => ?_
  rw [map_mul, map_mul, Complex.conj_ofReal, Complex.conj_ofReal]

theorem Pside_sum (w : Weight) (θ : ℝ) {T : ℝ} (hT : 0 < T) :
    ∑ k₁ ∈ Krange θ T, ∑ m₁ ∈ Mrange (Xtr T), ∑ k₂ ∈ Krange θ T, ∑ m₂ ∈ Mrange (Xtr T),
        ((cco θ T k₁ m₁ * cco θ T k₂ m₂ / Real.sqrt (((m₁ : ℝ) * k₁) * ((m₂ : ℝ) * k₂)) : ℝ) : ℂ)
          * Pside w T (((m₁ * k₁ : ℕ) : ℝ) / ((m₂ * k₂ : ℕ) : ℝ))
      = S2main w θ T + (starRingEnd ℂ) (S2main w θ T) := by
  have hterm : ∀ k₁ ∈ Krange θ T, ∀ m₁ ∈ Mrange (Xtr T), ∀ k₂ ∈ Krange θ T,
      ∀ m₂ ∈ Mrange (Xtr T),
      ((cco θ T k₁ m₁ * cco θ T k₂ m₂ / Real.sqrt (((m₁ : ℝ) * k₁) * ((m₂ : ℝ) * k₂)) : ℝ) : ℂ)
          * Pside w T (((m₁ * k₁ : ℕ) : ℝ) / ((m₂ * k₂ : ℕ) : ℝ))
        = S2term w θ T k₁ m₁ k₂ m₂ + (starRingEnd ℂ) (S2term w θ T k₂ m₂ k₁ m₁) := by
    intro k₁ hk₁ m₁ hm₁ k₂ hk₂ m₂ hm₂
    have ha := cast_mul_pos_of_mem hk₁ hm₁
    have hb := cast_mul_pos_of_mem hk₂ hm₂
    rw [Nat.cast_mul, Nat.cast_mul, Pside_split w hT, conj_S2term, div_eq_mul_inv,
      Complex.ofReal_mul, mul_assoc, mul_add, mul_add]
    congr 1
    · unfold S2term
      congr 1
      rw [← tsum_mul_left (α := ℂ)]
      refine tsum_congr fun n => ?_
      rw [packet_plus_term w T ha hb n]
      have e3 : (m₁ : ℝ) * k₁ * m₂ * k₂ * n = (m₁ : ℝ) * k₁ * ((m₂ : ℝ) * k₂) * n := by ring
      have e4 : (n : ℝ) * m₁ * k₁ / (m₂ * k₂) = (n : ℝ) * ((m₁ : ℝ) * k₁) / (m₂ * k₂) := by ring
      rw [e3, e4]
    · rw [mul_comm (cco θ T k₂ m₂) (cco θ T k₁ m₁)]
      congr 1
      rw [← tsum_mul_left (α := ℂ)]
      refine tsum_congr fun n => ?_
      rw [packet_minus_term w T ha hb n]
      have e3 : (m₂ : ℝ) * k₂ * m₁ * k₁ * n = (m₂ : ℝ) * k₂ * ((m₁ : ℝ) * k₁) * n := by ring
      have e4 : (n : ℝ) * m₂ * k₂ / (m₁ * k₁) = (n : ℝ) * ((m₂ : ℝ) * k₂) / (m₁ * k₁) := by ring
      rw [e3, e4]
  rw [sum4_congr hterm]
  simp only [Finset.sum_add_distrib]
  rw [sum4_swap (Krange θ T) (Mrange (Xtr T))
    (fun k₁ m₁ k₂ m₂ => (starRingEnd ℂ) (S2term w θ T k₂ m₂ k₁ m₁)), S2main_eq_sum_S2term]
  simp only [map_sum]

end BHB.Red.S2DAux
end
end Src_BHB_Red_S2DecompAux1
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
