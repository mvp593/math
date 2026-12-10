/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
-- Public proof by Kristian Muri Knausgård, adapted to this package. See NOTICE.
import Submission.PublicKnausgard.Part23
import Lean
section Src_Distinct67_WPA_Fourier

open MeasureTheory Filter Complex
open scoped BigOperators Real ComplexOrder

noncomputable section

namespace Distinct67

namespace WPA

theorem norm_le_var_of {f : ℝ → ℂ} (hf : BoundedVariationOn f Set.univ) {R : ℝ}
    (hs : ∀ z, f z ≠ 0 → |z| ≤ R) (x : ℝ) : ‖f x‖ ≤ (eVariationOn f Set.univ).toReal := by
  have h0 : f (|R| + 1) = 0 := by
    by_contra h
    have := hs _ h
    rw [abs_of_pos (by positivity)] at this
    linarith [le_abs_self R]
  have := hf.dist_le (Set.mem_univ x) (Set.mem_univ (|R| + 1))
  rwa [h0, dist_zero_right] at this

theorem integrable_of_bv {f : ℝ → ℂ} (hf : BoundedVariationOn f Set.univ) (hm : Measurable f) {R : ℝ}
    (hs : ∀ z, f z ≠ 0 → |z| ≤ R) : Integrable f := by
  have hsub : Function.support f ⊆ Set.Icc (-R) R := fun z hz => abs_le.mp (hs z hz)
  rw [← integrableOn_iff_integrable_of_support_subset hsub]
  exact Measure.integrableOn_of_bounded (by simp [Real.volume_Icc]) hm.aestronglyMeasurable
    (ae_of_all _ fun x => norm_le_var_of hf hs x)

theorem iint_of_bdd {G : ℝ → ℝ} (hG : Measurable G) {B : ℝ} (hb : ∀ z, |G z| ≤ B) (a b : ℝ) :
    IntervalIntegrable G volume a b :=
  (Measure.integrableOn_of_bounded (μ := volume) (s := Set.uIcc a b) (M := B)
    (by rw [Set.uIcc]; simp [Real.volume_Icc]) hG.aestronglyMeasurable
    (ae_of_all _ fun z => by rw [Real.norm_eq_abs]; exact hb z)).intervalIntegrable

theorem sum_norm_sub_le_var {f : ℝ → ℂ} (hf : BoundedVariationOn f Set.univ) (t h : ℝ) (hh : 0 ≤ h)
    (n : ℕ) : ∑ i ∈ Finset.range n, ‖f (t + (i + 1 : ℕ) * h) - f (t + i * h)‖ ≤
      (eVariationOn f Set.univ).toReal := by
  have hmono : Monotone fun i : ℕ => t + i * h := fun i j hij => by
    have : (i : ℝ) ≤ j := by exact_mod_cast hij
    nlinarith
  have hle := eVariationOn.sum_le (f := f) (s := Set.univ) (n := n) hmono (fun _ => Set.mem_univ _)
  have hfin : ∑ i ∈ Finset.range n, edist (f (t + ((i + 1 : ℕ) : ℝ) * h)) (f (t + (i : ℝ) * h)) ≠ ⊤ :=
    ne_top_of_le_ne_top hf hle
  rw [← ENNReal.toReal_le_toReal hfin hf, ENNReal.toReal_sum (fun i _ => edist_ne_top _ _)] at hle
  refine le_trans (le_of_eq (Finset.sum_congr rfl fun i _ => ?_)) hle
  rw [← dist_eq_norm, edist_dist, ENNReal.toReal_ofReal dist_nonneg]

theorem integral_norm_sub_shift_le_of_nonneg {f : ℝ → ℂ} (hf : BoundedVariationOn f Set.univ)
    (hm : Measurable f) {R : ℝ} (hs : ∀ z, f z ≠ 0 → |z| ≤ R) {h : ℝ} (hh : 0 ≤ h) :
    ∫ z, ‖f (z + h) - f z‖ ≤ h * (eVariationOn f Set.univ).toReal := by
  set V := (eVariationOn f Set.univ).toReal
  rcases hh.eq_or_lt with h0 | hpos
  · subst h0; simp
  set F : ℝ → ℝ := fun z => ‖f (z + h) - f z‖ with hF
  have hFm : Measurable F := ((hm.comp (measurable_id.add_const h)).sub hm).norm
  have hFb : ∀ z, F z ≤ 2 * V := fun z => by
    have h1 := norm_le_var_of hf hs (z + h)
    have h2 := norm_le_var_of hf hs z
    exact (norm_sub_le _ _).trans (by linarith)
  have hFn : ∀ z, 0 ≤ F z := fun z => norm_nonneg _
  have hFi' : ∀ d a b : ℝ, IntervalIntegrable (fun t => F (t + d)) volume a b := fun d a b =>
    (Measure.integrableOn_of_bounded (μ := volume) (s := Set.uIcc a b) (M := 2 * V)
      (by rw [Set.uIcc]; simp [Real.volume_Icc]) (hFm.comp (measurable_id.add_const d)).aestronglyMeasurable
      (ae_of_all _ fun z => by
        show |F (z + d)| ≤ 2 * V
        rw [abs_of_nonneg (hFn _)]; exact hFb _)).intervalIntegrable
  have hFi : ∀ a b : ℝ, IntervalIntegrable F volume a b := fun a b => by
    simpa using hFi' 0 a b
  obtain ⟨M, hM⟩ := exists_nat_gt ((|R| + h + 1) / h)
  have hMh : |R| + h + 1 < M * h := by rwa [div_lt_iff₀ hpos] at hM
  have hsupp : ∀ z, z ∉ Set.Ioc (-(M * h)) (M * h) → F z = 0 := by
    intro z hz
    simp only [Set.mem_Ioc, not_and_or, not_lt, not_le] at hz
    have hR := le_abs_self R
    have hR' := neg_abs_le R
    have h1 : f (z + h) = 0 := by
      by_contra hne
      have := abs_le.mp ((hs _ hne).trans (le_abs_self R))
      rcases hz with hz | hz <;> linarith [this.1, this.2]
    have h2 : f z = 0 := by
      by_contra hne
      have := abs_le.mp ((hs _ hne).trans (le_abs_self R))
      rcases hz with hz | hz <;> linarith [this.1, this.2]
    simp [hF, h1, h2]

  have hfull : ∫ z, F z = ∫ z in (-(M * h))..(M * h), F z := by
    rw [intervalIntegral.integral_of_le (by nlinarith),
      setIntegral_eq_integral_of_forall_compl_eq_zero (fun z hz => hsupp z hz)]

  set a : ℕ → ℝ := fun i => -(M * h) + i * h with ha
  have hsplit := intervalIntegral.sum_integral_adjacent_intervals (μ := volume) (f := F) (a := a)
    (n := 2 * M) (fun k _ => hFi _ _)
  have ha0 : a 0 = -(M * h) := by simp [ha]
  have ha2 : a (2 * M) = M * h := by simp only [ha]; push_cast; ring
  rw [ha0, ha2] at hsplit
  have hshift : ∀ k, ∫ x in a k..a (k + 1), F x = ∫ t in (0 : ℝ)..h, F (t + a k) := by
    intro k
    rw [intervalIntegral.integral_comp_add_right F (a k), zero_add]
    congr 1
    simp only [ha]; push_cast; ring
  simp only [hshift] at hsplit
  rw [← intervalIntegral.integral_finsetSum (fun k _ => hFi' (a k) 0 h)] at hsplit
  rw [hfull, ← hsplit]
  have hpt : ∀ t ∈ Set.Icc (0 : ℝ) h, ∑ k ∈ Finset.range (2 * M), F (t + a k) ≤ V := by
    intro t _
    have := sum_norm_sub_le_var hf (t - M * h) h hpos.le (2 * M)
    refine le_trans (le_of_eq (Finset.sum_congr rfl fun k _ => ?_)) this
    simp only [hF, ha]
    congr 3 <;> push_cast <;> ring
  calc ∫ t in (0 : ℝ)..h, ∑ k ∈ Finset.range (2 * M), F (t + a k)
      ≤ ∫ t in (0 : ℝ)..h, V :=
        intervalIntegral.integral_mono_on hpos.le
          (iint_of_bdd (Finset.measurable_sum _ fun k _ => hFm.comp (measurable_id.add_const _))
            (B := ∑ k ∈ Finset.range (2 * M), 2 * V) (fun t => by
              show |∑ k ∈ Finset.range (2 * M), F (t + a k)| ≤ _
              rw [abs_of_nonneg (Finset.sum_nonneg fun k _ => hFn _)]
              exact Finset.sum_le_sum fun k _ => hFb _) 0 h)
          intervalIntegrable_const hpt
    _ = h * V := by simp

theorem integral_norm_sub_shift_le_of {f : ℝ → ℂ} (hf : BoundedVariationOn f Set.univ)
    (hm : Measurable f) {R : ℝ} (hs : ∀ z, f z ≠ 0 → |z| ≤ R) (h : ℝ) :
    ∫ z, ‖f (z + h) - f z‖ ≤ |h| * (eVariationOn f Set.univ).toReal := by
  rcases le_total 0 h with hh | hh
  · rw [abs_of_nonneg hh]; exact integral_norm_sub_shift_le_of_nonneg hf hm hs hh
  · have := integral_norm_sub_shift_le_of_nonneg hf hm hs (neg_nonneg.mpr hh)
    rw [abs_of_nonpos hh]
    rw [← integral_add_right_eq_self (fun z => ‖f (z + h) - f z‖) (-h)] at *
    refine le_trans (le_of_eq ?_) this
    refine integral_congr_ae (ae_of_all _ fun z => ?_)
    simp only
    rw [norm_sub_rev]; congr 3; ring

end WPA

namespace Window

theorem norm_le_var (W : Window) (x : ℝ) : ‖W.g x‖ ≤ (eVariationOn W.g Set.univ).toReal :=
  WPA.norm_le_var_of W.bv W.supp x

theorem integrable (W : Window) : Integrable W.g := WPA.integrable_of_bv W.bv W.meas W.supp

theorem bvNorm_nonneg (W : Window) : 0 ≤ W.bvNorm :=
  le_max_of_le_left (integral_nonneg fun _ => norm_nonneg _)

theorem var_le_bvNorm (W : Window) : (eVariationOn W.g Set.univ).toReal ≤ 2 * π * W.bvNorm := by
  have h := le_max_right (∫ z, ‖W.g z‖) ((eVariationOn W.g Set.univ).toReal / (2 * π))
  have hπ : 0 < 2 * π := by positivity
  rw [div_le_iff₀' hπ] at h
  exact h

theorem l1_le_bvNorm (W : Window) : ∫ z, ‖W.g z‖ ≤ W.bvNorm := le_max_left _ _

theorem integral_norm_sub_shift_le (W : Window) (h : ℝ) :
    ∫ z, ‖W.g (z + h) - W.g z‖ ≤ |h| * (eVariationOn W.g Set.univ).toReal :=
  WPA.integral_norm_sub_shift_le_of W.bv W.meas W.supp h

theorem norm_cexp_check (z : ℝ) (y : ℂ) :
    ‖Complex.exp (2 * π * I * z * y)‖ = Real.exp (-(2 * π * z * y.im)) := by
  rw [Complex.norm_exp]
  congr 1
  simp [Complex.mul_re, Complex.mul_im]

theorem norm_cexp_check_le {z : ℝ} (hz : |z| ≤ 1 / 2) (y : ℂ) :
    ‖Complex.exp (2 * π * I * z * y)‖ ≤ Real.exp (π * |y.im|) := by
  rw [norm_cexp_check]
  apply Real.exp_le_exp.mpr
  have h1 : -(z * y.im) ≤ |z| * |y.im| := by
    rw [← abs_mul]; exact neg_le_abs _
  have h2 : |z| * |y.im| ≤ 1 / 2 * |y.im| := mul_le_mul_of_nonneg_right hz (abs_nonneg _)
  nlinarith [Real.pi_pos]

theorem integrable_mul_cexp (W : Window) (y : ℂ) :
    Integrable fun z => W.g z * Complex.exp (2 * π * I * z * y) := by
  refine (W.integrable.norm.mul_const (Real.exp (π * |y.im|))).mono'
    (W.meas.aestronglyMeasurable.mul (by fun_prop : Continuous fun z : ℝ =>
      Complex.exp (2 * π * I * z * y)).aestronglyMeasurable) (ae_of_all _ fun z => ?_)
  rw [norm_mul]
  by_cases hz : W.g z = 0
  · simp [hz]
  · exact mul_le_mul_of_nonneg_left (norm_cexp_check_le (W.supp z hz) y) (norm_nonneg _)

theorem norm_check_le (W : Window) (y : ℂ) : ‖W.check y‖ ≤ W.bvNorm * Real.exp (π * |y.im|) := by
  unfold check
  refine (norm_integral_le_integral_norm _).trans ?_
  calc ∫ z, ‖W.g z * Complex.exp (2 * π * I * z * y)‖ ≤ ∫ z, ‖W.g z‖ * Real.exp (π * |y.im|) := by
        refine integral_mono_of_nonneg (ae_of_all _ fun _ => norm_nonneg _)
          (W.integrable.norm.mul_const _) (ae_of_all _ fun z => ?_)
        dsimp only
        rw [norm_mul]
        by_cases hz : W.g z = 0
        · simp [hz]
        · exact mul_le_mul_of_nonneg_left (norm_cexp_check_le (W.supp z hz) y) (norm_nonneg _)
    _ = (∫ z, ‖W.g z‖) * Real.exp (π * |y.im|) := integral_mul_const _ _
    _ ≤ W.bvNorm * Real.exp (π * |y.im|) :=
        mul_le_mul_of_nonneg_right (l1_le_bvNorm W) (Real.exp_pos _).le

theorem integral_shift_mul_cexp (W : Window) (h : ℝ) (y : ℂ) :
    ∫ z, W.g (z + h) * Complex.exp (2 * π * I * z * y) =
      Complex.exp (2 * π * I * (-h) * y) * W.check y := by
  have := integral_add_right_eq_self (μ := volume)
    (fun z => W.g z * Complex.exp (2 * π * I * ((z - h : ℝ) : ℂ) * y)) h
  simp only [add_sub_cancel_right] at this
  rw [this, check, ← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun z => ?_)
  simp only
  rw [mul_left_comm, ← Complex.exp_add]
  congr 2
  push_cast
  ring

theorem norm_check_le_div (W : Window) {y : ℂ} (hy : y.re ≠ 0) :
    ‖W.check y‖ ≤ Real.exp (π * |y.im|) * (eVariationOn W.g Set.univ).toReal / (2 * |y.re|) := by
  set a := y.re
  set b := y.im
  set V := (eVariationOn W.g Set.univ).toReal
  have ha : 0 < |a| := abs_pos.mpr hy
  set h : ℝ := if 0 ≤ b then -(1 / (2 * |a|)) else 1 / (2 * |a|) with hh
  have habs : |h| = 1 / (2 * |a|) := by
    rw [hh]; split_ifs <;> simp [abs_of_pos ha]
  have hhb : h * b ≤ 0 := by
    rw [hh]; split_ifs with hb
    · have : 0 ≤ 1 / (2 * |a|) := by positivity
      nlinarith
    · have : 0 ≤ 1 / (2 * |a|) := by positivity
      nlinarith

  have hha : h * a = 1 / 2 ∨ h * a = -(1 / 2) := by
    rw [hh]
    rcases lt_or_gt_of_ne hy with hneg | hpos
    · rw [abs_of_neg hneg]
      split_ifs
      · left; field_simp
      · right; field_simp
    · rw [abs_of_pos hpos]
      split_ifs
      · right; field_simp
      · left; field_simp
  have he : Complex.exp (2 * π * I * (-h) * y) = -(Real.exp (2 * π * h * b) : ℂ) := by
    have hy' : y = (a : ℂ) + (b : ℂ) * I := (Complex.re_add_im y).symm
    have : 2 * π * I * ((-h : ℝ) : ℂ) * y =
        ((2 * π * h * b : ℝ) : ℂ) + ((-(2 * π * (h * a)) : ℝ) : ℂ) * I := by
      rw [hy']; push_cast; ring_nf; rw [Complex.I_sq]; ring
    rw [show ((-h : ℝ) : ℂ) = -(h : ℂ) by push_cast; ring] at this
    rw [this, Complex.exp_add, ← Complex.ofReal_exp]
    have hexp : Complex.exp (((-(2 * π * (h * a)) : ℝ) : ℂ) * I) = -1 := by
      rcases hha with h1 | h1
      · rw [h1, show (-(2 * π * (1 / 2)) : ℝ) = -π by ring]
        push_cast
        rw [neg_mul, Complex.exp_neg, Complex.exp_pi_mul_I]
        norm_num
      · rw [h1, show (-(2 * π * -(1 / 2)) : ℝ) = π by ring]
        exact Complex.exp_pi_mul_I
    rw [hexp]; ring

  have hint1 := W.integrable_mul_cexp y
  have hint2 : Integrable fun z => W.g (z + h) * Complex.exp (2 * π * I * z * y) := by
    have := (hint1.const_mul (Complex.exp (2 * π * I * (-h) * y))).comp_add_right h
    refine this.congr (ae_of_all _ fun z => ?_)
    simp only
    rw [mul_left_comm, ← Complex.exp_add]
    congr 2
    push_cast; ring
  have hid : ∫ z, (W.g z - W.g (z + h)) * Complex.exp (2 * π * I * z * y) =
      (1 + (Real.exp (2 * π * h * b) : ℂ)) * W.check y := by
    simp only [sub_mul]
    rw [integral_sub hint1 hint2, integral_shift_mul_cexp, he, check]
    ring

  have hbound : ‖∫ z, (W.g z - W.g (z + h)) * Complex.exp (2 * π * I * z * y)‖ ≤
      Real.exp (π * |b|) * (|h| * V) := by
    refine (norm_integral_le_integral_norm _).trans ?_
    calc ∫ z, ‖(W.g z - W.g (z + h)) * Complex.exp (2 * π * I * z * y)‖
        ≤ ∫ z, Real.exp (π * |b|) * ‖W.g (z + h) - W.g z‖ := by
          refine integral_mono_of_nonneg (ae_of_all _ fun _ => norm_nonneg _)
            ((WPA.integrable_of_bv W.bv W.meas W.supp |>.comp_add_right h |>.sub W.integrable).norm.const_mul _)
            (ae_of_all _ fun z => ?_)
          dsimp only
          rw [norm_mul, norm_sub_rev, mul_comm]
          by_cases hz : W.g (z + h) - W.g z = 0
          · simp [hz]
          · refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
            rw [norm_cexp_check]
            apply Real.exp_le_exp.mpr
            have hzb : -(z * b) ≤ |b| / 2 := by
              have hor : W.g (z + h) ≠ 0 ∨ W.g z ≠ 0 := by
                by_contra hc; push Not at hc; exact hz (by rw [hc.1, hc.2, sub_zero])
              have hh0 : 0 ≤ |h| := abs_nonneg h
              rcases le_or_gt 0 b with hb | hb
              · have hhn : h ≤ 0 := by
                  rw [hh, if_pos hb]
                  have : 0 ≤ 1 / (2 * |a|) := by positivity
                  linarith
                have hz' : -(1 / 2) ≤ z := by
                  rcases hor with h1 | h1
                  · have := abs_le.mp (W.supp _ h1); linarith
                  · have := abs_le.mp (W.supp _ h1); linarith
                rw [abs_of_nonneg hb]; nlinarith
              · have hhp : 0 ≤ h := by rw [hh, if_neg (not_le.mpr hb)]; positivity
                have hz' : z ≤ 1 / 2 := by
                  rcases hor with h1 | h1
                  · have := abs_le.mp (W.supp _ h1); linarith
                  · have := abs_le.mp (W.supp _ h1); linarith
                rw [abs_of_neg hb]; nlinarith
            nlinarith [Real.pi_pos]
      _ = Real.exp (π * |b|) * ∫ z, ‖W.g (z + h) - W.g z‖ := integral_const_mul _ _
      _ ≤ Real.exp (π * |b|) * (|h| * V) :=
          mul_le_mul_of_nonneg_left (W.integral_norm_sub_shift_le h) (Real.exp_pos _).le
  have hfac : ‖W.check y‖ ≤ ‖(1 + (Real.exp (2 * π * h * b) : ℂ)) * W.check y‖ := by
    rw [norm_mul]
    have : (1 : ℝ) ≤ ‖(1 + (Real.exp (2 * π * h * b) : ℂ))‖ := by
      rw [← Complex.ofReal_one, ← Complex.ofReal_add, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos (by positivity)]
      linarith [Real.exp_pos (2 * π * h * b)]
    nlinarith [norm_nonneg (W.check y)]
  rw [← hid] at hfac
  refine hfac.trans (hbound.trans (le_of_eq ?_))
  rw [habs]
  ring

theorem check_bound (W : Window) (y : ℂ) :
    ‖W.check y‖ * max 1 |y.re| ≤ π * W.bvNorm * Real.exp (π * |y.im|) := by
  have hBV := W.bvNorm_nonneg
  have hE := Real.exp_pos (π * |y.im|)
  rcases le_or_gt |y.re| 1 with h1 | h1
  · rw [max_eq_left h1, mul_one]
    refine (W.norm_check_le y).trans ?_
    have : W.bvNorm ≤ π * W.bvNorm := le_mul_of_one_le_left hBV (by linarith [Real.pi_gt_three])
    nlinarith
  · rw [max_eq_right h1.le]
    have hre : y.re ≠ 0 := fun h => by rw [h, abs_zero] at h1; linarith
    have hd := W.norm_check_le_div hre
    have hV := W.var_le_bvNorm
    have ha : 0 < |y.re| := by linarith
    rw [le_div_iff₀ (by positivity)] at hd
    nlinarith

theorem check_zero (W : Window) : W.check 0 = ∫ z, W.g z := by
  simp [check]

end Window

variable {ν : ℕ}

namespace WPA

theorem integrable_g_mul_star (W W' : Window) (c : ℝ) :
    Integrable fun z => W.g z * star (W'.g (z - c)) := by
  refine (W.integrable.norm.mul_const (eVariationOn W'.g Set.univ).toReal).mono'
    (W.meas.aestronglyMeasurable.mul
      (continuous_star.measurable.comp (W'.meas.comp (measurable_id.sub_const c))).aestronglyMeasurable) (ae_of_all _ fun z => ?_)
  rw [norm_mul, norm_star]
  exact mul_le_mul_of_nonneg_left (W'.norm_le_var _) (norm_nonneg _)

theorem phiW_sub_norm_le (W : Fin ν → Window) {ψ : ℝ} (hψ : 0 < ψ) (j k : Fin ν) (u u' : ℝ) :
    ‖phiW W ψ j k u - phiW W ψ j k u'‖ ≤
      ψ⁻¹ * ((eVariationOn (W j).g Set.univ).toReal * (|u - u'| / ψ * (eVariationOn (W k).g Set.univ).toReal)) := by
  set Vj := (eVariationOn (W j).g Set.univ).toReal
  set Vk := (eVariationOn (W k).g Set.univ).toReal
  unfold phiW
  rw [← mul_sub, ← integral_sub (integrable_g_mul_star _ _ _) (integrable_g_mul_star _ _ _), norm_mul,
    norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hψ]
  refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr hψ.le)
  refine (norm_integral_le_integral_norm _).trans ?_
  have hint : Integrable fun z => ‖(W k).g (z - u / ψ) - (W k).g (z - u' / ψ)‖ := by
    have := (((W k).integrable.comp_sub_right (u / ψ)).sub ((W k).integrable.comp_sub_right (u' / ψ))).norm
    exact this
  calc ∫ z, ‖(W j).g z * star ((W k).g (z - u / ψ)) - (W j).g z * star ((W k).g (z - u' / ψ))‖
      ≤ ∫ z, Vj * ‖(W k).g (z - u / ψ) - (W k).g (z - u' / ψ)‖ := by
        refine integral_mono_of_nonneg (ae_of_all _ fun _ => norm_nonneg _) (hint.const_mul _)
          (ae_of_all _ fun z => ?_)
        dsimp only
        rw [← mul_sub, norm_mul, ← star_sub, norm_star]
        exact mul_le_mul_of_nonneg_right ((W j).norm_le_var z) (norm_nonneg _)
    _ = Vj * ∫ z, ‖(W k).g (z - u / ψ) - (W k).g (z - u' / ψ)‖ := integral_const_mul _ _
    _ ≤ Vj * (|u - u'| / ψ * Vk) := by
        refine mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
        have h := (W k).integral_norm_sub_shift_le ((u' - u) / ψ)
        rw [← integral_sub_right_eq_self (fun z => ‖(W k).g (z + (u' - u) / ψ) - (W k).g z‖) (u' / ψ)] at h
        refine le_trans (le_of_eq ?_) (h.trans (le_of_eq ?_))
        · refine integral_congr_ae (ae_of_all _ fun z => ?_)
          dsimp only
          congr 3; ring
        · rw [abs_div, abs_of_pos hψ, abs_sub_comm]

end WPA

theorem phiW_continuous (W : Fin ν → Window) {ψ : ℝ} (hψ : 0 < ψ) (j k : Fin ν) :
    Continuous (phiW W ψ j k) := by
  set Vj := (eVariationOn (W j).g Set.univ).toReal
  set Vk := (eVariationOn (W k).g Set.univ).toReal
  have hK : 0 ≤ ψ⁻¹ * Vj * (Vk / ψ) := by
    have := (inv_nonneg.mpr hψ.le)
    positivity
  refine (LipschitzWith.of_dist_le_mul (K := Real.toNNReal (ψ⁻¹ * Vj * (Vk / ψ))) fun u u' => ?_).continuous
  rw [Real.coe_toNNReal _ hK, dist_eq_norm, Real.dist_eq]
  refine (WPA.phiW_sub_norm_le W hψ j k u u').trans (le_of_eq ?_)
  ring

theorem phiW_eq_zero (W : Fin ν → Window) {ψ : ℝ} (hψ : 0 < ψ) (j k : Fin ν) {u : ℝ} (hu : ψ < |u|) :
    phiW W ψ j k u = 0 := by
  unfold phiW
  have h0 : (fun z => (W j).g z * star ((W k).g (z - u / ψ))) = fun _ => 0 := by
    funext z
    by_cases h1 : (W j).g z = 0
    · simp [h1]
    by_cases h2 : (W k).g (z - u / ψ) = 0
    · simp [h2]
    exfalso
    have a1 := abs_le.mp ((W j).supp z h1)
    have a2 := abs_le.mp ((W k).supp _ h2)
    have : |u / ψ| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
    rw [abs_div, abs_of_pos hψ, div_le_one hψ] at this
    linarith
  rw [h0, integral_zero, mul_zero]

theorem phiW_neg (W : Fin ν → Window) (ψ : ℝ) (j k : Fin ν) (u : ℝ) :
    phiW W ψ j k (-u) = star (phiW W ψ k j u) := by
  unfold phiW
  simp only [star_mul', Complex.star_def]
  rw [← integral_conj, map_inv₀, Complex.conj_ofReal]
  congr 1
  rw [← integral_add_right_eq_self
    (fun z => (starRingEnd ℂ) ((W k).g z * (starRingEnd ℂ) ((W j).g (z - u / ψ)))) (u / ψ)]
  refine integral_congr_ae (ae_of_all _ fun z => ?_)
  simp only [map_mul, add_sub_cancel_right, Complex.conj_conj]
  rw [mul_comm, neg_div, sub_neg_eq_add]

theorem phiW_norm_le (W : Fin ν → Window) {ψ : ℝ} (hψ : 0 < ψ) (j k : Fin ν) (u : ℝ) :
    ‖phiW W ψ j k u‖ ≤ 2 * π * ψ⁻¹ * (W j).bvNorm * (W k).bvNorm := by
  unfold phiW
  rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hψ]
  have h1 : ‖∫ z, (W j).g z * star ((W k).g (z - u / ψ))‖ ≤
      (∫ z, ‖(W j).g z‖) * (eVariationOn (W k).g Set.univ).toReal := by
    refine (norm_integral_le_integral_norm _).trans ?_
    rw [← integral_mul_const]
    refine integral_mono_of_nonneg (ae_of_all _ fun _ => norm_nonneg _)
      ((W j).integrable.norm.mul_const _) (ae_of_all _ fun z => ?_)
    dsimp only
    rw [norm_mul, norm_star]
    exact mul_le_mul_of_nonneg_left ((W k).norm_le_var _) (norm_nonneg _)
  have h2 := (W j).l1_le_bvNorm
  have h3 := (W k).var_le_bvNorm
  have h4 : 0 ≤ ∫ z, ‖(W j).g z‖ := integral_nonneg fun _ => norm_nonneg _
  have h5 : 0 ≤ (eVariationOn (W k).g Set.univ).toReal := ENNReal.toReal_nonneg
  have h6 := (W j).bvNorm_nonneg
  have hψi : 0 < ψ⁻¹ := inv_pos.mpr hψ
  calc ψ⁻¹ * ‖∫ z, (W j).g z * star ((W k).g (z - u / ψ))‖
      ≤ ψ⁻¹ * ((∫ z, ‖(W j).g z‖) * (eVariationOn (W k).g Set.univ).toReal) :=
        mul_le_mul_of_nonneg_left h1 hψi.le
    _ ≤ ψ⁻¹ * ((W j).bvNorm * (2 * π * (W k).bvNorm)) := by
        refine mul_le_mul_of_nonneg_left (mul_le_mul h2 h3 h5 h6) hψi.le
    _ = 2 * π * ψ⁻¹ * (W j).bvNorm * (W k).bvNorm := by ring

theorem phiW_fourier (W : Fin ν → Window) {ψ : ℝ} (hψ : 0 < ψ) (j k : Fin ν) (w : ℂ) :
    ∫ u, phiW W ψ j k u * Complex.exp (2 * π * I * u * w) =
      (W j).check (ψ * w) * star ((W k).check (ψ * star w)) := by
  set gj := (W j).g
  set gk := (W k).g
  set Vk := (eVariationOn gk Set.univ).toReal
  set F : ℝ → ℝ → ℂ := fun u z => gj z * star (gk (z - u / ψ)) * Complex.exp (2 * π * I * u * w) with hF

  set B := Real.exp (2 * π * ψ * |w.im|)
  have hbnd : ∀ u z, ‖F u z‖ ≤ (B * Set.indicator (Set.Icc (-ψ) ψ) (fun _ => (1 : ℝ)) u) * (Vk * ‖gj z‖) := by
    intro u z
    by_cases h1 : gj z = 0
    · simp [hF, h1]
    by_cases h2 : gk (z - u / ψ) = 0
    · simp only [hF, h2, star_zero, mul_zero, zero_mul, norm_zero]
      exact mul_nonneg (mul_nonneg (Real.exp_pos _).le (Set.indicator_nonneg (fun _ _ => zero_le_one) _))
        (mul_nonneg ENNReal.toReal_nonneg (norm_nonneg _))
    have a1 := abs_le.mp ((W j).supp z h1)
    have a2 := abs_le.mp ((W k).supp _ h2)
    have hu : u ∈ Set.Icc (-ψ) ψ := by
      have : |u / ψ| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
      rw [abs_div, abs_of_pos hψ, div_le_one hψ] at this
      exact abs_le.mp this
    rw [Set.indicator_of_mem hu, mul_one]
    simp only [hF, norm_mul, norm_star]
    have he : ‖Complex.exp (2 * π * I * u * w)‖ ≤ B := by
      rw [Window.norm_cexp_check]
      apply Real.exp_le_exp.mpr
      have : -(u * w.im) ≤ ψ * |w.im| := by
        have := abs_le.mpr ⟨hu.1, hu.2⟩
        calc -(u * w.im) ≤ |u * w.im| := neg_le_abs _
          _ = |u| * |w.im| := abs_mul _ _
          _ ≤ ψ * |w.im| := mul_le_mul_of_nonneg_right this (abs_nonneg _)
      nlinarith [Real.pi_pos]
    have hk := (W k).norm_le_var (z - u / ψ)
    calc ‖gj z‖ * ‖gk (z - u / ψ)‖ * ‖Complex.exp (2 * π * I * u * w)‖ ≤ ‖gj z‖ * Vk * B := by
          gcongr
      _ = B * (Vk * ‖gj z‖) := by ring
  have hmeasF : Measurable (Function.uncurry F) := by
    have h1 : Measurable fun p : ℝ × ℝ => gj p.2 := (W j).meas.comp measurable_snd
    have h2 : Measurable fun p : ℝ × ℝ => star (gk (p.2 - p.1 / ψ)) :=
      continuous_star.measurable.comp ((W k).meas.comp (measurable_snd.sub (measurable_fst.div_const ψ)))
    have h3 : Measurable fun p : ℝ × ℝ => Complex.exp (2 * π * I * p.1 * w) :=
      (by fun_prop : Continuous fun p : ℝ × ℝ => Complex.exp (2 * π * I * p.1 * w)).measurable
    exact (h1.mul h2).mul h3
  have hFint : Integrable (Function.uncurry F) (volume.prod volume) := by
    have hI1 : Integrable (fun u : ℝ => B * Set.indicator (Set.Icc (-ψ) ψ) (fun _ => (1 : ℝ)) u) :=
      ((integrable_indicator_iff measurableSet_Icc).mpr (integrableOn_const (by simp [Real.volume_Icc]))).const_mul B
    have hI2 : Integrable (fun z : ℝ => Vk * ‖gj z‖) := (W j).integrable.norm.const_mul Vk
    refine (hI1.mul_prod hI2).mono' hmeasF.aestronglyMeasurable (ae_of_all _ fun p => ?_)
    exact hbnd p.1 p.2

  have hL : ∫ u, phiW W ψ j k u * Complex.exp (2 * π * I * u * w) = (ψ⁻¹ : ℂ) * ∫ u, ∫ z, F u z := by
    rw [← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun u => ?_)
    simp only [phiW, hF]
    rw [mul_assoc, ← integral_mul_const]
  rw [hL, integral_integral_swap hFint]

  set C : ℂ := ∫ t, star (gk t) * Complex.exp (2 * π * I * t * (-(ψ * w))) with hC
  have hinner : ∀ z, ∫ u, F u z = gj z * ((ψ : ℂ) * (Complex.exp (2 * π * I * z * (ψ * w)) * C)) := by
    intro z
    simp only [hF, mul_assoc (gj z)]
    rw [integral_const_mul]
    congr 1
    have h1 := Measure.integral_comp_mul_left
      (fun u : ℝ => star (gk (z - u / ψ)) * Complex.exp (2 * π * I * u * w)) ψ
    rw [abs_inv, abs_of_pos hψ] at h1
    have h1' : ∫ u, star (gk (z - u / ψ)) * Complex.exp (2 * π * I * u * w) =
        (ψ : ℂ) * ∫ v, star (gk (z - ψ * v / ψ)) * Complex.exp (2 * π * I * ((ψ * v : ℝ) : ℂ) * w) := by
      rw [h1, Complex.real_smul, ← mul_assoc, ← Complex.ofReal_mul, mul_inv_cancel₀ hψ.ne',
        Complex.ofReal_one, one_mul]
    rw [h1']
    congr 1
    have h2 := integral_sub_left_eq_self
      (fun t : ℝ => star (gk t) * Complex.exp (2 * π * I * ((ψ * (z - t) : ℝ) : ℂ) * w)) volume z
    simp only [sub_sub_cancel] at h2
    have e1 : ∀ v : ℝ, star (gk (z - ψ * v / ψ)) * Complex.exp (2 * π * I * ((ψ * v : ℝ) : ℂ) * w) =
        star (gk (z - v)) * Complex.exp (2 * π * I * ((ψ * v : ℝ) : ℂ) * w) := by
      intro v; rw [mul_div_cancel_left₀ v hψ.ne']
    simp_rw [e1]
    rw [h2, hC, ← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun t => ?_)
    simp only
    rw [mul_left_comm, ← Complex.exp_add]
    congr 2
    push_cast; ring
  simp_rw [hinner]
  have e2 : ∀ z : ℝ, gj z * ((ψ : ℂ) * (Complex.exp (2 * π * I * z * (ψ * w)) * C)) =
      (ψ : ℂ) * C * (gj z * Complex.exp (2 * π * I * z * (ψ * w))) := fun z => by ring
  simp_rw [e2]
  rw [integral_const_mul, ← mul_assoc, ← mul_assoc, inv_mul_cancel₀ (by exact_mod_cast hψ.ne'), one_mul,
    mul_comm, Window.check]
  congr 1
  rw [hC, Window.check, Complex.star_def, ← integral_conj]
  refine integral_congr_ae (ae_of_all _ fun t => ?_)
  simp only [map_mul, Complex.star_def, ← Complex.exp_conj, map_ofNat, Complex.conj_ofReal, Complex.conj_I,
    Complex.conj_conj]
  congr 2
  ring

open Matrix in
theorem Gmat_posSemidef (W : Fin ν → Window) {ψ : ℝ} (hψ : 0 < ψ) : (Gmat W ψ).PosSemidef := by
  have hG : ∀ j k, Gmat W ψ j k = (ψ⁻¹ : ℂ) * ∫ z, (W j).g z * star ((W k).g z) := by
    intro j k; simp [Gmat, phiW]
  have hint : ∀ j k, Integrable fun z => (W j).g z * star ((W k).g z) := fun j k => by
    simpa using WPA.integrable_g_mul_star (W j) (W k) 0
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun x => ?_
  · ext j k
    rw [Matrix.conjTranspose_apply, hG, hG]
    simp only [star_mul', Complex.star_def]
    rw [← integral_conj, map_inv₀, Complex.conj_ofReal]
    congr 1
    refine integral_congr_ae (ae_of_all _ fun z => ?_)
    simp only [map_mul, Complex.star_def, Complex.conj_conj]
    ring
  · set F : ℝ → ℂ := fun z => ∑ j, star (x j) * (W j).g z with hF
    have hq : star x ⬝ᵥ (Gmat W ψ *ᵥ x) = (ψ⁻¹ : ℂ) * ∫ z, F z * star (F z) := by
      have e : ∀ z, F z * star (F z) = ∑ j, ∑ k, star (x j) * x k * ((W j).g z * star ((W k).g z)) := by
        intro z
        simp only [hF, star_sum, star_mul', star_star]
        rw [Finset.sum_mul_sum]
        refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
        ring
      simp_rw [e]
      rw [integral_finsetSum _ fun j _ => integrable_finsetSum _ fun k _ => (hint j k).const_mul _]
      simp_rw [integral_finsetSum _ fun k _ => (hint _ k).const_mul _, integral_const_mul]
      simp only [dotProduct, Matrix.mulVec, hG, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
      simp only [Pi.star_apply]
      ring
    have hnn : ∫ z, F z * star (F z) = ((∫ z, ‖F z‖ ^ 2 : ℝ) : ℂ) := by
      rw [← integral_complex_ofReal]
      refine integral_congr_ae (ae_of_all _ fun z => ?_)
      simp only
      rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    rw [hq, hnn, ← Complex.ofReal_inv, ← Complex.ofReal_mul, Complex.zero_le_real]
    exact mul_nonneg (inv_nonneg.mpr hψ.le) (integral_nonneg fun _ => by positivity)

end Distinct67
end
end Src_Distinct67_WPA_Fourier

section Src_Distinct67_WPA_EFCont

open MeasureTheory Filter Complex Topology
open scoped BigOperators Real

noncomputable section

namespace Distinct67

namespace WPA

theorem gammaBracket_eq (r : ℝ) : Zeta23.EF.gammaBracket r = 2 * π * Zeta23.mu r := by
  simp only [Zeta23.EF.gammaBracket, Zeta23.mu]
  field_simp

theorem mu_continuous : Continuous Zeta23.mu := Zeta23.gammaFacts.smooth.continuous

end WPA

theorem abs_mu_le : ∃ C : ℝ, 0 ≤ C ∧ ∀ τ : ℝ, |Zeta23.mu τ| ≤ C * (1 + Real.log (1 + |τ|)) := by
  obtain ⟨C₀, hC₀⟩ := Zeta23.gammaFacts.stirling
  set A := |Zeta23.mu 0| + |Zeta23.mu 1| + |C₀| + 1 / (2 * π) * (Real.log (2 * π) + 1)
  have hlog2π : 0 ≤ Real.log (2 * π) := Real.log_nonneg (by linarith [Real.pi_gt_three])
  have hA : 0 ≤ A := by positivity
  refine ⟨A, hA, fun τ => ?_⟩
  have hlog : 0 ≤ Real.log (1 + |τ|) := Real.log_nonneg (by linarith [abs_nonneg τ])
  have hA1 : A ≤ A * (1 + Real.log (1 + |τ|)) := le_mul_of_one_le_right hA (by linarith)
  rcases le_or_gt |τ| 1 with h | h
  ·
    have h0 := Zeta23.gammaFacts.mu_zero_le τ
    have h1 : Zeta23.mu τ ≤ Zeta23.mu 1 := by
      have he : Zeta23.mu τ = Zeta23.mu |τ| := by
        rcases le_total 0 τ with ht | ht
        · rw [abs_of_nonneg ht]
        · rw [abs_of_nonpos ht, Zeta23.gammaFacts.even]
      rw [he]
      exact Zeta23.gammaFacts.monotoneOn (Set.mem_Ici.mpr (abs_nonneg τ)) (Set.mem_Ici.mpr zero_le_one) h
    refine le_trans ?_ hA1
    rw [abs_le]
    constructor
    · have := neg_abs_le (Zeta23.mu 0)
      have : 0 ≤ |Zeta23.mu 1| + |C₀| + 1 / (2 * π) * (Real.log (2 * π) + 1) := by
        have : 0 ≤ Real.log (2 * π) := Real.log_nonneg (by linarith [Real.pi_gt_three])
        positivity
      linarith
    · have := le_abs_self (Zeta23.mu 1)
      have : 0 ≤ |Zeta23.mu 0| + |C₀| + 1 / (2 * π) * (Real.log (2 * π) + 1) := by
        have : 0 ≤ Real.log (2 * π) := Real.log_nonneg (by linarith [Real.pi_gt_three])
        positivity
      linarith
  · have hS := hC₀ τ h.le
    have hτ2 : 1 ≤ τ ^ 2 := by nlinarith [sq_abs τ]
    have hCτ : C₀ / τ ^ 2 ≤ |C₀| := by
      rw [div_le_iff₀ (by linarith)]
      nlinarith [le_abs_self C₀, abs_nonneg C₀]
    have hl1 : Real.log (|τ| / (2 * π)) ≤ Real.log (1 + |τ|) := by
      apply Real.log_le_log (by positivity)
      have : |τ| / (2 * π) ≤ |τ| := div_le_self (abs_nonneg τ) (by linarith [Real.pi_gt_three])
      linarith
    have hl2 : -Real.log (|τ| / (2 * π)) ≤ Real.log (2 * π) := by
      rw [Real.log_div (by positivity) (by positivity)]
      have := Real.log_nonneg h.le
      linarith
    have hpi : 0 < 1 / (2 * π) := by positivity
    have hlog2 : 0 ≤ Real.log (2 * π) := Real.log_nonneg (by linarith [Real.pi_gt_three])
    have hb : |1 / (2 * π) * Real.log (|τ| / (2 * π))| ≤ 1 / (2 * π) * (Real.log (2 * π) + Real.log (1 + |τ|)) := by
      rw [abs_mul, abs_of_pos hpi]
      refine mul_le_mul_of_nonneg_left ?_ hpi.le
      rw [abs_le]; constructor <;> linarith
    have := abs_sub_abs_le_abs_sub (Zeta23.mu τ) (1 / (2 * π) * Real.log (|τ| / (2 * π)))
    have hfin : |Zeta23.mu τ| ≤ |C₀| + 1 / (2 * π) * (Real.log (2 * π) + Real.log (1 + |τ|)) := by
      linarith
    refine hfin.trans ?_
    have hpl : 1 / (2 * π) * Real.log (1 + |τ|) ≤ 1 / (2 * π) * (Real.log (2 * π) + 1) * Real.log (1 + |τ|) := by
      apply mul_le_mul_of_nonneg_right _ hlog
      have : 1 / (2 * π) ≤ 1 / (2 * π) * (Real.log (2 * π) + 1) := le_mul_of_one_le_right hpi.le (by linarith)
      exact this
    have hxx : |C₀| + 1 / (2 * π) * Real.log (2 * π) ≤ A := by
      simp only [A]; nlinarith [abs_nonneg (Zeta23.mu 0), abs_nonneg (Zeta23.mu 1), hpi]
    nlinarith [abs_nonneg (Zeta23.mu 0), abs_nonneg (Zeta23.mu 1), abs_nonneg C₀]

namespace WPA

theorem continuous_paperFT {f : ℝ → ℂ} (hf : Continuous f) (hfs : HasCompactSupport f) :
    Continuous (Zeta23.paperFT f) := by
  have h : Zeta23.paperFT f = fun z => ∫ u in tsupport f, f u * Complex.exp (I * z * u) := by
    funext z
    rw [Zeta23.paperFT, setIntegral_eq_integral_of_forall_compl_eq_zero]
    intro u hu
    rw [image_eq_zero_of_notMem_tsupport hu, zero_mul]
  rw [h]
  exact continuous_parametric_integral_of_continuous (by fun_prop) hfs.isCompact

def bump (n : ℕ) : ContDiffBump (0 : ℝ) where
  rIn := 1 / (2 * ((n : ℝ) + 2))
  rOut := 1 / ((n : ℝ) + 2)
  rIn_pos := by positivity
  rIn_lt_rOut := by
    have : (0 : ℝ) < n + 2 := by positivity
    rw [div_lt_div_iff₀ (by positivity) this]
    linarith

def eta (n : ℕ) : ℝ → ℝ := (bump n).normed volume

theorem eta_nonneg (n : ℕ) (t : ℝ) : 0 ≤ eta n t := (bump n).nonneg_normed t

theorem eta_integral (n : ℕ) : ∫ t, eta n t = 1 := (bump n).integral_normed

theorem eta_supp (n : ℕ) {t : ℝ} (ht : eta n t ≠ 0) : |t| ≤ 1 := by
  have h : t ∈ Function.support (eta n) := ht
  rw [eta, (bump n).support_normed_eq, Metric.mem_ball, Real.dist_eq, sub_zero] at h
  have : (bump n).rOut ≤ 1 := by
    simp only [bump]
    rw [div_le_one (by positivity)]
    linarith [(n.cast_nonneg : (0 : ℝ) ≤ n)]
  linarith

theorem rOut_tendsto : Tendsto (fun n : ℕ => (bump n).rOut) atTop (𝓝 0) := by
  simp only [bump]
  have : Tendsto (fun n : ℕ => ((n : ℝ) + 2)) atTop atTop :=
    tendsto_atTop_add_const_right _ 2 tendsto_natCast_atTop_atTop
  have h := this.inv_tendsto_atTop
  refine h.congr fun n => ?_
  simp

def kmol (k : ℝ → ℂ) (n : ℕ) : ℝ → ℂ := convolution (eta n) k (ContinuousLinearMap.lsmul ℝ ℝ) volume

theorem kmol_apply (k : ℝ → ℂ) (n : ℕ) (x : ℝ) : kmol k n x = ∫ t, (eta n t : ℂ) * k (x - t) := by
  rw [kmol, convolution_def]
  refine integral_congr_ae (ae_of_all _ fun t => ?_)
  simp [ContinuousLinearMap.lsmul_apply, Complex.real_smul]

theorem kmol_contDiff {k : ℝ → ℂ} (hk : Continuous k) (n : ℕ) : ContDiff ℝ 2 (kmol k n) :=
  (bump n).hasCompactSupport_normed.contDiff_convolution_left (ContinuousLinearMap.lsmul ℝ ℝ)
    (bump n).contDiff_normed hk.locallyIntegrable

theorem kmol_hasCompactSupport {k : ℝ → ℂ} (hks : HasCompactSupport k) (n : ℕ) :
    HasCompactSupport (kmol k n) :=
  (bump n).hasCompactSupport_normed.convolution (ContinuousLinearMap.lsmul ℝ ℝ) hks

theorem kmol_tendsto {k : ℝ → ℂ} (hk : Continuous k) (x : ℝ) :
    Tendsto (fun n => kmol k n x) atTop (𝓝 (k x)) := by
  have := ContDiffBump.convolution_tendsto_right (μ := volume) (φ := bump) (g := fun _ => k)
    (k := fun _ => x) (x₀ := x) (z₀ := k x) rOut_tendsto
    (Eventually.of_forall fun _ => hk.aestronglyMeasurable)
    ((hk.tendsto x).comp tendsto_snd) tendsto_const_nhds
  exact this

def etaFT (n : ℕ) (z : ℂ) : ℂ := Zeta23.paperFT (fun t => (eta n t : ℂ)) z

theorem etaFT_tendsto (z : ℂ) : Tendsto (fun n => etaFT n z) atTop (𝓝 1) := by
  have := ContDiffBump.convolution_tendsto_right (μ := volume) (φ := bump)
    (g := fun _ (s : ℝ) => Complex.exp (-(I * z * s))) (k := fun _ => (0 : ℝ)) (x₀ := 0) (z₀ := 1)
    rOut_tendsto (Eventually.of_forall fun _ => (by fun_prop : Continuous fun s : ℝ =>
      Complex.exp (-(I * z * s))).aestronglyMeasurable)
    (by
      have hc : Continuous fun s : ℝ => Complex.exp (-(I * z * s)) := by fun_prop
      have := (hc.tendsto 0).comp (tendsto_snd (f := (atTop : Filter ℕ)))
      simp only [mul_zero, Complex.ofReal_zero, neg_zero, Complex.exp_zero] at this
      exact this) tendsto_const_nhds
  refine this.congr fun n => ?_
  rw [convolution_def, etaFT, Zeta23.paperFT]
  refine integral_congr_ae (ae_of_all _ fun t => ?_)
  simp only [ContinuousLinearMap.lsmul_apply, Complex.real_smul, zero_sub, Complex.ofReal_neg]
  rw [show -(I * z * -(t : ℂ)) = I * z * t by ring]
  rfl

theorem norm_etaFT_le (n : ℕ) (z : ℂ) : ‖etaFT n z‖ ≤ Real.exp |z.im| := by
  unfold etaFT Zeta23.paperFT
  refine (norm_integral_le_integral_norm _).trans ?_
  calc ∫ t, ‖(eta n t : ℂ) * Complex.exp (I * z * t)‖ ≤ ∫ t, eta n t * Real.exp |z.im| := by
        refine integral_mono_of_nonneg (ae_of_all _ fun _ => norm_nonneg _)
          ((bump n).integrable_normed.mul_const _) (ae_of_all _ fun t => ?_)
        dsimp only
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (eta_nonneg n t)]
        by_cases ht : eta n t = 0
        · simp [ht]
        refine mul_le_mul_of_nonneg_left ?_ (eta_nonneg n t)
        rw [Complex.norm_exp]
        apply Real.exp_le_exp.mpr
        have h1 := eta_supp n ht
        have : (I * z * (t : ℂ)).re = -(z.im * t) := by simp [Complex.mul_re]
        rw [this]
        have := abs_mul z.im t
        have := neg_abs_le (z.im * t)
        have h2 : |z.im| * |t| ≤ |z.im| := mul_le_of_le_one_right (abs_nonneg _) h1
        linarith
    _ = Real.exp |z.im| := by rw [integral_mul_const, eta_integral, one_mul]

theorem norm_etaFT_real_le (n : ℕ) (r : ℝ) : ‖etaFT n r‖ ≤ 1 := by
  have := norm_etaFT_le n r
  simpa using this

theorem paperFT_kmol {k : ℝ → ℂ} (hk : Continuous k) (hks : HasCompactSupport k) (n : ℕ) (z : ℂ) :
    Zeta23.paperFT (kmol k n) z = etaFT n z * Zeta23.paperFT k z := by
  have hη : Continuous fun t => (eta n t : ℂ) := Complex.continuous_ofReal.comp (bump n).continuous_normed
  have hηs : HasCompactSupport fun t => (eta n t : ℂ) :=
    (bump n).hasCompactSupport_normed.comp_left Complex.ofReal_zero
  have e : kmol k n = Zeta23.EF.weilTest (fun t => (eta n t : ℂ)) (Zeta23.EF.tilde k) := by
    funext x
    rw [kmol_apply, Zeta23.EF.weilTest, convolution_def]
    refine integral_congr_ae (ae_of_all _ fun t => ?_)
    simp [Zeta23.EF.tilde]
  rw [e, Zeta23.EF.paperFT_weilTest hη (Zeta23.EF.continuous_tilde hk) hηs
    (Zeta23.EF.hasCompactSupport_tilde hks), Zeta23.EF.paperFT_tilde, Complex.conj_conj, Complex.conj_conj,
    etaFT]

theorem summable_mult_div_shift' (γ₀ : ℝ) :
    Summable fun z : Zeta23.zetaZeroConfig.carrier =>
      (Zeta23.zeroMult (z : ℂ) : ℝ) / (1 + ((z : ℂ).im - γ₀) ^ 2) := by
  have hs : Summable fun z : Zeta23.zetaZeroConfig.carrier =>
      (Zeta23.zeroMult (z : ℂ) : ℝ) / (1 + Complex.normSq (Zeta23.gammaOf (z : ℂ))) :=
    Zeta23.WeilEF.zero_sum_inv_sq Zeta23.zetaSeam
  refine (hs.mul_left ((5 / 2) * (1 + γ₀ ^ 2))).of_nonneg_of_le (fun z => by positivity) fun z => ?_
  have hz : Zeta23.IsNontrivialZero (z : ℂ) := z.2
  obtain ⟨-, hre0, hre1⟩ := hz
  set γ := (z : ℂ).im
  have hn : Complex.normSq (Zeta23.gammaOf (z : ℂ)) ≤ γ ^ 2 + 1 / 4 := by
    rw [Complex.normSq_apply, Zeta23.WeilEF.gammaOf_re, Zeta23.WeilEF.gammaOf_im]
    nlinarith
  have hpeetre : 1 + γ ^ 2 ≤ 2 * (1 + γ₀ ^ 2) * (1 + (γ - γ₀) ^ 2) := by
    nlinarith [sq_nonneg (γ₀ * (γ - γ₀) - 1), sq_nonneg (γ - 2 * γ₀), sq_nonneg γ₀, sq_nonneg (γ - γ₀)]
  have hm : (0 : ℝ) ≤ Zeta23.zeroMult (z : ℂ) := Nat.cast_nonneg _
  have h1 : 0 < 1 + (γ - γ₀) ^ 2 := by positivity
  have h2 : 0 < 1 + Complex.normSq (Zeta23.gammaOf (z : ℂ)) := by
    have := Complex.normSq_nonneg (Zeta23.gammaOf (z : ℂ)); linarith
  rw [mul_div_assoc', div_le_div_iff₀ h1 h2]
  have : 1 + Complex.normSq (Zeta23.gammaOf (z : ℂ)) ≤ 5 / 2 * (1 + γ₀ ^ 2) * (1 + (γ - γ₀) ^ 2) := by
    nlinarith
  nlinarith

theorem integrable_decay_log {M c C : ℝ} (hM : 0 ≤ M) (hC : 0 ≤ C) :
    Integrable fun r : ℝ => M / (1 + (r - c) ^ 2) * (C * (1 + Real.log (1 + |r|))) := by
  refine ((integrable_one_add_norm (μ := volume) (E := ℝ) (r := 3 / 2) (by norm_num)).const_mul
    (12 * M * C * (1 + c ^ 2))).mono' (by fun_prop) (ae_of_all _ fun r => ?_)
  set s := 1 + |r| with hs
  have hs1 : 1 ≤ s := by linarith [abs_nonneg r]
  have hs0 : 0 < s := by linarith
  have hsq : 0 < Real.sqrt s := Real.sqrt_pos.mpr hs0

  have hlog : 1 + Real.log s ≤ 3 * Real.sqrt s := by
    have h1 := Real.log_le_sub_one_of_pos hsq
    rw [Real.log_sqrt hs0.le] at h1
    have : 1 ≤ Real.sqrt s := Real.one_le_sqrt.mpr hs1
    linarith
  have hlog0 : 0 ≤ Real.log s := Real.log_nonneg hs1

  have hpe : s ^ 2 ≤ 4 * (1 + c ^ 2) * (1 + (r - c) ^ 2) := by
    have h1 : 1 + r ^ 2 ≤ 2 * (1 + c ^ 2) * (1 + (r - c) ^ 2) := by
      nlinarith [sq_nonneg (c * (r - c) - 1), sq_nonneg (r - 2 * c), sq_nonneg c, sq_nonneg (r - c)]
    have h2 : s ^ 2 ≤ 2 * (1 + r ^ 2) := by
      rw [hs]; nlinarith [sq_abs r, sq_nonneg (|r| - 1)]
    linarith
  have hpow : (1 + ‖r‖) ^ (-(3 / 2 : ℝ)) = 1 / (s * Real.sqrt s) := by
    rw [Real.norm_eq_abs, ← hs, Real.rpow_neg hs0.le, Real.sqrt_eq_rpow, one_div,
      show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add hs0, Real.rpow_one]
  rw [hpow, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  have hd : 0 < 1 + (r - c) ^ 2 := by positivity
  rw [div_mul_eq_mul_div, div_le_iff₀ hd]
  have key : C * (1 + Real.log s) * (s * Real.sqrt s) ≤ 3 * C * s ^ 2 := by
    have hss2 : Real.sqrt s * Real.sqrt s = s := Real.mul_self_sqrt hs0.le
    calc C * (1 + Real.log s) * (s * Real.sqrt s) = (C * (s * Real.sqrt s)) * (1 + Real.log s) := by ring
      _ ≤ (C * (s * Real.sqrt s)) * (3 * Real.sqrt s) :=
          mul_le_mul_of_nonneg_left hlog (by positivity)
      _ = 3 * C * s * (Real.sqrt s * Real.sqrt s) := by ring
      _ = 3 * C * s ^ 2 := by rw [hss2]; ring
  have hss : 0 < s * Real.sqrt s := by positivity
  rw [show 12 * M * C * (1 + c ^ 2) * (1 / (s * Real.sqrt s)) * (1 + (r - c) ^ 2) =
      12 * M * C * (1 + c ^ 2) * (1 + (r - c) ^ 2) / (s * Real.sqrt s) by ring, le_div_iff₀ hss]
  have h3 : M * (C * (1 + Real.log s)) * (s * Real.sqrt s) ≤ M * (3 * C * s ^ 2) := by
    rw [mul_assoc]; exact mul_le_mul_of_nonneg_left key hM
  have h4 : M * (3 * C * s ^ 2) ≤ 12 * M * C * (1 + c ^ 2) * (1 + (r - c) ^ 2) := by
    have := mul_le_mul_of_nonneg_left hpe (by positivity : 0 ≤ 3 * M * C)
    nlinarith
  linarith

end WPA

theorem EF_cont (hRH : RiemannHypothesis) {k : ℝ → ℂ} (hk : Continuous k) (hks : HasCompactSupport k)
    {M c : ℝ} (hdec : ∀ r : ℝ, ‖Zeta23.paperFT k (r : ℂ)‖ ≤ M / (1 + (r - c) ^ 2)) :
    HasSum (fun ρ : Zeta23.zetaZeroConfig.carrier =>
        (Zeta23.zeroMult (ρ : ℂ) : ℂ) * Zeta23.paperFT k (((ρ : ℂ).im : ℝ) : ℂ))
      (Zeta23.EF.literatureRHS k) := by
  classical
  have hmult : ∀ ρ : Zeta23.zetaZeroConfig.carrier,
      (Zeta23.zetaZeroConfig.mult (ρ : ℂ) : ℂ) = (Zeta23.zeroMult (ρ : ℂ) : ℂ) := fun ρ => by
    rw [Zeta23.zetaZeroConfig_mult]
  have hgam : ∀ ρ : Zeta23.zetaZeroConfig.carrier, Zeta23.gammaOf (ρ : ℂ) = (((ρ : ℂ).im : ℝ) : ℂ) :=
    fun ρ => TMA.Kernel.gammaOf_eq_im hRH ρ.2
  have hcont : ∀ n, Continuous (WPA.kmol k n) := fun n => (WPA.kmol_contDiff hk n).continuous

  have hEF : ∀ n : ℕ, ∑' ρ : Zeta23.zetaZeroConfig.carrier,
      (Zeta23.zeroMult (ρ : ℂ) : ℂ) * Zeta23.paperFT (WPA.kmol k n) (((ρ : ℂ).im : ℝ) : ℂ) =
        Zeta23.EF.literatureRHS (WPA.kmol k n) := fun n => by
    have h := (Zeta23.WeilEF.EF_lit_zetaZeroConfig (WPA.kmol k n) (WPA.kmol_contDiff hk n)
      (WPA.kmol_hasCompactSupport hks n)).2
    rw [← h]
    exact tsum_congr fun ρ => by rw [hmult, hgam]

  have hM : 0 ≤ M := by
    have := (norm_nonneg _).trans (hdec c)
    simpa using this
  set bound : Zeta23.zetaZeroConfig.carrier → ℝ :=
    fun ρ => M * ((Zeta23.zeroMult (ρ : ℂ) : ℝ) / (1 + ((ρ : ℂ).im - c) ^ 2)) with hbound
  have hbsum : Summable bound := (WPA.summable_mult_div_shift' c).mul_left M
  have hnorm : ∀ ρ : Zeta23.zetaZeroConfig.carrier,
      ‖(Zeta23.zeroMult (ρ : ℂ) : ℂ) * Zeta23.paperFT k (((ρ : ℂ).im : ℝ) : ℂ)‖ ≤ bound ρ := by
    intro ρ
    rw [norm_mul, Complex.norm_natCast, hbound]
    calc (Zeta23.zeroMult (ρ : ℂ) : ℝ) * ‖Zeta23.paperFT k (((ρ : ℂ).im : ℝ) : ℂ)‖
        ≤ (Zeta23.zeroMult (ρ : ℂ) : ℝ) * (M / (1 + ((ρ : ℂ).im - c) ^ 2)) :=
          mul_le_mul_of_nonneg_left (hdec _) (Nat.cast_nonneg _)
      _ = _ := by ring
  have hzero : Tendsto (fun n : ℕ => ∑' ρ : Zeta23.zetaZeroConfig.carrier,
      (Zeta23.zeroMult (ρ : ℂ) : ℂ) * Zeta23.paperFT (WPA.kmol k n) (((ρ : ℂ).im : ℝ) : ℂ)) atTop
      (𝓝 (∑' ρ : Zeta23.zetaZeroConfig.carrier,
        (Zeta23.zeroMult (ρ : ℂ) : ℂ) * Zeta23.paperFT k (((ρ : ℂ).im : ℝ) : ℂ))) := by
    refine tendsto_tsum_of_dominated_convergence hbsum (fun ρ => ?_) (Eventually.of_forall fun n ρ => ?_)
    · simp_rw [WPA.paperFT_kmol hk hks]
      have := ((WPA.etaFT_tendsto (((ρ : ℂ).im : ℝ) : ℂ)).mul_const
        (Zeta23.paperFT k (((ρ : ℂ).im : ℝ) : ℂ))).const_mul (Zeta23.zeroMult (ρ : ℂ) : ℂ)
      simpa using this
    · rw [WPA.paperFT_kmol hk hks]
      refine le_trans ?_ (hnorm ρ)
      rw [norm_mul, norm_mul, norm_mul]
      have := WPA.norm_etaFT_real_le n (ρ : ℂ).im
      have h0 := norm_nonneg (Zeta23.paperFT k (((ρ : ℂ).im : ℝ) : ℂ))
      have h1 := norm_nonneg ((Zeta23.zeroMult (ρ : ℂ) : ℂ))
      nlinarith [mul_nonneg h1 h0]

  have hpole : ∀ z : ℂ, Tendsto (fun n => Zeta23.paperFT (WPA.kmol k n) z) atTop (𝓝 (Zeta23.paperFT k z)) := by
    intro z
    simp_rw [WPA.paperFT_kmol hk hks]
    simpa using (WPA.etaFT_tendsto z).mul_const (Zeta23.paperFT k z)

  obtain ⟨R, hR⟩ := hks.isCompact.isBounded.subset_closedBall 0
  have hR' : tsupport k ⊆ Set.Icc (-(|R| + 1)) (|R| + 1) := by
    intro x hx
    have := hR hx
    rw [Metric.mem_closedBall, Real.dist_eq, sub_zero] at this
    have := abs_le.mp (this.trans (le_abs_self R))
    exact ⟨by linarith, by linarith⟩
  have hRn : ∀ n, tsupport (WPA.kmol k n) ⊆ Set.Icc (-(|R| + 1)) (|R| + 1) := by
    intro n
    refine closure_minimal ?_ isClosed_Icc
    refine (support_convolution_subset (L := ContinuousLinearMap.lsmul ℝ ℝ)).trans ?_
    rintro x ⟨a, ha, b, hb, rfl⟩
    have h1 := WPA.eta_supp n ha
    have h2 := hR (subset_tsupport _ hb)
    rw [Metric.mem_closedBall, Real.dist_eq, sub_zero] at h2
    have h1' := abs_le.mp h1
    have h2' := abs_le.mp (h2.trans (le_abs_self R))
    exact ⟨by linarith, by linarith⟩
  set S := Finset.Ioc 0 ⌊Real.exp (|R| + 1)⌋₊
  have hprime_eq : ∀ g : ℝ → ℂ, tsupport g ⊆ Set.Icc (-(|R| + 1)) (|R| + 1) →
      ∑' n : ℕ, ((ArithmeticFunction.vonMangoldt n / Real.sqrt n : ℝ) : ℂ) * (g (Real.log n) + g (-Real.log n)) =
        ∑ n ∈ S, ((ArithmeticFunction.vonMangoldt n / Real.sqrt n : ℝ) : ℂ) * (g (Real.log n) + g (-Real.log n)) :=
    fun g hg => tsum_eq_sum fun n hn => Zeta23.EF.prime_summand_eq_zero hg hn
  have hprime : Tendsto (fun n => ∑' m : ℕ, ((ArithmeticFunction.vonMangoldt m / Real.sqrt m : ℝ) : ℂ) *
      (WPA.kmol k n (Real.log m) + WPA.kmol k n (-Real.log m))) atTop
      (𝓝 (∑' m : ℕ, ((ArithmeticFunction.vonMangoldt m / Real.sqrt m : ℝ) : ℂ) *
        (k (Real.log m) + k (-Real.log m)))) := by
    simp_rw [hprime_eq _ (hRn _), hprime_eq _ hR']
    exact tendsto_finsetSum S fun m _ =>
      ((WPA.kmol_tendsto hk _).add (WPA.kmol_tendsto hk _)).const_mul _

  obtain ⟨C, hC, hμ⟩ := abs_mu_le
  have hgB : ∀ r : ℝ, ‖(Zeta23.EF.gammaBracket r : ℂ)‖ ≤ 2 * π * C * (1 + Real.log (1 + |r|)) := by
    intro r
    rw [Complex.norm_real, Real.norm_eq_abs, WPA.gammaBracket_eq, abs_mul, abs_of_pos (by positivity)]
    have := hμ r
    nlinarith [Real.pi_pos]
  have hgBc : Continuous fun r : ℝ => (Zeta23.EF.gammaBracket r : ℂ) := by
    have : (fun r : ℝ => (Zeta23.EF.gammaBracket r : ℂ)) = fun r => ((2 * π * Zeta23.mu r : ℝ) : ℂ) := by
      funext r; rw [WPA.gammaBracket_eq]
    rw [this]
    exact Complex.continuous_ofReal.comp (continuous_const.mul WPA.mu_continuous)
  have hgamma : Tendsto (fun n => ∫ r : ℝ, Zeta23.paperFT (WPA.kmol k n) r * (Zeta23.EF.gammaBracket r : ℂ))
      atTop (𝓝 (∫ r : ℝ, Zeta23.paperFT k r * (Zeta23.EF.gammaBracket r : ℂ))) := by
    refine tendsto_integral_of_dominated_convergence
      (fun r : ℝ => M / (1 + (r - c) ^ 2) * (2 * π * C * (1 + Real.log (1 + |r|)))) (fun n => ?_)
      (by
        have := WPA.integrable_decay_log (M := M) (c := c) (C := 2 * π * C) hM (by positivity)
        refine this.congr (ae_of_all _ fun r => ?_)
        ring)
      (fun n => ae_of_all _ fun r => ?_) (ae_of_all _ fun r => ?_)
    · exact (((WPA.continuous_paperFT (hcont n) (WPA.kmol_hasCompactSupport hks n)).comp
        Complex.continuous_ofReal).mul hgBc).aestronglyMeasurable
    · rw [WPA.paperFT_kmol hk hks, norm_mul, norm_mul]
      have h1 := WPA.norm_etaFT_real_le n r
      have h2 := hdec r
      have h3 := hgB r
      have h0 := norm_nonneg (Zeta23.paperFT k (r : ℂ))
      have h4 := norm_nonneg ((Zeta23.EF.gammaBracket r : ℂ))
      have h5 := norm_nonneg (WPA.etaFT n r)
      calc ‖WPA.etaFT n r‖ * ‖Zeta23.paperFT k (r : ℂ)‖ * ‖(Zeta23.EF.gammaBracket r : ℂ)‖
          ≤ 1 * (M / (1 + (r - c) ^ 2)) * (2 * π * C * (1 + Real.log (1 + |r|))) := by gcongr
        _ = _ := by ring
    · simp_rw [WPA.paperFT_kmol hk hks]
      simpa [mul_assoc] using ((WPA.etaFT_tendsto r).mul_const
        (Zeta23.paperFT k r * (Zeta23.EF.gammaBracket r : ℂ)))
  have hRHS : Tendsto (fun n => Zeta23.EF.literatureRHS (WPA.kmol k n)) atTop
      (𝓝 (Zeta23.EF.literatureRHS k)) := by
    unfold Zeta23.EF.literatureRHS
    exact (((hpole _).add (hpole _)).sub hprime).add (hgamma.const_mul _)
  have hlim := tendsto_nhds_unique (hzero.congr fun n => hEF n) hRHS
  rw [← hlim]
  exact (Summable.of_norm_bounded hbsum hnorm).hasSum

end Distinct67
end
end Src_Distinct67_WPA_EFCont

section Src_Distinct67_WPA_WindowEF

open MeasureTheory Filter Complex
open scoped BigOperators Real ComplexOrder FourierTransform

noncomputable section

namespace Distinct67

namespace WPA

theorem summable_mult_div_shift (γ₀ : ℝ) :
    Summable fun z : Zeta23.zetaZeroConfig.carrier =>
      (Zeta23.zeroMult (z : ℂ) : ℝ) / (1 + ((z : ℂ).im - γ₀) ^ 2) := by
  have hs : Summable fun z : Zeta23.zetaZeroConfig.carrier =>
      (Zeta23.zeroMult (z : ℂ) : ℝ) / (1 + Complex.normSq (Zeta23.gammaOf (z : ℂ))) :=
    Zeta23.WeilEF.zero_sum_inv_sq Zeta23.zetaSeam
  refine (hs.mul_left ((5 / 2) * (1 + γ₀ ^ 2))).of_nonneg_of_le (fun z => by positivity) fun z => ?_
  have hz : Zeta23.IsNontrivialZero (z : ℂ) := z.2
  obtain ⟨-, hre0, hre1⟩ := hz
  set γ := (z : ℂ).im
  have hn : Complex.normSq (Zeta23.gammaOf (z : ℂ)) ≤ γ ^ 2 + 1 / 4 := by
    rw [Complex.normSq_apply, Zeta23.WeilEF.gammaOf_re, Zeta23.WeilEF.gammaOf_im]
    nlinarith
  have hpeetre : 1 + γ ^ 2 ≤ 2 * (1 + γ₀ ^ 2) * (1 + (γ - γ₀) ^ 2) := by
    nlinarith [sq_nonneg (γ₀ * (γ - γ₀) - 1), sq_nonneg (γ - 2 * γ₀), sq_nonneg γ₀, sq_nonneg (γ - γ₀)]
  have hm : (0 : ℝ) ≤ Zeta23.zeroMult (z : ℂ) := Nat.cast_nonneg _
  have h1 : 0 < 1 + (γ - γ₀) ^ 2 := by positivity
  have h2 : 0 < 1 + Complex.normSq (Zeta23.gammaOf (z : ℂ)) := by
    have := Complex.normSq_nonneg (Zeta23.gammaOf (z : ℂ)); linarith
  rw [mul_div_assoc', div_le_div_iff₀ h1 h2]
  have : 1 + Complex.normSq (Zeta23.gammaOf (z : ℂ)) ≤ 5 / 2 * (1 + γ₀ ^ 2) * (1 + (γ - γ₀) ^ 2) := by
    nlinarith
  nlinarith

theorem inv_max_sq_le {c : ℝ} (hc : 0 < c) (d : ℝ) :
    1 / max 1 |c * d| ^ 2 ≤ 2 * max 1 (1 / c ^ 2) / (1 + d ^ 2) := by
  have hM : 1 ≤ max 1 |c * d| := le_max_left _ _
  have hM2 : 0 < max 1 |c * d| ^ 2 := by positivity
  rw [div_le_div_iff₀ hM2 (by positivity), one_mul]
  rcases le_total (d ^ 2) 1 with hd | hd
  · have : 1 + d ^ 2 ≤ 2 := by linarith
    have h1 : 1 ≤ max 1 |c * d| ^ 2 := one_le_pow₀ hM
    have h2 : 1 ≤ max 1 (1 / c ^ 2) := le_max_left _ _
    nlinarith
  · have hcd : |c * d| ^ 2 ≤ max 1 |c * d| ^ 2 := pow_le_pow_left₀ (abs_nonneg _) (le_max_right _ _) 2
    rw [sq_abs, mul_pow] at hcd
    have h2 : 1 / c ^ 2 ≤ max 1 (1 / c ^ 2) := le_max_right _ _
    have hc2 : 0 < c ^ 2 := by positivity
    have : 1 + d ^ 2 ≤ 2 * d ^ 2 := by linarith
    calc 1 + d ^ 2 ≤ 2 * d ^ 2 := this
      _ = 2 * (1 / c ^ 2) * (c ^ 2 * d ^ 2) := by field_simp
      _ ≤ 2 * max 1 (1 / c ^ 2) * max 1 |c * d| ^ 2 := by gcongr

theorem check_real_bound (W : Window) (y : ℝ) : ‖W.check y‖ * max 1 |y| ≤ π * W.bvNorm := by
  have := W.check_bound y
  simpa using this

variable {ν : ℕ}

theorem norm_Mterm_le (W : Fin ν → Window) (ψ T : ℝ) (ρ : ℂ) (j k : Fin ν)
    (z : Zeta23.zetaZeroConfig.carrier) :
    ‖Mterm W ψ T ρ j k z‖ ≤ (Zeta23.zeroMult (z : ℂ) : ℝ) * (π * (W j).bvNorm) * (π * (W k).bvNorm) /
      max 1 |ψ * ((z : ℂ).im - ρ.im) * Real.log T / (2 * π)| ^ 2 := by
  set y := ψ * ((z : ℂ).im - ρ.im) * Real.log T / (2 * π)
  have hM : 0 < max 1 |y| := lt_of_lt_of_le one_pos (le_max_left _ _)
  have hj := check_real_bound (W j) y
  have hk := check_real_bound (W k) y
  unfold Mterm
  rw [norm_mul, norm_mul, norm_star, Complex.norm_natCast]
  rw [← le_div_iff₀ hM] at hj hk
  have h0j : 0 ≤ π * (W j).bvNorm / max 1 |y| := by have := (W j).bvNorm_nonneg; positivity
  calc (Zeta23.zeroMult (z : ℂ) : ℝ) * (‖(W j).check (y : ℂ)‖ * ‖(W k).check (y : ℂ)‖)
      ≤ (Zeta23.zeroMult (z : ℂ) : ℝ) * ((π * (W j).bvNorm / max 1 |y|) * (π * (W k).bvNorm / max 1 |y|)) := by
        gcongr
    _ = _ := by field_simp

theorem summable_norm_Mterm (W : Fin ν → Window) {ψ : ℝ} (hψ : 0 < ψ) {T : ℝ} (hT : 1 < T) (ρ : ℂ)
    (j k : Fin ν) : Summable fun z => ‖Mterm W ψ T ρ j k z‖ := by
  set c := ψ * Real.log T / (2 * π)
  have hc : 0 < c := div_pos (mul_pos hψ (Real.log_pos hT)) (by positivity)
  have hs := (summable_mult_div_shift ρ.im).mul_left
    ((π * (W j).bvNorm) * (π * (W k).bvNorm) * (2 * max 1 (1 / c ^ 2)))
  refine hs.of_nonneg_of_le (fun _ => norm_nonneg _) fun z => (norm_Mterm_le W ψ T ρ j k z).trans ?_
  have hy : ψ * ((z : ℂ).im - ρ.im) * Real.log T / (2 * π) = c * ((z : ℂ).im - ρ.im) := by
    simp only [c]; ring
  rw [hy]
  have h := inv_max_sq_le hc ((z : ℂ).im - ρ.im)
  have hA : 0 ≤ (π * (W j).bvNorm) * (π * (W k).bvNorm) := by
    have := (W j).bvNorm_nonneg; have := (W k).bvNorm_nonneg; positivity
  have hm : (0 : ℝ) ≤ Zeta23.zeroMult (z : ℂ) := Nat.cast_nonneg _
  calc (Zeta23.zeroMult (z : ℂ) : ℝ) * (π * (W j).bvNorm) * (π * (W k).bvNorm) /
        max 1 |c * ((z : ℂ).im - ρ.im)| ^ 2
      = (Zeta23.zeroMult (z : ℂ) : ℝ) * ((π * (W j).bvNorm) * (π * (W k).bvNorm)) *
          (1 / max 1 |c * ((z : ℂ).im - ρ.im)| ^ 2) := by ring
    _ ≤ (Zeta23.zeroMult (z : ℂ) : ℝ) * ((π * (W j).bvNorm) * (π * (W k).bvNorm)) *
          (2 * max 1 (1 / c ^ 2) / (1 + ((z : ℂ).im - ρ.im) ^ 2)) := by gcongr
    _ = _ := by ring

open Matrix in

theorem matrix_ineq_i_aux (W : Fin ν → Window) {ψ : ℝ} (hψ : 0 < ψ) {T : ℝ} (hT : 1 < T)
    (ρ : Zeta23.zetaZeroConfig.carrier) :
    (∀ j k, Summable fun z => ‖Mterm W ψ T ρ j k z‖) ∧
      (Mfull W ψ T ρ - ((Zeta23.zeroMult ρ : ℕ) : ℂ) • ccStar W).PosSemidef := by
  refine ⟨fun j k => summable_norm_Mterm W hψ hT ρ j k, ?_⟩
  set a : Zeta23.zetaZeroConfig.carrier → Fin ν → ℂ := fun z j =>
    (W j).check ((ψ * ((z : ℂ).im - (ρ : ℂ).im) * Real.log T / (2 * π) : ℝ) : ℂ) with ha
  have hterm : ∀ z j k, Mterm W ψ T ρ j k z = (Zeta23.zeroMult (z : ℂ) : ℂ) * (a z j * star (a z k)) :=
    fun z j k => rfl
  have hsum : ∀ j k, Summable fun z => Mterm W ψ T ρ j k z := fun j k =>
    (summable_norm_Mterm W hψ hT ρ j k).of_norm
  have haρ : a ρ = cvec W := by
    funext j
    simp only [ha, sub_self, mul_zero, zero_mul, zero_div, Complex.ofReal_zero, Window.check_zero, cvec]
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun x => ?_
  · refine IsHermitian.sub ?_ ?_
    · ext j k
      simp only [Matrix.conjTranspose_apply, Mfull, Matrix.of_apply]
      rw [tsum_star]
      refine tsum_congr fun z => ?_
      rw [hterm, hterm, star_mul', star_mul', star_star, star_natCast]
      ring
    · exact (Matrix.posSemidef_vecMulVec_self_star (cvec W)).isHermitian.smul (by simp [IsSelfAdjoint])
  ·
    set S : Zeta23.zetaZeroConfig.carrier → ℂ := fun z => ∑ j, star (x j) * a z j
    set f : Zeta23.zetaZeroConfig.carrier → ℝ := fun z => (Zeta23.zeroMult (z : ℂ) : ℝ) * ‖S z‖ ^ 2
    have hfz : ∀ z, ∑ j, ∑ k, star (x j) * x k * Mterm W ψ T ρ j k z = (f z : ℂ) := by
      intro z
      have e : (f z : ℂ) = (Zeta23.zeroMult (z : ℂ) : ℂ) * (S z * star (S z)) := by
        simp only [f]
        rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
        push_cast; ring
      rw [e]
      simp only [hterm, S, star_sum, star_mul', star_star]
      rw [Finset.sum_mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      ring
    have hf0 : ∀ z, 0 ≤ f z := fun z => by positivity
    have hfs : Summable f := by
      have : Summable fun z => ∑ j, ∑ k, star (x j) * x k * Mterm W ψ T ρ j k z :=
        summable_sum fun j _ => summable_sum fun k _ => (hsum j k).mul_left _
      exact (Complex.summable_ofReal.mp (this.congr hfz))
    have hq : star x ⬝ᵥ (Mfull W ψ T ρ *ᵥ x) = ((∑' z, f z : ℝ) : ℂ) := by
      rw [Complex.ofReal_tsum, ← tsum_congr hfz,
        Summable.tsum_finsetSum fun j _ => summable_sum fun k _ => (hsum j k).mul_left _]
      simp only [dotProduct, mulVec, Pi.star_apply, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Summable.tsum_finsetSum fun k _ => (hsum j k).mul_left _]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [tsum_mul_left]
      simp only [Mfull, Matrix.of_apply]
      ring
    have hρ : star x ⬝ᵥ ((((Zeta23.zeroMult ρ : ℕ) : ℂ) • ccStar W) *ᵥ x) = ((f ρ : ℝ) : ℂ) := by
      rw [smul_mulVec, dotProduct_smul, ccStar, WPA.dotProduct_vecMulVec_mulVec]
      simp only [f, S, haρ, smul_eq_mul]
      have : ‖star (cvec W) ⬝ᵥ x‖ = ‖∑ j, star (x j) * cvec W j‖ := by
        rw [← norm_star, Matrix.star_dotProduct, star_star, dotProduct]
        rfl
      rw [this]
      push_cast; ring
    rw [sub_mulVec, dotProduct_sub, hq, hρ, ← Complex.ofReal_sub, Complex.zero_le_real, sub_nonneg]
    exact hfs.le_tsum ρ fun z _ => hf0 z

def kwin (W : Fin ν → Window) (ψ T : ℝ) (j k : Fin ν) (γ : ℝ) (x : ℝ) : ℂ :=
  ((Real.log T)⁻¹ : ℂ) * Complex.exp (-(I * γ * x)) * phiW W ψ j k (x / Real.log T)

variable (W : Fin ν → Window) {ψ T : ℝ} (j k : Fin ν) (γ : ℝ)

theorem kwin_continuous (hψ : 0 < ψ) : Continuous (kwin W ψ T j k γ) := by
  unfold kwin
  exact (by fun_prop : Continuous fun x : ℝ => ((Real.log T)⁻¹ : ℂ) * Complex.exp (-(I * γ * x))).mul
    ((phiW_continuous W hψ j k).comp (continuous_id.div_const _))

theorem kwin_eq_zero (hψ : 0 < ψ) (hT : 1 < T) {x : ℝ} (hx : ψ * Real.log T < |x|) :
    kwin W ψ T j k γ x = 0 := by
  have hL := Real.log_pos hT
  unfold kwin
  rw [phiW_eq_zero W hψ j k, mul_zero]
  rw [abs_div, abs_of_pos hL, lt_div_iff₀ hL]
  exact hx

theorem kwin_hasCompactSupport (hψ : 0 < ψ) (hT : 1 < T) : HasCompactSupport (kwin W ψ T j k γ) := by
  refine HasCompactSupport.intro (isCompact_Icc (a := -(ψ * Real.log T)) (b := ψ * Real.log T)) fun x hx => ?_
  apply kwin_eq_zero W j k γ hψ hT
  rw [Set.mem_Icc, not_and_or, not_le, not_le] at hx
  rcases hx with h | h
  · rw [abs_of_neg (by have := mul_pos hψ (Real.log_pos hT); linarith)]; linarith
  · rw [abs_of_pos (by have := mul_pos hψ (Real.log_pos hT); linarith)]; exact h

theorem paperFT_kwin (hψ : 0 < ψ) (hT : 1 < T) (z : ℂ) :
    Zeta23.paperFT (kwin W ψ T j k γ) z =
      (W j).check (ψ * ((z - γ) * Real.log T / (2 * π))) *
        star ((W k).check (ψ * star ((z - γ) * Real.log T / (2 * π)))) := by
  have hL := Real.log_pos hT
  rw [← phiW_fourier W hψ j k]
  unfold Zeta23.paperFT kwin
  have h := Measure.integral_comp_mul_left (fun x : ℝ => ((Real.log T)⁻¹ : ℂ) *
    Complex.exp (-(I * γ * x)) * phiW W ψ j k (x / Real.log T) * Complex.exp (I * z * x)) (Real.log T)
  rw [abs_inv, abs_of_pos hL] at h
  have h' : ∫ x : ℝ, ((Real.log T)⁻¹ : ℂ) * Complex.exp (-(I * γ * x)) * phiW W ψ j k (x / Real.log T) *
      Complex.exp (I * z * x) = (Real.log T : ℂ) * ∫ u : ℝ, ((Real.log T)⁻¹ : ℂ) *
        Complex.exp (-(I * γ * ((Real.log T * u : ℝ) : ℂ))) * phiW W ψ j k (Real.log T * u / Real.log T) *
          Complex.exp (I * z * ((Real.log T * u : ℝ) : ℂ)) := by
    rw [h, Complex.real_smul, ← mul_assoc, ← Complex.ofReal_mul, mul_inv_cancel₀ hL.ne',
      Complex.ofReal_one, one_mul]
  rw [h', ← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun u => ?_)
  simp only
  rw [mul_div_cancel_left₀ u hL.ne']
  have hLc : (Real.log T : ℂ) ≠ 0 := by exact_mod_cast hL.ne'
  have hinv : (Real.log T : ℂ) * ((Real.log T : ℂ))⁻¹ = 1 := mul_inv_cancel₀ hLc
  calc (Real.log T : ℂ) * (((Real.log T : ℂ))⁻¹ * Complex.exp (-(I * γ * ((Real.log T * u : ℝ) : ℂ))) *
        phiW W ψ j k u * Complex.exp (I * z * ((Real.log T * u : ℝ) : ℂ)))
      = ((Real.log T : ℂ) * ((Real.log T : ℂ))⁻¹) * (phiW W ψ j k u *
          (Complex.exp (-(I * γ * ((Real.log T * u : ℝ) : ℂ))) * Complex.exp (I * z * ((Real.log T * u : ℝ) : ℂ)))) := by
        ring
    _ = phiW W ψ j k u * Complex.exp (2 * π * I * u * ((z - γ) * Real.log T / (2 * π))) := by
        rw [hinv, one_mul, ← Complex.exp_add]
        congr 2
        push_cast
        field_simp
        ring

theorem paperFT_kwin_real (hψ : 0 < ψ) (hT : 1 < T) (r : ℝ) :
    Zeta23.paperFT (kwin W ψ T j k γ) r =
      (W j).check ((ψ * (r - γ) * Real.log T / (2 * π) : ℝ) : ℂ) *
        star ((W k).check ((ψ * (r - γ) * Real.log T / (2 * π) : ℝ) : ℂ)) := by
  rw [paperFT_kwin W j k γ hψ hT]
  have e : (ψ : ℂ) * (((r : ℂ) - γ) * Real.log T / (2 * π)) = ((ψ * (r - γ) * Real.log T / (2 * π) : ℝ) : ℂ) := by
    push_cast; ring
  have e' : (ψ : ℂ) * star (((r : ℂ) - γ) * Real.log T / (2 * π)) =
      ((ψ * (r - γ) * Real.log T / (2 * π) : ℝ) : ℂ) := by
    have h0 : ((r : ℂ) - γ) * (Real.log T : ℂ) / (2 * π) = (((r - γ) * Real.log T / (2 * π) : ℝ) : ℂ) := by
      push_cast; ring
    rw [h0, Complex.star_def, Complex.conj_ofReal]
    push_cast; ring
  rw [e, e']

theorem norm_paperFT_kwin_real_le (hψ : 0 < ψ) (hT : 1 < T) (r : ℝ) :
    ‖Zeta23.paperFT (kwin W ψ T j k γ) r‖ ≤ (π * (W j).bvNorm) * (π * (W k).bvNorm) /
      max 1 |ψ * (r - γ) * Real.log T / (2 * π)| ^ 2 := by
  set y := ψ * (r - γ) * Real.log T / (2 * π)
  rw [paperFT_kwin_real W j k γ hψ hT, norm_mul, norm_star]
  have hM : 0 < max 1 |y| := lt_of_lt_of_le one_pos (le_max_left _ _)
  have hj := check_real_bound (W j) y
  have hk := check_real_bound (W k) y
  rw [← le_div_iff₀ hM] at hj hk
  have h0j : 0 ≤ π * (W j).bvNorm / max 1 |y| := by have := (W j).bvNorm_nonneg; positivity
  calc ‖(W j).check (y : ℂ)‖ * ‖(W k).check (y : ℂ)‖ ≤ (π * (W j).bvNorm / max 1 |y|) *
        (π * (W k).bvNorm / max 1 |y|) := mul_le_mul hj hk (norm_nonneg _) h0j
    _ = _ := by field_simp

theorem norm_paperFT_kwin_real_le' (hψ : 0 < ψ) (hT : 1 < T) (r : ℝ) :
    ‖Zeta23.paperFT (kwin W ψ T j k γ) r‖ ≤
      (π * (W j).bvNorm) * (π * (W k).bvNorm) * (2 * max 1 (1 / (ψ * Real.log T / (2 * π)) ^ 2)) /
        (1 + (r - γ) ^ 2) := by
  set c := ψ * Real.log T / (2 * π)
  have hc : 0 < c := div_pos (mul_pos hψ (Real.log_pos hT)) (by positivity)
  refine (norm_paperFT_kwin_real_le W j k γ hψ hT r).trans ?_
  have hy : ψ * (r - γ) * Real.log T / (2 * π) = c * (r - γ) := by simp only [c]; ring
  rw [hy]
  have h := inv_max_sq_le hc (r - γ)
  have hA : 0 ≤ (π * (W j).bvNorm) * (π * (W k).bvNorm) := by
    have := (W j).bvNorm_nonneg; have := (W k).bvNorm_nonneg; positivity
  calc (π * (W j).bvNorm) * (π * (W k).bvNorm) / max 1 |c * (r - γ)| ^ 2
      = (π * (W j).bvNorm) * (π * (W k).bvNorm) * (1 / max 1 |c * (r - γ)| ^ 2) := by ring
    _ ≤ (π * (W j).bvNorm) * (π * (W k).bvNorm) * (2 * max 1 (1 / c ^ 2) / (1 + (r - γ) ^ 2)) := by gcongr
    _ = _ := by ring

theorem Mterm_eq_paperFT (hψ : 0 < ψ) (hT : 1 < T) (ρ : ℂ) (z : Zeta23.zetaZeroConfig.carrier) :
    Mterm W ψ T ρ j k z = (Zeta23.zeroMult (z : ℂ) : ℂ) * Zeta23.paperFT (kwin W ψ T j k ρ.im) ((z : ℂ).im : ℝ) := by
  rw [paperFT_kwin_real W j k ρ.im hψ hT]
  rfl

theorem Mfull_eq_literatureRHS (hRH : RiemannHypothesis) (hψ : 0 < ψ) (hT : 1 < T) (ρ : ℂ) :
    Mfull W ψ T ρ j k = Zeta23.EF.literatureRHS (kwin W ψ T j k ρ.im) := by
  have h := EF_cont hRH (kwin_continuous W j k ρ.im hψ) (kwin_hasCompactSupport W j k ρ.im hψ hT)
    (norm_paperFT_kwin_real_le' W j k ρ.im hψ hT)
  rw [← h.tsum_eq]
  simp only [Mfull, Matrix.of_apply]
  exact tsum_congr fun z => Mterm_eq_paperFT W j k hψ hT ρ z

theorem prime_sum_kwin (hψ : 0 < ψ) (hT : 1 < T) {ρ : ℂ} (hρ : ρ.re = 1 / 2) :
    ∑' n : ℕ, ((ArithmeticFunction.vonMangoldt n / Real.sqrt n : ℝ) : ℂ) *
        (kwin W ψ T j k ρ.im (Real.log n) + kwin W ψ T j k ρ.im (-Real.log n)) =
      Jwin W ψ T j k ρ + star (Jwin W ψ T k j ρ) := by
  have hL := Real.log_pos hT
  rw [tsum_eq_sum (s := Finset.Icc 1 ⌊T ^ ψ⌋₊)]
  · unfold Jwin
    rw [star_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun n hn => ?_
    have hn1 : 0 < n := (Finset.mem_Icc.mp hn).1
    have hpow := FejerMultiplicity.on_line_power hρ hn1
    have hφ := phiW_neg W ψ j k (Real.log n / Real.log T)
    rw [mul_add]
    congr 1
    · simp only [kwin, un]
      rw [hpow]
      push_cast
      ring
    · simp only [kwin, un]
      rw [neg_div, hφ, hpow]
      simp only [star_mul', Complex.star_def, map_mul, ← Complex.exp_conj, Complex.conj_ofReal, map_neg,
        Complex.conj_I]
      push_cast
      have e : ∀ a x : ℂ, -(I * a * -x) = - -I * a * x := fun a x => by ring
      simp only [e]
      ring
  · intro n hn
    rcases Nat.eq_zero_or_pos n with h0 | hpos
    · subst h0; simp
    · have hlt := lt_un_of_not_mem hT hpos hn
      unfold un at hlt
      rw [lt_div_iff₀ hL] at hlt
      have hlog : 0 ≤ Real.log n := Real.log_nonneg (by exact_mod_cast hpos)
      rw [kwin_eq_zero W j k ρ.im hψ hT (by rw [abs_of_nonneg hlog]; linarith),
        kwin_eq_zero W j k ρ.im hψ hT (by rw [abs_neg, abs_of_nonneg hlog]; linarith)]
      simp

theorem integrable_paperFT_kwin (hψ : 0 < ψ) (hT : 1 < T) :
    Integrable fun r : ℝ => Zeta23.paperFT (kwin W ψ T j k γ) r := by
  refine ((integrable_inv_one_add_sq.comp_sub_right γ).const_mul
    ((π * (W j).bvNorm) * (π * (W k).bvNorm) * (2 * max 1 (1 / (ψ * Real.log T / (2 * π)) ^ 2)))).mono'
    ((continuous_paperFT (kwin_continuous W j k γ hψ) (kwin_hasCompactSupport W j k γ hψ hT)).comp
      Complex.continuous_ofReal).aestronglyMeasurable (ae_of_all _ fun r => ?_)
  refine (norm_paperFT_kwin_real_le' W j k γ hψ hT r).trans (le_of_eq ?_)
  simp only [Function.comp, div_eq_mul_inv]

theorem integral_paperFT_kwin (hψ : 0 < ψ) (hT : 1 < T) :
    ∫ r : ℝ, Zeta23.paperFT (kwin W ψ T j k γ) r = 2 * π * (((Real.log T)⁻¹ : ℝ) : ℂ) * Gmat W ψ j k := by
  have hc := kwin_continuous W j k γ (T := T) hψ
  have hcs := kwin_hasCompactSupport W j k γ hψ hT
  have hP := integrable_paperFT_kwin W j k γ hψ hT
  have hF : Integrable (𝓕 (kwin W ψ T j k γ)) := by
    have := hP.comp_mul_left' (show (-(2 * π) : ℝ) ≠ 0 by have := Real.pi_pos; linarith)
    refine this.congr (ae_of_all _ fun ξ => ?_)
    simp only [Function.comp]
    rw [Zeta23.EF.paperFT_ofReal_eq_fourier]
    congr 1
    field_simp
  have hinv := Zeta23.EF.paper_inversion hc (hc.integrable_of_hasCompactSupport hcs) hF 0
  simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero, mul_one] at hinv
  have h0 : kwin W ψ T j k γ 0 = (((Real.log T)⁻¹ : ℝ) : ℂ) * Gmat W ψ j k := by
    simp [kwin, Gmat]
  rw [h0] at hinv
  have h2π : (2 * π : ℂ) ≠ 0 := by have := Real.pi_pos; exact_mod_cast (by positivity : (2 * π : ℝ) ≠ 0)
  calc ∫ r : ℝ, Zeta23.paperFT (kwin W ψ T j k γ) r
      = 2 * π * (1 / (2 * π) * ∫ r : ℝ, Zeta23.paperFT (kwin W ψ T j k γ) r) := by field_simp
    _ = 2 * π * ((((Real.log T)⁻¹ : ℝ) : ℂ) * Gmat W ψ j k) := by rw [← hinv]
    _ = _ := by ring

theorem gamma_kwin (hψ : 0 < ψ) (hT : 1 < T) :
    (1 / (2 * π) : ℂ) * ∫ r : ℝ, Zeta23.paperFT (kwin W ψ T j k γ) r * (Zeta23.EF.gammaBracket r : ℂ) =
      ((lambdaGamma T γ : ℝ) : ℂ) * Gmat W ψ j k +
        ∫ r : ℝ, Zeta23.paperFT (kwin W ψ T j k γ) r *
          ((Zeta23.mu r - 1 / (2 * π) * Real.log (|γ| / (2 * π)) : ℝ) : ℂ) := by
  have hL := Real.log_pos hT
  rw [Zeta23.EF.gamma_term]
  have hP := integrable_paperFT_kwin W j k γ hψ hT
  set c₀ := 1 / (2 * π) * Real.log (|γ| / (2 * π))
  obtain ⟨C, hC, hμ⟩ := abs_mu_le
  set M := (π * (W j).bvNorm) * (π * (W k).bvNorm) * (2 * max 1 (1 / (ψ * Real.log T / (2 * π)) ^ 2))
  have hM : 0 ≤ M := by
    have := (W j).bvNorm_nonneg; have := (W k).bvNorm_nonneg; positivity
  have hcP : Continuous fun r : ℝ => Zeta23.paperFT (kwin W ψ T j k γ) r :=
    (continuous_paperFT (kwin_continuous W j k γ hψ) (kwin_hasCompactSupport W j k γ hψ hT)).comp
      Complex.continuous_ofReal
  have hint1 : Integrable fun r : ℝ => Zeta23.paperFT (kwin W ψ T j k γ) r *
      ((Zeta23.mu r - c₀ : ℝ) : ℂ) := by
    have hb := (integrable_decay_log (M := M) (c := γ) (C := C) hM hC).add
      ((integrable_inv_one_add_sq.comp_sub_right γ).const_mul (M * |c₀|))
    refine hb.mono' (hcP.mul (Complex.continuous_ofReal.comp
      (mu_continuous.sub continuous_const))).aestronglyMeasurable (ae_of_all _ fun r => ?_)
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    have h1 := norm_paperFT_kwin_real_le' W j k γ hψ hT r
    have h2 : |Zeta23.mu r - c₀| ≤ C * (1 + Real.log (1 + |r|)) + |c₀| := (abs_sub _ _).trans (by linarith [hμ r])
    have hd : 0 < 1 + (r - γ) ^ 2 := by positivity
    calc ‖Zeta23.paperFT (kwin W ψ T j k γ) r‖ * |Zeta23.mu r - c₀|
        ≤ M / (1 + (r - γ) ^ 2) * (C * (1 + Real.log (1 + |r|)) + |c₀|) :=
          mul_le_mul h1 h2 (abs_nonneg _) (by positivity)
      _ = M / (1 + (r - γ) ^ 2) * (C * (1 + Real.log (1 + |r|))) + M * |c₀| * (1 + (r - γ) ^ 2)⁻¹ := by
          field_simp
  have hsplit : ∫ τ : ℝ, Zeta23.paperFT (kwin W ψ T j k γ) τ * (Zeta23.mu τ : ℂ) =
      (∫ r : ℝ, Zeta23.paperFT (kwin W ψ T j k γ) r * ((Zeta23.mu r - c₀ : ℝ) : ℂ)) +
        (c₀ : ℂ) * ∫ r : ℝ, Zeta23.paperFT (kwin W ψ T j k γ) r := by
    rw [← integral_const_mul, ← integral_add hint1 (hP.const_mul _)]
    refine integral_congr_ae (ae_of_all _ fun r => ?_)
    simp only
    push_cast; ring
  rw [hsplit, integral_paperFT_kwin W j k γ hψ hT, add_comm]
  congr 1
  have hlam : lambdaGamma T γ = Real.log (|γ| / (2 * π)) / Real.log T := by
    rw [lambdaGamma, ← Real.log_abs, abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 * π)]
  rw [hlam]
  simp only [c₀]
  have : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_pos.ne'
  push_cast
  field_simp

theorem Mfull_sub_eq (hRH : RiemannHypothesis) (hψ : 0 < ψ) (hT : 1 < T) {ρ : ℂ} (hρ : ρ.re = 1 / 2) :
    Mfull W ψ T ρ j k - (((lambdaGamma T ρ.im : ℝ) : ℂ) * Gmat W ψ j k - Jwin W ψ T j k ρ -
        star (Jwin W ψ T k j ρ)) =
      Zeta23.paperFT (kwin W ψ T j k ρ.im) (I / 2) + Zeta23.paperFT (kwin W ψ T j k ρ.im) (-I / 2) +
        ∫ r : ℝ, Zeta23.paperFT (kwin W ψ T j k ρ.im) r *
          ((Zeta23.mu r - 1 / (2 * π) * Real.log (|ρ.im| / (2 * π)) : ℝ) : ℂ) := by
  rw [Mfull_eq_literatureRHS W j k hRH hψ hT ρ, Zeta23.EF.literatureRHS, prime_sum_kwin W j k hψ hT hρ,
    gamma_kwin W j k ρ.im hψ hT]
  ring

end WPA

end Distinct67
end
end Src_Distinct67_WPA_WindowEF

section Src_Distinct67_WPA_EFBounds

open MeasureTheory Filter Complex
open scoped BigOperators Real ComplexOrder

noncomputable section

namespace Distinct67

namespace WPA

theorem integrable_rho_sq {ϱ : ℝ} (hϱ : 0 < ϱ) : Integrable fun v : ℝ => ϱ ^ 2 / (ϱ ^ 2 + v ^ 2) := by
  refine (integrable_inv_one_add_sq.comp_div hϱ.ne').congr (ae_of_all _ fun v => ?_)
  simp only
  field_simp

theorem integral_rho_sq {ϱ : ℝ} (hϱ : 0 < ϱ) : ∫ v : ℝ, ϱ ^ 2 / (ϱ ^ 2 + v ^ 2) = π * ϱ := by
  have h := Measure.integral_comp_div (fun v : ℝ => (1 + v ^ 2)⁻¹) ϱ
  rw [integral_univ_inv_one_add_sq, abs_of_pos hϱ, smul_eq_mul] at h
  rw [← mul_comm, ← h]
  refine integral_congr_ae (ae_of_all _ fun v => ?_)
  simp only
  field_simp

theorem integral_near {ϱ X : ℝ} (hϱ : 0 < ϱ) (hX : 0 ≤ X) :
    ∫ t in Set.Ioi 0, Set.indicator (Set.Iic X) (fun t : ℝ => ϱ / (ϱ + t)) t = ϱ * Real.log (1 + X / ϱ) := by
  rw [setIntegral_indicator measurableSet_Iic, Set.Ioi_inter_Iic, ← intervalIntegral.integral_of_le hX]
  have e : (fun t : ℝ => ϱ / (ϱ + t)) = fun t => ϱ * (ϱ + t)⁻¹ := by funext t; ring
  rw [e, intervalIntegral.integral_const_mul, intervalIntegral.integral_comp_add_left (fun x => x⁻¹),
    integral_inv]
  · congr 1
    rw [add_zero]
    congr 1
    field_simp
  · rw [Set.uIcc_of_le (by linarith)]
    intro h
    exact absurd h.1 (by linarith)

theorem integrableOn_near {ϱ X : ℝ} (hϱ : 0 < ϱ) :
    IntegrableOn (Set.indicator (Set.Iic X) (fun t : ℝ => ϱ / (ϱ + t))) (Set.Ioi 0) := by
  rw [IntegrableOn, integrable_indicator_iff measurableSet_Iic, IntegrableOn,
    Measure.restrict_restrict measurableSet_Iic]
  refine (ContinuousOn.integrableOn_Icc (a := 0) (b := X) ?_).mono_set ?_
  · refine continuousOn_const.div (continuousOn_const.add continuousOn_id) fun t ht => ?_
    have := ht.1; positivity
  · rintro t ⟨h1, h2⟩; exact ⟨le_of_lt h2, h1⟩

theorem integral_Ioi_inv_sq {X : ℝ} (hX : 0 < X) : ∫ t in Set.Ioi X, t ^ (-2 : ℝ) = 1 / X := by
  rw [integral_Ioi_rpow_of_lt (by norm_num) hX]
  rw [show (-2 : ℝ) + 1 = -1 by norm_num, Real.rpow_neg_one]
  field_simp

theorem integral_Ioi_rpow_three_halves {X : ℝ} (hX : 0 < X) :
    ∫ t in Set.Ioi X, t ^ (-(3 / 2) : ℝ) = 2 / Real.sqrt X := by
  rw [integral_Ioi_rpow_of_lt (by norm_num) hX]
  rw [show -(3 / 2 : ℝ) + 1 = -(1 / 2) by norm_num, Real.rpow_neg hX.le, ← Real.sqrt_eq_rpow]
  field_simp

theorem mu_near {C : ℝ} (hS : ∀ τ : ℝ, 1 ≤ |τ| →
    |Zeta23.mu τ - 1 / (2 * π) * Real.log (|τ| / (2 * π))| ≤ C / τ ^ 2)
    {γ v : ℝ} (hγ : 2 ≤ |γ|) (hv : |v| ≤ |γ| / 2) :
    |Zeta23.mu (v + γ) - 1 / (2 * π) * Real.log (|γ| / (2 * π))| ≤ 4 * max C 0 / γ ^ 2 + |v| / (π * |γ|) := by
  have hγ0 : 0 < |γ| := by linarith
  have h1 : |γ| / 2 ≤ |v + γ| := by
    have := abs_sub_abs_le_abs_sub γ (-v)
    rw [sub_neg_eq_add, abs_neg, add_comm γ v] at this
    linarith
  have hτ : 1 ≤ |v + γ| := by linarith
  have hS' := hS _ hτ
  have hγ2 : 0 < γ ^ 2 := by nlinarith [sq_abs γ]
  have hsq : γ ^ 2 / 4 ≤ (v + γ) ^ 2 := by
    have := pow_le_pow_left₀ (by positivity) h1 2
    rw [div_pow, sq_abs, sq_abs] at this
    norm_num at this
    linarith
  have hC1 : C / (v + γ) ^ 2 ≤ 4 * max C 0 / γ ^ 2 := by
    have hpos : 0 < (v + γ) ^ 2 := by linarith
    calc C / (v + γ) ^ 2 ≤ max C 0 / (v + γ) ^ 2 := div_le_div_of_nonneg_right (le_max_left _ _) hpos.le
      _ ≤ max C 0 / (γ ^ 2 / 4) := div_le_div_of_nonneg_left (le_max_right _ _) (div_pos hγ2 (by norm_num)) hsq
      _ = 4 * max C 0 / γ ^ 2 := by field_simp

  set x := |v + γ| / |γ| with hx
  have hx0 : 1 / 2 ≤ x := by rw [hx, le_div_iff₀ hγ0]; linarith
  have hxv : |x - 1| ≤ |v| / |γ| := by
    rw [hx, div_sub_one hγ0.ne', abs_div, abs_of_pos hγ0]
    exact div_le_div_of_nonneg_right (by
      have := abs_abs_sub_abs_le_abs_sub (v + γ) γ
      simpa using this) hγ0.le
  have hlog : |Real.log x| ≤ 2 * (|v| / |γ|) := by
    have hxpos : 0 < x := by linarith
    have u1 := Real.log_le_sub_one_of_pos hxpos
    have u2 := Real.one_sub_inv_le_log_of_pos hxpos
    have u3 : 1 - x⁻¹ = (x - 1) / x := by field_simp
    rw [abs_le] at hxv ⊢
    constructor
    · rw [u3] at u2
      have : -(2 * (|v| / |γ|)) ≤ (x - 1) / x := by
        rw [le_div_iff₀ hxpos]
        have : 0 ≤ |v| / |γ| := by positivity
        nlinarith
      linarith
    · linarith
  have hlog' : Real.log (|v + γ| / (2 * π)) - Real.log (|γ| / (2 * π)) = Real.log x := by
    rw [hx, Real.log_div (by positivity) (by positivity), Real.log_div (by positivity) (by positivity),
      Real.log_div (by positivity) (by positivity)]
    ring
  have htri : |Zeta23.mu (v + γ) - 1 / (2 * π) * Real.log (|γ| / (2 * π))| ≤
      |Zeta23.mu (v + γ) - 1 / (2 * π) * Real.log (|v + γ| / (2 * π))| + 1 / (2 * π) * |Real.log x| := by
    have : Zeta23.mu (v + γ) - 1 / (2 * π) * Real.log (|γ| / (2 * π)) =
        (Zeta23.mu (v + γ) - 1 / (2 * π) * Real.log (|v + γ| / (2 * π))) + 1 / (2 * π) * Real.log x := by
      rw [← hlog']; ring
    rw [this]
    refine (abs_add_le _ _).trans (le_of_eq ?_)
    rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 1 / (2 * π))]
  refine htri.trans ?_
  have : 1 / (2 * π) * |Real.log x| ≤ |v| / (π * |γ|) := by
    calc 1 / (2 * π) * |Real.log x| ≤ 1 / (2 * π) * (2 * (|v| / |γ|)) :=
          mul_le_mul_of_nonneg_left hlog (by positivity)
      _ = |v| / (π * |γ|) := by field_simp
  linarith

theorem mu_far {C : ℝ} (hC : 0 ≤ C) (hμ : ∀ τ : ℝ, |Zeta23.mu τ| ≤ C * (1 + Real.log (1 + |τ|)))
    {γ v : ℝ} (hγ : 2 ≤ |γ|) (hv : |γ| / 2 < |v|) :
    |Zeta23.mu (v + γ) - 1 / (2 * π) * Real.log (|γ| / (2 * π))| ≤ 3 * (C + 1) * (1 + Real.log |v|) := by
  have hv1 : 1 < |v| := by linarith
  have hlv : 0 ≤ Real.log |v| := Real.log_nonneg hv1.le
  have h4 : Real.log 4 ≤ 2 := by
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 4 / Real.exp 1 by positivity)
    rw [Real.log_div (by norm_num) (Real.exp_pos 1).ne', Real.log_exp] at this
    have he : 2.7 < Real.exp 1 := by
      have := Real.exp_one_gt_d9; norm_num at this ⊢; linarith
    have : 4 / Real.exp 1 - 1 ≤ 1 := by rw [div_sub_one (Real.exp_pos 1).ne', div_le_one (Real.exp_pos 1)]; linarith
    linarith
  have hlogπ : Real.log (4 * π) ≤ 3 := by
    have hπ : π < 3.15 := Real.pi_lt_d2
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 4 * π / Real.exp 2 by positivity)
    rw [Real.log_div (by positivity) (Real.exp_pos 2).ne', Real.log_exp] at this
    have he : 7.3 < Real.exp 2 := by
      have := Real.exp_one_gt_d9
      have h2 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
      rw [h2]; nlinarith
    have : 4 * π / Real.exp 2 - 1 ≤ 1 := by
      rw [div_sub_one (Real.exp_pos 2).ne', div_le_one (Real.exp_pos 2)]; nlinarith
    linarith

  have hA : |Zeta23.mu (v + γ)| ≤ C * (3 + Real.log |v|) := by
    refine (hμ _).trans (mul_le_mul_of_nonneg_left ?_ hC)
    have hle : 1 + |v + γ| ≤ 4 * |v| := by
      have := abs_add_le v γ; linarith
    have := Real.log_le_log (by positivity) hle
    rw [Real.log_mul (by norm_num) (by positivity)] at this
    linarith

  have hB : |Real.log (|γ| / (2 * π))| ≤ 3 + Real.log |v| := by
    have hg : 0 < |γ| := by linarith
    rw [Real.log_div hg.ne' (by positivity)]
    have hlg : 0 ≤ Real.log |γ| := Real.log_nonneg (by linarith)
    have hl2π : 0 ≤ Real.log (2 * π) := Real.log_nonneg (by linarith [Real.pi_gt_three])
    have hlγ : Real.log |γ| ≤ Real.log 2 + Real.log |v| := by
      rw [← Real.log_mul (by norm_num) (by positivity)]
      exact Real.log_le_log hg (by linarith)
    have : Real.log 2 + Real.log (2 * π) = Real.log (4 * π) := by
      rw [← Real.log_mul (by norm_num) (by positivity)]; ring_nf
    rw [abs_le]; constructor <;> linarith
  have hpi : 1 / (2 * π) ≤ 1 := by rw [div_le_one (by positivity)]; linarith [Real.pi_gt_three]
  calc |Zeta23.mu (v + γ) - 1 / (2 * π) * Real.log (|γ| / (2 * π))|
      ≤ |Zeta23.mu (v + γ)| + 1 / (2 * π) * |Real.log (|γ| / (2 * π))| := by
        refine (abs_sub _ _).trans (le_of_eq ?_)
        rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 1 / (2 * π))]
    _ ≤ C * (3 + Real.log |v|) + 1 * (3 + Real.log |v|) := by
        gcongr
    _ ≤ 3 * (C + 1) * (1 + Real.log |v|) := by nlinarith

theorem inv_max_le_rho_sq {ϱ : ℝ} (hϱ : 0 < ϱ) (v : ℝ) :
    1 / max 1 (|v| / ϱ) ^ 2 ≤ 2 * (ϱ ^ 2 / (ϱ ^ 2 + v ^ 2)) := by
  have hM : 0 < max 1 (|v| / ϱ) ^ 2 := by positivity
  rcases le_total |v| ϱ with h | h
  · rw [max_eq_left (by rw [div_le_one hϱ]; exact h), one_pow, div_one]
    rw [← mul_div_assoc, le_div_iff₀ (by positivity), one_mul]
    nlinarith [sq_abs v, abs_nonneg v]
  · rw [max_eq_right (by rw [le_div_iff₀ hϱ, one_mul]; exact h), div_pow, one_div_div, sq_abs,
      ← mul_div_assoc, div_le_div_iff₀ (by nlinarith [sq_abs v]) (by positivity)]
    have : ϱ ^ 2 ≤ v ^ 2 := by nlinarith [sq_abs v]
    nlinarith [mul_le_mul_of_nonneg_left this (sq_nonneg ϱ)]

theorem inv_max_mul_abs_le {ϱ : ℝ} (hϱ : 0 < ϱ) (v : ℝ) :
    1 / max 1 (|v| / ϱ) ^ 2 * |v| ≤ 2 * (ϱ * (ϱ / (ϱ + |v|))) := by
  have hv := abs_nonneg v
  rw [show 2 * (ϱ * (ϱ / (ϱ + |v|))) = 2 * ϱ ^ 2 / (ϱ + |v|) by ring, le_div_iff₀ (by positivity)]
  rcases le_total |v| ϱ with h | h
  · rw [max_eq_left (by rw [div_le_one hϱ]; exact h), one_pow, div_one, one_mul]
    nlinarith
  · rw [max_eq_right (by rw [le_div_iff₀ hϱ, one_mul]; exact h), div_pow, one_div_div]
    have hv0 : 0 < |v| := lt_of_lt_of_le hϱ h
    have e : ϱ ^ 2 / |v| ^ 2 * |v| * (ϱ + |v|) = ϱ ^ 2 * (ϱ + |v|) / |v| := by field_simp
    rw [e, div_le_iff₀ hv0]
    nlinarith

theorem inv_max_le_rho_div_sq {ϱ : ℝ} (hϱ : 0 < ϱ) {v : ℝ} (hv : v ≠ 0) :
    1 / max 1 (|v| / ϱ) ^ 2 ≤ ϱ ^ 2 * |v| ^ (-2 : ℝ) := by
  have hv0 : 0 < |v| := abs_pos.mpr hv
  have h1 : |v| / ϱ ≤ max 1 (|v| / ϱ) := le_max_right _ _
  have h2 : (|v| / ϱ) ^ 2 ≤ max 1 (|v| / ϱ) ^ 2 := pow_le_pow_left₀ (by positivity) h1 2
  rw [Real.rpow_neg hv0.le, Real.rpow_two, div_le_iff₀ (by positivity)]
  rw [div_pow] at h2
  calc 1 = (ϱ ^ 2 * (|v| ^ 2)⁻¹) * ((|v| ^ 2) / ϱ ^ 2) := by field_simp
    _ ≤ (ϱ ^ 2 * (|v| ^ 2)⁻¹) * max 1 (|v| / ϱ) ^ 2 := by gcongr

variable {ν : ℕ}

theorem norm_paperFT_kwin_shift (W : Fin ν → Window) (j k : Fin ν) {ψ T : ℝ} (γ : ℝ) (hψ : 0 < ψ)
    (hT : 1 < T) (v : ℝ) :
    ‖Zeta23.paperFT (kwin W ψ T j k γ) ((v + γ : ℝ) : ℂ)‖ ≤
      (π * (W j).bvNorm) * (π * (W k).bvNorm) * (1 / max 1 (|v| / (2 * π / (ψ * Real.log T))) ^ 2) := by
  have h := norm_paperFT_kwin_real_le W j k γ hψ hT (v + γ)
  have hL := Real.log_pos hT
  have e : |ψ * (v + γ - γ) * Real.log T / (2 * π)| = |v| / (2 * π / (ψ * Real.log T)) := by
    rw [add_sub_cancel_right, abs_div, abs_mul, abs_mul, abs_of_pos hψ, abs_of_pos hL,
      abs_of_pos (by positivity : (0 : ℝ) < 2 * π)]
    field_simp
  rw [e] at h
  refine h.trans (le_of_eq ?_)
  ring

set_option maxHeartbeats 1000000 in

theorem norm_R_le : ∃ K : ℝ, 0 ≤ K ∧ ∀ {ν : ℕ} (W : Fin ν → Window) (j k : Fin ν) {ψ T γ : ℝ},
    0 < ψ → 1 < T → 2 ≤ |γ| →
    ‖∫ r : ℝ, Zeta23.paperFT (kwin W ψ T j k γ) r *
        ((Zeta23.mu r - 1 / (2 * π) * Real.log (|γ| / (2 * π)) : ℝ) : ℂ)‖ ≤
      (π * (W j).bvNorm) * (π * (W k).bvNorm) * K *
        ((2 * π / (ψ * Real.log T)) / γ ^ 2 + (2 * π / (ψ * Real.log T)) ^ 2 *
          (1 + Real.log (1 + |γ|) + Real.log (1 + ψ * Real.log T / (2 * π))) / |γ|) := by
  obtain ⟨CS, hCS⟩ := Zeta23.gammaFacts.stirling
  obtain ⟨Cμ, hCμ0, hμ⟩ := abs_mu_le
  set K₀ := 3 * (Cμ + 1) with hK₀
  set CS' := max CS 0 with hCS'
  have hK₀0 : 0 ≤ K₀ := by positivity
  have hCS'0 : 0 ≤ CS' := le_max_right _ _
  refine ⟨8 * π * CS' + 4 / π + 20 * K₀, by positivity, ?_⟩
  intro ν W j k ψ T γ hψ hT hγ
  have hL := Real.log_pos hT
  set ϱ := 2 * π / (ψ * Real.log T) with hϱdef
  have hϱ : 0 < ϱ := by positivity
  have hinvϱ : ψ * Real.log T / (2 * π) = 1 / ϱ := by rw [hϱdef]; field_simp
  rw [hinvϱ]
  set A := (π * (W j).bvNorm) * (π * (W k).bvNorm) with hA
  have hA0 : 0 ≤ A := by have := (W j).bvNorm_nonneg; have := (W k).bvNorm_nonneg; positivity
  set c₀ := 1 / (2 * π) * Real.log (|γ| / (2 * π))
  set X := |γ| / 2 with hX
  have hX1 : 1 ≤ X := by rw [hX]; linarith
  have hX0 : 0 < X := by linarith
  have hγ0 : 0 < |γ| := by linarith
  have hlX : 0 ≤ Real.log X := Real.log_nonneg hX1
  set h₁ : ℝ → ℝ := fun t => ϱ / (ϱ + t)
  set h₂ : ℝ → ℝ := fun t => (1 + Real.log X) * t ^ (-2 : ℝ) + 2 / Real.sqrt X * t ^ (-(3 / 2) : ℝ)
  set g : ℝ → ℝ := fun t => 1 / (π * |γ|) * (2 * ϱ * Set.indicator (Set.Iic X) h₁ t) +
    K₀ * ϱ ^ 2 * Set.indicator (Set.Ioi X) h₂ t with hg
  set G : ℝ → ℝ := fun v => A * (4 * CS' / γ ^ 2 * (2 * (ϱ ^ 2 / (ϱ ^ 2 + v ^ 2))) + g |v|) with hG
  set F : ℝ → ℝ := fun v => ‖Zeta23.paperFT (kwin W ψ T j k γ) ((v + γ : ℝ) : ℂ)‖ * |Zeta23.mu (v + γ) - c₀|

  have hpt : ∀ v, F v ≤ G v := by
    intro v
    have hm := norm_paperFT_kwin_shift W j k γ hψ hT v
    rw [← hϱdef] at hm
    set q := 1 / max 1 (|v| / ϱ) ^ 2
    have hq0 : 0 ≤ q := by positivity
    have hf0 : ∀ t, 0 ≤ Set.indicator (Set.Ioi X) h₂ t := fun t =>
      Set.indicator_nonneg (fun t ht => by
        have : 0 < t := lt_trans hX0 ht
        positivity) _
    have hfirst : 0 ≤ 4 * CS' / γ ^ 2 * (2 * (ϱ ^ 2 / (ϱ ^ 2 + v ^ 2))) := by positivity
    rcases le_or_gt |v| X with hv | hv
    ·
      have hB := mu_near hCS hγ hv
      have hind : Set.indicator (Set.Iic X) h₁ |v| = ϱ / (ϱ + |v|) := Set.indicator_of_mem (Set.mem_Iic.mpr hv) h₁
      have hind2 : Set.indicator (Set.Ioi X) h₂ |v| = 0 :=
        Set.indicator_of_notMem (fun h => absurd h (not_lt.mpr hv)) _
      have hq1 := inv_max_le_rho_sq hϱ v
      have hq2 := inv_max_mul_abs_le hϱ v
      calc F v ≤ A * q * (4 * CS' / γ ^ 2 + |v| / (π * |γ|)) :=
            mul_le_mul hm hB (abs_nonneg _) (by positivity)
        _ = A * (4 * CS' / γ ^ 2 * q + 1 / (π * |γ|) * (q * |v|)) := by ring
        _ ≤ A * (4 * CS' / γ ^ 2 * (2 * (ϱ ^ 2 / (ϱ ^ 2 + v ^ 2))) +
              1 / (π * |γ|) * (2 * (ϱ * (ϱ / (ϱ + |v|))))) := by gcongr
        _ = G v := by
            simp only [hG, hg, hind, hind2, mul_zero, add_zero]
            ring
    ·
      have hB := mu_far hCμ0 hμ hγ hv
      have hv0 : 0 < |v| := lt_trans hX0 hv
      have hvne : v ≠ 0 := abs_pos.mp hv0
      have hind : Set.indicator (Set.Iic X) h₁ |v| = 0 :=
        Set.indicator_of_notMem (fun h => absurd (Set.mem_Iic.mp h) (not_le.mpr hv)) _
      have hind2 : Set.indicator (Set.Ioi X) h₂ |v| = h₂ |v| := Set.indicator_of_mem hv _
      have hq3 := inv_max_le_rho_div_sq hϱ hvne

      have hlog : 1 + Real.log |v| ≤ (1 + Real.log X) + 2 * Real.sqrt |v| / Real.sqrt X := by
        have hy : 0 < |v| / X := by positivity
        have h1 := Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr hy)
        rw [Real.log_sqrt hy.le, Real.log_div hv0.ne' hX0.ne', Real.sqrt_div' _ hX0.le] at h1
        have : 0 ≤ Real.sqrt |v| / Real.sqrt X := by positivity
        rw [mul_div_assoc]
        linarith
      have hrp : |v| ^ (-2 : ℝ) * Real.sqrt |v| = |v| ^ (-(3 / 2) : ℝ) := by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_add hv0]
        norm_num
      calc F v ≤ A * q * (K₀ * (1 + Real.log |v|)) := mul_le_mul hm hB (abs_nonneg _) (by positivity)
        _ ≤ A * (ϱ ^ 2 * |v| ^ (-2 : ℝ)) * (K₀ * ((1 + Real.log X) + 2 * Real.sqrt |v| / Real.sqrt X)) := by
            have : 0 ≤ 1 + Real.log |v| := by have := Real.log_nonneg (by linarith : (1 : ℝ) ≤ |v|); linarith
            gcongr
        _ = A * (K₀ * ϱ ^ 2 * h₂ |v|) := by
            simp only [h₂]
            rw [← hrp]
            field_simp
        _ ≤ G v := by
            simp only [hG, hg, hind, hind2, mul_zero, zero_add]
            nlinarith [mul_nonneg hA0 hfirst]

  have hh₁m : Measurable h₁ := measurable_const.div (measurable_const.add measurable_id)
  have hh₂m : Measurable h₂ :=
    (measurable_const.mul (measurable_id.pow_const _)).add (measurable_const.mul (measurable_id.pow_const _))
  have hint_near : Integrable fun v : ℝ => Set.indicator (Set.Iic X) h₁ |v| := by
    refine ((integrable_indicator_iff (s := Set.Icc (-X) X) (f := fun _ : ℝ => (1 : ℝ)) measurableSet_Icc).mpr
      (integrableOn_const (C := (1 : ℝ)) (by simp [Real.volume_Icc]))).mono'
      ((hh₁m.indicator measurableSet_Iic).comp measurable_abs).aestronglyMeasurable
      (ae_of_all _ fun v => ?_)
    by_cases hv : |v| ≤ X
    · rw [Set.indicator_of_mem (Set.mem_Iic.mpr hv),
        Set.indicator_of_mem (show v ∈ Set.Icc (-X) X from abs_le.mp hv)]
      simp only [h₁, Real.norm_eq_abs]
      have := abs_nonneg v
      rw [abs_of_nonneg (by positivity), div_le_one (by positivity)]
      linarith
    · rw [Set.indicator_of_notMem (fun h => hv (Set.mem_Iic.mp h)), norm_zero]
      exact Set.indicator_nonneg (fun _ _ => zero_le_one) _
  have hfar_bd : ∀ t : ℝ, X < t → h₂ t ≤ (1 + Real.log X + 2 / Real.sqrt X) * (2 : ℝ) ^ (3 / 2 : ℝ) *
      (1 + t) ^ (-(3 / 2) : ℝ) := by
    intro t ht
    have ht1 : 1 ≤ t := by linarith
    have ht0 : 0 < t := by linarith
    have hA1 : t ^ (-2 : ℝ) ≤ t ^ (-(3 / 2) : ℝ) := Real.rpow_le_rpow_of_exponent_le ht1 (by norm_num)
    have hA2 : t ^ (-(3 / 2) : ℝ) ≤ (2 : ℝ) ^ (3 / 2 : ℝ) * (1 + t) ^ (-(3 / 2) : ℝ) := by
      have h := Real.rpow_le_rpow_of_nonpos (by linarith : (0 : ℝ) < 1 + t) (by linarith : 1 + t ≤ 2 * t)
        (by norm_num : -(3 / 2 : ℝ) ≤ 0)
      rw [Real.mul_rpow (by norm_num) ht0.le, Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2)] at h
      have h2 : 0 < (2 : ℝ) ^ (3 / 2 : ℝ) := by positivity
      calc t ^ (-(3 / 2) : ℝ) = (2 : ℝ) ^ (3 / 2 : ℝ) * (((2 : ℝ) ^ (3 / 2 : ℝ))⁻¹ * t ^ (-(3 / 2) : ℝ)) := by
            field_simp
        _ ≤ _ := mul_le_mul_of_nonneg_left h h2.le
    have hsX : 0 ≤ 2 / Real.sqrt X := by positivity
    simp only [h₂]
    calc (1 + Real.log X) * t ^ (-2 : ℝ) + 2 / Real.sqrt X * t ^ (-(3 / 2) : ℝ)
        ≤ (1 + Real.log X) * t ^ (-(3 / 2) : ℝ) + 2 / Real.sqrt X * t ^ (-(3 / 2) : ℝ) := by gcongr
      _ = (1 + Real.log X + 2 / Real.sqrt X) * t ^ (-(3 / 2) : ℝ) := by ring
      _ ≤ (1 + Real.log X + 2 / Real.sqrt X) * ((2 : ℝ) ^ (3 / 2 : ℝ) * (1 + t) ^ (-(3 / 2) : ℝ)) := by gcongr
      _ = _ := by ring
  have hint_far : Integrable fun v : ℝ => Set.indicator (Set.Ioi X) h₂ |v| := by
    refine ((integrable_one_add_norm (μ := volume) (E := ℝ) (r := 3 / 2) (by norm_num)).const_mul
      ((1 + Real.log X + 2 / Real.sqrt X) * (2 : ℝ) ^ (3 / 2 : ℝ))).mono'
      ((hh₂m.indicator measurableSet_Ioi).comp measurable_abs).aestronglyMeasurable
      (ae_of_all _ fun v => ?_)
    by_cases hv : X < |v|
    · rw [Set.indicator_of_mem (show |v| ∈ Set.Ioi X from hv)]
      have hv0 : 0 < |v| := lt_trans hX0 hv
      have h0 : 0 ≤ h₂ |v| := by simp only [h₂]; positivity
      rw [Real.norm_eq_abs, abs_of_nonneg h0, Real.norm_eq_abs]
      have := hfar_bd |v| hv
      linarith
    · rw [Set.indicator_of_notMem (show |v| ∉ Set.Ioi X from hv), norm_zero]
      positivity
  have hgint : Integrable fun v : ℝ => g |v| :=
    ((hint_near.const_mul (2 * ϱ)).const_mul (1 / (π * |γ|))).add (hint_far.const_mul (K₀ * ϱ ^ 2))
  have hGint : Integrable G :=
    (((integrable_rho_sq hϱ).const_mul 2).const_mul (4 * CS' / γ ^ 2)).add hgint |>.const_mul A

  have h1 : ‖∫ r : ℝ, Zeta23.paperFT (kwin W ψ T j k γ) r * ((Zeta23.mu r - c₀ : ℝ) : ℂ)‖ ≤ ∫ v, F v := by
    refine (norm_integral_le_integral_norm _).trans (le_of_eq ?_)
    rw [← integral_add_right_eq_self (fun r : ℝ =>
      ‖Zeta23.paperFT (kwin W ψ T j k γ) r * ((Zeta23.mu r - c₀ : ℝ) : ℂ)‖) γ]
    refine integral_congr_ae (ae_of_all _ fun v => ?_)
    simp only [F]
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
  have h2 : ∫ v, F v ≤ ∫ v, G v :=
    integral_mono_of_nonneg (ae_of_all _ fun v => by simp only [F]; positivity) hGint (ae_of_all _ hpt)

  have hnearI : ∫ t in Set.Ioi 0, Set.indicator (Set.Iic X) h₁ t = ϱ * Real.log (1 + X / ϱ) :=
    integral_near hϱ hX0.le
  have hfarI : ∫ t in Set.Ioi 0, Set.indicator (Set.Ioi X) h₂ t =
      (1 + Real.log X) * (1 / X) + 2 / Real.sqrt X * (2 / Real.sqrt X) := by
    rw [setIntegral_indicator measurableSet_Ioi, Set.Ioi_inter_Ioi, max_eq_right hX0.le]
    have i1 : IntegrableOn (fun t : ℝ => t ^ (-2 : ℝ)) (Set.Ioi X) :=
      integrableOn_Ioi_rpow_of_lt (by norm_num) hX0
    have i2 : IntegrableOn (fun t : ℝ => t ^ (-(3 / 2) : ℝ)) (Set.Ioi X) :=
      integrableOn_Ioi_rpow_of_lt (by norm_num) hX0
    simp only [h₂]
    rw [integral_add (i1.const_mul _) (i2.const_mul _), integral_const_mul, integral_const_mul,
      integral_Ioi_inv_sq hX0, integral_Ioi_rpow_three_halves hX0]
  have hnearOn : IntegrableOn (Set.indicator (Set.Iic X) h₁) (Set.Ioi 0) := integrableOn_near hϱ
  have hfarOn : IntegrableOn (Set.indicator (Set.Ioi X) h₂) (Set.Ioi 0) := by
    rw [IntegrableOn, integrable_indicator_iff measurableSet_Ioi, IntegrableOn,
      Measure.restrict_restrict measurableSet_Ioi, Set.Ioi_inter_Ioi, max_eq_left hX0.le]
    exact ((integrableOn_Ioi_rpow_of_lt (by norm_num) hX0).const_mul _).add
      ((integrableOn_Ioi_rpow_of_lt (by norm_num) hX0).const_mul _)
  have hgI : ∫ t in Set.Ioi 0, g t = 1 / (π * |γ|) * (2 * ϱ * (ϱ * Real.log (1 + X / ϱ))) +
      K₀ * ϱ ^ 2 * ((1 + Real.log X) * (1 / X) + 2 / Real.sqrt X * (2 / Real.sqrt X)) := by
    simp only [hg]
    rw [integral_add ((hnearOn.const_mul _).const_mul _) (hfarOn.const_mul _), integral_const_mul,
      integral_const_mul, integral_const_mul, hnearI, hfarI]
  have h3 : ∫ v, G v = A * (4 * CS' / γ ^ 2 * (2 * (π * ϱ)) +
      2 * (1 / (π * |γ|) * (2 * ϱ * (ϱ * Real.log (1 + X / ϱ))) +
        K₀ * ϱ ^ 2 * ((1 + Real.log X) * (1 / X) + 2 / Real.sqrt X * (2 / Real.sqrt X)))) := by
    simp only [hG]
    rw [integral_const_mul, integral_add (((integrable_rho_sq hϱ).const_mul 2).const_mul _) hgint,
      integral_const_mul, integral_const_mul, integral_rho_sq hϱ, integral_comp_abs (f := g), hgI]

  have hsX : Real.sqrt X * Real.sqrt X = X := Real.mul_self_sqrt hX0.le
  have hsX0 : 0 < Real.sqrt X := Real.sqrt_pos.mpr hX0
  have hfar_simp : (1 + Real.log X) * (1 / X) + 2 / Real.sqrt X * (2 / Real.sqrt X) =
      2 * (5 + Real.log X) / |γ| := by
    rw [show 2 / Real.sqrt X * (2 / Real.sqrt X) = 4 / (Real.sqrt X * Real.sqrt X) by ring, hsX, hX]
    field_simp
    ring
  have hLg : 0 ≤ Real.log (1 + |γ|) := Real.log_nonneg (by linarith)
  have hiϱ : 0 ≤ 1 / ϱ := by positivity
  have hLϱ : 0 ≤ Real.log (1 + 1 / ϱ) := Real.log_nonneg (by linarith)
  have hlogX : Real.log X ≤ Real.log (1 + |γ|) := Real.log_le_log hX0 (by rw [hX]; linarith)
  have hlog1 : Real.log (1 + X / ϱ) ≤ Real.log (1 + |γ|) + Real.log (1 + 1 / ϱ) := by
    rw [← Real.log_mul (by linarith) (by linarith)]
    apply Real.log_le_log (by positivity)
    have : X / ϱ ≤ |γ| * (1 / ϱ) := by
      rw [mul_one_div]; exact div_le_div_of_nonneg_right (by rw [hX]; linarith) hϱ.le
    rw [show (1 + |γ|) * (1 + 1 / ϱ) = 1 + 1 / ϱ + |γ| + |γ| * (1 / ϱ) by ring]
    linarith [abs_nonneg γ]
  rw [hfar_simp] at h3
  refine h1.trans (h2.trans (le_of_eq h3 |>.trans ?_))
  rw [mul_assoc A]
  refine mul_le_mul_of_nonneg_left ?_ hA0
  set P := ϱ / γ ^ 2
  set Q := ϱ ^ 2 / |γ|
  have hP0 : 0 ≤ P := by positivity
  have hQ0 : 0 ≤ Q := by positivity
  set B := Q * (1 + Real.log (1 + |γ|) + Real.log (1 + 1 / ϱ))
  have hB0 : 0 ≤ B := by positivity
  have e1 : 4 * CS' / γ ^ 2 * (2 * (π * ϱ)) = 8 * π * CS' * P := by simp only [P]; ring
  have e2 : 2 * (1 / (π * |γ|) * (2 * ϱ * (ϱ * Real.log (1 + X / ϱ)))) =
      4 / π * (Q * Real.log (1 + X / ϱ)) := by
    simp only [Q]; field_simp; ring
  have e3 : 2 * (K₀ * ϱ ^ 2 * (2 * (5 + Real.log X) / |γ|)) = 4 * K₀ * (Q * (5 + Real.log X)) := by
    simp only [Q]; field_simp; ring
  have e4 : ϱ ^ 2 * (1 + Real.log (1 + |γ|) + Real.log (1 + 1 / ϱ)) / |γ| = B := by
    simp only [B, Q]; ring
  rw [mul_add 2, e1, e2, e3, e4]
  have hπ : 0 < 4 / π := by positivity
  have k1 : 8 * π * CS' * P ≤ 8 * π * CS' * (P + B) :=
    mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have k2 : 4 / π * (Q * Real.log (1 + X / ϱ)) ≤ 4 / π * (P + B) := by
    refine mul_le_mul_of_nonneg_left ?_ hπ.le
    have : Q * Real.log (1 + X / ϱ) ≤ B := by
      simp only [B]
      exact mul_le_mul_of_nonneg_left (by linarith) hQ0
    linarith
  have k3 : 4 * K₀ * (Q * (5 + Real.log X)) ≤ 20 * K₀ * (P + B) := by
    have h5 : Q * (5 + Real.log X) ≤ 5 * B := by
      have hb : 5 * B = Q * (5 * (1 + Real.log (1 + |γ|) + Real.log (1 + 1 / ϱ))) := by simp only [B]; ring
      rw [hb]
      exact mul_le_mul_of_nonneg_left (by linarith) hQ0
    have h6 : 4 * K₀ * (Q * (5 + Real.log X)) ≤ 4 * K₀ * (5 * B) :=
      mul_le_mul_of_nonneg_left h5 (by positivity)
    have h7 : 20 * K₀ * B ≤ 20 * K₀ * (P + B) := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    linarith
  calc 8 * π * CS' * P + (4 / π * (Q * Real.log (1 + X / ϱ)) + 4 * K₀ * (Q * (5 + Real.log X)))
      ≤ 8 * π * CS' * (P + B) + (4 / π * (P + B) + 20 * K₀ * (P + B)) := by linarith
    _ = (8 * π * CS' + 4 / π + 20 * K₀) * (P + B) := by ring

theorem norm_pole_le (W : Fin ν → Window) (j k : Fin ν) {ψ T : ℝ} (γ : ℝ) (hψ : 0 < ψ) (hT : 1 < T)
    {s : ℂ} (hs : s.re = 0) (hsi : |s.im| = 1 / 2) :
    ‖Zeta23.paperFT (kwin W ψ T j k γ) s‖ ≤ (π * (W j).bvNorm) * (π * (W k).bvNorm) *
      (Real.exp (ψ * Real.log T / 2) / max 1 (|γ| / (2 * π / (ψ * Real.log T))) ^ 2) := by
  have hL := Real.log_pos hT
  rw [paperFT_kwin W j k γ hψ hT, norm_mul, norm_star]
  set w : ℂ := (s - γ) * Real.log T / (2 * π)
  have hre : ∀ y : ℂ, y = ψ * w ∨ y = ψ * star w → |y.re| = |γ| / (2 * π / (ψ * Real.log T)) ∧
      π * |y.im| = ψ * Real.log T / 4 := by
    intro y hy
    have hw_re : w.re = -γ * Real.log T / (2 * π) := by
      simp only [w, Complex.div_re, Complex.mul_re, Complex.sub_re, Complex.ofReal_re, Complex.ofReal_im, hs]
      simp [Complex.normSq, Complex.mul_re, Complex.mul_im]
      field_simp
    have hw_im : w.im = s.im * Real.log T / (2 * π) := by
      simp only [w, Complex.div_im, Complex.mul_re, Complex.mul_im, Complex.sub_re, Complex.sub_im,
        Complex.ofReal_re, Complex.ofReal_im, hs]
      simp [Complex.normSq, Complex.mul_re, Complex.mul_im]
      field_simp
    rcases hy with rfl | rfl
    · simp only [Complex.re_ofReal_mul, Complex.im_ofReal_mul, hw_re, hw_im, abs_mul, abs_div, abs_neg,
        abs_of_pos hψ, abs_of_pos hL, abs_of_pos (by positivity : (0 : ℝ) < 2 * π), hsi]
      refine ⟨by field_simp, by field_simp; norm_num⟩
    · simp only [Complex.re_ofReal_mul, Complex.im_ofReal_mul, Complex.star_def, Complex.conj_re,
        Complex.conj_im, hw_re, hw_im, abs_mul, abs_div, abs_neg, abs_of_pos hψ, abs_of_pos hL,
        abs_of_pos (by positivity : (0 : ℝ) < 2 * π), hsi]
      refine ⟨by field_simp, by field_simp; norm_num⟩
  have hb : ∀ (V : Window) (y : ℂ), (y = ψ * w ∨ y = ψ * star w) →
      ‖V.check y‖ ≤ π * V.bvNorm * Real.exp (ψ * Real.log T / 4) /
        max 1 (|γ| / (2 * π / (ψ * Real.log T))) := by
    intro V y hy
    obtain ⟨h1, h2⟩ := hre y hy
    have := V.check_bound y
    rw [h1, h2] at this
    rw [le_div_iff₀ (lt_of_lt_of_le one_pos (le_max_left _ _))]
    exact this
  have hj := hb (W j) _ (Or.inl rfl)
  have hk := hb (W k) _ (Or.inr rfl)
  have hM : 0 < max 1 (|γ| / (2 * π / (ψ * Real.log T))) := lt_of_lt_of_le one_pos (le_max_left _ _)
  have h0 : 0 ≤ π * (W j).bvNorm * Real.exp (ψ * Real.log T / 4) /
      max 1 (|γ| / (2 * π / (ψ * Real.log T))) := by have := (W j).bvNorm_nonneg; positivity
  calc ‖(W j).check (ψ * w)‖ * ‖(W k).check (ψ * star w)‖
      ≤ (π * (W j).bvNorm * Real.exp (ψ * Real.log T / 4) / max 1 (|γ| / (2 * π / (ψ * Real.log T)))) *
        (π * (W k).bvNorm * Real.exp (ψ * Real.log T / 4) / max 1 (|γ| / (2 * π / (ψ * Real.log T)))) :=
        mul_le_mul hj hk (norm_nonneg _) h0
    _ = _ := by
        rw [show Real.exp (ψ * Real.log T / 2) = Real.exp (ψ * Real.log T / 4) * Real.exp (ψ * Real.log T / 4) by
          rw [← Real.exp_add]; ring_nf]
        field_simp

def errProf (K ψ T γ : ℝ) : ℝ :=
  2 * (Real.exp (ψ * Real.log T / 2) / max 1 (|γ| / (2 * π / (ψ * Real.log T))) ^ 2) +
    K * ((2 * π / (ψ * Real.log T)) / γ ^ 2 + (2 * π / (ψ * Real.log T)) ^ 2 *
      (1 + Real.log (1 + |γ|) + Real.log (1 + ψ * Real.log T / (2 * π))) / |γ|)

theorem Mfull_err (hRH : RiemannHypothesis) : ∃ K : ℝ, 0 ≤ K ∧ ∀ {ν : ℕ} (W : Fin ν → Window) (j k : Fin ν)
    {ψ T : ℝ}, 0 < ψ → 1 < T → ∀ ρ : Zeta23.zetaZeroConfig.carrier, 2 ≤ |(ρ : ℂ).im| →
      ‖Mfull W ψ T ρ j k - (((lambdaGamma T (ρ : ℂ).im : ℝ) : ℂ) * Gmat W ψ j k - Jwin W ψ T j k ρ -
          star (Jwin W ψ T k j ρ))‖ ≤
        (π * (W j).bvNorm) * (π * (W k).bvNorm) * errProf K ψ T (ρ : ℂ).im := by
  obtain ⟨K, hK, hR⟩ := norm_R_le
  refine ⟨K, hK, fun W j k ψ T hψ hT ρ hγ => ?_⟩
  have hρ : (ρ : ℂ).re = 1 / 2 := Zeta23.RH_implies_on_line hRH ρ.2
  rw [Mfull_sub_eq W j k hRH hψ hT hρ]
  have hp1 := norm_pole_le W j k (ρ : ℂ).im hψ hT (s := I / 2) (by simp) (by simp)
  have hp2 := norm_pole_le W j k (ρ : ℂ).im hψ hT (s := -I / 2) (by simp) (by norm_num [abs_of_neg])
  have hr := hR W j k hψ hT hγ
  refine (norm_add_le _ _).trans ((add_le_add (norm_add_le _ _) hr).trans (le_of_eq_of_le rfl ?_))
  unfold errProf
  have hA : 0 ≤ (π * (W j).bvNorm) * (π * (W k).bvNorm) := by
    have := (W j).bvNorm_nonneg; have := (W k).bvNorm_nonneg; positivity
  nlinarith [hp1, hp2]

end WPA

end Distinct67
end
end Src_Distinct67_WPA_EFBounds

section Src_Distinct67_WPA_Pointwise

open MeasureTheory Filter Complex Matrix
open scoped BigOperators Real ComplexOrder

noncomputable section

namespace Distinct67

namespace WPA

variable {ν : ℕ}

theorem isHermitian_ccStar (W : Fin ν → Window) : (ccStar W).IsHermitian :=
  (Matrix.posSemidef_vecMulVec_self_star (cvec W)).isHermitian

theorem Mfull_isHermitian (W : Fin ν → Window) {ψ T : ℝ} (hψ : 0 < ψ) (hT : 1 < T)
    (ρ : Zeta23.zetaZeroConfig.carrier) : (Mfull W ψ T ρ).IsHermitian := by
  have h := (matrix_ineq_i_aux W hψ hT ρ).2.isHermitian
  have h2 := (isHermitian_ccStar W).smul (k := ((Zeta23.zeroMult ρ : ℕ) : ℂ)) (by simp [IsSelfAdjoint])
  have := h.add h2
  simpa using this

def Emat (W : Fin ν → Window) (ψ T : ℝ) (lam : ℝ) (ρ : ℂ) : Matrix (Fin ν) (Fin ν) ℂ :=
  Matrix.of fun j k => Mfull W ψ T ρ j k - ((lam : ℂ) * Gmat W ψ j k - Jwin W ψ T j k ρ - star (Jwin W ψ T k j ρ))

theorem Emat_isHermitian (W : Fin ν → Window) {ψ T : ℝ} (hψ : 0 < ψ) (hT : 1 < T) (lam : ℝ)
    (ρ : Zeta23.zetaZeroConfig.carrier) : (Emat W ψ T lam ρ).IsHermitian := by
  have hM := Mfull_isHermitian W hψ hT ρ
  have hG := (Gmat_posSemidef W hψ).isHermitian
  ext j k
  simp only [Emat, Matrix.conjTranspose_apply, Matrix.of_apply, star_sub, star_mul',
    Complex.star_def, Complex.conj_ofReal, Complex.conj_conj]
  have h1 : (starRingEnd ℂ) (Mfull W ψ T ρ k j) = Mfull W ψ T ρ j k := by
    have := congrFun (congrFun hM j) k
    rwa [Matrix.conjTranspose_apply] at this
  have h2 : (starRingEnd ℂ) (Gmat W ψ k j) = Gmat W ψ j k := by
    have := congrFun (congrFun hG j) k
    rwa [Matrix.conjTranspose_apply] at this
  rw [h1, h2]
  ring

theorem Mo_psd_of (W : Fin ν → Window) {ψ T : ℝ} (hψ : 0 < ψ) (hT : 1 < T)
    (ρ : Zeta23.zetaZeroConfig.carrier) {μ : ℕ} (hμ : μ ≤ Zeta23.zeroMult ρ) (lam δ : ℝ)
    (hδ : max (lam - 1) 0 * (∑ j, ∑ k, ‖Gmat W ψ j k‖) + ∑ j, ∑ k, ‖Emat W ψ T lam ρ j k‖ ≤ δ) :
    (Mo W ψ T ρ - (μ : ℂ) • ccStar W + (δ : ℂ) • (1 : Matrix (Fin ν) (Fin ν) ℂ)).PosSemidef := by
  set cG := ∑ j, ∑ k, ‖Gmat W ψ j k‖
  set cE := ∑ j, ∑ k, ‖Emat W ψ T lam ρ j k‖
  have h1 := (matrix_ineq_i_aux W hψ hT ρ).2
  have h2 : (((Zeta23.zeroMult ρ - μ : ℕ) : ℂ) • ccStar W).PosSemidef :=
    (Matrix.posSemidef_vecMulVec_self_star (cvec W)).smul (by positivity)
  have h3 := posSemidef_smul_add (Gmat W ψ) (Gmat_posSemidef W hψ) (1 - lam)
  have h4 := posSemidef_add_sumNorm (-Emat W ψ T lam ρ) (Emat_isHermitian W hψ hT lam ρ).neg
  have h5 : (((δ - max (lam - 1) 0 * cG - cE : ℝ) : ℂ) • (1 : Matrix (Fin ν) (Fin ν) ℂ)).PosSemidef :=
    Matrix.PosSemidef.one.smul (by
      have : 0 ≤ δ - max (lam - 1) 0 * cG - cE := by linarith
      exact_mod_cast this)
  have hcE : ∑ j, ∑ k, ‖(-Emat W ψ T lam ρ) j k‖ = cE := by simp [cE]
  rw [hcE] at h4
  have hmax : max (-(1 - lam)) 0 = max (lam - 1) 0 := by ring_nf
  rw [hmax] at h3
  change ((((1 - lam : ℝ) : ℂ) • Gmat W ψ + ((max (lam - 1) 0 * cG : ℝ) : ℂ) •
    (1 : Matrix (Fin ν) (Fin ν) ℂ)).PosSemidef) at h3
  have hsum := (((h1.add h2).add h3).add h4).add h5
  convert hsum using 1
  ext j k
  simp only [Mo, Emat, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul,
    Matrix.neg_apply]
  rw [Nat.cast_sub hμ]
  push_cast
  ring

end WPA

end Distinct67
end
end Src_Distinct67_WPA_Pointwise

section Src_Distinct67_WPA_ZeroSums

open MeasureTheory Filter
open scoped BigOperators Real

noncomputable section

namespace Distinct67

namespace WPA

theorem localCount : ∃ A₀ : ℝ, 1 ≤ A₀ ∧ ∀ (t : ℝ) (s : Finset Zeta23.zetaZeroConfig.carrier),
    (∀ z ∈ s, t < (z : ℂ).im ∧ (z : ℂ).im ≤ t + 1) →
      ∑ z ∈ s, (Zeta23.zeroMult (z : ℂ) : ℝ) ≤ A₀ * Real.log (|t| + 3) := by
  obtain ⟨A₀, hA₀, hloc⟩ := Zeta23.RvM.zetaZeroConfig_local_count
  have h := Zeta23.Tail.LocalCount.ofWindowCount Zeta23.zetaZeroConfig hA₀ hloc
  refine ⟨A₀, hA₀, fun t s hs => ?_⟩
  have := h.window t s hs
  simpa [Zeta23.zetaZeroConfig_mult] using this

theorem count_le : ∃ A₀ : ℝ, 1 ≤ A₀ ∧ ∀ (Y : ℝ), 0 ≤ Y → ∀ s : Finset Zeta23.zetaZeroConfig.carrier,
    (∀ z ∈ s, |(z : ℂ).im| ≤ Y) →
      ∑ z ∈ s, (Zeta23.zeroMult (z : ℂ) : ℝ) ≤ (2 * Y + 5) * A₀ * Real.log (Y + 5) := by
  classical
  obtain ⟨A₀, hA₀, hloc⟩ := localCount
  refine ⟨A₀, hA₀, fun Y hY s hs => ?_⟩
  set N : ℕ := ⌈Y⌉₊ + 1
  have hNY : (N : ℝ) ≤ Y + 2 := by
    simp only [N]; push_cast; linarith [Nat.ceil_lt_add_one hY]
  set key : Zeta23.zetaZeroConfig.carrier → ℤ := fun z => ⌈(z : ℂ).im⌉ - 1
  have hkey : ∀ z ∈ s, key z ∈ Finset.Icc (-(N : ℤ)) N := by
    intro z hz
    have h1 := abs_le.mp (hs z hz)
    simp only [key, Finset.mem_Icc]
    constructor
    · have : (-(N : ℤ) : ℝ) ≤ (⌈(z : ℂ).im⌉ : ℝ) - 1 := by
        have := Int.le_ceil (z : ℂ).im
        push_cast; simp only [N]; push_cast
        linarith [Nat.le_ceil Y]
      exact_mod_cast this
    · have h2 : ⌈(z : ℂ).im⌉ ≤ ⌈Y⌉ := Int.ceil_le_ceil h1.2
      have h3 : ⌈Y⌉ ≤ (⌈Y⌉₊ : ℤ) := by
        rw [Int.ceil_le]; push_cast; exact Nat.le_ceil Y
      simp only [N]; push_cast; omega
  rw [← Finset.sum_fiberwise_of_maps_to hkey]
  calc ∑ k ∈ Finset.Icc (-(N : ℤ)) N, ∑ z ∈ s with key z = k, (Zeta23.zeroMult (z : ℂ) : ℝ)
      ≤ ∑ k ∈ Finset.Icc (-(N : ℤ)) N, A₀ * Real.log (Y + 5) := by
        refine Finset.sum_le_sum fun k hk => ?_
        refine (hloc k _ fun z hz => ?_).trans ?_
        · simp only [Finset.mem_filter] at hz
          rw [← hz.2]
          simp only [key]
          push_cast
          constructor
          · linarith [Int.ceil_lt_add_one (z : ℂ).im]
          · linarith [Int.le_ceil (z : ℂ).im]
        · refine mul_le_mul_of_nonneg_left (Real.log_le_log (by positivity) ?_) (by linarith)
          have hk' := Finset.mem_Icc.mp hk
          have : |(k : ℝ)| ≤ N := by
            rw [abs_le]; constructor <;> [exact_mod_cast hk'.1; exact_mod_cast hk'.2]
          linarith
    _ = ((2 * N + 1 : ℕ) : ℝ) * (A₀ * Real.log (Y + 5)) := by
        rw [Finset.sum_const, Int.card_Icc, nsmul_eq_mul]
        congr 1
        have : (N : ℤ) + 1 - -(N : ℤ) = ((2 * N + 1 : ℕ) : ℤ) := by push_cast; ring
        rw [this, Int.toNat_natCast]
    _ ≤ (2 * Y + 5) * A₀ * Real.log (Y + 5) := by
        have hl : 0 ≤ Real.log (Y + 5) := Real.log_nonneg (by linarith)
        push_cast
        nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ A₀) hl]

theorem sum_cw_le (hRH : RiemannHypothesis) (w : TMA.HeightWeight) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ T : ℝ in atTop, ∀ s : Finset Zeta23.zetaZeroConfig.carrier,
      ∑ z ∈ s, TMA.cw w.h T z ≤ C * T * Real.log T := by
  refine ⟨(|w.kap1| + 1) / (2 * π), by positivity, ?_⟩
  filter_upwards [Distinct855.mass hRH w 1 one_pos, eventually_ge_atTop (1 : ℝ)] with T ⟨v, hv, hb⟩ hT s
  have hcw : ∀ z : Zeta23.zetaZeroConfig.carrier, 0 ≤ TMA.cw w.h T z := fun z =>
    mul_nonneg (Nat.cast_nonneg _) (w.h_nonneg _)
  refine (sum_le_hasSum s (fun z _ => hcw z) hv).trans ?_
  have hD := dsc_nonneg_of_one_le hT
  have : v ≤ (w.kap1 + 1) * TMA.Dsc T := by
    have := (abs_le.mp hb).2; nlinarith
  refine this.trans ?_
  unfold TMA.Dsc
  have hL := Real.log_nonneg hT
  have : (w.kap1 + 1) * (T * Real.log T / (2 * π)) ≤ (|w.kap1| + 1) * (T * Real.log T / (2 * π)) :=
    mul_le_mul_of_nonneg_right (by linarith [le_abs_self w.kap1]) (by positivity)
  refine this.trans (le_of_eq ?_)
  ring

theorem h_small' (w : TMA.HeightWeight) : ∃ B : ℝ, 0 ≤ B ∧ ∀ x, |x| ≤ 1 → w.h x ≤ B * x ^ 2 := by
  obtain ⟨B, hB⟩ := w.h_small
  refine ⟨max B 0, le_max_right _ _, fun x hx => (hB x hx).trans ?_⟩
  exact mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg _)

theorem h_large (w : TMA.HeightWeight) : ∃ C : ℝ, 0 ≤ C ∧ ∀ x : ℝ, x ≠ 0 → w.h x ≤ C / x ^ 2 := by
  refine ⟨∫ u, ‖deriv (deriv w.k) u‖, integral_nonneg fun _ => norm_nonneg _, fun x hx => ?_⟩
  have h := Zeta23.norm_paperFT_mul_sq_le w.k_contDiff w.k_supp (x : ℂ)
  rw [w.h_eq x, Complex.ofReal_im, abs_zero, zero_mul, Real.exp_zero, one_mul, Complex.norm_real,
    Real.norm_eq_abs, abs_of_nonneg (w.h_nonneg x), Complex.norm_real, Real.norm_eq_abs, sq_abs] at h
  rw [le_div_iff₀ (by positivity)]
  exact h

theorem summable_sq_geom : Summable fun j : ℕ => ((j : ℝ) + 1) ^ 2 * (1 / 2 : ℝ) ^ j := by
  have hr : ‖(1 / 2 : ℝ)‖ < 1 := by norm_num
  have h2 := summable_pow_mul_geometric_of_norm_lt_one 2 hr
  have h1 := summable_pow_mul_geometric_of_norm_lt_one 1 hr
  have h0 := summable_pow_mul_geometric_of_norm_lt_one 0 hr
  refine ((h2.add (h1.mul_left 2)).add h0).congr fun j => ?_
  simp only [pow_one, pow_zero, one_mul]
  ring

theorem dyadic_tail (w : TMA.HeightWeight) {Ch : ℝ} (hCh : 0 ≤ Ch)
    (hh : ∀ x : ℝ, x ≠ 0 → w.h x ≤ Ch / x ^ 2) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ {T CQ : ℝ}, 3 ≤ T → 0 ≤ CQ → ∀ Q : Zeta23.zetaZeroConfig.carrier → ℝ,
      (∀ z, 0 ≤ Q z) →
      (∀ U ≥ T, ∀ s : Finset Zeta23.zetaZeroConfig.carrier, (∀ z ∈ s, U ≤ |(z : ℂ).im| ∧ |(z : ℂ).im| ≤ 2 * U) →
        ∑ z ∈ s, (Zeta23.zeroMult (z : ℂ) : ℝ) * Q z ≤ CQ * U * Real.log U) →
      ∀ s : Finset Zeta23.zetaZeroConfig.carrier, (∀ z ∈ s, 2 * π * T < |(z : ℂ).im|) →
        ∑ z ∈ s, TMA.cw w.h T z * (Q z * (Real.log (|(z : ℂ).im| / (2 * π)) / Real.log T - 1)) ≤
          K * Ch * CQ * T := by
  classical
  set S₂ := ∑' j : ℕ, ((j : ℝ) + 1) ^ 2 * (1 / 2 : ℝ) ^ j
  have hS₂ : 0 ≤ S₂ := tsum_nonneg fun j => by positivity
  refine ⟨S₂, hS₂, fun {T CQ} hT hCQ Q hQ hmean s hs => ?_⟩
  have hT0 : 0 < T := by linarith
  have hL1 : 1 ≤ Real.log T := by
    have := Real.log_le_log (by norm_num : (0 : ℝ) < 3) hT
    have h3 : 1 < Real.log 3 := by
      rw [Real.lt_log_iff_exp_lt (by norm_num)]; have := Real.exp_one_lt_d9; linarith
    linarith
  set L := Real.log T
  have h2π : 0 < 2 * π := by positivity
  set y : Zeta23.zetaZeroConfig.carrier → ℝ := fun z => |(z : ℂ).im| / (2 * π * T)
  set jz : Zeta23.zetaZeroConfig.carrier → ℕ := fun z => Nat.log 2 ⌊y z⌋₊
  have hy1 : ∀ z ∈ s, 1 < y z := fun z hz => by
    simp only [y]; rw [lt_div_iff₀ (by positivity), one_mul]; exact hs z hz
  have hfl : ∀ z ∈ s, ⌊y z⌋₊ ≠ 0 := fun z hz => by
    have := hy1 z hz
    exact Nat.pos_iff_ne_zero.mp (Nat.floor_pos.mpr this.le)
  have hlow : ∀ z ∈ s, (2 : ℝ) ^ jz z ≤ y z := fun z hz => by
    have h1 := Nat.pow_log_le_self 2 (hfl z hz)
    have h2 : (2 : ℝ) ^ jz z ≤ (⌊y z⌋₊ : ℝ) := by exact_mod_cast h1
    exact h2.trans (Nat.floor_le (by linarith [hy1 z hz]))
  have hup : ∀ z ∈ s, y z < 2 ^ (jz z + 1) := fun z hz => by
    have h1 := Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) ⌊y z⌋₊
    have h2 : (⌊y z⌋₊ : ℝ) + 1 ≤ (2 : ℝ) ^ (jz z + 1) := by exact_mod_cast h1
    linarith [Nat.lt_floor_add_one (y z)]
  set U : ℕ → ℝ := fun j => 2 ^ j * (2 * π * T)
  have hU0 : ∀ j, 0 < U j := fun j => by positivity
  have hUT : ∀ j, T ≤ U j := fun j => by
    have h1 : (1 : ℝ) ≤ 2 ^ j := one_le_pow₀ (by norm_num)
    have h2 : T ≤ 2 * π * T := by nlinarith [Real.pi_gt_three]
    exact h2.trans (le_mul_of_one_le_left (by positivity) h1)

  have hblock : ∀ j ∈ s.image jz, ∑ z ∈ s with jz z = j,
      TMA.cw w.h T z * (Q z * (Real.log (|(z : ℂ).im| / (2 * π)) / L - 1)) ≤
        Ch * CQ * T * (((j : ℝ) + 1) ^ 2 * (1 / 2 : ℝ) ^ j) := by
    intro j _
    set F := s.filter (fun z => jz z = j)
    have hFs : ∀ z ∈ F, U j ≤ |(z : ℂ).im| ∧ |(z : ℂ).im| ≤ 2 * U j := by
      intro z hz
      simp only [F, Finset.mem_filter] at hz
      obtain ⟨hz, rfl⟩ := hz
      have h1 := hlow z hz
      have h2 := hup z hz
      simp only [y] at h1 h2
      rw [le_div_iff₀ (by positivity)] at h1
      rw [div_lt_iff₀ (by positivity)] at h2
      simp only [U]
      constructor
      · linarith
      · rw [pow_succ] at h2; linarith
    have hm := hmean (U j) (hUT j) F hFs
    have hpt : ∀ z ∈ F, TMA.cw w.h T z * (Q z * (Real.log (|(z : ℂ).im| / (2 * π)) / L - 1)) ≤
        (Zeta23.zeroMult (z : ℂ) : ℝ) * Q z * (Ch * T ^ 2 / U j ^ 2 * (((j : ℝ) + 1) * Real.log 2 / L)) := by
      intro z hz
      have ⟨h1, h2⟩ := hFs z hz
      simp only [F, Finset.mem_filter] at hz
      obtain ⟨hzs, hj⟩ := hz
      have hγ0 : 0 < |(z : ℂ).im| := lt_of_lt_of_le (hU0 j) h1

      have hlam : Real.log (|(z : ℂ).im| / (2 * π)) / L - 1 = Real.log (y z) / L := by
        simp only [y]
        rw [div_sub_one (by linarith), Real.log_div hγ0.ne' (by positivity),
          Real.log_div hγ0.ne' (by positivity), Real.log_mul (by positivity) hT0.ne']
        ring
      have hlog : Real.log (y z) ≤ ((j : ℝ) + 1) * Real.log 2 := by
        have := Real.log_le_log (by linarith [hy1 z hzs]) (le_of_lt (hup z hzs))
        rw [Real.log_pow, hj] at this
        push_cast at this
        linarith
      have hlam0 : 0 ≤ Real.log (y z) / L := div_nonneg (Real.log_nonneg (hy1 z hzs).le) (by linarith)

      have hcw : TMA.cw w.h T z ≤ (Zeta23.zeroMult (z : ℂ) : ℝ) * (Ch * T ^ 2 / U j ^ 2) := by
        unfold TMA.cw
        refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
        have hx : (z : ℂ).im / T ≠ 0 := div_ne_zero (fun h => by rw [h, abs_zero] at hγ0; linarith) hT0.ne'
        refine (hh _ hx).trans ?_
        rw [div_pow, div_div_eq_mul_div]
        apply div_le_div_of_nonneg_left (by positivity) (by positivity)
        have : U j ^ 2 ≤ ((z : ℂ).im) ^ 2 := by
          rw [← sq_abs (z : ℂ).im]; exact pow_le_pow_left₀ (hU0 j).le h1 2
        exact this
      rw [hlam]
      have hQz := hQ z
      have hcw0 : 0 ≤ TMA.cw w.h T z := mul_nonneg (Nat.cast_nonneg _) (w.h_nonneg _)
      calc TMA.cw w.h T z * (Q z * (Real.log (y z) / L))
          ≤ (Zeta23.zeroMult (z : ℂ) : ℝ) * (Ch * T ^ 2 / U j ^ 2) * (Q z * (((j : ℝ) + 1) * Real.log 2 / L)) := by
            gcongr
        _ = _ := by ring
    refine (Finset.sum_le_sum hpt).trans ?_
    rw [← Finset.sum_mul]
    refine (mul_le_mul_of_nonneg_right hm (by positivity)).trans ?_

    have hlogU : Real.log (U j) ≤ ((j : ℝ) + 1) * (L + 2) := by
      simp only [U]
      rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_mul (by positivity) hT0.ne']
      have hl2 : Real.log 2 ≤ 1 := by
        have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2); linarith
      have hl2π : Real.log (2 * π) ≤ 2 := by
        rw [Real.log_le_iff_le_exp h2π]
        have he : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
        have := Real.exp_one_gt_d9
        rw [he]; nlinarith [Real.pi_lt_d2]
      have hl20 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
      have hj0 : (0 : ℝ) ≤ j := Nat.cast_nonneg j
      nlinarith
    have hl2 : Real.log 2 * 3 ≤ 2 * π := by
      have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2); nlinarith [Real.pi_gt_three]
    have hUj : U j = 2 ^ j * (2 * π * T) := rfl
    have h2j : (0 : ℝ) < 2 ^ j := by positivity
    have hhalf : (1 / 2 : ℝ) ^ j = 1 / 2 ^ j := by rw [one_div_pow]
    rw [hhalf]
    have hpos : 0 < U j := hU0 j
    have hlU0 : 0 ≤ Real.log (U j) := Real.log_nonneg (by linarith [hUT j])
    calc CQ * U j * Real.log (U j) * (Ch * T ^ 2 / U j ^ 2 * (((j : ℝ) + 1) * Real.log 2 / L))
        = Ch * CQ * T ^ 2 * ((j : ℝ) + 1) * Real.log 2 * Real.log (U j) / (U j * L) := by
          field_simp
      _ ≤ Ch * CQ * T ^ 2 * ((j : ℝ) + 1) * Real.log 2 * (((j : ℝ) + 1) * (L + 2)) / (U j * L) := by
          gcongr
      _ ≤ Ch * CQ * T * (((j : ℝ) + 1) ^ 2 * (1 / 2 ^ j)) := by
          have hL2 : L + 2 ≤ 3 * L := by linarith
          have hA : 0 ≤ Ch * CQ * T ^ 2 * ((j : ℝ) + 1) ^ 2 := by positivity
          have : Real.log 2 * (L + 2) ≤ 2 * π * L := by nlinarith [Real.log_nonneg (by norm_num : (1:ℝ) ≤ 2)]
          have e : Ch * CQ * T * (((j : ℝ) + 1) ^ 2 * (1 / 2 ^ j)) * (U j * L) =
              (Ch * CQ * T ^ 2 * ((j : ℝ) + 1) ^ 2) * (2 * π * L) := by rw [hUj]; field_simp
          have e' : Ch * CQ * T ^ 2 * ((j : ℝ) + 1) * Real.log 2 * (((j : ℝ) + 1) * (L + 2)) =
              (Ch * CQ * T ^ 2 * ((j : ℝ) + 1) ^ 2) * (Real.log 2 * (L + 2)) := by ring
          rw [div_le_iff₀ (by positivity), e, e']
          exact mul_le_mul_of_nonneg_left this hA
  rw [← Finset.sum_fiberwise_of_maps_to (fun z hz => Finset.mem_image_of_mem jz hz)]
  refine (Finset.sum_le_sum hblock).trans ?_
  rw [← Finset.mul_sum]
  calc Ch * CQ * T * ∑ j ∈ s.image jz, ((j : ℝ) + 1) ^ 2 * (1 / 2 : ℝ) ^ j ≤ Ch * CQ * T * S₂ :=
        mul_le_mul_of_nonneg_left (summable_sq_geom.sum_le_tsum _ fun j _ => by positivity) (by positivity)
    _ = S₂ * Ch * CQ * T := by ring

end WPA

end Distinct67
end
end Src_Distinct67_WPA_ZeroSums

section Src_Distinct67_WPB_FlatEuler

open scoped BigOperators

noncomputable section

namespace Distinct67.WPB.FL

def fw (c : ℕ → ℝ) (n : ℕ) : ℝ := (∏ p ∈ n.primeFactors, c p) / n

theorem fw_one (c : ℕ → ℝ) : fw c 1 = 1 := by simp [fw]

theorem fw_mul (c : ℕ → ℝ) {m n : ℕ} (h : m.Coprime n) : fw c (m * n) = fw c m * fw c n := by
  unfold fw
  rw [h.primeFactors_mul, Finset.prod_union h.disjoint_primeFactors, Nat.cast_mul, mul_div_mul_comm]

theorem fw_nonneg {c : ℕ → ℝ} (hc : ∀ p, 0 ≤ c p) (n : ℕ) : 0 ≤ fw c n :=
  div_nonneg (Finset.prod_nonneg fun p _ => hc p) (Nat.cast_nonneg n)

theorem fw_prime_pow (c : ℕ → ℝ) {p : ℕ} (hp : p.Prime) (e : ℕ) :
    fw c (p ^ e) = if e = 0 then 1 else c p * ((p:ℝ)⁻¹) ^ e := by
  rcases Nat.eq_zero_or_pos e with rfl | he
  · simpa [fw]
  · rw [if_neg he.ne', fw, Nat.primeFactors_prime_pow he.ne' hp, Finset.prod_singleton, Nat.cast_pow,
      inv_pow, div_eq_mul_inv]

theorem hasSum_fw_prime_pow (c : ℕ → ℝ) {p : ℕ} (hp : p.Prime) :
    HasSum (fun e => fw c (p ^ e)) (1 + c p / ((p:ℝ) - 1)) := by
  have h2 : (2:ℝ) ≤ p := by exact_mod_cast hp.two_le
  have hr0 : 0 ≤ (p:ℝ)⁻¹ := by positivity
  have hr1 : (p:ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by linarith)
  have hg := hasSum_geometric_of_lt_one hr0 hr1
  have key : (fun e => fw c (p ^ e)) =
      fun e => c p * ((p:ℝ)⁻¹) ^ e + (if e = 0 then 1 - c p else 0) := by
    funext e; rw [fw_prime_pow c hp]; split_ifs with he <;> simp [he]
  rw [key]
  have := (hg.mul_left (c p)).add (hasSum_ite_eq 0 (1 - c p))
  have hp0 : (p:ℝ) ≠ 0 := by positivity
  have hp1 : (p:ℝ) - 1 ≠ 0 := by linarith
  have h1r : (1 - (p:ℝ)⁻¹) = ((p:ℝ) - 1) / p := by field_simp
  have hv : 1 + c p / ((p:ℝ) - 1) = c p * (1 - (p:ℝ)⁻¹)⁻¹ + (1 - c p) := by
    rw [h1r, inv_div]
    field_simp
    ring
  rw [hv]
  exact this

theorem summable_norm_fw_prime_pow {c : ℕ → ℝ} (hc : ∀ p, 0 ≤ c p) {p : ℕ} (hp : p.Prime) :
    Summable (fun e : ℕ => ‖fw c (p ^ e)‖) :=
  (hasSum_fw_prime_pow c hp).summable.congr fun _ => (Real.norm_of_nonneg (fw_nonneg hc _)).symm

theorem sum_fw_le {c : ℕ → ℝ} (hc : ∀ p, 0 ≤ c p) (X : ℕ) (s : Finset ℕ)
    (hs : ∀ p, p.Prime → p ≤ X → p ∈ s) :
    ∑ n ∈ Finset.Icc 1 X, fw c n ≤ ∏ p ∈ s with p.Prime, (1 + c p / ((p:ℝ) - 1)) := by
  classical
  obtain ⟨-, hS⟩ := EulerProduct.summable_and_hasSum_factoredNumbers_prod_filter_prime_tsum
    (f := fw c) (fw_one c) (fun h => fw_mul c h) (fun hp => summable_norm_fw_prime_pow hc hp) s
  have hprod : ∏ p ∈ s with p.Prime, ∑' e : ℕ, fw c (p ^ e) =
      ∏ p ∈ s with p.Prime, (1 + c p / ((p:ℝ) - 1)) :=
    Finset.prod_congr rfl fun p hp => (hasSum_fw_prime_pow c (Finset.mem_filter.mp hp).2).tsum_eq
  rw [hprod] at hS
  have hmem : ∀ n ∈ Finset.Icc 1 X, n ∈ Nat.factoredNumbers s := by
    intro n hn
    obtain ⟨h1, hX⟩ := Finset.mem_Icc.mp hn
    refine Nat.mem_factoredNumbers.mpr ⟨by omega, fun p hp => ?_⟩
    exact hs p (Nat.prime_of_mem_primeFactorsList hp)
      ((Nat.le_of_dvd (by omega) (Nat.dvd_of_mem_primeFactorsList hp)).trans hX)
  rw [← Finset.sum_subtype_of_mem (fw c) hmem]
  exact sum_le_hasSum _ (fun i _ => fw_nonneg hc _) hS

def cupd (c : ℕ → ℝ) (p : ℕ) (q : ℕ) : ℝ := if q = p then 1 else c q

theorem cupd_nonneg {c : ℕ → ℝ} (hc : ∀ p, 0 ≤ c p) (p q : ℕ) : 0 ≤ cupd c p q := by
  unfold cupd; split_ifs
  · exact zero_le_one
  · exact hc q

theorem fw_sq_mul (c : ℕ → ℝ) {p : ℕ} (hp : p.Prime) {k : ℕ} (hk : k ≠ 0) :
    fw c (p * p * k) = c p / ((p:ℝ) * p) * fw (cupd c p) k := by
  classical
  have hp0 : p ≠ 0 := hp.ne_zero
  have hpf : (p * p * k).primeFactors = insert p k.primeFactors := by
    rw [Nat.primeFactors_mul (mul_ne_zero hp0 hp0) hk, Nat.primeFactors_mul hp0 hp0, hp.primeFactors,
      Finset.union_idempotent, Finset.insert_eq]
  have h1 : ∏ q ∈ (p * p * k).primeFactors, c q = c p * ∏ q ∈ k.primeFactors.erase p, c q := by
    rw [hpf, ← Finset.mul_prod_erase (insert p k.primeFactors) c (Finset.mem_insert_self p _),
      Finset.erase_insert_eq_erase]
  have h2 : ∏ q ∈ k.primeFactors, cupd c p q = ∏ q ∈ k.primeFactors.erase p, c q := by
    rw [← Finset.prod_erase k.primeFactors (f := cupd c p) (a := p) (by simp [cupd])]
    exact Finset.prod_congr rfl fun q hq => by simp [cupd, Finset.ne_of_mem_erase hq]
  unfold fw
  rw [h1, h2, Nat.cast_mul, Nat.cast_mul, mul_div_mul_comm]

theorem prod_cupd_le {c : ℕ → ℝ} (hc : ∀ p, 0 ≤ c p) (s : Finset ℕ) {p : ℕ} (hp : p.Prime) :
    ∏ q ∈ s with q.Prime, (1 + cupd c p q / ((q:ℝ) - 1)) ≤
      (p:ℝ) / ((p:ℝ) - 1) * ∏ q ∈ s with q.Prime, (1 + c q / ((q:ℝ) - 1)) := by
  classical
  have hp2 : (2:ℝ) ≤ p := by exact_mod_cast hp.two_le
  have hr1 : 1 ≤ (p:ℝ) / ((p:ℝ) - 1) := by
    rw [le_div_iff₀ (by linarith)]; linarith
  have hfac : ∀ q ∈ s.filter Nat.Prime, (1 + cupd c p q / ((q:ℝ) - 1)) ≤
      (1 + c q / ((q:ℝ) - 1)) * (if q = p then (p:ℝ) / ((p:ℝ) - 1) else 1) := by
    intro q hq
    have hq2 : (2:ℝ) ≤ q := by exact_mod_cast (Finset.mem_filter.mp hq).2.two_le
    by_cases hqp : q = p
    · subst hqp
      simp only [cupd, if_true]
      have hcq : 0 ≤ c q / ((q:ℝ) - 1) := div_nonneg (hc q) (by linarith)
      have e1 : 1 + 1 / ((q:ℝ) - 1) = (q:ℝ) / ((q:ℝ) - 1) := by
        field_simp [show (q:ℝ) - 1 ≠ 0 by linarith]; ring
      rw [e1]
      nlinarith
    · simp [cupd, hqp]
  calc ∏ q ∈ s with q.Prime, (1 + cupd c p q / ((q:ℝ) - 1))
      ≤ ∏ q ∈ s with q.Prime, ((1 + c q / ((q:ℝ) - 1)) * (if q = p then (p:ℝ) / ((p:ℝ) - 1) else 1)) := by
        refine Finset.prod_le_prod (fun q hq => ?_) hfac
        have hq2 : (2:ℝ) ≤ q := by exact_mod_cast (Finset.mem_filter.mp hq).2.two_le
        have := div_nonneg (cupd_nonneg hc p q) (show (0:ℝ) ≤ (q:ℝ) - 1 by linarith)
        linarith
    _ = (∏ q ∈ s with q.Prime, (1 + c q / ((q:ℝ) - 1))) *
          ∏ q ∈ s with q.Prime, (if q = p then (p:ℝ) / ((p:ℝ) - 1) else 1) := Finset.prod_mul_distrib
    _ ≤ (∏ q ∈ s with q.Prime, (1 + c q / ((q:ℝ) - 1))) * ((p:ℝ) / ((p:ℝ) - 1)) := by
        apply mul_le_mul_of_nonneg_left
        · rw [Finset.prod_ite_eq']; split_ifs
          · exact le_rfl
          · exact hr1
        · refine Finset.prod_nonneg fun q hq => ?_
          have hq2 : (2:ℝ) ≤ q := by exact_mod_cast (Finset.mem_filter.mp hq).2.two_le
          have := div_nonneg (hc q) (show (0:ℝ) ≤ (q:ℝ) - 1 by linarith)
          linarith
    _ = _ := mul_comm _ _

end Distinct67.WPB.FL
end
end Src_Distinct67_WPB_FlatEuler

section Src_Distinct67_WPB_Flat

open scoped BigOperators

noncomputable section

namespace Distinct67.WPB

namespace FL

open LowBand.MertensAux

def K0 : ℝ := 1 + (KM + 2 * KU) / Real.log 2

theorem un_nonneg {T : ℝ} (hT : 2 ≤ T) (n : ℕ) : 0 ≤ un T n :=
  div_nonneg (Real.log_natCast_nonneg n) (Real.log_pos (by linarith)).le

theorem prime_PU {T : ℝ} {q : ℕ} (hq : q ∈ PU T) : q.Prime := (Finset.mem_filter.mp hq).2

theorem prod_un_le {T : ℝ} (hT : 2 ≤ T) :
    ∏ p ∈ PU T with p.Prime, (1 + un T p / ((p:ℝ) - 1)) ≤ Real.exp K0 := by
  have hlogT : 0 < Real.log T := Real.log_pos (by linarith)
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hle : Real.log 2 ≤ Real.log T := Real.log_le_log (by norm_num) hT
  have hterm : ∀ p ∈ PU T, 0 ≤ un T p / ((p:ℝ) - 1) := by
    intro p hp
    have : (2:ℝ) ≤ p := by exact_mod_cast (prime_PU hp).two_le
    exact div_nonneg (un_nonneg hT p) (by linarith)
  calc ∏ p ∈ PU T with p.Prime, (1 + un T p / ((p:ℝ) - 1))
      ≤ ∏ p ∈ PU T with p.Prime, Real.exp (un T p / ((p:ℝ) - 1)) := by
        refine Finset.prod_le_prod (fun p hp => ?_) (fun p _ => ?_)
        · linarith [hterm p (Finset.mem_filter.mp hp).1]
        · linarith [Real.add_one_le_exp (un T p / ((p:ℝ) - 1))]
    _ = Real.exp (∑ p ∈ PU T with p.Prime, un T p / ((p:ℝ) - 1)) := (Real.exp_sum _ _).symm
    _ ≤ Real.exp K0 := by
        apply Real.exp_le_exp.mpr
        have hKM := KM_pos
        have hKU := KU_nonneg
        have hsub : ∑ p ∈ PU T with p.Prime, un T p / ((p:ℝ) - 1) ≤ ∑ p ∈ PU T, un T p / ((p:ℝ) - 1) :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun p hp _ => hterm p hp)
        have heq : ∑ p ∈ PU T, un T p / ((p:ℝ) - 1) =
            (∑ p ∈ PU T, Real.log p / ((p:ℝ) - 1)) / Real.log T := by
          rw [Finset.sum_div]
          exact Finset.sum_congr rfl fun p _ => by unfold un; ring
        have hM := sum_w_le (z := T) (by linarith)
        have h1 : (∑ p ∈ PU T, Real.log p / ((p:ℝ) - 1)) / Real.log T ≤
            (Real.log T + KM + 2 * KU) / Real.log T := div_le_div_of_nonneg_right hM hlogT.le
        have h2 : (Real.log T + KM + 2 * KU) / Real.log T = 1 + (KM + 2 * KU) / Real.log T := by
          field_simp; ring
        have h3 : (KM + 2 * KU) / Real.log T ≤ (KM + 2 * KU) / Real.log 2 :=
          div_le_div_of_nonneg_left (by linarith) hlog2 hle
        unfold K0
        linarith

theorem mem_PU_of_le {T : ℝ} (hT : 2 ≤ T) {X : ℕ} (hX : (X:ℝ) ≤ T) :
    ∀ p, p.Prime → p ≤ X → p ∈ PU T := fun p hp hpX =>
  (mem_PU (by linarith)).mpr ⟨hp, le_trans (by exact_mod_cast hpX) hX⟩

theorem sum_dvd_sq_le {T : ℝ} (hT : 2 ≤ T) {X : ℕ} (hX : (X:ℝ) ≤ T) {p : ℕ} (hp : p.Prime) :
    ∑ n ∈ Finset.Icc 1 X, (if p * p ∣ n then fw (un T) n else 0) ≤
      Real.log p / ((p:ℝ) * ((p:ℝ) - 1)) * (Real.exp K0 / Real.log T) := by
  classical
  have hlogT : 0 < Real.log T := Real.log_pos (by linarith)
  have hp2 : (2:ℝ) ≤ p := by exact_mod_cast hp.two_le
  have hc := un_nonneg hT
  have hpp : 0 < p * p := Nat.mul_pos hp.pos hp.pos
  rw [← Finset.sum_filter]
  have hsub : (Finset.Icc 1 X).filter (fun n => p * p ∣ n) ⊆ (Finset.Icc 1 X).image (fun k => p * p * k) := by
    intro n hn
    obtain ⟨hn, hd⟩ := Finset.mem_filter.mp hn
    obtain ⟨h1, hnX⟩ := Finset.mem_Icc.mp hn
    refine Finset.mem_image.mpr ⟨n / (p * p), Finset.mem_Icc.mpr ⟨?_, ?_⟩, Nat.mul_div_cancel' hd⟩
    · rcases Nat.eq_zero_or_pos (n / (p * p)) with h | h
      · have := Nat.mul_div_cancel' hd; rw [h, mul_zero] at this; omega
      · exact h
    · exact (Nat.div_le_self n _).trans hnX
  have hinj : Set.InjOn (fun k => p * p * k) (Finset.Icc 1 X : Set ℕ) :=
    fun a _ b _ h => Nat.eq_of_mul_eq_mul_left hpp h
  calc ∑ n ∈ (Finset.Icc 1 X).filter (fun n => p * p ∣ n), fw (un T) n
      ≤ ∑ n ∈ (Finset.Icc 1 X).image (fun k => p * p * k), fw (un T) n :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub (fun n _ _ => fw_nonneg hc n)
    _ = ∑ k ∈ Finset.Icc 1 X, fw (un T) (p * p * k) := Finset.sum_image hinj
    _ = ∑ k ∈ Finset.Icc 1 X, un T p / ((p:ℝ) * p) * fw (cupd (un T) p) k :=
        Finset.sum_congr rfl fun k hk =>
          fw_sq_mul (un T) hp (by have := (Finset.mem_Icc.mp hk).1; omega)
    _ = un T p / ((p:ℝ) * p) * ∑ k ∈ Finset.Icc 1 X, fw (cupd (un T) p) k := by rw [Finset.mul_sum]
    _ ≤ un T p / ((p:ℝ) * p) * ((p:ℝ) / ((p:ℝ) - 1) * Real.exp K0) := by
        apply mul_le_mul_of_nonneg_left _ (div_nonneg (hc p) (by positivity))
        calc ∑ k ∈ Finset.Icc 1 X, fw (cupd (un T) p) k
            ≤ ∏ q ∈ PU T with q.Prime, (1 + cupd (un T) p q / ((q:ℝ) - 1)) :=
              sum_fw_le (cupd_nonneg hc p) X (PU T) (mem_PU_of_le hT hX)
          _ ≤ (p:ℝ) / ((p:ℝ) - 1) * ∏ q ∈ PU T with q.Prime, (1 + un T q / ((q:ℝ) - 1)) :=
              prod_cupd_le hc (PU T) hp
          _ ≤ (p:ℝ) / ((p:ℝ) - 1) * Real.exp K0 :=
              mul_le_mul_of_nonneg_left (prod_un_le hT) (div_nonneg (by linarith) (by linarith))
    _ = Real.log p / ((p:ℝ) * ((p:ℝ) - 1)) * (Real.exp K0 / Real.log T) := by
        unfold un
        have hp0 : (p:ℝ) ≠ 0 := by positivity
        have hp1 : (p:ℝ) - 1 ≠ 0 := by linarith
        field_simp

end FL

open FL LowBand.MertensAux

theorem flat_sum : ∃ B : ℝ, ∀ T : ℝ, 2 ≤ T → ∀ X : ℕ, (X : ℝ) ≤ T →
    ∑ n ∈ Finset.Icc 1 X, (∏ p ∈ n.primeFactors, un T p) / n ≤ B := by
  refine ⟨Real.exp K0, fun T hT X hX => ?_⟩
  exact (sum_fw_le (un_nonneg hT) X (PU T) (mem_PU_of_le hT hX)).trans (prod_un_le hT)

theorem flat_sum_nonsq : ∃ B : ℝ, ∀ T : ℝ, 2 ≤ T → ∀ X : ℕ, (X : ℝ) ≤ T →
    ∑ n ∈ (Finset.Icc 1 X).filter (fun n => ¬ Squarefree n), (∏ p ∈ n.primeFactors, un T p) / n ≤
      B / Real.log T := by
  classical
  refine ⟨2 * KU * Real.exp K0, fun T hT X hX => ?_⟩
  have hc := un_nonneg hT
  have hlogT : 0 < Real.log T := Real.log_pos (by linarith)
  have hP : ∀ q ∈ PU T, q.Prime := fun q hq => prime_PU hq

  have hpt : ∀ n ∈ (Finset.Icc 1 X).filter (fun n => ¬ Squarefree n),
      fw (un T) n ≤ ∑ p ∈ PU T, (if p * p ∣ n then fw (un T) n else 0) := by
    intro n hn
    obtain ⟨hn, hsq⟩ := Finset.mem_filter.mp hn
    obtain ⟨h1, hnX⟩ := Finset.mem_Icc.mp hn
    rw [Nat.squarefree_iff_prime_squarefree] at hsq
    push Not at hsq
    obtain ⟨p, hp, hd⟩ := hsq
    have hpn : p ≤ n := (Nat.le_mul_of_pos_right p hp.pos).trans (Nat.le_of_dvd (by omega) hd)
    have hmem : p ∈ PU T := mem_PU_of_le hT hX p hp (hpn.trans hnX)
    have := Finset.single_le_sum (f := fun p => if p * p ∣ n then fw (un T) n else 0)
      (fun q _ => by split_ifs <;> first | exact fw_nonneg hc n | exact le_rfl) hmem
    simpa [hd] using this
  calc ∑ n ∈ (Finset.Icc 1 X).filter (fun n => ¬ Squarefree n), (∏ p ∈ n.primeFactors, un T p) / n
      = ∑ n ∈ (Finset.Icc 1 X).filter (fun n => ¬ Squarefree n), fw (un T) n := rfl
    _ ≤ ∑ n ∈ (Finset.Icc 1 X).filter (fun n => ¬ Squarefree n),
          ∑ p ∈ PU T, (if p * p ∣ n then fw (un T) n else 0) := Finset.sum_le_sum hpt
    _ ≤ ∑ n ∈ Finset.Icc 1 X, ∑ p ∈ PU T, (if p * p ∣ n then fw (un T) n else 0) := by
        refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun n _ _ => ?_
        exact Finset.sum_nonneg fun p _ => by split_ifs <;> first | exact fw_nonneg hc n | exact le_rfl
    _ = ∑ p ∈ PU T, ∑ n ∈ Finset.Icc 1 X, (if p * p ∣ n then fw (un T) n else 0) := Finset.sum_comm
    _ ≤ ∑ p ∈ PU T, Real.log p / ((p:ℝ) * ((p:ℝ) - 1)) * (Real.exp K0 / Real.log T) :=
        Finset.sum_le_sum fun p hp => sum_dvd_sq_le hT hX (hP p hp)
    _ = (∑ p ∈ PU T, Real.log p / ((p:ℝ) * ((p:ℝ) - 1))) * (Real.exp K0 / Real.log T) := by
        rw [Finset.sum_mul]
    _ ≤ 2 * KU * (Real.exp K0 / Real.log T) :=
        mul_le_mul_of_nonneg_right (sum_prime_aux_le (PU T) hP) (div_nonneg (Real.exp_pos _).le hlogT.le)
    _ = 2 * KU * Real.exp K0 / Real.log T := by ring

end Distinct67.WPB
end
end Src_Distinct67_WPB_Flat

section Src_Distinct67_WPB_WordAF

open scoped BigOperators

noncomputable section

namespace Distinct67.WPB

def letterCoef (ψ T : ℝ) : Letter → ℕ → ℝ
  | Letter.J σ h, n => if n ∈ Finset.Icc 1 ⌊T ^ (ψ * h)⌋₊ then
      ArithmeticFunction.vonMangoldt n * (ψ⁻¹ * σ (un T n / ψ)) / Real.log T else 0
  | Letter.A d K h, n => ∑ p ∈ (primeTuples d (T ^ (ψ * h))).filter (fun p => ∏ i, p i = n),
      (∏ i, un T (p i)) * (ψ⁻¹ ^ d * K (fun i => un T (p i) / ψ))

theorem letterCoef_zero (ψ T : ℝ) (L : Letter) : letterCoef ψ T L 0 = 0 := by
  cases L with
  | J σ h => simp [letterCoef]
  | A d K h =>
    simp only [letterCoef]
    refine Finset.sum_eq_zero fun p hp => ?_
    exfalso
    obtain ⟨hp1, hp2⟩ := Finset.mem_filter.mp hp
    have hmem := (Finset.mem_filter.mp hp1).1
    rw [Fintype.mem_piFinset] at hmem
    obtain ⟨i, -, hi⟩ := Finset.prod_eq_zero_iff.mp hp2
    have := (Finset.mem_filter.mp (hmem i)).1
    simp [hi] at this

def letterAF (ψ T : ℝ) (L : Letter) : ArithmeticFunction ℝ := ⟨letterCoef ψ T L, letterCoef_zero ψ T L⟩

@[simp] theorem letterAF_apply (ψ T : ℝ) (L : Letter) (n : ℕ) : letterAF ψ T L n = letterCoef ψ T L n := rfl

def wordAF (ψ T : ℝ) (W : Word) : ArithmeticFunction ℝ := (W.map (letterAF ψ T)).prod

@[simp] theorem wordAF_zero (ψ T : ℝ) : wordAF ψ T 0 = 1 := by simp [wordAF]

theorem wordAF_cons (ψ T : ℝ) (L : Letter) (W : Word) :
    wordAF ψ T (L ::ₘ W) = letterAF ψ T L * wordAF ψ T W := by
  simp [wordAF, Multiset.map_cons, Multiset.prod_cons]

def letterDeg : Letter → ℕ
  | Letter.J _ _ => 1
  | Letter.A d _ _ => d

def wordDeg (W : Word) : ℕ := (W.map letterDeg).sum

@[simp] theorem wordDeg_zero : wordDeg 0 = 0 := by simp [wordDeg]

theorem wordDeg_cons (L : Letter) (W : Word) : wordDeg (L ::ₘ W) = letterDeg L + wordDeg W := by
  simp [wordDeg]

end Distinct67.WPB
end
end Src_Distinct67_WPB_WordAF

section Src_Distinct67_WPB_WordEval

open scoped BigOperators

noncomputable section

namespace Distinct67.WPB.WE

open Distinct67 Distinct67.WPB

def dsum (f : ArithmeticFunction ℝ) (N : ℕ) (s : ℂ) : ℂ :=
  ∑ n ∈ Finset.Icc 1 N, ((f n : ℝ) : ℂ) * (n : ℂ) ^ (-s)

theorem dsum_mul (a b : ArithmeticFunction ℝ) (N₁ N₂ N : ℕ) (s : ℂ)
    (ha : ∀ n, a n ≠ 0 → n ≤ N₁) (hb : ∀ n, b n ≠ 0 → n ≤ N₂) (hN : N₁ * N₂ ≤ N) :
    dsum a N₁ s * dsum b N₂ s = dsum (a * b) N s := by
  classical
  unfold dsum
  rw [Finset.sum_mul_sum, ← Finset.sum_product']
  have hmaps : ∀ x ∈ Finset.Icc 1 N₁ ×ˢ Finset.Icc 1 N₂, (fun x : ℕ × ℕ => x.1 * x.2) x ∈ Finset.Icc 1 N := by
    intro x hx
    simp only [Finset.mem_product, Finset.mem_Icc] at hx
    simp only [Finset.mem_Icc]
    refine ⟨Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (by omega) (by omega)), ?_⟩
    exact (Nat.mul_le_mul hx.1.2 hx.2.2).trans hN
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hk0 : k ≠ 0 := by have := (Finset.mem_Icc.mp hk).1; omega
  rw [ArithmeticFunction.mul_apply, Complex.ofReal_sum, Finset.sum_mul]
  calc ∑ x ∈ (Finset.Icc 1 N₁ ×ˢ Finset.Icc 1 N₂).filter (fun x : ℕ × ℕ => x.1 * x.2 = k),
          ((a x.1 : ℂ) * (x.1 : ℂ) ^ (-s)) * ((b x.2 : ℂ) * (x.2 : ℂ) ^ (-s))
        = ∑ x ∈ k.divisorsAntidiagonal,
          ((a x.1 : ℂ) * (x.1 : ℂ) ^ (-s)) * ((b x.2 : ℂ) * (x.2 : ℂ) ^ (-s)) := by
          apply Finset.sum_subset
          · intro x hx
            simp only [Finset.mem_filter] at hx
            rw [Nat.mem_divisorsAntidiagonal]
            exact ⟨hx.2, hk0⟩
          · intro x hx hx'
            have hx1 := Nat.left_ne_zero_of_mem_divisorsAntidiagonal hx
            have hx2 := Nat.right_ne_zero_of_mem_divisorsAntidiagonal hx
            rw [Nat.mem_divisorsAntidiagonal] at hx
            by_cases h1 : a x.1 = 0
            · simp [h1]
            by_cases h2 : b x.2 = 0
            · simp [h2]
            exfalso
            apply hx'
            simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]
            exact ⟨⟨⟨by omega, ha _ h1⟩, ⟨by omega, hb _ h2⟩⟩, hx.1⟩
      _ = ∑ x ∈ k.divisorsAntidiagonal, ((a x.1 * b x.2 : ℝ) : ℂ) * (k : ℂ) ^ (-s) := by
          refine Finset.sum_congr rfl fun x hx => ?_
          rw [Nat.mem_divisorsAntidiagonal] at hx
          rw [← hx.1, Nat.cast_mul, Complex.natCast_mul_natCast_cpow]
          push_cast
          ring

theorem mem_primeTuples {d : ℕ} {X : ℝ} {p : Fin d → ℕ} (hp : p ∈ primeTuples d X) :
    (∀ i, (p i).Prime) ∧ StrictMono p ∧ ((∏ i, p i : ℕ) : ℝ) ≤ X := by
  unfold primeTuples at hp
  rw [Finset.mem_filter, Fintype.mem_piFinset] at hp
  exact ⟨fun i => (Finset.mem_filter.mp (hp.1 i)).2, hp.2.1, hp.2.2⟩

theorem prod_primes_pos {d : ℕ} {p : Fin d → ℕ} (hp : ∀ i, (p i).Prime) : 0 < ∏ i, p i :=
  Finset.prod_pos fun i _ => (hp i).pos

theorem letter_eval_eq (ψ T : ℝ) (L : Letter) (s : ℂ) :
    L.eval ψ T s = dsum (letterAF ψ T L) ⌊T ^ (ψ * L.len)⌋₊ s := by
  cases L with
  | J σ h =>
    simp only [Letter.eval, dsum, letterAF_apply, letterCoef, Letter.len]
    refine Finset.sum_congr rfl fun n hn => ?_
    rw [if_pos hn]
  | A d K h =>
    simp only [Letter.eval, dsum, letterAF_apply, letterCoef, Letter.len]
    have hmaps : ∀ p ∈ primeTuples d (T ^ (ψ * h)), (fun p : Fin d → ℕ => ∏ i, p i) p ∈
        Finset.Icc 1 ⌊T ^ (ψ * h)⌋₊ := by
      intro p hp
      obtain ⟨hpr, -, hle⟩ := mem_primeTuples hp
      exact Finset.mem_Icc.mpr ⟨prod_primes_pos hpr, Nat.le_floor hle⟩
    rw [← Finset.sum_fiberwise_of_maps_to hmaps]
    refine Finset.sum_congr rfl fun n hn => ?_
    rw [Complex.ofReal_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun p hp => ?_
    rw [(Finset.mem_filter.mp hp).2]

theorem letterAF_support (ψ T : ℝ) (hT : 1 < T) (L : Letter) (n : ℕ) (hn : letterAF ψ T L n ≠ 0) :
    1 ≤ n ∧ (n : ℝ) ≤ T ^ (ψ * L.len) := by
  cases L with
  | J σ h =>
    simp only [letterAF_apply, letterCoef, Letter.len] at hn ⊢
    by_cases hmem : n ∈ Finset.Icc 1 ⌊T ^ (ψ * h)⌋₊
    · obtain ⟨h1, h2⟩ := Finset.mem_Icc.mp hmem
      refine ⟨h1, ?_⟩
      have h0 : 0 ≤ T ^ (ψ * h) := Real.rpow_nonneg (by linarith) _
      exact (Nat.cast_le.mpr h2).trans (Nat.floor_le h0)
    · rw [if_neg hmem] at hn
      exact absurd rfl hn
  | A d K h =>
    simp only [letterAF_apply, letterCoef, Letter.len] at hn ⊢
    obtain ⟨p, hp, -⟩ := Finset.exists_ne_zero_of_sum_ne_zero hn
    obtain ⟨hp1, hp2⟩ := Finset.mem_filter.mp hp
    obtain ⟨hpr, -, hle⟩ := mem_primeTuples hp1
    rw [← hp2]
    exact ⟨prod_primes_pos hpr, hle⟩

theorem word_len_cons (L : Letter) (W : Word) : Word.len (L ::ₘ W) = L.len + W.len := by
  simp [Word.len]

theorem word_eval_cons (ψ T : ℝ) (s : ℂ) (L : Letter) (W : Word) :
    Word.eval ψ T s (L ::ₘ W) = L.eval ψ T s * W.eval ψ T s := by
  simp [Word.eval]

theorem wordAF_support' (ψ T : ℝ) (hT : 1 < T) (W : Word) :
    ∀ n, wordAF ψ T W n ≠ 0 → 1 ≤ n ∧ (n : ℝ) ≤ T ^ (ψ * W.len) := by
  induction W using Multiset.induction_on with
  | empty =>
    intro n hn
    simp only [wordAF_zero, ArithmeticFunction.one_apply] at hn
    have : n = 1 := by by_contra h; exact hn (if_neg h)
    subst this
    simp [Word.len]
  | cons L W ih =>
    intro n hn
    rw [wordAF_cons, ArithmeticFunction.mul_apply] at hn
    obtain ⟨x, hx, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hn
    have h1 := letterAF_support ψ T hT L x.1 (left_ne_zero_of_mul hne)
    have h2 := ih x.2 (right_ne_zero_of_mul hne)
    rw [Nat.mem_divisorsAntidiagonal] at hx
    rw [← hx.1, word_len_cons]
    refine ⟨Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (by omega) (by omega)), ?_⟩
    rw [Nat.cast_mul, mul_add, Real.rpow_add (by linarith)]
    exact mul_le_mul h1.2 h2.2 (Nat.cast_nonneg _) (Real.rpow_nonneg (by linarith) _)

theorem floor_mul_floor_le {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) : ⌊x⌋₊ * ⌊y⌋₊ ≤ ⌊x * y⌋₊ := by
  apply Nat.le_floor
  push_cast
  exact mul_le_mul (Nat.floor_le hx) (Nat.floor_le hy) (Nat.cast_nonneg _) hx

theorem word_eval_eq' (ψ T : ℝ) (hT : 1 < T) (W : Word) (s : ℂ) :
    W.eval ψ T s = dsum (wordAF ψ T W) ⌊T ^ (ψ * W.len)⌋₊ s := by
  induction W using Multiset.induction_on with
  | empty =>
    simp [Word.eval, Word.len, dsum, ArithmeticFunction.one_apply]
  | cons L W ih =>
    rw [word_eval_cons, ih, letter_eval_eq, wordAF_cons]
    apply dsum_mul
    · intro n hn
      exact Nat.le_floor (letterAF_support ψ T hT L n hn).2
    · intro n hn
      exact Nat.le_floor (wordAF_support' ψ T hT W n hn).2
    · rw [word_len_cons, mul_add, Real.rpow_add (by linarith)]
      exact floor_mul_floor_le (Real.rpow_nonneg (by linarith) _) (Real.rpow_nonneg (by linarith) _)

theorem range_eq_primeFactors {d : ℕ} {p : Fin d → ℕ} (hp : ∀ i, (p i).Prime) :
    Set.range p = ↑(∏ i, p i).primeFactors := by
  have hn : (∏ i, p i) ≠ 0 := (prod_primes_pos hp).ne'
  ext q
  simp only [Set.mem_range, Finset.mem_coe, Nat.mem_primeFactors_of_ne_zero hn]
  constructor
  · rintro ⟨i, rfl⟩
    exact ⟨hp i, Finset.dvd_prod_of_mem _ (Finset.mem_univ i)⟩
  · rintro ⟨hq, hdvd⟩
    obtain ⟨i, -, hi⟩ := (Prime.dvd_finsetProd_iff hq.prime _).mp hdvd
    exact ⟨i, ((Nat.prime_dvd_prime_iff_eq hq (hp i)).mp hi).symm⟩

theorem letterAF_primeFactors (ψ T : ℝ) (L : Letter) (n : ℕ) (hn : letterAF ψ T L n ≠ 0) :
    n.primeFactors.card ≤ letterDeg L := by
  cases L with
  | J σ h =>
    simp only [letterAF_apply, letterCoef, letterDeg] at hn ⊢
    by_cases hmem : n ∈ Finset.Icc 1 ⌊T ^ (ψ * h)⌋₊
    · rw [if_pos hmem] at hn
      have hΛ : ArithmeticFunction.vonMangoldt n ≠ 0 := by
        intro h0; apply hn; rw [h0]; simp
      obtain ⟨p, k, hp, hk, rfl⟩ := (isPrimePow_nat_iff n).mp (ArithmeticFunction.vonMangoldt_ne_zero_iff.mp hΛ)
      rw [Nat.primeFactors_prime_pow hk.ne' hp, Finset.card_singleton]
    · rw [if_neg hmem] at hn
      exact absurd rfl hn
  | A d K h =>
    simp only [letterAF_apply, letterCoef, letterDeg] at hn ⊢
    obtain ⟨p, hp, -⟩ := Finset.exists_ne_zero_of_sum_ne_zero hn
    obtain ⟨hp1, hp2⟩ := Finset.mem_filter.mp hp
    obtain ⟨hpr, -, -⟩ := mem_primeTuples hp1
    rw [← hp2]
    have h := range_eq_primeFactors hpr
    rw [← Set.image_univ, ← Finset.coe_univ, ← Finset.coe_image] at h
    rw [← Finset.coe_inj.mp h]
    exact Finset.card_image_le.trans (by simp)

theorem wordAF_primeFactors' (ψ T : ℝ) (W : Word) :
    ∀ n, wordAF ψ T W n ≠ 0 → n.primeFactors.card ≤ wordDeg W := by
  induction W using Multiset.induction_on with
  | empty =>
    intro n hn
    simp only [wordAF_zero, ArithmeticFunction.one_apply] at hn
    have : n = 1 := by by_contra h; exact hn (if_neg h)
    subst this
    simp
  | cons L W ih =>
    intro n hn
    rw [wordAF_cons, ArithmeticFunction.mul_apply] at hn
    obtain ⟨x, hx, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hn
    have h1 := letterAF_primeFactors ψ T L x.1 (left_ne_zero_of_mul hne)
    have h2 := ih x.2 (right_ne_zero_of_mul hne)
    have hx1 := Nat.left_ne_zero_of_mem_divisorsAntidiagonal hx
    have hx2 := Nat.right_ne_zero_of_mem_divisorsAntidiagonal hx
    rw [Nat.mem_divisorsAntidiagonal] at hx
    rw [← hx.1, Nat.primeFactors_mul hx1 hx2, wordDeg_cons]
    exact (Finset.card_union_le _ _).trans (Nat.add_le_add h1 h2)

theorem un_nonneg {T : ℝ} (hT : 1 < T) (p : ℕ) : 0 ≤ un T p :=
  div_nonneg (Real.log_natCast_nonneg p) (Real.log_pos hT).le

def B (T : ℝ) : ArithmeticFunction ℝ :=
  ⟨fun n => if n = 0 then 0 else ∏ p ∈ n.primeFactors, un T p, by simp⟩

theorem B_apply {T : ℝ} {n : ℕ} (hn : n ≠ 0) : B T n = ∏ p ∈ n.primeFactors, un T p := by
  show (if n = 0 then 0 else _) = _
  rw [if_neg hn]

theorem B_nonneg {T : ℝ} (hT : 1 < T) (n : ℕ) : 0 ≤ B T n := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  · rw [B_apply hn]
    exact Finset.prod_nonneg fun p _ => un_nonneg hT p

theorem B_one (T : ℝ) : B T 1 = 1 := by
  rw [B_apply one_ne_zero]
  simp

theorem B_mult (T : ℝ) : (B T).IsMultiplicative := by
  rw [ArithmeticFunction.IsMultiplicative.iff_ne_zero]
  refine ⟨B_one T, fun {m n} hm hn hmn => ?_⟩
  rw [B_apply (Nat.mul_ne_zero hm hn), B_apply hm, B_apply hn, Nat.Coprime.primeFactors_mul hmn,
    Finset.prod_union hmn.disjoint_primeFactors]

theorem B_prime_pow (T : ℝ) {p : ℕ} (hp : p.Prime) {j : ℕ} (hj : j ≠ 0) : B T (p ^ j) = un T p := by
  rw [B_apply (pow_ne_zero _ hp.ne_zero), Nat.primeFactors_prime_pow hj hp, Finset.prod_singleton]

theorem BB_nonneg {T : ℝ} (hT : 1 < T) (n : ℕ) : 0 ≤ (B T * B T) n := by
  rw [ArithmeticFunction.mul_apply]
  exact Finset.sum_nonneg fun x _ => mul_nonneg (B_nonneg hT _) (B_nonneg hT _)

theorem BB_prime_pow_le {T : ℝ} (hT : 1 < T) {p : ℕ} (hp : p.Prime) {k : ℕ} (hk : k ≠ 0)
    (hle : ((p ^ k : ℕ) : ℝ) ≤ T) : (B T * B T) (p ^ k) ≤ 3 * un T p := by
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
  have hu := un_nonneg hT p
  have hmu : ((m : ℝ) + 1) * un T p ≤ 1 := by
    unfold un
    rw [← mul_div_assoc, div_le_one (Real.log_pos hT)]
    have : ((m : ℝ) + 1) * Real.log p = Real.log ((p ^ (m + 1) : ℕ) : ℝ) := by
      push_cast
      rw [Real.log_pow]
      push_cast
      ring
    rw [this]
    exact Real.log_le_log (by exact_mod_cast pow_pos hp.pos _) hle
  rw [ArithmeticFunction.mul_apply, Nat.sum_divisorsAntidiagonal (fun i j => B T i * B T j),
    Nat.sum_divisors_prime_pow hp, Finset.sum_range_succ, Finset.sum_range_succ']
  have hmid : ∀ j ∈ Finset.range m,
      B T (p ^ (j + 1)) * B T (p ^ (m + 1) / p ^ (j + 1)) = un T p * un T p := by
    intro j hj
    rw [Finset.mem_range] at hj
    rw [Nat.pow_div (by omega) hp.pos, B_prime_pow T hp (by omega), B_prime_pow T hp (by omega)]
  rw [Finset.sum_congr rfl hmid, Finset.sum_const, Finset.card_range, nsmul_eq_mul, pow_zero, Nat.div_one,
    Nat.div_self (pow_pos hp.pos _), B_one, B_prime_pow T hp (by omega)]
  nlinarith

theorem BB_le {T : ℝ} (hT : 1 < T) {n : ℕ} (hn : n ≠ 0) (hle : (n : ℝ) ≤ T) :
    (B T * B T) n ≤ 3 ^ n.primeFactors.card * B T n := by
  rw [ArithmeticFunction.IsMultiplicative.multiplicative_factorization _ ((B_mult T).mul (B_mult T)) hn,
    B_apply hn, Finsupp.prod, Nat.support_factorization, ← Finset.prod_const, ← Finset.prod_mul_distrib]
  apply Finset.prod_le_prod
  · intro p _
    exact BB_nonneg hT _
  · intro p hp
    have hp' := Nat.prime_of_mem_primeFactors hp
    apply BB_prime_pow_le hT hp'
    · exact (hp'.factorization_pos_of_dvd hn (Nat.dvd_of_mem_primeFactors hp)).ne'
    · exact (Nat.cast_le.mpr (Nat.le_of_dvd (Nat.pos_of_ne_zero hn) (Nat.ordProj_dvd n p))).trans hle

theorem letter_bound (ψ : ℝ) (hψ : 0 < ψ) (L : Letter) (hL : L.Regular) :
    ∃ C, 0 ≤ C ∧ ∀ T, 1 < T → ∀ n, |letterAF ψ T L n| ≤ C * B T n := by
  cases L with
  | J σ h =>
    obtain ⟨-, -, hreg, -⟩ := hL
    obtain ⟨M, hM⟩ := hreg.bdd
    have hM' : ∀ x, |σ x| ≤ M := fun x => hM (fun _ => x)
    have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM' 0)
    refine ⟨ψ⁻¹ * M, by positivity, fun T hT n => ?_⟩
    simp only [letterAF_apply, letterCoef]
    have hB := B_nonneg hT n
    split_ifs with hmem
    · by_cases hΛ : ArithmeticFunction.vonMangoldt n = 0
      · rw [hΛ]
        simp only [zero_mul, zero_div, abs_zero]
        positivity
      · obtain ⟨p, k, hp, hk, rfl⟩ :=
          (isPrimePow_nat_iff n).mp (ArithmeticFunction.vonMangoldt_ne_zero_iff.mp hΛ)
        rw [B_prime_pow T hp hk.ne', ArithmeticFunction.vonMangoldt_apply_pow hk.ne',
          ArithmeticFunction.vonMangoldt_apply_prime hp]
        have hlogT := Real.log_pos hT
        have hlogp : 0 ≤ Real.log p := Real.log_natCast_nonneg p
        rw [abs_div, abs_mul, abs_mul, abs_of_nonneg hlogp, abs_of_pos hlogT, abs_of_pos (inv_pos.mpr hψ)]
        have hσ := hM' (un T (p ^ k) / ψ)
        have hu : 0 ≤ Real.log p / Real.log T := div_nonneg hlogp hlogT.le
        calc Real.log p * (ψ⁻¹ * |σ (un T (p ^ k) / ψ)|) / Real.log T
            = (Real.log p / Real.log T) * (ψ⁻¹ * |σ (un T (p ^ k) / ψ)|) := by ring
          _ ≤ (Real.log p / Real.log T) * (ψ⁻¹ * M) := by gcongr
          _ = ψ⁻¹ * M * un T p := by unfold un; ring
    · simp only [abs_zero]
      positivity
  | A d K h =>
    obtain ⟨-, -, -, hreg, -, -⟩ := hL
    obtain ⟨M, hM⟩ := hreg.bdd
    have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM 0)
    refine ⟨ψ⁻¹ ^ d * M, by positivity, fun T hT n => ?_⟩
    simp only [letterAF_apply, letterCoef]
    have hB := B_nonneg hT n
    have hcard : ((primeTuples d (T ^ (ψ * h))).filter (fun p => ∏ i, p i = n)).card ≤ 1 := by
      rw [Finset.card_le_one]
      intro p hp q hq
      obtain ⟨hp1, hp2⟩ := Finset.mem_filter.mp hp
      obtain ⟨hq1, hq2⟩ := Finset.mem_filter.mp hq
      obtain ⟨hpr, hpm, -⟩ := mem_primeTuples hp1
      obtain ⟨hqr, hqm, -⟩ := mem_primeTuples hq1
      rw [← hpm.range_inj hqm, range_eq_primeFactors hpr, range_eq_primeFactors hqr, hp2, hq2]
    have hterm : ∀ p ∈ (primeTuples d (T ^ (ψ * h))).filter (fun p => ∏ i, p i = n),
        |(∏ i, un T (p i)) * (ψ⁻¹ ^ d * K (fun i => un T (p i) / ψ))| ≤ ψ⁻¹ ^ d * M * B T n := by
      intro p hp
      obtain ⟨hp1, hp2⟩ := Finset.mem_filter.mp hp
      obtain ⟨hpr, hpm, -⟩ := mem_primeTuples hp1
      have hn0 : n ≠ 0 := hp2 ▸ (prod_primes_pos hpr).ne'
      have hprod : ∏ i, un T (p i) = B T n := by
        rw [B_apply hn0, ← hp2]
        have h := range_eq_primeFactors hpr
        rw [← Set.image_univ, ← Finset.coe_univ, ← Finset.coe_image] at h
        rw [← Finset.coe_inj.mp h, Finset.prod_image (fun i _ j _ hij => hpm.injective hij)]
      rw [hprod, abs_mul, abs_of_nonneg hB, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ ψ⁻¹ ^ d)]
      have hK := hM (fun i => un T (p i) / ψ)
      calc B T n * (ψ⁻¹ ^ d * |K (fun i => un T (p i) / ψ)|) ≤ B T n * (ψ⁻¹ ^ d * M) := by gcongr
        _ = ψ⁻¹ ^ d * M * B T n := by ring
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_card_nsmul _ _ _ hterm).trans ?_)
    rw [nsmul_eq_mul]
    exact mul_le_of_le_one_left (by positivity) (by exact_mod_cast hcard)

theorem letter_len_pos {L : Letter} (hL : L.Regular) : 0 < L.len := by
  cases L with
  | J σ h => exact hL.1
  | A d K h => exact hL.2.1

theorem word_len_nonneg {W : Word} (hW : W.Regular) : 0 ≤ W.len := by
  unfold Word.len
  apply Multiset.sum_nonneg
  intro x hx
  obtain ⟨L, hL, rfl⟩ := Multiset.mem_map.mp hx
  exact (letter_len_pos (hW L hL)).le

theorem word_bound (ψ : ℝ) (hψ : 0 < ψ) (hψ1 : ψ ≤ 1) (W : Word) :
    W.Regular → W.len ≤ 1 → ∃ C, 0 ≤ C ∧ ∀ T, 1 < T → ∀ n, |wordAF ψ T W n| ≤ C * B T n := by
  induction W using Multiset.induction_on with
  | empty =>
    intro _ _
    refine ⟨1, zero_le_one, fun T hT n => ?_⟩
    simp only [wordAF_zero, ArithmeticFunction.one_apply]
    split_ifs with h
    · subst h
      rw [B_one]
      simp
    · rw [abs_zero, one_mul]
      exact B_nonneg hT n
  | cons L W ih =>
    intro hW hl
    have hL : L.Regular := hW L (Multiset.mem_cons_self L W)
    have hWs : Word.Regular W := fun L' hL' => hW L' (Multiset.mem_cons_of_mem hL')
    have hLpos : 0 < L.len := letter_len_pos hL
    have hWnn : 0 ≤ Word.len W := word_len_nonneg hWs
    have hl' := hl
    rw [word_len_cons] at hl'
    obtain ⟨CW, hCW, hWb⟩ := ih hWs (by linarith)
    obtain ⟨CL, hCL, hLb⟩ := letter_bound ψ hψ L hL
    refine ⟨CL * CW * 3 ^ wordDeg (L ::ₘ W), by positivity, fun T hT n => ?_⟩
    by_cases hn : wordAF ψ T (L ::ₘ W) n = 0
    · rw [hn, abs_zero]
      exact mul_nonneg (by positivity) (B_nonneg hT n)
    have hsupp := wordAF_support' ψ T hT (L ::ₘ W) n hn
    have hK1 := wordAF_primeFactors' ψ T (L ::ₘ W) n hn
    have hn0 : n ≠ 0 := by have := hsupp.1; omega
    have hnT : (n : ℝ) ≤ T := by
      refine hsupp.2.trans ?_
      have hexp : ψ * Word.len (L ::ₘ W) ≤ 1 := by
        rw [word_len_cons]
        calc ψ * (L.len + Word.len W) ≤ 1 * (L.len + Word.len W) := by gcongr
          _ ≤ 1 := by linarith
      calc T ^ (ψ * Word.len (L ::ₘ W)) ≤ T ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hT.le hexp
        _ = T := Real.rpow_one T
    rw [wordAF_cons, ArithmeticFunction.mul_apply]
    calc |∑ x ∈ n.divisorsAntidiagonal, letterAF ψ T L x.1 * wordAF ψ T W x.2|
        ≤ ∑ x ∈ n.divisorsAntidiagonal, |letterAF ψ T L x.1 * wordAF ψ T W x.2| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ x ∈ n.divisorsAntidiagonal, (CL * B T x.1) * (CW * B T x.2) := by
          gcongr with x hx
          rw [abs_mul]
          exact mul_le_mul (hLb T hT x.1) (hWb T hT x.2) (abs_nonneg _) (mul_nonneg hCL (B_nonneg hT _))
      _ = CL * CW * (B T * B T) n := by
          rw [ArithmeticFunction.mul_apply, Finset.mul_sum]
          exact Finset.sum_congr rfl fun x _ => by ring
      _ ≤ CL * CW * (3 ^ n.primeFactors.card * B T n) := by
          gcongr
          exact BB_le hT hn0 hnT
      _ ≤ CL * CW * 3 ^ wordDeg (L ::ₘ W) * B T n := by
          rw [← mul_assoc]
          have := B_nonneg hT n
          gcongr
          norm_num

end Distinct67.WPB.WE

namespace Distinct67.WPB

theorem wordAF_support (ψ T : ℝ) (hT : 1 < T) (W : Word) (n : ℕ) (hn : wordAF ψ T W n ≠ 0) :
    1 ≤ n ∧ (n : ℝ) ≤ T ^ (ψ * W.len) :=
  WE.wordAF_support' ψ T hT W n hn

theorem word_eval_eq (ψ T : ℝ) (hT : 1 < T) (W : Word) (s : ℂ) :
    W.eval ψ T s = ∑ n ∈ Finset.Icc 1 ⌊T ^ (ψ * W.len)⌋₊, ((wordAF ψ T W n : ℝ) : ℂ) * (n : ℂ) ^ (-s) :=
  WE.word_eval_eq' ψ T hT W s

theorem wordAF_primeFactors (ψ T : ℝ) (W : Word) (n : ℕ) (hn : wordAF ψ T W n ≠ 0) :
    n.primeFactors.card ≤ wordDeg W :=
  WE.wordAF_primeFactors' ψ T W n hn

theorem wordAF_bound (ψ : ℝ) (hψ : 0 < ψ) (hψ1 : ψ ≤ 1) (W : Word) (hW : W.Regular) (hl : W.len ≤ 1) :
    ∃ C : ℝ, ∀ T : ℝ, 1 < T → ∀ n : ℕ, |wordAF ψ T W n| ≤ C * ∏ p ∈ n.primeFactors, un T p := by
  obtain ⟨C, hC, hb⟩ := WE.word_bound ψ hψ hψ1 W hW hl
  refine ⟨C, fun T hT n => ?_⟩
  rcases eq_or_ne n 0 with rfl | hn
  · simpa using hC
  · rw [← WE.B_apply hn]
    exact hb T hT n

end Distinct67.WPB
end
end Src_Distinct67_WPB_WordEval

section Src_Distinct67_WPA_Localiser

open MeasureTheory Filter Complex
open scoped BigOperators Real

noncomputable section

namespace Distinct67

namespace WPA

theorem norm_cpow_neg_half' {n : ℕ} (hn : 0 < n) {s : ℂ} (hs : s.re = 1 / 2) :
    ‖(n : ℂ) ^ (-s)‖ = 1 / Real.sqrt n := by
  rw [Complex.norm_natCast_cpow_of_pos hn, Complex.neg_re, hs, Real.sqrt_eq_rpow,
    Real.rpow_neg (Nat.cast_nonneg _), one_div, one_div]

theorem primeTuples_prod_injOn (d : ℕ) (X : ℝ) :
    Set.InjOn (fun p : Fin d → ℕ => ∏ i, p i) (primeTuples d X : Set (Fin d → ℕ)) := by
  classical
  intro p hp q hq hpq
  simp only at hpq
  simp only [Finset.mem_coe, primeTuples, Finset.mem_filter, Fintype.mem_piFinset] at hp hq
  have hpr : ∀ i, (p i).Prime := fun i => (hp.1 i).2
  have hqr : ∀ i, (q i).Prime := fun i => (hq.1 i).2
  have key : ∀ (a b : Fin d → ℕ), (∀ i, (a i).Prime) → (∀ i, (b i).Prime) → ∏ i, a i = ∏ i, b i →
      ∀ i, ∃ j, b j = a i := by
    intro a b ha hb hab i
    have h1 : a i ∣ ∏ j, b j := hab ▸ Finset.dvd_prod_of_mem a (Finset.mem_univ i)
    obtain ⟨j, -, hj⟩ := ((Nat.prime_iff.mp (ha i)).dvd_finsetProd_iff b).mp h1
    exact ⟨j, ((Nat.prime_dvd_prime_iff_eq (ha i) (hb j)).mp hj).symm⟩
  have himg : Finset.univ.image p = Finset.univ.image q := by
    ext r
    simp only [Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨i, rfl⟩; exact key p q hpr hqr hpq i
    · rintro ⟨i, rfl⟩; exact key q p hqr hpr hpq.symm i
  have hcard : (Finset.univ.image p).card = d := by
    rw [Finset.card_image_of_injective _ hp.2.1.injective]; simp
  have e1 := Finset.orderEmbOfFin_unique hcard (fun x => Finset.mem_image_of_mem p (Finset.mem_univ x)) hp.2.1
  have e2 := Finset.orderEmbOfFin_unique hcard
    (fun x => himg ▸ Finset.mem_image_of_mem q (Finset.mem_univ x)) hq.2.1
  exact e1.trans e2.symm

theorem letter_bound {ℓ : Letter} (hℓ : ℓ.Regular) {ψ : ℝ} (hψ : 0 < ψ) (hψ1 : ψ ≤ 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ T ≥ 3, ∀ s : ℂ, s.re = 1 / 2 → ‖ℓ.eval ψ T s‖ ≤ C * T ^ (ψ * ℓ.len / 2) := by
  cases ℓ with
  | J σ h =>
    obtain ⟨h0, h1, hreg, -⟩ := hℓ
    obtain ⟨Cσ, hCσ⟩ := hreg.bdd
    refine ⟨ψ⁻¹ * max Cσ 0 * (2 * Real.log 4 + 16), by positivity, fun T hT s hs => ?_⟩
    have hT0 : 0 < T := by linarith
    have hL1 : 1 ≤ Real.log T := by
      rw [Real.le_log_iff_exp_le hT0]; have := Real.exp_one_lt_d9; linarith
    simp only [Letter.eval, Letter.len]
    refine (norm_sum_le _ _).trans ?_
    have hpt : ∀ n ∈ Finset.Icc 1 ⌊T ^ (ψ * h)⌋₊,
        ‖((ArithmeticFunction.vonMangoldt n * (ψ⁻¹ * σ (un T n / ψ)) / Real.log T : ℝ) : ℂ) * (n : ℂ) ^ (-s)‖ ≤
          ψ⁻¹ * max Cσ 0 * (ArithmeticFunction.vonMangoldt n / Real.sqrt n) := by
      intro n hn
      have hn0 : 0 < n := (Finset.mem_Icc.mp hn).1
      rw [norm_mul, norm_cpow_neg_half' hn0 hs, Complex.norm_real, Real.norm_eq_abs]
      have hσ : |σ (un T n / ψ)| ≤ max Cσ 0 := (hCσ (fun _ => un T n / ψ)).trans (le_max_left _ _)
      have hΛ := (ArithmeticFunction.vonMangoldt_nonneg (n := n))
      rw [abs_div, abs_mul, abs_mul, abs_of_nonneg hΛ, abs_of_pos (inv_pos.mpr hψ),
        abs_of_pos (by linarith : (0 : ℝ) < Real.log T)]
      have hs0 : 0 < Real.sqrt n := Real.sqrt_pos.mpr (by exact_mod_cast hn0)
      calc ArithmeticFunction.vonMangoldt n * (ψ⁻¹ * |σ (un T n / ψ)|) / Real.log T * (1 / Real.sqrt n)
          ≤ ArithmeticFunction.vonMangoldt n * (ψ⁻¹ * max Cσ 0) / 1 * (1 / Real.sqrt n) := by
            gcongr
        _ = _ := by ring
    refine (Finset.sum_le_sum hpt).trans ?_
    rw [← Finset.mul_sum]
    have hset : Finset.Icc 1 ⌊T ^ (ψ * h)⌋₊ = Finset.Ioc 0 ⌊T ^ (ψ * h)⌋₊ := by
      ext n; simp only [Finset.mem_Icc, Finset.mem_Ioc]; omega
    rw [hset]
    have hx : 1 ≤ T ^ (ψ * h) := Real.one_le_rpow (by linarith) (by positivity)
    have hch := Zeta23.Cheb.sum_vonMangoldt_div_sqrt_le hx
    have hsq : Real.sqrt (T ^ (ψ * h)) = T ^ (ψ * h / 2) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hT0.le]; ring_nf
    rw [hsq] at hch
    calc ψ⁻¹ * max Cσ 0 * ∑ n ∈ Finset.Ioc 0 ⌊T ^ (ψ * h)⌋₊, ArithmeticFunction.vonMangoldt n / Real.sqrt n
        ≤ ψ⁻¹ * max Cσ 0 * ((2 * Real.log 4 + 16) * T ^ (ψ * h / 2)) :=
          mul_le_mul_of_nonneg_left hch (by positivity)
      _ = _ := by ring
  | A d K h =>
    obtain ⟨hd, h0, h1, hreg, -, -⟩ := hℓ
    obtain ⟨CK, hCK⟩ := hreg.bdd
    refine ⟨ψ⁻¹ ^ d * max CK 0 * 2, by positivity, fun T hT s hs => ?_⟩
    have hT0 : 0 < T := by linarith
    have hL : 0 < Real.log T := Real.log_pos (by linarith)
    simp only [Letter.eval, Letter.len]
    refine (norm_sum_le _ _).trans ?_
    set X := T ^ (ψ * h)
    have hX1 : 1 ≤ X := Real.one_le_rpow (by linarith) (by positivity)
    have hpt : ∀ p ∈ primeTuples d X, ‖(((∏ i, un T (p i)) * (ψ⁻¹ ^ d * K (fun i => un T (p i) / ψ)) : ℝ) : ℂ) *
        ((∏ i, p i : ℕ) : ℂ) ^ (-s)‖ ≤ ψ⁻¹ ^ d * max CK 0 * (1 / Real.sqrt (∏ i, p i : ℕ)) := by
      intro p hp
      simp only [primeTuples, Finset.mem_filter, Fintype.mem_piFinset] at hp
      have hpi : ∀ i, 1 ≤ p i ∧ (p i : ℝ) ≤ X := fun i => by
        have h := Finset.mem_Icc.mp (hp.1 i).1
        exact ⟨h.1, (Nat.cast_le.mpr h.2).trans (Nat.floor_le (by linarith))⟩
      have hprod0 : 0 < ∏ i, p i := Finset.prod_pos fun i _ => (hpi i).1
      rw [norm_mul, norm_cpow_neg_half' hprod0 hs, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_mul]
      have hu : |∏ i, un T (p i)| ≤ 1 := by
        rw [Finset.abs_prod]
        refine Finset.prod_le_one (fun i _ => abs_nonneg _) fun i _ => ?_
        have hp1 : (1 : ℝ) ≤ p i := by exact_mod_cast (hpi i).1
        have hlog := Real.log_le_log (by linarith) (hpi i).2
        rw [Real.log_rpow hT0] at hlog
        unfold un
        rw [abs_div, abs_of_nonneg (Real.log_nonneg hp1), abs_of_pos hL, div_le_one hL]
        have hψh : ψ * h ≤ 1 := by nlinarith
        have := mul_le_mul_of_nonneg_right hψh hL.le
        linarith
      have hK : |ψ⁻¹ ^ d| * |K (fun i => un T (p i) / ψ)| ≤ ψ⁻¹ ^ d * max CK 0 := by
        rw [abs_of_pos (by positivity)]
        exact mul_le_mul_of_nonneg_left ((hCK _).trans (le_max_left _ _)) (by positivity)
      calc |∏ i, un T (p i)| * (|ψ⁻¹ ^ d| * |K (fun i => un T (p i) / ψ)|) * (1 / Real.sqrt (∏ i, p i : ℕ))
          ≤ 1 * (ψ⁻¹ ^ d * max CK 0) * (1 / Real.sqrt (∏ i, p i : ℕ)) := by
            gcongr
        _ = _ := by ring
    refine (Finset.sum_le_sum hpt).trans ?_
    rw [← Finset.mul_sum]
    have himg : ∑ p ∈ primeTuples d X, 1 / Real.sqrt ((∏ i, p i : ℕ) : ℝ) ≤
        ∑ n ∈ Finset.Ioc 0 ⌊X⌋₊, 1 / Real.sqrt n := by
      rw [← Finset.sum_image (f := fun n : ℕ => 1 / Real.sqrt n) (primeTuples_prod_injOn d X)]
      refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun _ _ _ => by positivity
      intro n hn
      obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hn
      simp only [primeTuples, Finset.mem_filter, Fintype.mem_piFinset] at hp
      rw [Finset.mem_Ioc]
      refine ⟨Finset.prod_pos fun i _ => (Finset.mem_Icc.mp (hp.1 i).1).1, ?_⟩
      exact Nat.le_floor hp.2.2
    have h2 := Zeta23.Cheb.sum_one_div_sqrt_le ⌊X⌋₊
    have h3 : Real.sqrt (⌊X⌋₊ : ℝ) ≤ T ^ (ψ * h / 2) := by
      rw [show T ^ (ψ * h / 2) = Real.sqrt X by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hT0.le]; ring_nf]
      exact Real.sqrt_le_sqrt (Nat.floor_le (by linarith))
    calc ψ⁻¹ ^ d * max CK 0 * ∑ p ∈ primeTuples d X, 1 / Real.sqrt ((∏ i, p i : ℕ) : ℝ)
        ≤ ψ⁻¹ ^ d * max CK 0 * (2 * T ^ (ψ * h / 2)) := by
          refine mul_le_mul_of_nonneg_left (himg.trans (h2.trans ?_)) (by positivity)
          linarith
      _ = _ := by ring

end WPA

theorem loc_sup {nL : ℕ} (L : Fin nL → Letter) (hL : ∀ i, (L i).Regular) {ψ : ℝ} (hψ : 0 < ψ)
    (hψ1 : ψ < 1) (p : MvPolynomial (Fin nL) ℝ) (hp : lpLenLE L p 1) :
    ∃ C T₀ : ℝ, 0 ≤ C ∧ ∀ T ≥ T₀, ∀ s : ℂ, s.re = 1 / 2 → ‖lpEval L ψ T s p‖ ≤ C * T ^ (ψ / 2) := by
  classical
  choose C hC0 hC using fun i => WPA.letter_bound (hL i) hψ hψ1.le
  have hCm : ∀ m : Fin nL →₀ ℕ, 0 ≤ ∏ i, C i ^ m i := fun m =>
    Finset.prod_nonneg fun i _ => pow_nonneg (hC0 i) _
  refine ⟨∑ m ∈ p.support, |p.coeff m| * ∏ i, C i ^ m i, 3,
    Finset.sum_nonneg fun m _ => mul_nonneg (abs_nonneg _) (hCm m), fun T hT s hs => ?_⟩
  have hT0 : 0 < T := by linarith
  have hT1 : 1 ≤ T := by linarith
  have hev : lpEval L ψ T s p = ∑ m ∈ p.support, ((p.coeff m : ℝ) : ℂ) *
      ∏ i, (L i).eval ψ T s ^ m i := by
    rw [lpEval, MvPolynomial.aeval_def, MvPolynomial.eval₂_eq']
    rfl
  rw [hev, Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun m hm => ?_)
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_prod, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
  have hlen : ∑ i, (m i : ℝ) * (L i).len ≤ 1 := hp m hm
  calc ∏ i, ‖(L i).eval ψ T s ^ m i‖ ≤ ∏ i, (C i * T ^ (ψ * (L i).len / 2)) ^ m i := by
        refine Finset.prod_le_prod (fun i _ => norm_nonneg _) fun i _ => ?_
        rw [norm_pow]
        exact pow_le_pow_left₀ (norm_nonneg _) (hC i T hT s hs) _
    _ = (∏ i, C i ^ m i) * T ^ (ψ / 2 * ∑ i, (m i : ℝ) * (L i).len) := by
        rw [Finset.mul_sum, Real.rpow_sum_of_pos hT0, ← Finset.prod_mul_distrib]
        refine Finset.prod_congr rfl fun i _ => ?_
        rw [mul_pow, ← Real.rpow_natCast (T ^ _), ← Real.rpow_mul hT0.le]
        congr 2; ring
    _ ≤ (∏ i, C i ^ m i) * T ^ (ψ / 2) := by
        refine mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hT1 ?_) (hCm m)
        have : 0 < ψ / 2 := by positivity
        nlinarith

namespace WPA

variable {nL : ℕ} (L : Fin nL → Letter)

theorem multiset_map_prod_toMultiset' {M : Type*} [CommMonoid M] (g : Fin nL → M) (m : Fin nL →₀ ℕ) :
    (m.toMultiset.map g).prod = m.prod fun i k => g i ^ k := by
  induction m using Finsupp.induction with
  | zero => simp
  | single_add i k f hi hk ih =>
    have hdisj : Disjoint (Finsupp.single i k).support f.support := by
      rw [Finsupp.support_single_ne_zero _ hk]
      simpa [Finset.disjoint_singleton_left] using hi
    rw [Finsupp.toMultiset_add, Multiset.map_add, Multiset.prod_add, ih,
      Finsupp.prod_add_index_of_disjoint hdisj]
    congr 1
    rw [Finsupp.prod_single_index (by simp)]
    simp [Finsupp.toMultiset_single, Multiset.map_nsmul, Multiset.prod_nsmul]

theorem monoWord_eval' (ψ T : ℝ) (s : ℂ) (m : Fin nL →₀ ℕ) :
    (monoWord L m).eval ψ T s = m.prod fun i k => (L i).eval ψ T s ^ k := by
  unfold Word.eval monoWord
  rw [Multiset.map_map]
  exact multiset_map_prod_toMultiset' (fun i => (L i).eval ψ T s) m

theorem monoWord_len' (m : Fin nL →₀ ℕ) : (monoWord L m).len = monoLen L m := by
  unfold Word.len monoWord monoLen
  rw [Multiset.map_map]
  induction m using Finsupp.induction with
  | zero => simp
  | single_add i k f hi hk ih =>
    rw [Finsupp.toMultiset_add, Multiset.map_add, Multiset.sum_add, ih]
    simp only [Finsupp.toMultiset_single, Multiset.map_nsmul, Multiset.sum_nsmul, Multiset.map_singleton,
      Multiset.sum_singleton, Finsupp.coe_add, Pi.add_apply, Nat.cast_add, add_mul, Finset.sum_add_distrib]
    congr 1
    rw [Finset.sum_eq_single i]
    · simp [nsmul_eq_mul]
    · intro j _ hj; simp [Ne.symm hj]
    · intro h; exact absurd (Finset.mem_univ i) h

theorem lpEval_eq_sum' (ψ T : ℝ) (s : ℂ) (p : MvPolynomial (Fin nL) ℝ) :
    lpEval L ψ T s p = ∑ m ∈ p.support, ((p.coeff m : ℝ) : ℂ) * (monoWord L m).eval ψ T s := by
  conv_lhs => rw [p.as_sum]
  rw [lpEval, map_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [MvPolynomial.aeval_monomial, monoWord_eval']
  rfl

def locCoef (ψ T : ℝ) (p : MvPolynomial (Fin nL) ℝ) (n : ℕ) : ℝ :=
  ∑ m ∈ p.support, p.coeff m * WPB.wordAF ψ T (monoWord L m) n

theorem lpEval_eq_dsum {ψ T : ℝ} (hψ : 0 < ψ) (hT : 1 < T) (p : MvPolynomial (Fin nL) ℝ) (hp : lpLenLE L p 1)
    (s : ℂ) : lpEval L ψ T s p = ∑ n ∈ Finset.Icc 1 ⌊T ^ ψ⌋₊, ((locCoef L ψ T p n : ℝ) : ℂ) * (n : ℂ) ^ (-s) := by
  rw [lpEval_eq_sum']
  simp only [locCoef]
  push_cast
  simp only [Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun m hm => ?_
  rw [WPB.word_eval_eq ψ T hT, Finset.mul_sum]
  have hlen : (monoWord L m).len ≤ 1 := by rw [monoWord_len']; exact hp m hm
  have hsub : Finset.Icc 1 ⌊T ^ (ψ * (monoWord L m).len)⌋₊ ⊆ Finset.Icc 1 ⌊T ^ ψ⌋₊ := by
    have hle : T ^ (ψ * (monoWord L m).len) ≤ T ^ ψ := by
      calc T ^ (ψ * (monoWord L m).len) ≤ T ^ (ψ * 1) := by
            apply Real.rpow_le_rpow_of_exponent_le hT.le
            exact mul_le_mul_of_nonneg_left hlen hψ.le
        _ = T ^ ψ := by rw [mul_one]
    exact Finset.Icc_subset_Icc_right (Nat.floor_mono hle)
  refine (Finset.sum_subset hsub fun n hn hn' => ?_).trans (Finset.sum_congr rfl fun n _ => by ring)
  have h0 : WPB.wordAF ψ T (monoWord L m) n = 0 := by
    by_contra h
    have hs := WPB.wordAF_support ψ T hT _ n h
    exact hn' (Finset.mem_Icc.mpr ⟨hs.1, Nat.le_floor hs.2⟩)
  simp [h0]

theorem locCoef_bound (hL : ∀ i, (L i).Regular) {ψ : ℝ} (hψ : 0 < ψ) (hψ1 : ψ ≤ 1)
    (p : MvPolynomial (Fin nL) ℝ) (hp : lpLenLE L p 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ T : ℝ, 1 < T → ∀ n : ℕ, |locCoef L ψ T p n| ≤ C * ∏ q ∈ n.primeFactors, un T q := by
  have hb : ∀ m ∈ p.support, ∃ C : ℝ, ∀ T : ℝ, 1 < T → ∀ n : ℕ,
      |WPB.wordAF ψ T (monoWord L m) n| ≤ C * ∏ q ∈ n.primeFactors, un T q := fun m hm =>
    WPB.wordAF_bound ψ hψ hψ1 _ (fun x hx => by
      obtain ⟨i, -, rfl⟩ := Multiset.mem_map.mp hx; exact hL i) (by rw [monoWord_len']; exact hp m hm)
  choose! C hC using hb
  refine ⟨∑ m ∈ p.support, |p.coeff m| * max (C m) 0,
    Finset.sum_nonneg fun m _ => by positivity, fun T hT n => ?_⟩
  have hB : 0 ≤ ∏ q ∈ n.primeFactors, un T q := Finset.prod_nonneg fun q _ => WPB.WE.un_nonneg hT q
  unfold locCoef
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun m hm => ?_
  rw [abs_mul, mul_assoc]
  refine mul_le_mul_of_nonneg_left ((hC m hm T hT n).trans ?_) (abs_nonneg _)
  exact mul_le_mul_of_nonneg_right (le_max_left _ _) hB

theorem prod_un_le_one {T : ℝ} (hT : 1 < T) {n : ℕ} (hn : (n : ℝ) ≤ T) :
    ∏ q ∈ n.primeFactors, un T q ≤ 1 := by
  refine Finset.prod_le_one (fun q _ => WPB.WE.un_nonneg hT q) fun q hq => ?_
  have hq0 := Nat.pos_of_mem_primeFactors hq
  have hle : (q : ℝ) ≤ T := (Nat.cast_le.mpr (Nat.le_of_mem_primeFactors hq)).trans hn
  unfold un
  rw [div_le_one (Real.log_pos hT)]
  exact Real.log_le_log (by exact_mod_cast hq0) hle

end WPA

namespace WPA

theorem lpEval_eq_star_poly {nL : ℕ} {L : Fin nL → Letter} {ψ T U : ℝ} (hψ : 0 < ψ) (hT : 1 < T) (hU : 1 < U) (p : MvPolynomial (Fin nL) ℝ)
    (hp : lpLenLE L p 1) {z : ℂ} (hz : z.re = 1 / 2) :
    lpEval L ψ T z p = star (FejerPrimeMoments.polynomial (Finset.Icc 1 ⌊T ^ ψ⌋₊)
      (fun n => locCoef L ψ T p n / Real.sqrt n) U 1 z) := by
  have hLU := Real.log_pos hU
  rw [lpEval_eq_dsum L hψ hT p hp, FejerPrimeMoments.polynomial, star_sum]
  refine Finset.sum_congr rfl fun n hn => ?_
  have hn0 : 0 < n := (Finset.mem_Icc.mp hn).1
  rw [FejerMultiplicity.on_line_power hz hn0, TMA.phase, TMA.lamOf]
  have e : (1 * Real.log U * z.im * (Real.log n / (1 * Real.log U)) : ℝ) = z.im * Real.log n := by
    field_simp
  rw [e]
  simp only [star_mul', Complex.star_def, Complex.conj_ofReal, ← Complex.exp_conj, map_mul, Complex.conj_I]
  push_cast
  ring_nf

theorem poly_conj (S : Finset ℕ) (a : ℕ → ℝ) (U : ℝ) (z : ℂ) :
    FejerPrimeMoments.polynomial S a U 1 (star z) = star (FejerPrimeMoments.polynomial S a U 1 z) := by
  rw [FejerPrimeMoments.polynomial, FejerPrimeMoments.polynomial, star_sum]
  refine Finset.sum_congr rfl fun n _ => ?_
  simp only [TMA.phase, star_mul', Complex.star_def, Complex.conj_ofReal, ← Complex.exp_conj, map_mul,
    Complex.conj_I, Complex.conj_im]
  congr 2
  push_cast
  ring

theorem conj_mem {z : ℂ} (hz : z ∈ Zeta23.zetaZeroConfig.carrier) :
    star z ∈ Zeta23.zetaZeroConfig.carrier ∧ Zeta23.zeroMult (star z) = Zeta23.zeroMult z := by
  have hz' : Zeta23.IsNontrivialZero z := hz
  obtain ⟨h0, h1, h2⟩ := hz'
  have hne : z ≠ 1 := fun h => by rw [h] at h2; simp at h2
  refine ⟨⟨?_, by simpa using h1, by simpa using h2⟩, ?_⟩
  · rw [Complex.star_def, Zeta23.riemannZeta_conj hne, h0, map_zero]
  · unfold Zeta23.zeroMult
    rw [Complex.star_def, Zeta23.analyticOrderAt_zeta_conj hne]

theorem div_sum_le (S : Finset ℕ) (K : ℕ) (a B : ℕ → ℝ) {C : ℝ} (hC : 0 ≤ C) (hB0 : ∀ n, 0 ≤ B n)
    (hS : ∀ n ∈ S, 1 ≤ n) (hB1 : ∀ n ∈ S, B n ≤ 1) (ha : ∀ n ∈ S, |a n| ≤ C * B n / Real.sqrt n) :
    ∑ n ∈ S, ∑ m ∈ S, |a n| * |a m| * FejerPrimeMoments.divisorMass K n m ≤
      2 * C ^ 2 * (∑ m ∈ S, B m / m) *
        ∑ k ∈ Finset.Icc 2 K, ArithmeticFunction.vonMangoldt k / k := by
  classical

  have hone : ∀ k ∈ Finset.Icc 2 K, ∀ n m : ℕ, n ∈ S → m ∈ S → n = m * k →
      |a n| * |a m| * TMA.lamCoeff k ≤ C ^ 2 * (B m / m) * (ArithmeticFunction.vonMangoldt k / k) := by
    intro k hk n m hn hm hnm
    have hk2 : 2 ≤ k := (Finset.mem_Icc.mp hk).1
    have hm1 := hS m hm
    have hkR : (0 : ℝ) < k := by exact_mod_cast (show 0 < k by omega)
    have hmR : (0 : ℝ) < m := by exact_mod_cast hm1
    have han : |a n| ≤ C / (Real.sqrt m * Real.sqrt k) := by
      refine (ha n hn).trans ?_
      rw [hnm, Nat.cast_mul, Real.sqrt_mul hmR.le]
      gcongr
      calc C * B (m * k) ≤ C * 1 := mul_le_mul_of_nonneg_left (hB1 _ (hnm ▸ hn)) hC
        _ = C := mul_one C
    have ham := ha m hm
    have hΛ : 0 ≤ ArithmeticFunction.vonMangoldt k := ArithmeticFunction.vonMangoldt_nonneg
    have hsk : 0 < Real.sqrt k := Real.sqrt_pos.mpr hkR
    have hsm : 0 < Real.sqrt m := Real.sqrt_pos.mpr hmR
    unfold TMA.lamCoeff
    calc |a n| * |a m| * (ArithmeticFunction.vonMangoldt k / Real.sqrt k)
        ≤ (C / (Real.sqrt m * Real.sqrt k)) * (C * B m / Real.sqrt m) *
            (ArithmeticFunction.vonMangoldt k / Real.sqrt k) := by
          gcongr
      _ = C ^ 2 * (B m / (Real.sqrt m * Real.sqrt m)) *
            (ArithmeticFunction.vonMangoldt k / (Real.sqrt k * Real.sqrt k)) := by
          field_simp
      _ = _ := by rw [Real.mul_self_sqrt hmR.le, Real.mul_self_sqrt hkR.le]
  have hterm : ∀ k ∈ Finset.Icc 2 K, ∑ n ∈ S, ∑ m ∈ S, |a n| * |a m| *
      (TMA.lamCoeff k * ((if n = m * k then (1 : ℝ) else 0) + (if m = n * k then 1 else 0))) ≤
        2 * C ^ 2 * (∑ m ∈ S, B m / m) * (ArithmeticFunction.vonMangoldt k / k) := by
    intro k hk
    have h1 : ∑ n ∈ S, ∑ m ∈ S, |a n| * |a m| * (TMA.lamCoeff k * (if n = m * k then (1 : ℝ) else 0)) ≤
        C ^ 2 * (∑ m ∈ S, B m / m) * (ArithmeticFunction.vonMangoldt k / k) := by
      rw [Finset.sum_comm, Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_le_sum fun m hm => ?_
      simp only [mul_ite, mul_one, mul_zero]
      rw [Finset.sum_ite_eq' S (m * k)]
      split_ifs with hmk
      · exact hone k hk _ m hmk hm rfl
      · have : 0 ≤ B m / m := div_nonneg (hB0 m) (Nat.cast_nonneg m)
        have : 0 ≤ ArithmeticFunction.vonMangoldt k / k :=
          div_nonneg ArithmeticFunction.vonMangoldt_nonneg (Nat.cast_nonneg k)
        positivity
    have h2 : ∑ n ∈ S, ∑ m ∈ S, |a n| * |a m| * (TMA.lamCoeff k * (if m = n * k then (1 : ℝ) else 0)) ≤
        C ^ 2 * (∑ m ∈ S, B m / m) * (ArithmeticFunction.vonMangoldt k / k) := by
      rw [Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_le_sum fun n hn => ?_
      simp only [mul_ite, mul_one, mul_zero]
      rw [Finset.sum_ite_eq' S (n * k)]
      split_ifs with hnk
      · rw [mul_comm |a n|]; exact hone k hk _ n hnk hn rfl
      · have : 0 ≤ B n / n := div_nonneg (hB0 n) (Nat.cast_nonneg n)
        have : 0 ≤ ArithmeticFunction.vonMangoldt k / k :=
          div_nonneg ArithmeticFunction.vonMangoldt_nonneg (Nat.cast_nonneg k)
        positivity
    have e : ∀ n m, |a n| * |a m| * (TMA.lamCoeff k * ((if n = m * k then (1 : ℝ) else 0) +
        (if m = n * k then 1 else 0))) = |a n| * |a m| * (TMA.lamCoeff k * (if n = m * k then (1 : ℝ) else 0)) +
        |a n| * |a m| * (TMA.lamCoeff k * (if m = n * k then (1 : ℝ) else 0)) := fun n m => by ring
    simp only [e, Finset.sum_add_distrib]
    linarith
  rw [Finset.mul_sum (Finset.Icc 2 K)]
  unfold FejerPrimeMoments.divisorMass
  simp only [Finset.mul_sum (s := Finset.Icc 2 K)]
  calc ∑ x ∈ S, ∑ y ∈ S, ∑ i ∈ Finset.Icc 2 K, |a x| * |a y| *
        (TMA.lamCoeff i * ((if x = y * i then (1 : ℝ) else 0) + (if y = x * i then 1 else 0)))
      = ∑ i ∈ Finset.Icc 2 K, ∑ x ∈ S, ∑ y ∈ S, |a x| * |a y| *
        (TMA.lamCoeff i * ((if x = y * i then (1 : ℝ) else 0) + (if y = x * i then 1 else 0))) :=
        (Finset.sum_congr rfl fun x _ => Finset.sum_comm).trans Finset.sum_comm
    _ ≤ _ := Finset.sum_le_sum hterm

end WPA

theorem loc_mean_square (hRH : RiemannHypothesis) (w : TMA.HeightWeight) {nL : ℕ} (L : Fin nL → Letter)
    (hL : ∀ i, (L i).Regular) {ψ : ℝ} (hψ : 0 < ψ) (hψ1 : ψ < 1) (p : MvPolynomial (Fin nL) ℝ)
    (hp : lpLenLE L p 1) :
    ∃ C T₀ : ℝ, 0 ≤ C ∧ ∀ T ≥ T₀, ∀ U ≥ T, ∀ S : Finset Zeta23.zetaZeroConfig.carrier,
      (∀ z ∈ S, U ≤ |(z : ℂ).im| ∧ |(z : ℂ).im| ≤ 2 * U) →
        ∑ z ∈ S, (Zeta23.zeroMult (z : ℂ) : ℝ) * ‖lpEval L ψ T (z : ℂ) p‖ ^ 2 ≤ C * U * Real.log U := by
  classical
  obtain ⟨Cc, hCc, hcb⟩ := WPA.locCoef_bound L hL hψ hψ1.le p hp
  obtain ⟨Bf, hBf⟩ := WPB.flat_sum
  obtain ⟨D, hD, hev⟩ := PairMoments.hermitian_two hRH w hψ hψ1
  obtain ⟨U₁, hU₁⟩ := Filter.eventually_atTop.mp hev
  set κ := |w.kap1| / (2 * π) with hκ
  have hκ0 : 0 ≤ κ := by positivity
  set Q := Cc ^ 2 * max Bf 0 with hQ
  have hQ0 : 0 ≤ Q := by positivity
  set C₀ := Q * (19 * κ + 2 * D)
  have hC₀ : 0 ≤ C₀ := by positivity
  refine ⟨2 * C₀, max U₁ 3, by positivity, fun T hT U hU S hS => ?_⟩
  have hT3 : 3 ≤ T := le_trans (le_max_right _ _) hT
  have hT1 : 1 < T := by linarith
  have hT0 : 0 < T := by linarith
  have hU3 : 3 ≤ U := by linarith
  have hU1 : 1 < U := by linarith
  have hU0 : 0 < U := by linarith
  have hUU₁ : U₁ ≤ U := le_trans (le_max_left _ _) (le_trans hT hU)
  have hlogU : 1 ≤ Real.log U := by
    rw [Real.le_log_iff_exp_le hU0]; have := Real.exp_one_lt_d9; linarith
  set N := ⌊T ^ ψ⌋₊
  set SN := Finset.Icc 1 N
  set c : ℕ → ℝ := fun n => WPA.locCoef L ψ T p n
  set a : ℕ → ℝ := fun n => c n / Real.sqrt n
  set Bn : ℕ → ℝ := fun n => ∏ q ∈ n.primeFactors, un T q
  have hBn0 : ∀ n, 0 ≤ Bn n := fun n => Finset.prod_nonneg fun q _ => WPB.WE.un_nonneg hT1 q
  have hNT : (N : ℝ) ≤ T := (Nat.floor_le (by positivity)).trans (by
    calc T ^ ψ ≤ T ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hT1.le hψ1.le
      _ = T := Real.rpow_one T)
  have hSN : ∀ n ∈ SN, 1 ≤ n ∧ (n : ℝ) ≤ T := fun n hn => by
    obtain ⟨h1, h2⟩ := Finset.mem_Icc.mp hn
    exact ⟨h1, (Nat.cast_le.mpr h2).trans hNT⟩
  have hBn1 : ∀ n ∈ SN, Bn n ≤ 1 := fun n hn => WPA.prod_un_le_one hT1 (hSN n hn).2
  have ha : ∀ n ∈ SN, |a n| ≤ Cc * Bn n / Real.sqrt n := fun n hn => by
    simp only [a, abs_div, abs_of_nonneg (Real.sqrt_nonneg _)]
    exact div_le_div_of_nonneg_right (hcb T hT1 n) (Real.sqrt_nonneg _)

  have hsq : ∑ n ∈ SN, a n ^ 2 ≤ Q := by
    have hpt : ∀ n ∈ SN, a n ^ 2 ≤ Cc ^ 2 * (Bn n / n) := fun n hn => by
      have h1 := ha n hn
      have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (hSN n hn).1
      have hs : Real.sqrt n ^ 2 = n := Real.sq_sqrt (by linarith)
      have hB := hBn1 n hn
      have hB0 := hBn0 n
      calc a n ^ 2 = |a n| ^ 2 := (sq_abs _).symm
        _ ≤ (Cc * Bn n / Real.sqrt n) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) h1 2
        _ = Cc ^ 2 * (Bn n ^ 2 / n) := by rw [div_pow, hs]; ring
        _ ≤ Cc ^ 2 * (Bn n / n) := by
            gcongr
            nlinarith
    refine (Finset.sum_le_sum hpt).trans ?_
    rw [← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left ((hBf T (by linarith) N hNT).trans (le_max_left _ _)) (by positivity)

  set K := TMA.Nmax U 1
  have hK1 : 1 ≤ K := by
    simp only [K, TMA.Nmax, Real.rpow_one]
    exact Nat.le_floor (by push_cast; linarith)
  have hKU : (K : ℝ) ≤ 2 * U := by
    simp only [K, TMA.Nmax, Real.rpow_one]; exact Nat.floor_le (by linarith)
  have hmert : ∑ k ∈ Finset.Icc 2 K, ArithmeticFunction.vonMangoldt k / k ≤ Real.log U + 7 := by
    have h1 : ∑ k ∈ Finset.Icc 2 K, ArithmeticFunction.vonMangoldt k / k ≤
        ∑ k ∈ Finset.Ioc 0 K, ArithmeticFunction.vonMangoldt k / k :=
      Finset.sum_le_sum_of_subset_of_nonneg (fun k hk => by
        rw [Finset.mem_Icc] at hk; rw [Finset.mem_Ioc]; omega)
        fun k _ _ => div_nonneg ArithmeticFunction.vonMangoldt_nonneg (Nat.cast_nonneg k)
    have h2 := Zeta23.Cheb.mertensFirst (x := (K : ℝ)) (by exact_mod_cast hK1)
    rw [Nat.floor_natCast] at h2
    have h3 : Real.log K ≤ Real.log 2 + Real.log U := by
      rw [← Real.log_mul (by norm_num) hU0.ne']
      exact Real.log_le_log (by exact_mod_cast hK1) hKU
    have h4 : Real.log 2 ≤ 1 := by
      have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2); linarith
    have h5 : Real.log 4 ≤ 2 := by
      rw [show (4 : ℝ) = 2 * 2 by norm_num, Real.log_mul (by norm_num) (by norm_num)]; linarith
    linarith [(abs_le.mp h2).2]
  have hdiv : ∑ n ∈ SN, ∑ m ∈ SN, |a n| * |a m| * FejerPrimeMoments.divisorMass K n m ≤
      2 * Q * (Real.log U + 7) := by
    have h := WPA.div_sum_le SN K a Bn hCc hBn0 (fun n hn => (hSN n hn).1) hBn1 ha
    have hfl : ∑ m ∈ SN, Bn m / m ≤ max Bf 0 := (hBf T (by linarith) N hNT).trans (le_max_left _ _)
    have hm0 : 0 ≤ ∑ k ∈ Finset.Icc 2 K, ArithmeticFunction.vonMangoldt k / k :=
      Finset.sum_nonneg fun k _ => div_nonneg ArithmeticFunction.vonMangoldt_nonneg (Nat.cast_nonneg k)
    refine h.trans ?_
    calc 2 * Cc ^ 2 * (∑ m ∈ SN, Bn m / m) * ∑ k ∈ Finset.Icc 2 K, ArithmeticFunction.vonMangoldt k / k
        ≤ 2 * Cc ^ 2 * max Bf 0 * (Real.log U + 7) := by gcongr
      _ = 2 * Q * (Real.log U + 7) := by simp only [hQ]; ring

  have hpos : ∀ S' : Finset Zeta23.zetaZeroConfig.carrier, (∀ z ∈ S', U ≤ (z : ℂ).im ∧ (z : ℂ).im ≤ 2 * U) →
      ∑ z ∈ S', (Zeta23.zeroMult (z : ℂ) : ℝ) * ‖lpEval L ψ T (z : ℂ) p‖ ^ 2 ≤ C₀ * U * Real.log U := by
    intro S' hS'
    have hKr : SN ⊆ BHB.Krange ψ U :=
      Finset.Icc_subset_Icc_right (Nat.floor_mono (Real.rpow_le_rpow hT0.le hU hψ.le))
    obtain ⟨v, hv, hvb⟩ := hU₁ U hUU₁ SN SN hKr hKr a a
    have hx : ∀ z : Zeta23.zetaZeroConfig.carrier,
        ‖lpEval L ψ T (z : ℂ) p‖ = ‖FejerPrimeMoments.polynomial SN a U 1 z‖ := fun z => by
      rw [WPA.lpEval_eq_star_poly hψ hT1 hU1 p hp (Zeta23.RH_implies_on_line hRH z.2), norm_star]
    have hPP : ∀ z : ℂ, (FejerPrimeMoments.polynomial SN a U 1 z *
        (starRingEnd ℂ) (FejerPrimeMoments.polynomial SN a U 1 z)).re =
          ‖FejerPrimeMoments.polynomial SN a U 1 z‖ ^ 2 := fun z => by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re]
    have hcw0 : ∀ z : Zeta23.zetaZeroConfig.carrier, 0 ≤ TMA.cw w.h U z := fun z =>
      mul_nonneg (Nat.cast_nonneg _) (w.h_nonneg _)
    have h1 : ∑ z ∈ S', (Zeta23.zeroMult (z : ℂ) : ℝ) * ‖lpEval L ψ T (z : ℂ) p‖ ^ 2 ≤
        ∑ z ∈ S', TMA.cw w.h U z * (FejerPrimeMoments.polynomial SN a U 1 z *
          (starRingEnd ℂ) (FejerPrimeMoments.polynomial SN a U 1 z)).re := by
      refine Finset.sum_le_sum fun z hz => ?_
      rw [hx, hPP]
      have hh : 1 ≤ w.h ((z : ℂ).im / U) := w.h_ge_one _
        (by rw [le_div_iff₀ hU0]; linarith [(hS' z hz).1]) (by rw [div_le_iff₀ hU0]; linarith [(hS' z hz).2])
      unfold TMA.cw
      have hm : (0 : ℝ) ≤ Zeta23.zeroMult (z : ℂ) := Nat.cast_nonneg _
      have := sq_nonneg ‖FejerPrimeMoments.polynomial SN a U 1 z‖
      nlinarith [mul_le_mul_of_nonneg_left hh hm]
    have h2 : ∑ z ∈ S', TMA.cw w.h U z * (FejerPrimeMoments.polynomial SN a U 1 z *
        (starRingEnd ℂ) (FejerPrimeMoments.polynomial SN a U 1 z)).re ≤ v :=
      sum_le_hasSum S' (fun z _ => by rw [hPP]; exact mul_nonneg (hcw0 z) (sq_nonneg _)) hv

    have hlog2π : |Real.log (U / (2 * π))| ≤ Real.log U + 2 := by
      have h2π : 0 < 2 * π := by positivity
      rw [Real.log_div hU0.ne' h2π.ne']
      have a1 : 0 ≤ Real.log (2 * π) := Real.log_nonneg (by linarith [Real.pi_gt_three])
      have a2 : Real.log (2 * π) ≤ 2 := by
        rw [Real.log_le_iff_le_exp h2π]
        have he : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
        have := Real.exp_one_gt_d9
        rw [he]; nlinarith [Real.pi_lt_d2]
      rw [abs_le]; constructor <;> linarith
    have hk : ∀ n m, |PairMoments.kzero w U n m| ≤
        (if n = m then U * κ * |Real.log (U / (2 * π))| else 0) +
          U * κ * FejerPrimeMoments.divisorMass K n m := by
      intro n m
      unfold PairMoments.kzero
      refine (abs_sub _ _).trans (add_le_add ?_ (le_of_eq ?_))
      · split_ifs
        · rw [abs_mul, abs_mul, abs_div, abs_of_pos hU0, abs_of_pos (by positivity : (0 : ℝ) < 2 * π)]
        · simp
      · rw [abs_mul, abs_mul, abs_div, abs_of_pos hU0, abs_of_pos (by positivity : (0 : ℝ) < 2 * π),
          abs_of_nonneg (FejerPrimeMoments.divisorMass_nonneg _ _ _)]
    have hX : ∑ n ∈ SN, ∑ m ∈ SN, a n * a m * PairMoments.kzero w U n m ≤
        U * κ * |Real.log (U / (2 * π))| * ∑ n ∈ SN, a n ^ 2 +
          U * κ * ∑ n ∈ SN, ∑ m ∈ SN, |a n| * |a m| * FejerPrimeMoments.divisorMass K n m := by
      calc ∑ n ∈ SN, ∑ m ∈ SN, a n * a m * PairMoments.kzero w U n m
          ≤ ∑ n ∈ SN, ∑ m ∈ SN, |a n| * |a m| * ((if n = m then U * κ * |Real.log (U / (2 * π))| else 0) +
              U * κ * FejerPrimeMoments.divisorMass K n m) := by
            refine Finset.sum_le_sum fun n _ => Finset.sum_le_sum fun m _ => ?_
            refine (le_abs_self _).trans ?_
            rw [abs_mul, abs_mul]
            exact mul_le_mul_of_nonneg_left (hk n m) (by positivity)
        _ = U * κ * |Real.log (U / (2 * π))| * ∑ n ∈ SN, a n ^ 2 +
              U * κ * ∑ n ∈ SN, ∑ m ∈ SN, |a n| * |a m| * FejerPrimeMoments.divisorMass K n m := by
            simp only [mul_add, Finset.sum_add_distrib, mul_ite, mul_zero]
            congr 1
            · rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun n hn => ?_
              rw [Finset.sum_ite_eq SN n (fun m => |a n| * |a m| * (U * κ * |Real.log (U / (2 * π))|)),
                if_pos hn, ← sq_abs (a n)]
              ring
            · rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun n _ => ?_
              rw [Finset.mul_sum]
              exact Finset.sum_congr rfl fun m _ => by ring
    have hv' : v ≤ C₀ * U * Real.log U := by
      have hvb' := (abs_le.mp hvb).2
      have hsum2 : ∑ n ∈ SN, a n ^ 2 + ∑ m ∈ SN, a m ^ 2 ≤ 2 * Q := by linarith
      have e1 : U * κ * |Real.log (U / (2 * π))| * ∑ n ∈ SN, a n ^ 2 ≤ U * κ * (3 * Real.log U) * Q := by
        have : |Real.log (U / (2 * π))| ≤ 3 * Real.log U := by linarith
        have hs0 : 0 ≤ ∑ n ∈ SN, a n ^ 2 := Finset.sum_nonneg fun n _ => sq_nonneg _
        gcongr
      have e2 : U * κ * ∑ n ∈ SN, ∑ m ∈ SN, |a n| * |a m| * FejerPrimeMoments.divisorMass K n m ≤
          U * κ * (16 * Q * Real.log U) := by
        refine mul_le_mul_of_nonneg_left (hdiv.trans ?_) (by positivity)
        nlinarith
      have e3 : D * U * (∑ n ∈ SN, a n ^ 2 + ∑ m ∈ SN, a m ^ 2) ≤ 2 * D * Q * U * Real.log U := by
        have := mul_le_mul_of_nonneg_left hsum2 (by positivity : 0 ≤ D * U)
        have : D * U * (2 * Q) ≤ D * U * (2 * Q) * Real.log U := le_mul_of_one_le_right (by positivity) hlogU
        nlinarith
      have e4 : C₀ * U * Real.log U =
          U * κ * (3 * Real.log U) * Q + U * κ * (16 * Q * Real.log U) + 2 * D * Q * U * Real.log U := by
        simp only [C₀]
        ring
      linarith
    linarith

  rw [← Finset.sum_filter_add_sum_filter_not S (fun z : Zeta23.zetaZeroConfig.carrier => 0 < (z : ℂ).im)]
  have hP : ∑ z ∈ S.filter (fun z : Zeta23.zetaZeroConfig.carrier => 0 < (z : ℂ).im),
      (Zeta23.zeroMult (z : ℂ) : ℝ) * ‖lpEval L ψ T (z : ℂ) p‖ ^ 2 ≤ C₀ * U * Real.log U :=
    hpos _ fun z hz => by
      obtain ⟨hzS, hz0⟩ := Finset.mem_filter.mp hz
      have h := hS z hzS
      rw [abs_of_pos hz0] at h
      exact h
  set cc : Zeta23.zetaZeroConfig.carrier → Zeta23.zetaZeroConfig.carrier :=
    fun z => ⟨star (z : ℂ), (WPA.conj_mem z.2).1⟩
  have hcc_inj : Set.InjOn cc (S.filter (fun z : Zeta23.zetaZeroConfig.carrier => ¬ 0 < (z : ℂ).im) : Set _) :=
    fun z _ z' _ h => by
      have : star (z : ℂ) = star (z' : ℂ) := congrArg Subtype.val h
      exact Subtype.ext (star_injective this)
  have hN : ∑ z ∈ S.filter (fun z : Zeta23.zetaZeroConfig.carrier => ¬ 0 < (z : ℂ).im),
      (Zeta23.zeroMult (z : ℂ) : ℝ) * ‖lpEval L ψ T (z : ℂ) p‖ ^ 2 ≤ C₀ * U * Real.log U := by
    have hfun : ∀ z : Zeta23.zetaZeroConfig.carrier,
        (Zeta23.zeroMult (z : ℂ) : ℝ) * ‖lpEval L ψ T (z : ℂ) p‖ ^ 2 =
          (Zeta23.zeroMult ((cc z : ℂ)) : ℝ) * ‖lpEval L ψ T ((cc z : ℂ)) p‖ ^ 2 := fun z => by
      have hre : (z : ℂ).re = 1 / 2 := Zeta23.RH_implies_on_line hRH z.2
      have hre' : (star (z : ℂ)).re = 1 / 2 := by simpa using hre
      simp only [cc]
      rw [(WPA.conj_mem z.2).2, WPA.lpEval_eq_star_poly hψ hT1 hU1 p hp hre',
        WPA.lpEval_eq_star_poly hψ hT1 hU1 p hp hre, WPA.poly_conj, norm_star, norm_star, norm_star]
    rw [Finset.sum_congr rfl fun z _ => hfun z, ← Finset.sum_image (f := fun z : Zeta23.zetaZeroConfig.carrier =>
      (Zeta23.zeroMult (z : ℂ) : ℝ) * ‖lpEval L ψ T (z : ℂ) p‖ ^ 2) hcc_inj]
    refine hpos _ fun z hz => ?_
    obtain ⟨z₀, hz₀, rfl⟩ := Finset.mem_image.mp hz
    obtain ⟨hzS, hz0⟩ := Finset.mem_filter.mp hz₀
    have h := hS z₀ hzS
    have hneg : (z₀ : ℂ).im < 0 := by
      rcases lt_or_eq_of_le (not_lt.mp hz0) with h' | h'
      · exact h'
      · rw [h', abs_zero] at h; linarith [h.1]
    rw [abs_of_neg hneg] at h
    simp only [cc, Complex.star_def, Complex.conj_im]
    exact ⟨h.1, h.2⟩
  linarith
end Distinct67
end
end Src_Distinct67_WPA_Localiser

section Src_Distinct67_WPA_LocSmooth

open MeasureTheory Filter Complex Matrix
open scoped BigOperators Real ComplexOrder

noncomputable section

namespace Distinct67

namespace WPA

variable {ν : ℕ}

theorem norm_cpow_neg_half {n : ℕ} (hn : 0 < n) {s : ℂ} (hs : s.re = 1 / 2) :
    ‖(n : ℂ) ^ (-s)‖ = 1 / Real.sqrt n := by
  rw [Complex.norm_natCast_cpow_of_pos hn, Complex.neg_re, hs, Real.sqrt_eq_rpow,
    Real.rpow_neg (Nat.cast_nonneg _), one_div, one_div]

theorem norm_Jwin_le (W : Fin ν → Window) {ψ T : ℝ} (hψ : 0 < ψ) (hT : 1 < T) (j k : Fin ν) {s : ℂ}
    (hs : s.re = 1 / 2) :
    ‖Jwin W ψ T j k s‖ ≤ 2 * π * ψ⁻¹ * (W j).bvNorm * (W k).bvNorm / Real.log T *
      ((2 * Real.log 4 + 16) * Real.sqrt (T ^ ψ)) := by
  have hL := Real.log_pos hT
  set Φ := 2 * π * ψ⁻¹ * (W j).bvNorm * (W k).bvNorm
  unfold Jwin
  refine (norm_sum_le _ _).trans ?_
  have hpt : ∀ n ∈ Finset.Icc 1 ⌊T ^ ψ⌋₊, ‖((ArithmeticFunction.vonMangoldt n / Real.log T : ℝ) : ℂ) *
      phiW W ψ j k (un T n) * (n : ℂ) ^ (-s)‖ ≤ Φ / Real.log T * (ArithmeticFunction.vonMangoldt n / Real.sqrt n) := by
    intro n hn
    have hn0 : 0 < n := (Finset.mem_Icc.mp hn).1
    rw [norm_mul, norm_mul, norm_cpow_neg_half hn0 hs, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (div_nonneg ArithmeticFunction.vonMangoldt_nonneg hL.le)]
    have := phiW_norm_le W hψ j k (un T n)
    have hΛ := (ArithmeticFunction.vonMangoldt_nonneg (n := n))
    calc ArithmeticFunction.vonMangoldt n / Real.log T * ‖phiW W ψ j k (un T n)‖ * (1 / Real.sqrt n)
        ≤ ArithmeticFunction.vonMangoldt n / Real.log T * Φ * (1 / Real.sqrt n) := by gcongr
      _ = _ := by ring
  refine (Finset.sum_le_sum hpt).trans ?_
  rw [← Finset.mul_sum]
  have hset : Finset.Icc 1 ⌊T ^ ψ⌋₊ = Finset.Ioc 0 ⌊T ^ ψ⌋₊ := by
    ext n; simp only [Finset.mem_Icc, Finset.mem_Ioc]; omega
  rw [hset]
  have hx : 1 ≤ T ^ ψ := Real.one_le_rpow hT.le hψ.le
  have hΦ : 0 ≤ Φ / Real.log T := by
    have := (W j).bvNorm_nonneg; have := (W k).bvNorm_nonneg
    have : 0 < ψ⁻¹ := inv_pos.mpr hψ
    positivity
  exact mul_le_mul_of_nonneg_left (Zeta23.Cheb.sum_vonMangoldt_div_sqrt_le hx) hΦ

theorem abs_locForm_le (W : Fin ν → Window) (ψ T : ℝ) (μ : ℕ) {ι : Type*} [Fintype ι]
    (H : Matrix (Fin ν × ι) (Fin ν × ι) ℝ) (xv : ι → ℂ) (s : ℂ) {Mb : ℝ}
    (hMb : ∀ j k, ‖(Mo W ψ T s - (μ : ℂ) • ccStar W) j k‖ ≤ Mb) :
    |locForm W ψ T μ H xv s| ≤ (∑ p, ∑ q, |H p q|) * Mb * ∑ i, ‖xv i‖ ^ 2 := by
  set X := ∑ i, ‖xv i‖ ^ 2
  have hX : ∀ i, ‖xv i‖ ^ 2 ≤ X := fun i =>
    Finset.single_le_sum (f := fun i => ‖xv i‖ ^ 2) (fun i _ => by positivity) (Finset.mem_univ i)
  unfold locForm
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  rw [Finset.sum_mul, Finset.sum_mul]
  refine Finset.sum_le_sum fun p _ => (Finset.abs_sum_le_sum_abs _ _).trans ?_
  rw [Finset.sum_mul, Finset.sum_mul]
  refine Finset.sum_le_sum fun q _ => ?_
  have hM := hMb p.1 q.1
  have hM0 : 0 ≤ Mb := (norm_nonneg _).trans hM
  have hxx : ‖xv p.2‖ * ‖xv q.2‖ ≤ X := by
    have h1 := hX p.2; have h2 := hX q.2
    nlinarith [sq_nonneg (‖xv p.2‖ - ‖xv q.2‖), norm_nonneg (xv p.2), norm_nonneg (xv q.2)]
  rw [abs_mul]
  calc |H p q| * |((Mo W ψ T s - (μ : ℂ) • ccStar W) p.1 q.1 * xv p.2 * star (xv q.2)).re|
      ≤ |H p q| * (Mb * X) := by
        refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg (H p q))
        refine (Complex.abs_re_le_norm _).trans ?_
        rw [norm_mul, norm_mul, norm_star, mul_assoc]
        exact mul_le_mul hM hxx (by positivity) hM0
    _ = |H p q| * Mb * X := by ring

theorem norm_Mo_sub_le (W : Fin ν → Window) {ψ T : ℝ} (hψ : 0 < ψ) (hT : 1 < T) (μ : ℕ) {s : ℂ}
    (hs : s.re = 1 / 2) (j k : Fin ν) :
    ‖(Mo W ψ T s - (μ : ℂ) • ccStar W) j k‖ ≤
      2 * π * ψ⁻¹ * (W j).bvNorm * (W k).bvNorm * (1 + 2 / Real.log T * ((2 * Real.log 4 + 16) *
        Real.sqrt (T ^ ψ))) + μ * (W j).bvNorm * (W k).bvNorm := by
  have hG : ‖Gmat W ψ j k‖ ≤ 2 * π * ψ⁻¹ * (W j).bvNorm * (W k).bvNorm := phiW_norm_le W hψ j k 0
  have hJ1 := norm_Jwin_le W hψ hT j k hs
  have hJ2 := norm_Jwin_le W hψ hT k j hs
  have hc : ∀ i, ‖cvec W i‖ ≤ (W i).bvNorm := fun i =>
    (norm_integral_le_integral_norm _).trans (W i).l1_le_bvNorm
  simp only [Mo, Matrix.sub_apply, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul, ccStar,
    Matrix.vecMulVec_apply, Pi.star_apply]
  have e1 : ∀ a b c d : ℂ, ‖a - b - c - d‖ ≤ ‖a‖ + ‖b‖ + ‖c‖ + ‖d‖ := fun a b c d => by
    calc ‖a - b - c - d‖ ≤ ‖a - b - c‖ + ‖d‖ := norm_sub_le _ _
      _ ≤ ‖a - b‖ + ‖c‖ + ‖d‖ := by gcongr; exact norm_sub_le _ _
      _ ≤ ‖a‖ + ‖b‖ + ‖c‖ + ‖d‖ := by gcongr; exact norm_sub_le _ _
  refine (e1 _ _ _ _).trans ?_
  rw [norm_star, norm_mul, norm_mul, norm_star, Complex.norm_natCast]
  have h4 : (μ : ℝ) * (‖cvec W j‖ * ‖cvec W k‖) ≤ μ * ((W j).bvNorm * (W k).bvNorm) := by
    have := hc j; have := hc k
    have := norm_nonneg (cvec W j); have := norm_nonneg (cvec W k)
    have := (W j).bvNorm_nonneg
    gcongr
  have e2 : 2 * π * ψ⁻¹ * (W k).bvNorm * (W j).bvNorm = 2 * π * ψ⁻¹ * (W j).bvNorm * (W k).bvNorm := by ring
  rw [e2] at hJ2
  have e3 : 2 * π * ψ⁻¹ * (W j).bvNorm * (W k).bvNorm * (1 + 2 / Real.log T * ((2 * Real.log 4 + 16) *
        Real.sqrt (T ^ ψ))) + μ * (W j).bvNorm * (W k).bvNorm =
      2 * π * ψ⁻¹ * (W j).bvNorm * (W k).bvNorm +
        2 * π * ψ⁻¹ * (W j).bvNorm * (W k).bvNorm / Real.log T * ((2 * Real.log 4 + 16) * Real.sqrt (T ^ ψ)) +
        2 * π * ψ⁻¹ * (W j).bvNorm * (W k).bvNorm / Real.log T * ((2 * Real.log 4 + 16) * Real.sqrt (T ^ ψ)) +
        μ * ((W j).bvNorm * (W k).bvNorm) := by ring
  rw [e3]
  linarith

theorem errProf_nonneg {K ψ T γ : ℝ} (hK : 0 ≤ K) (hψ : 0 < ψ) (hT : 1 < T) (hγ : 2 ≤ |γ|) :
    0 ≤ errProf K ψ T γ := by
  have hL := Real.log_pos hT
  have hγ0 : 0 < |γ| := by linarith
  have h1 : 0 ≤ Real.log (1 + |γ|) := Real.log_nonneg (by linarith)
  have h2 : 0 ≤ Real.log (1 + ψ * Real.log T / (2 * π)) := Real.log_nonneg (by
    have : 0 ≤ ψ * Real.log T / (2 * π) := by positivity
    linarith)
  unfold errProf
  positivity

theorem pointwise_lower (W : Fin ν → Window) {ψ T K : ℝ} (hψ : 0 < ψ) (hT : 1 < T) (hK : 0 ≤ K)
    (μ : ℕ) (χ : ℕ → ℝ) (hχ : ∀ m, 0 ≤ χ m ∧ χ m ≤ 1) (hχμ : ∀ m, m < μ → χ m = 0)
    {ι : Type*} [Fintype ι] (H : Matrix (Fin ν × ι) (Fin ν × ι) ℝ) (hH : H.PosSemidef) (xv : ι → ℂ)
    (ρ : Zeta23.zetaZeroConfig.carrier) (hγ : 2 ≤ |(ρ : ℂ).im|)
    (hE : ∀ j k, ‖Emat W ψ T (lambdaGamma T (ρ : ℂ).im) ρ j k‖ ≤
      (π * (W j).bvNorm) * (π * (W k).bvNorm) * errProf K ψ T (ρ : ℂ).im) :
    -(H.trace * (∑ i, ‖xv i‖ ^ 2) * ((∑ j, ∑ k, ‖Gmat W ψ j k‖) * max (lambdaGamma T (ρ : ℂ).im - 1) 0 +
        (∑ j, ∑ k, (π * (W j).bvNorm) * (π * (W k).bvNorm)) * errProf K ψ T (ρ : ℂ).im)) ≤
      χ (Zeta23.zeroMult ρ) * locForm W ψ T μ H xv ρ := by
  classical
  set cG := ∑ j, ∑ k, ‖Gmat W ψ j k‖
  set A := ∑ j, ∑ k, (π * (W j).bvNorm) * (π * (W k).bvNorm)
  set e := errProf K ψ T (ρ : ℂ).im
  have he : 0 ≤ e := errProf_nonneg hK hψ hT hγ
  have hcG : 0 ≤ cG := by positivity
  have hA : 0 ≤ A := Finset.sum_nonneg fun j _ => Finset.sum_nonneg fun k _ => by
    have := (W j).bvNorm_nonneg; have := (W k).bvNorm_nonneg; positivity
  set δ := cG * max (lambdaGamma T (ρ : ℂ).im - 1) 0 + A * e
  have hδ : 0 ≤ δ := by positivity
  have htr : 0 ≤ H.trace := hH.trace_nonneg
  have hX : 0 ≤ ∑ i, ‖xv i‖ ^ 2 := by positivity
  have hRHS : -(H.trace * (∑ i, ‖xv i‖ ^ 2) * δ) ≤ 0 := by
    have := mul_nonneg (mul_nonneg htr hX) hδ; linarith
  obtain ⟨hχ0, hχ1⟩ := hχ (Zeta23.zeroMult ρ)
  by_cases hμ : μ ≤ Zeta23.zeroMult ρ
  · have hpsd := Mo_psd_of W hψ hT ρ hμ (lambdaGamma T (ρ : ℂ).im) δ (by
      have : ∑ j, ∑ k, ‖Emat W ψ T (lambdaGamma T (ρ : ℂ).im) ρ j k‖ ≤ A * e := by
        rw [Finset.sum_mul]
        exact Finset.sum_le_sum fun j _ => by
          rw [Finset.sum_mul]; exact Finset.sum_le_sum fun k _ => hE j k
      have : max (lambdaGamma T (ρ : ℂ).im - 1) 0 * cG = cG * max (lambdaGamma T (ρ : ℂ).im - 1) 0 := mul_comm _ _
      linarith)
    have hlf := loc_trace_bound_gen (Mo W ψ T ρ - (μ : ℂ) • ccStar W) hδ hpsd H hH xv
    change -(δ * H.trace * ∑ i, ‖xv i‖ ^ 2) ≤ locForm W ψ T μ H xv ρ at hlf
    have hlf' : -(H.trace * (∑ i, ‖xv i‖ ^ 2) * δ) ≤ locForm W ψ T μ H xv ρ := by linarith
    rcases le_total 0 (locForm W ψ T μ H xv ρ) with h | h
    · exact hRHS.trans (mul_nonneg hχ0 h)
    · calc -(H.trace * (∑ i, ‖xv i‖ ^ 2) * δ) ≤ locForm W ψ T μ H xv ρ := hlf'
        _ ≤ χ (Zeta23.zeroMult ρ) * locForm W ψ T μ H xv ρ := by nlinarith
  · rw [hχμ _ (not_le.mp hμ), zero_mul]
    exact hRHS

theorem errProf_split {K ψ T γ δ : ℝ} (hK : 0 ≤ K) (hψ : 0 < ψ) (hT : 1 < T) (hγ : 2 ≤ |γ|) (hδ : 0 < δ)
    (hδ1 : δ ≤ 1) :
    errProf K ψ T γ ≤ (2 * Real.exp (ψ * Real.log T / 2) * (2 * π / (ψ * Real.log T)) ^ 2 +
        K * (2 * π / (ψ * Real.log T))) / γ ^ 2 +
      K * (2 * π / (ψ * Real.log T)) ^ 2 * (1 + 2 / δ + Real.log (1 + ψ * Real.log T / (2 * π))) *
        |γ| ^ (δ - 1) := by
  have hL := Real.log_pos hT
  set ϱ := 2 * π / (ψ * Real.log T)
  have hϱ : 0 < ϱ := by positivity
  set ℓ := Real.log (1 + ψ * Real.log T / (2 * π))
  have hℓ0 : 0 ≤ ψ * Real.log T / (2 * π) := by positivity
  have hℓ : 0 ≤ ℓ := Real.log_nonneg (by linarith)
  have hγ0 : 0 < |γ| := by linarith
  have hγ2 : γ ^ 2 = |γ| ^ 2 := (sq_abs γ).symm
  unfold errProf
  rw [← sq_abs γ] at *

  have hp : Real.exp (ψ * Real.log T / 2) / max 1 (|γ| / ϱ) ^ 2 ≤ Real.exp (ψ * Real.log T / 2) * ϱ ^ 2 / |γ| ^ 2 := by
    have hm : (|γ| / ϱ) ^ 2 ≤ max 1 (|γ| / ϱ) ^ 2 := pow_le_pow_left₀ (by positivity) (le_max_right _ _) 2
    calc Real.exp (ψ * Real.log T / 2) / max 1 (|γ| / ϱ) ^ 2 ≤ Real.exp (ψ * Real.log T / 2) / (|γ| / ϱ) ^ 2 :=
          div_le_div_of_nonneg_left (Real.exp_pos _).le (by positivity) hm
      _ = _ := by field_simp

  have hpow : |γ| ^ (δ - 1) = |γ| ^ δ / |γ| := by
    rw [Real.rpow_sub hγ0, Real.rpow_one]
  have hγδ : 1 ≤ |γ| ^ δ := Real.one_le_rpow (by linarith) hδ.le
  have hlog : Real.log (1 + |γ|) ≤ 2 / δ * |γ| ^ δ := by
    have h1 := Real.log_le_rpow_div (by linarith : (0 : ℝ) ≤ 1 + |γ|) hδ
    have h2 : (1 + |γ|) ^ δ ≤ (2 * |γ|) ^ δ := Real.rpow_le_rpow (by linarith) (by linarith) hδ.le
    have h3 : (2 * |γ|) ^ δ = 2 ^ δ * |γ| ^ δ := Real.mul_rpow (by norm_num) hγ0.le
    have h4 : (2 : ℝ) ^ δ ≤ 2 := by
      calc (2 : ℝ) ^ δ ≤ 2 ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) hδ1
        _ = 2 := Real.rpow_one 2
    have : (1 + |γ|) ^ δ / δ ≤ 2 * |γ| ^ δ / δ := by
      apply div_le_div_of_nonneg_right _ hδ.le
      rw [h3] at h2; nlinarith [Real.rpow_nonneg hγ0.le δ]
    calc Real.log (1 + |γ|) ≤ 2 * |γ| ^ δ / δ := h1.trans this
      _ = 2 / δ * |γ| ^ δ := by ring
  have hbr : 1 + Real.log (1 + |γ|) + ℓ ≤ (1 + 2 / δ + ℓ) * |γ| ^ δ := by nlinarith
  have hl : ϱ ^ 2 * (1 + Real.log (1 + |γ|) + ℓ) / |γ| ≤ ϱ ^ 2 * (1 + 2 / δ + ℓ) * |γ| ^ (δ - 1) := by
    rw [hpow, mul_div_assoc', div_le_div_iff_of_pos_right hγ0, mul_assoc]
    exact mul_le_mul_of_nonneg_left hbr (by positivity)
  have hK' := mul_le_mul_of_nonneg_left hl hK
  calc 2 * (Real.exp (ψ * Real.log T / 2) / max 1 (|γ| / ϱ) ^ 2) +
        K * (ϱ / |γ| ^ 2 + ϱ ^ 2 * (1 + Real.log (1 + |γ|) + ℓ) / |γ|)
      ≤ 2 * (Real.exp (ψ * Real.log T / 2) * ϱ ^ 2 / |γ| ^ 2) +
        K * (ϱ / |γ| ^ 2) + K * (ϱ ^ 2 * (1 + 2 / δ + ℓ) * |γ| ^ (δ - 1)) := by nlinarith
    _ = _ := by ring

theorem sum_errProf_le (w : TMA.HeightWeight) {B Nc Cw T δ E₁ E₂ : ℝ} (hB0 : 0 ≤ B)
    (hB : ∀ x, |x| ≤ 1 → w.h x ≤ B * x ^ 2) (hT : 2 ≤ T) (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hE₁ : 0 ≤ E₁)
    (hE₂ : 0 ≤ E₂)
    (hcount : ∀ s : Finset Zeta23.zetaZeroConfig.carrier, (∀ z ∈ s, |(z : ℂ).im| ≤ T) →
      ∑ z ∈ s, (Zeta23.zeroMult (z : ℂ) : ℝ) ≤ Nc)
    (hcw : ∀ s : Finset Zeta23.zetaZeroConfig.carrier, ∑ z ∈ s, TMA.cw w.h T z ≤ Cw)
    (s : Finset Zeta23.zetaZeroConfig.carrier) (hs : ∀ z ∈ s, 2 ≤ |(z : ℂ).im|) :
    ∑ z ∈ s, TMA.cw w.h T z * (E₁ / ((z : ℂ).im) ^ 2 + E₂ * |(z : ℂ).im| ^ (δ - 1)) ≤
      (E₁ / T ^ 2 + E₂ * T ^ (δ - 1)) * (B * Nc + Cw) := by
  classical
  have hT0 : 0 < T := by linarith
  set g : ℝ := E₁ / T ^ 2 + E₂ * T ^ (δ - 1)
  have hg : 0 ≤ g := by positivity
  rw [← Finset.sum_filter_add_sum_filter_not s (fun z : Zeta23.zetaZeroConfig.carrier => |(z : ℂ).im| ≤ T)]
  have hcw0 : ∀ z : Zeta23.zetaZeroConfig.carrier, 0 ≤ TMA.cw w.h T z := fun z =>
    mul_nonneg (Nat.cast_nonneg _) (w.h_nonneg _)

  have hlow : ∑ z ∈ s.filter (fun z : Zeta23.zetaZeroConfig.carrier => |(z : ℂ).im| ≤ T),
      TMA.cw w.h T z * (E₁ / ((z : ℂ).im) ^ 2 + E₂ * |(z : ℂ).im| ^ (δ - 1)) ≤ g * B * Nc := by
    have hpt : ∀ z ∈ s.filter (fun z : Zeta23.zetaZeroConfig.carrier => |(z : ℂ).im| ≤ T),
        TMA.cw w.h T z * (E₁ / ((z : ℂ).im) ^ 2 + E₂ * |(z : ℂ).im| ^ (δ - 1)) ≤
          g * B * (Zeta23.zeroMult (z : ℂ) : ℝ) := by
      intro z hz
      simp only [Finset.mem_filter] at hz
      obtain ⟨hzs, hzT⟩ := hz
      have hγ := hs z hzs
      have hγ0 : 0 < |(z : ℂ).im| := by linarith
      have hx : |(z : ℂ).im / T| ≤ 1 := by rw [abs_div, abs_of_pos hT0, div_le_one hT0]; exact hzT
      have hcwz : TMA.cw w.h T z ≤ (Zeta23.zeroMult (z : ℂ) : ℝ) * (B * ((z : ℂ).im / T) ^ 2) :=
        mul_le_mul_of_nonneg_left (hB _ hx) (Nat.cast_nonneg _)
      have hsq : ((z : ℂ).im) ^ 2 = |(z : ℂ).im| ^ 2 := (sq_abs _).symm
      have hm := (Nat.cast_nonneg (Zeta23.zeroMult (z : ℂ)) : (0 : ℝ) ≤ _)
      have hr : |(z : ℂ).im| ^ 2 * |(z : ℂ).im| ^ (δ - 1) ≤ T ^ 2 * T ^ (δ - 1) := by
        rw [← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_add hγ0, ← Real.rpow_add hT0]
        exact Real.rpow_le_rpow (abs_nonneg _) hzT (by push_cast; linarith)
      calc TMA.cw w.h T z * (E₁ / ((z : ℂ).im) ^ 2 + E₂ * |(z : ℂ).im| ^ (δ - 1))
          ≤ (Zeta23.zeroMult (z : ℂ) : ℝ) * (B * ((z : ℂ).im / T) ^ 2) *
              (E₁ / ((z : ℂ).im) ^ 2 + E₂ * |(z : ℂ).im| ^ (δ - 1)) :=
            mul_le_mul_of_nonneg_right hcwz (by positivity)
        _ = (Zeta23.zeroMult (z : ℂ) : ℝ) * B * (E₁ / T ^ 2 +
              E₂ * (|(z : ℂ).im| ^ 2 * |(z : ℂ).im| ^ (δ - 1)) / T ^ 2) := by
            rw [div_pow, hsq]; field_simp
        _ ≤ (Zeta23.zeroMult (z : ℂ) : ℝ) * B * (E₁ / T ^ 2 + E₂ * (T ^ 2 * T ^ (δ - 1)) / T ^ 2) := by
            gcongr
        _ = g * B * (Zeta23.zeroMult (z : ℂ) : ℝ) := by simp only [g]; field_simp
    refine (Finset.sum_le_sum hpt).trans ?_
    rw [← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (hcount _ fun z hz => (Finset.mem_filter.mp hz).2) (by positivity)

  have hhigh : ∑ z ∈ s.filter (fun z : Zeta23.zetaZeroConfig.carrier => ¬ |(z : ℂ).im| ≤ T),
      TMA.cw w.h T z * (E₁ / ((z : ℂ).im) ^ 2 + E₂ * |(z : ℂ).im| ^ (δ - 1)) ≤ g * Cw := by
    have hpt : ∀ z ∈ s.filter (fun z : Zeta23.zetaZeroConfig.carrier => ¬ |(z : ℂ).im| ≤ T),
        TMA.cw w.h T z * (E₁ / ((z : ℂ).im) ^ 2 + E₂ * |(z : ℂ).im| ^ (δ - 1)) ≤ g * TMA.cw w.h T z := by
      intro z hz
      simp only [Finset.mem_filter, not_le] at hz
      have hTz := hz.2
      have hγ0 : 0 < |(z : ℂ).im| := by linarith
      rw [mul_comm]
      refine mul_le_mul_of_nonneg_right ?_ (hcw0 z)
      have h1 : E₁ / ((z : ℂ).im) ^ 2 ≤ E₁ / T ^ 2 := by
        rw [← sq_abs]
        exact div_le_div_of_nonneg_left hE₁ (by positivity) (pow_le_pow_left₀ hT0.le hTz.le 2)
      have h2 : |(z : ℂ).im| ^ (δ - 1) ≤ T ^ (δ - 1) :=
        Real.rpow_le_rpow_of_nonpos hT0 hTz.le (by linarith)
      have := mul_le_mul_of_nonneg_left h2 hE₂
      simp only [g]; linarith
    refine (Finset.sum_le_sum hpt).trans ?_
    rw [← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (hcw _) hg
  calc _ ≤ g * B * Nc + g * Cw := add_le_add hlow hhigh
    _ = g * (B * Nc + Cw) := by ring

theorem eventually_small {a : ℝ} (ha : a < 1) (C : ℝ) (b : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ T : ℝ in atTop, C * T ^ a * Real.log T ^ b ≤ ε * T := by
  have ho := (isLittleO_log_rpow_rpow_atTop (b : ℝ) (by linarith : 0 < 1 - a)).def
    (by positivity : 0 < ε / (|C| + 1))
  filter_upwards [ho, eventually_ge_atTop (1 : ℝ)] with T hT hT1
  have hT0 : 0 < T := by linarith
  have hlog : 0 ≤ Real.log T := Real.log_nonneg hT1
  rw [Real.norm_eq_abs, Real.norm_eq_abs, Real.rpow_natCast, abs_of_nonneg (pow_nonneg hlog b),
    abs_of_nonneg (Real.rpow_nonneg hT0.le _)] at hT
  have hTa : 0 < T ^ a := Real.rpow_pos_of_pos hT0 a
  have hprod : T ^ a * T ^ (1 - a) = T := by rw [← Real.rpow_add hT0]; simp
  calc C * T ^ a * Real.log T ^ b ≤ |C| * T ^ a * Real.log T ^ b := by
        gcongr; exact le_abs_self C
    _ ≤ |C| * T ^ a * (ε / (|C| + 1) * T ^ (1 - a)) := by gcongr
    _ = |C| / (|C| + 1) * ε * (T ^ a * T ^ (1 - a)) := by ring
    _ ≤ 1 * ε * T := by
        rw [hprod]
        gcongr
        rw [div_le_one (by positivity)]; linarith
    _ = ε * T := by ring

theorem crude_T {ψ T : ℝ} (hψ : 0 < ψ) (hψ1 : ψ ≤ 1) (hT : 5 ≤ T) :
    1 ≤ Real.log T ∧ 2 * π / (ψ * Real.log T) ≤ 2 * π / ψ ∧ Real.exp (ψ * Real.log T / 2) ≤ T ^ (1 / 2 : ℝ) ∧
      Real.log (1 + ψ * Real.log T / (2 * π)) ≤ Real.log T ∧ (2 * T + 5) * Real.log (T + 5) ≤ 6 * T * Real.log T := by
  have hT0 : 0 < T := by linarith
  have hL1 : 1 ≤ Real.log T := by
    rw [Real.le_log_iff_exp_le hT0]; have := Real.exp_one_lt_d9; linarith
  have hL : 0 < Real.log T := by linarith
  refine ⟨hL1, ?_, ?_, ?_, ?_⟩
  · apply div_le_div_of_nonneg_left (by positivity) hψ
    nlinarith
  · rw [Real.rpow_def_of_pos hT0]
    apply Real.exp_le_exp.mpr; nlinarith
  · have h1 := Real.log_le_sub_one_of_pos (by positivity : (0 : ℝ) < 1 + ψ * Real.log T / (2 * π))
    have h2 : ψ * Real.log T / (2 * π) ≤ Real.log T := by
      rw [div_le_iff₀ (by positivity)]; nlinarith [Real.pi_gt_three]
    linarith
  · have h1 : Real.log (T + 5) ≤ 2 * Real.log T := by
      have : Real.log (T + 5) ≤ Real.log (2 * T) := Real.log_le_log (by linarith) (by linarith)
      rw [Real.log_mul (by norm_num) hT0.ne'] at this
      have : Real.log 2 ≤ Real.log T := Real.log_le_log (by norm_num) (by linarith)
      linarith
    have h2 : 2 * T + 5 ≤ 3 * T := by linarith
    have := Real.log_nonneg (by linarith : (1 : ℝ) ≤ T + 5)
    nlinarith

theorem pow_id1 {T ψ : ℝ} (hT0 : 0 < T) : T ^ (1 / 2 : ℝ) / T ^ 2 * T ^ ψ * T = T ^ (ψ - 1 / 2) := by
  have h : T ^ (ψ - 1 / 2) = T ^ ((1 / 2 : ℝ) + ψ + 1 - 2) := by congr 1; ring
  rw [h, Real.rpow_sub hT0, Real.rpow_add hT0, Real.rpow_add hT0, Real.rpow_one, Real.rpow_two]
  ring

theorem pow_id2 {T ψ δ : ℝ} (hT0 : 0 < T) : T ^ (δ - 1) * T ^ ψ * T = T ^ (ψ + δ) := by
  have h : T ^ (ψ + δ) = T ^ ((δ - 1) + ψ + 1) := by congr 1; ring
  rw [h, Real.rpow_add hT0, Real.rpow_add hT0, Real.rpow_one]

theorem E_bounds {ψ T K δ : ℝ} (hψ : 0 < ψ) (hψ1 : ψ ≤ 1) (hT : 5 ≤ T) (hK : 0 ≤ K) (hδ : 0 < δ) :
    2 * Real.exp (ψ * Real.log T / 2) * (2 * π / (ψ * Real.log T)) ^ 2 + K * (2 * π / (ψ * Real.log T)) ≤
        (2 * (2 * π / ψ) ^ 2 + K * (2 * π / ψ)) * T ^ (1 / 2 : ℝ) ∧
      K * (2 * π / (ψ * Real.log T)) ^ 2 * (1 + 2 / δ + Real.log (1 + ψ * Real.log T / (2 * π))) ≤
        K * (2 * π / ψ) ^ 2 * (2 + 2 / δ) * Real.log T := by
  obtain ⟨hL1, hϱ, hexp, hℓ, -⟩ := crude_T hψ hψ1 hT
  have hT1 : 1 ≤ T := by linarith
  have hL : 0 < Real.log T := by linarith
  have hϱ0 : 0 < 2 * π / (ψ * Real.log T) := by positivity
  have hϱ2 : (2 * π / (ψ * Real.log T)) ^ 2 ≤ (2 * π / ψ) ^ 2 := pow_le_pow_left₀ hϱ0.le hϱ 2
  have hs : 1 ≤ T ^ (1 / 2 : ℝ) := Real.one_le_rpow hT1 (by norm_num)
  have hℓ0 : 0 ≤ Real.log (1 + ψ * Real.log T / (2 * π)) := Real.log_nonneg (by
    have : 0 ≤ ψ * Real.log T / (2 * π) := by positivity
    linarith)
  constructor
  · have a1 : 2 * Real.exp (ψ * Real.log T / 2) * (2 * π / (ψ * Real.log T)) ^ 2 ≤
        2 * T ^ (1 / 2 : ℝ) * (2 * π / ψ) ^ 2 :=
      mul_le_mul (by linarith) hϱ2 (by positivity) (by positivity)
    have a2 : K * (2 * π / (ψ * Real.log T)) ≤ K * (2 * π / ψ) * T ^ (1 / 2 : ℝ) := by
      calc K * (2 * π / (ψ * Real.log T)) ≤ K * (2 * π / ψ) := mul_le_mul_of_nonneg_left hϱ hK
        _ ≤ K * (2 * π / ψ) * T ^ (1 / 2 : ℝ) := le_mul_of_one_le_right (by positivity) hs
    have : (2 * (2 * π / ψ) ^ 2 + K * (2 * π / ψ)) * T ^ (1 / 2 : ℝ) =
        2 * T ^ (1 / 2 : ℝ) * (2 * π / ψ) ^ 2 + K * (2 * π / ψ) * T ^ (1 / 2 : ℝ) := by ring
    linarith
  · have hbr : 1 + 2 / δ + Real.log (1 + ψ * Real.log T / (2 * π)) ≤ (2 + 2 / δ) * Real.log T := by
      have : 0 ≤ 2 / δ := by positivity
      nlinarith
    calc K * (2 * π / (ψ * Real.log T)) ^ 2 * (1 + 2 / δ + Real.log (1 + ψ * Real.log T / (2 * π)))
        ≤ K * (2 * π / ψ) ^ 2 * ((2 + 2 / δ) * Real.log T) := by gcongr
      _ = _ := by ring

theorem err_alg {T ψ δ Cx E₁ E₂ N c₁ c₂ c₃ Lg : ℝ} (hT0 : 0 < T) (hCx : 0 ≤ Cx) (hE₁ : 0 ≤ E₁)
    (hE₂ : 0 ≤ E₂) (hN : 0 ≤ N) (hc₁ : 0 ≤ c₁) (hc₂ : 0 ≤ c₂) (hLg : 0 ≤ Lg)
    (hE₁' : E₁ ≤ c₁ * T ^ (1 / 2 : ℝ)) (hE₂' : E₂ ≤ c₂ * Lg) (hN' : N ≤ c₃ * T * Lg) :
    Cx * T ^ ψ * ((E₁ / T ^ 2 + E₂ * T ^ (δ - 1)) * N) ≤
      Cx * (c₁ * c₃ * T ^ (ψ - 1 / 2) * Lg + c₂ * c₃ * T ^ (ψ + δ) * Lg ^ 2) := by
  have hTψ : 0 ≤ T ^ ψ := Real.rpow_nonneg hT0.le ψ
  have hTd : 0 ≤ T ^ (δ - 1) := Real.rpow_nonneg hT0.le _
  have h1 : E₁ / T ^ 2 + E₂ * T ^ (δ - 1) ≤ c₁ * T ^ (1 / 2 : ℝ) / T ^ 2 + c₂ * Lg * T ^ (δ - 1) :=
    add_le_add (div_le_div_of_nonneg_right hE₁' (by positivity)) (mul_le_mul_of_nonneg_right hE₂' hTd)
  have h0 : 0 ≤ E₁ / T ^ 2 + E₂ * T ^ (δ - 1) := by positivity
  calc Cx * T ^ ψ * ((E₁ / T ^ 2 + E₂ * T ^ (δ - 1)) * N)
      ≤ Cx * T ^ ψ * ((c₁ * T ^ (1 / 2 : ℝ) / T ^ 2 + c₂ * Lg * T ^ (δ - 1)) * (c₃ * T * Lg)) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        exact mul_le_mul h1 hN' hN (le_trans h0 h1)
    _ = Cx * (c₁ * c₃ * (T ^ (1 / 2 : ℝ) / T ^ 2 * T ^ ψ * T) * Lg +
          c₂ * c₃ * (T ^ (δ - 1) * T ^ ψ * T) * Lg ^ 2) := by ring
    _ = _ := by rw [pow_id1 hT0, pow_id2 hT0]

theorem final_arith {ε T Lg c₀ G1 c₄ : ℝ} (hε : 0 < ε) (hT0 : 0 < T) (hL1 : 1 ≤ Lg)
    (h0 : c₀ ≤ ε / (12 * π) * T) (hG1 : G1 ≤ 2 * (ε / (12 * π) * T * Lg))
    (hc4 : c₄ ≤ ε / (12 * π) * Lg) :
    -(ε * (T * Lg / (2 * π))) ≤ -(c₀ + G1 + c₄ * T) := by
  set ε' := ε / (12 * π)
  have hε' : 0 < ε' := by positivity
  have a0 : c₀ ≤ ε' * T * Lg := le_trans h0 (le_mul_of_one_le_right (by positivity) hL1)
  have a4 : c₄ * T ≤ ε' * T * Lg := by
    have := mul_le_mul_of_nonneg_right hc4 hT0.le; linarith
  have hfin : ε' * T * Lg * 4 ≤ ε * (T * Lg / (2 * π)) := by
    have hTL : 0 ≤ T * Lg := by positivity
    have e : ε' * T * Lg * 4 = ε * (T * Lg) / (3 * π) := by simp only [ε']; field_simp; ring
    rw [e, show ε * (T * Lg / (2 * π)) = ε * (T * Lg) / (2 * π) by ring]
    apply div_le_div_of_nonneg_left (by positivity) (by positivity)
    nlinarith [Real.pi_pos]
  linarith

set_option maxHeartbeats 2000000 in

theorem loc_smooth_aux (hRH : RiemannHypothesis) (w : TMA.HeightWeight) (W : Fin ν → Window)
    {ψ : ℝ} (hψ : 0 < ψ) (hψ1 : ψ < 1) {nL : ℕ} (L : Fin nL → Letter) (hL : ∀ i, (L i).Regular)
    (ι : Type) [Fintype ι] (x : ι → Loc nL) (hx : ∀ i, lpLenLE L (x i).p 1)
    (H : Matrix (Fin ν × ι) (Fin ν × ι) ℝ) (hH : H.PosSemidef)
    (μ : ℕ) (χ : ℕ → ℝ) (hχ : ∀ m, 0 ≤ χ m ∧ χ m ≤ 1) (hχμ : ∀ m, m < μ → χ m = 0) :
    MomentNonneg w (fun T z =>
      χ (Zeta23.zeroMult z) * locForm W ψ T μ H (fun i => (x i).eval L ψ T z) z) := by
  classical
  intro ε hε

  obtain ⟨K, hK, hErr⟩ := Mfull_err hRH
  obtain ⟨A₀, hA₀, hcnt⟩ := count_le
  obtain ⟨Cw, hCw, hcwev⟩ := sum_cw_le hRH w
  obtain ⟨B, hB0, hB⟩ := h_small' w
  obtain ⟨Ch, hCh, hhl⟩ := h_large w
  obtain ⟨Kd, hKd, hdy⟩ := dyadic_tail w hCh hhl

  choose Cs Ts hCs hTs using fun i => loc_sup L hL hψ hψ1 (x i).p (hx i)
  choose Cm Tm hCm hTm using fun i => loc_mean_square hRH w L hL hψ hψ1 (x i).p (hx i)
  set Cx := ∑ i, Cs i ^ 2
  set CX := ∑ i, Cm i
  have hCx : 0 ≤ Cx := by positivity
  have hCX : 0 ≤ CX := Finset.sum_nonneg fun i _ => hCm i
  have hevnorm : ∀ i T (z : ℂ), ‖(x i).eval L ψ T z‖ = ‖lpEval L ψ T z (x i).p‖ := by
    intro i T z; unfold Loc.eval; split_ifs <;> simp [norm_star]

  set cG := ∑ j, ∑ k, ‖Gmat W ψ j k‖
  set A := ∑ j, ∑ k, (π * (W j).bvNorm) * (π * (W k).bvNorm)
  set Hs := ∑ p, ∑ q, |H p q|
  set trH := H.trace
  have hBV : ∀ j, 0 ≤ (W j).bvNorm := fun j => (W j).bvNorm_nonneg
  have hcG : 0 ≤ cG := by positivity
  have hA : 0 ≤ A := Finset.sum_nonneg fun j _ => Finset.sum_nonneg fun k _ => by
    have := hBV j; have := hBV k; positivity
  have hHs : 0 ≤ Hs := by positivity
  have htr : 0 ≤ trH := hH.trace_nonneg
  set Mc := ∑ j, ∑ k, (2 * π * ψ⁻¹ * (W j).bvNorm * (W k).bvNorm * (1 + 2 * (2 * Real.log 4 + 16)) +
    μ * (W j).bvNorm * (W k).bvNorm)
  have hψi : 0 < ψ⁻¹ := inv_pos.mpr hψ
  have hl4 : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
  have hMc : 0 ≤ Mc := Finset.sum_nonneg fun j _ => Finset.sum_nonneg fun k _ => by
    have := hBV j; have := hBV k; positivity
  set δ := (1 - ψ) / 2 with hδdef
  have hδ : 0 < δ := by rw [hδdef]; linarith
  have hδ1 : δ ≤ 1 := by rw [hδdef]; linarith
  set T₀ := ∑ i, |Ts i| + ∑ i, |Tm i| + 5
  have hTs₀ : ∀ i, Ts i ≤ T₀ := fun i => by
    have h1 := Finset.single_le_sum (f := fun i => |Ts i|) (fun i _ => abs_nonneg _) (Finset.mem_univ i)
    have h2 : 0 ≤ ∑ i, |Tm i| := by positivity
    linarith [le_abs_self (Ts i)]
  have hTm₀ : ∀ i, Tm i ≤ T₀ := fun i => by
    have h1 := Finset.single_le_sum (f := fun i => |Tm i|) (fun i _ => abs_nonneg _) (Finset.mem_univ i)
    have h2 : 0 ≤ ∑ i, |Ts i| := by positivity
    linarith [le_abs_self (Tm i)]
  have hT₀5 : 5 ≤ T₀ := by
    have : 0 ≤ ∑ i, |Ts i| + ∑ i, |Tm i| := by positivity
    simp only [T₀]; linarith

  set N₂ := (2 * 2 + 5) * A₀ * Real.log (2 + 5)
  set c₀ := N₂ * (4 * B) * (Hs * Mc * Cx)
  set c₁ := 2 * (2 * π / ψ) ^ 2 + K * (2 * π / ψ)
  set c₂ := K * (2 * π / ψ) ^ 2 * (2 + 2 / δ)
  set c₃ := B * (6 * A₀) + Cw
  set c₄ := trH * cG * Kd * Ch * CX
  have hN₂ : 0 ≤ N₂ := by have := Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 2 + 5); positivity
  have hc₀ : 0 ≤ c₀ := by positivity
  have hc₁ : 0 ≤ c₁ := by positivity
  have hc₂ : 0 ≤ c₂ := by positivity
  have hc₃ : 0 ≤ c₃ := by positivity
  have hc₄ : 0 ≤ c₄ := by positivity
  set ε' := ε / (12 * π)
  have hε' : 0 < ε' := by positivity

  have ev0 := eventually_small (a := 0) (by norm_num) c₀ 0 hε'
  have ev1 := eventually_small (a := ψ - 1 / 2) (by linarith) (trH * A * Cx * (c₁ * c₃)) 0 hε'
  have ev2 := eventually_small (a := ψ + δ) (by rw [hδdef]; linarith) (trH * A * Cx * (c₂ * c₃)) 1 hε'
  have ev3 := Real.tendsto_log_atTop.eventually_ge_atTop (c₄ / ε')
  filter_upwards [eventually_ge_atTop T₀, hcwev, ev0, ev1, ev2, ev3] with T hT hcwT h0 h1 h2 h3
  have hT5 : 5 ≤ T := le_trans hT₀5 hT
  have hT0 : 0 < T := by linarith
  have hT1 : 1 < T := by linarith
  obtain ⟨hL1, hϱ, hexp, hℓ, hNc⟩ := crude_T hψ hψ1.le hT5
  set Lg := Real.log T
  have hTψ2 : 1 ≤ T ^ (ψ / 2) := Real.one_le_rpow hT1.le (by positivity)
  have hsq : ∀ i (z : Zeta23.zetaZeroConfig.carrier), ‖(x i).eval L ψ T z‖ ^ 2 ≤ Cs i ^ 2 * T ^ ψ := by
    intro i z
    have hre : (z : ℂ).re = 1 / 2 := Zeta23.RH_implies_on_line hRH z.2
    rw [hevnorm]
    have h := hTs i T (le_trans (hTs₀ i) hT) (z : ℂ) hre
    have hp : (T ^ (ψ / 2)) ^ 2 = T ^ ψ := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hT0.le]; norm_num
    calc ‖lpEval L ψ T (z : ℂ) (x i).p‖ ^ 2 ≤ (Cs i * T ^ (ψ / 2)) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) h 2
      _ = Cs i ^ 2 * T ^ ψ := by rw [mul_pow, hp]
  set X : Zeta23.zetaZeroConfig.carrier → ℝ := fun z => ∑ i, ‖(x i).eval L ψ T z‖ ^ 2
  have hX0 : ∀ z, 0 ≤ X z := fun z => by positivity
  have hXb : ∀ z, X z ≤ Cx * T ^ ψ := fun z => by
    simp only [X, Cx, Finset.sum_mul]; exact Finset.sum_le_sum fun i _ => hsq i z
  have hMo : ∀ (z : Zeta23.zetaZeroConfig.carrier) j k,
      ‖(Mo W ψ T z - (μ : ℂ) • ccStar W) j k‖ ≤ Mc * T ^ (ψ / 2) := by
    intro z j k
    have hre : (z : ℂ).re = 1 / 2 := Zeta23.RH_implies_on_line hRH z.2
    refine (norm_Mo_sub_le W hψ hT1 μ hre j k).trans ?_
    have hsqrt : Real.sqrt (T ^ ψ) = T ^ (ψ / 2) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hT0.le]; ring_nf
    rw [hsqrt]
    set c := 2 * π * ψ⁻¹ * (W j).bvNorm * (W k).bvNorm
    have hc : 0 ≤ c := by have := hBV j; have := hBV k; positivity
    have hterm : c * (1 + 2 / Lg * ((2 * Real.log 4 + 16) * T ^ (ψ / 2))) + μ * (W j).bvNorm * (W k).bvNorm ≤
        (c * (1 + 2 * (2 * Real.log 4 + 16)) + μ * (W j).bvNorm * (W k).bvNorm) * T ^ (ψ / 2) := by
      have h2L : 2 / Lg ≤ 2 := by rw [div_le_iff₀ (by linarith)]; linarith
      have hμ0 : 0 ≤ (μ : ℝ) * (W j).bvNorm * (W k).bvNorm := by have := hBV j; have := hBV k; positivity
      have hA4 : 0 ≤ 2 * Real.log 4 + 16 := by positivity
      have : 2 / Lg * ((2 * Real.log 4 + 16) * T ^ (ψ / 2)) ≤ 2 * (2 * Real.log 4 + 16) * T ^ (ψ / 2) := by
        rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right (by nlinarith) (by positivity)
      nlinarith [mul_le_mul_of_nonneg_left this hc]
    refine hterm.trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
    have hj := Finset.single_le_sum (f := fun j => ∑ k, (2 * π * ψ⁻¹ * (W j).bvNorm * (W k).bvNorm *
      (1 + 2 * (2 * Real.log 4 + 16)) + μ * (W j).bvNorm * (W k).bvNorm)) (fun j _ =>
        Finset.sum_nonneg fun k _ => by have := hBV j; have := hBV k; positivity) (Finset.mem_univ j)
    have hk := Finset.single_le_sum (f := fun k => (2 * π * ψ⁻¹ * (W j).bvNorm * (W k).bvNorm *
      (1 + 2 * (2 * Real.log 4 + 16)) + μ * (W j).bvNorm * (W k).bvNorm)) (fun k _ => by
        have := hBV j; have := hBV k; positivity) (Finset.mem_univ k)
    exact hk.trans hj
  set f : Zeta23.zetaZeroConfig.carrier → ℝ := fun z =>
    χ (Zeta23.zeroMult z) * locForm W ψ T μ H (fun i => (x i).eval L ψ T z) z
  have hfb : ∀ z, |f z| ≤ Hs * (Mc * T ^ (ψ / 2)) * (Cx * T ^ ψ) := by
    intro z
    obtain ⟨hχ0, hχ1⟩ := hχ (Zeta23.zeroMult z)
    have hlf := abs_locForm_le W ψ T μ H (fun i => (x i).eval L ψ T z) z (hMo z)
    simp only [f, abs_mul, abs_of_nonneg hχ0]
    have hl0 := abs_nonneg (locForm W ψ T μ H (fun i => (x i).eval L ψ T z) z)
    calc χ (Zeta23.zeroMult z) * |locForm W ψ T μ H (fun i => (x i).eval L ψ T z) z|
        ≤ 1 * |locForm W ψ T μ H (fun i => (x i).eval L ψ T z) z| := by gcongr
      _ ≤ Hs * (Mc * T ^ (ψ / 2)) * X z := by rw [one_mul]; exact hlf
      _ ≤ Hs * (Mc * T ^ (ψ / 2)) * (Cx * T ^ ψ) := by gcongr; exact hXb z
  have hcw0 : ∀ z : Zeta23.zetaZeroConfig.carrier, 0 ≤ TMA.cw w.h T z := fun z =>
    mul_nonneg (Nat.cast_nonneg _) (w.h_nonneg _)
  have hsumm : Summable fun z : Zeta23.zetaZeroConfig.carrier => TMA.cw w.h T z * f z := by
    refine ((TMA.summable_cw hRH w hT0).mul_right (Hs * (Mc * T ^ (ψ / 2)) * (Cx * T ^ ψ))).of_norm_bounded
      fun z => ?_
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hcw0 z)]
    exact mul_le_mul_of_nonneg_left (hfb z) (hcw0 z)
  refine ⟨_, hsumm.hasSum, ?_⟩

  set G1 := trH * A * Cx * (c₁ * c₃ * T ^ (ψ - 1 / 2) * Lg + c₂ * c₃ * T ^ (ψ + δ) * Lg ^ 2)
  have hlamγ : ∀ γ : ℝ, lambdaGamma T γ = Real.log (|γ| / (2 * π)) / Lg := fun γ => by
    rw [lambdaGamma, ← Real.log_abs, abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 * π)]
  have hfin : ∀ s : Finset Zeta23.zetaZeroConfig.carrier,
      -(c₀ + G1 + c₄ * T) ≤ ∑ z ∈ s, TMA.cw w.h T z * f z := by
    intro s
    rw [← Finset.sum_filter_add_sum_filter_not s (fun z : Zeta23.zetaZeroConfig.carrier => |(z : ℂ).im| < 2)]
    set s₁ := s.filter (fun z : Zeta23.zetaZeroConfig.carrier => |(z : ℂ).im| < 2)
    set s₂ := s.filter (fun z : Zeta23.zetaZeroConfig.carrier => ¬ |(z : ℂ).im| < 2)

    have hlow : -c₀ ≤ ∑ z ∈ s₁, TMA.cw w.h T z * f z := by
      set Bcr := Hs * (Mc * T ^ (ψ / 2)) * (Cx * T ^ ψ)
      have hpt : ∀ z ∈ s₁, -(Bcr * (4 * B / T ^ 2) * (Zeta23.zeroMult (z : ℂ) : ℝ)) ≤ TMA.cw w.h T z * f z := by
        intro z hz
        have hz2 := (Finset.mem_filter.mp hz).2
        have hx1 : |(z : ℂ).im / T| ≤ 1 := by rw [abs_div, abs_of_pos hT0, div_le_one hT0]; linarith
        have hcwz : TMA.cw w.h T z ≤ (Zeta23.zeroMult (z : ℂ) : ℝ) * (4 * B / T ^ 2) := by
          unfold TMA.cw
          refine mul_le_mul_of_nonneg_left ((hB _ hx1).trans ?_) (Nat.cast_nonneg _)
          rw [div_pow, mul_div_assoc']
          apply div_le_div_of_nonneg_right _ (by positivity)
          have : ((z : ℂ).im) ^ 2 ≤ 4 := by nlinarith [sq_abs (z : ℂ).im, abs_nonneg (z : ℂ).im]
          nlinarith
        have h1 := neg_abs_le (f z)
        have h2 := hfb z
        have hB0' : 0 ≤ Bcr := by positivity
        calc -(Bcr * (4 * B / T ^ 2) * (Zeta23.zeroMult (z : ℂ) : ℝ)) ≤ -(TMA.cw w.h T z * Bcr) := by
              nlinarith [hcw0 z]
          _ ≤ TMA.cw w.h T z * f z := by nlinarith [hcw0 z]
      have hcnt2 := hcnt 2 (by norm_num) s₁ fun z hz => (Finset.mem_filter.mp hz).2.le
      refine le_trans ?_ (Finset.sum_le_sum hpt)
      rw [Finset.sum_neg_distrib, ← Finset.mul_sum, neg_le_neg_iff]
      have hTψ : T ^ (ψ / 2) * T ^ ψ ≤ T ^ 2 := by
        have a1 : T ^ (ψ / 2) ≤ T := by
          have := Real.rpow_le_rpow_of_exponent_le hT1.le (by linarith : ψ / 2 ≤ 1); rwa [Real.rpow_one] at this
        have a2 : T ^ ψ ≤ T := by
          have := Real.rpow_le_rpow_of_exponent_le hT1.le hψ1.le; rwa [Real.rpow_one] at this
        nlinarith [Real.rpow_nonneg hT0.le (ψ / 2), Real.rpow_nonneg hT0.le ψ]
      calc Bcr * (4 * B / T ^ 2) * ∑ z ∈ s₁, (Zeta23.zeroMult (z : ℂ) : ℝ)
          ≤ Bcr * (4 * B / T ^ 2) * N₂ := by
            exact mul_le_mul_of_nonneg_left hcnt2 (by positivity)
        _ = N₂ * (4 * B) * (Hs * Mc * Cx) * (T ^ (ψ / 2) * T ^ ψ / T ^ 2) := by simp only [Bcr]; ring
        _ ≤ N₂ * (4 * B) * (Hs * Mc * Cx) * 1 := by
            gcongr; rw [div_le_one (by positivity)]; exact hTψ
        _ = c₀ := by simp only [c₀]; ring

    have hpt2 : ∀ z ∈ s₂, -(trH * cG * (TMA.cw w.h T z * (X z * max (lambdaGamma T (z : ℂ).im - 1) 0)) +
        trH * A * (TMA.cw w.h T z * (X z * errProf K ψ T (z : ℂ).im))) ≤ TMA.cw w.h T z * f z := by
      intro z hz
      have hγ : 2 ≤ |(z : ℂ).im| := not_lt.mp (Finset.mem_filter.mp hz).2
      have hE : ∀ j k, ‖Emat W ψ T (lambdaGamma T (z : ℂ).im) z j k‖ ≤
          (π * (W j).bvNorm) * (π * (W k).bvNorm) * errProf K ψ T (z : ℂ).im := fun j k => by
        unfold Emat; rw [Matrix.of_apply]; exact hErr W j k hψ hT1 z hγ
      have h := pointwise_lower W hψ hT1 hK μ χ hχ hχμ H hH (fun i => (x i).eval L ψ T z) z hγ hE
      have h' := mul_le_mul_of_nonneg_left h (hcw0 z)
      simp only [f]
      refine le_trans (le_of_eq ?_) h'
      simp only [X]; ring
    have hhigh : -(trH * cG * (Kd * Ch * CX * T) + G1) ≤ ∑ z ∈ s₂, TMA.cw w.h T z * f z := by
      refine le_trans ?_ (Finset.sum_le_sum hpt2)
      rw [Finset.sum_neg_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, neg_le_neg_iff]

      have hii : ∑ z ∈ s₂, TMA.cw w.h T z * (X z * max (lambdaGamma T (z : ℂ).im - 1) 0) ≤ Kd * Ch * CX * T := by
        rw [← Finset.sum_filter_add_sum_filter_not s₂
          (fun z : Zeta23.zetaZeroConfig.carrier => 2 * π * T < |(z : ℂ).im|)]
        have hzero : ∑ z ∈ s₂.filter (fun z : Zeta23.zetaZeroConfig.carrier => ¬ 2 * π * T < |(z : ℂ).im|),
            TMA.cw w.h T z * (X z * max (lambdaGamma T (z : ℂ).im - 1) 0) = 0 := by
          refine Finset.sum_eq_zero fun z hz => ?_
          have h1 := not_lt.mp (Finset.mem_filter.mp hz).2
          have hγ : 2 ≤ |(z : ℂ).im| := not_lt.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hz).1).2
          have hlam : lambdaGamma T (z : ℂ).im ≤ 1 := by
            rw [hlamγ, div_le_one (by linarith)]
            apply Real.log_le_log (by positivity)
            rw [div_le_iff₀ (by positivity)]; linarith
          rw [max_eq_right (by linarith), mul_zero, mul_zero]
        rw [hzero, add_zero]
        have hmean : ∀ U ≥ T, ∀ S : Finset Zeta23.zetaZeroConfig.carrier,
            (∀ z ∈ S, U ≤ |(z : ℂ).im| ∧ |(z : ℂ).im| ≤ 2 * U) →
              ∑ z ∈ S, (Zeta23.zeroMult (z : ℂ) : ℝ) * X z ≤ CX * U * Real.log U := by
          intro U hU S hS
          simp only [X, Finset.mul_sum]
          rw [Finset.sum_comm]
          simp only [CX, Finset.sum_mul]
          refine Finset.sum_le_sum fun i _ => ?_
          have := hTm i T (le_trans (hTm₀ i) hT) U hU S hS
          simp only [hevnorm] at *
          exact this
        have := hdy (T := T) (CQ := CX) (by linarith) hCX X hX0 hmean
          (s₂.filter (fun z : Zeta23.zetaZeroConfig.carrier => 2 * π * T < |(z : ℂ).im|))
          (fun z hz => (Finset.mem_filter.mp hz).2)
        refine le_trans (le_of_eq (Finset.sum_congr rfl fun z hz => ?_)) this
        have h1 := (Finset.mem_filter.mp hz).2
        have hγ0 : 0 < |(z : ℂ).im| := by have := Real.pi_pos; nlinarith
        have hlam : 1 ≤ lambdaGamma T (z : ℂ).im := by
          rw [hlamγ, le_div_iff₀ (by linarith), one_mul]
          apply Real.log_le_log hT0
          rw [le_div_iff₀ (by positivity)]; linarith
        rw [max_eq_left (by linarith), hlamγ]

      have hi : ∑ z ∈ s₂, TMA.cw w.h T z * (X z * errProf K ψ T (z : ℂ).im) ≤
          Cx * (c₁ * c₃ * T ^ (ψ - 1 / 2) * Lg + c₂ * c₃ * T ^ (ψ + δ) * Lg ^ 2) := by
        set E₁ := 2 * Real.exp (ψ * Lg / 2) * (2 * π / (ψ * Lg)) ^ 2 + K * (2 * π / (ψ * Lg))
        set E₂ := K * (2 * π / (ψ * Lg)) ^ 2 * (1 + 2 / δ + Real.log (1 + ψ * Lg / (2 * π)))
        obtain ⟨hE₁', hE₂'⟩ := E_bounds (K := K) (δ := δ) hψ hψ1.le hT5 hK hδ
        have hE₁ : 0 ≤ E₁ := by positivity
        have hE₂ : 0 ≤ E₂ := by
          have := Real.log_nonneg (show (1 : ℝ) ≤ 1 + ψ * Lg / (2 * π) by
            have : 0 ≤ ψ * Lg / (2 * π) := by positivity
            linarith)
          positivity
        have hsplit : ∀ z ∈ s₂, TMA.cw w.h T z * (X z * errProf K ψ T (z : ℂ).im) ≤
            Cx * T ^ ψ * (TMA.cw w.h T z * (E₁ / ((z : ℂ).im) ^ 2 + E₂ * |(z : ℂ).im| ^ (δ - 1))) := by
          intro z hz
          have hγ : 2 ≤ |(z : ℂ).im| := not_lt.mp (Finset.mem_filter.mp hz).2
          have he := errProf_split hK hψ hT1 hγ hδ hδ1
          have he0 := errProf_nonneg hK hψ hT1 hγ
          calc TMA.cw w.h T z * (X z * errProf K ψ T (z : ℂ).im)
              ≤ TMA.cw w.h T z * (Cx * T ^ ψ * (E₁ / ((z : ℂ).im) ^ 2 + E₂ * |(z : ℂ).im| ^ (δ - 1))) :=
                mul_le_mul_of_nonneg_left (mul_le_mul (hXb z) he he0 (by positivity)) (hcw0 z)
            _ = _ := by ring
        refine (Finset.sum_le_sum hsplit).trans ?_
        rw [← Finset.mul_sum]
        have hS := sum_errProf_le w hB0 hB (by linarith) hδ hδ1 hE₁ hE₂
          (hcnt T hT0.le) (fun s => hcwT s) s₂ (fun z hz => not_lt.mp (Finset.mem_filter.mp hz).2)
        refine (mul_le_mul_of_nonneg_left hS (by positivity)).trans ?_
        have hNc' : B * ((2 * T + 5) * A₀ * Real.log (T + 5)) + Cw * T * Lg ≤ c₃ * T * Lg := by
          have := mul_le_mul_of_nonneg_left hNc (by positivity : (0 : ℝ) ≤ B * A₀)
          have e : c₃ * T * Lg = B * A₀ * (6 * T * Lg) + Cw * T * Lg := by simp only [c₃]; ring
          rw [e]
          have e2 : B * ((2 * T + 5) * A₀ * Real.log (T + 5)) = B * A₀ * ((2 * T + 5) * Real.log (T + 5)) := by
            ring
          linarith
        have hN0 : 0 ≤ B * ((2 * T + 5) * A₀ * Real.log (T + 5)) + Cw * T * Lg := by
          have := Real.log_nonneg (by linarith : (1 : ℝ) ≤ T + 5)
          have := Real.log_nonneg hT1.le
          positivity
        exact err_alg hT0 hCx hE₁ hE₂ hN0 hc₁ hc₂ (by linarith) hE₁' hE₂' hNc'
      have a1 := mul_le_mul_of_nonneg_left hii (by positivity : 0 ≤ trH * cG)
      have a2 := mul_le_mul_of_nonneg_left hi (by positivity : 0 ≤ trH * A)
      have e : trH * A * (Cx * (c₁ * c₃ * T ^ (ψ - 1 / 2) * Lg + c₂ * c₃ * T ^ (ψ + δ) * Lg ^ 2)) = G1 := by
        simp only [G1]; ring
      rw [e] at a2
      exact add_le_add a1 a2
    have := add_le_add hlow hhigh
    have e : c₄ * T = trH * cG * (Kd * Ch * CX * T) := by simp only [c₄]; ring
    rw [e]
    linarith
  have hv : -(c₀ + G1 + c₄ * T) ≤ ∑' z : Zeta23.zetaZeroConfig.carrier, TMA.cw w.h T z * f z :=
    ge_of_tendsto hsumm.hasSum (Eventually.of_forall hfin)
  refine le_trans ?_ hv
  have h0' : c₀ ≤ ε' * T := by simpa using h0
  have h1' : trH * A * Cx * (c₁ * c₃) * T ^ (ψ - 1 / 2) ≤ ε' * T := by simpa using h1
  have h2' : trH * A * Cx * (c₂ * c₃) * T ^ (ψ + δ) * Lg ≤ ε' * T := by simpa using h2
  have hc4 : c₄ ≤ ε' * Lg := by rw [div_le_iff₀ hε'] at h3; linarith
  have hG1 : G1 ≤ 2 * (ε' * T * Lg) := by
    have a1 := mul_le_mul_of_nonneg_right h1' (by linarith : (0 : ℝ) ≤ Lg)
    have a2 := mul_le_mul_of_nonneg_right h2' (by linarith : (0 : ℝ) ≤ Lg)
    have e : G1 = trH * A * Cx * (c₁ * c₃) * T ^ (ψ - 1 / 2) * Lg +
        trH * A * Cx * (c₂ * c₃) * T ^ (ψ + δ) * Lg * Lg := by simp only [G1]; ring
    rw [e]; linarith
  exact final_arith hε hT0 hL1 h0' hG1 hc4

end WPA

end Distinct67
end
end Src_Distinct67_WPA_LocSmooth

section Src_Distinct67_MatrixIneq

open MeasureTheory Filter Complex
open scoped BigOperators Real ComplexOrder

noncomputable section

namespace Distinct67

variable {ν : ℕ}

theorem loc_smooth (hRH : RiemannHypothesis) (w : TMA.HeightWeight) (W : Fin ν → Window)
    {ψ : ℝ} (hψ : 0 < ψ) (hψ1 : ψ < 1) {nL : ℕ} (L : Fin nL → Letter) (hL : ∀ i, (L i).Regular)
    (ι : Type) [Fintype ι] (x : ι → Loc nL) (hx : ∀ i, lpLenLE L (x i).p 1)
    (H : Matrix (Fin ν × ι) (Fin ν × ι) ℝ) (hH : H.PosSemidef)
    (μ : ℕ) (χ : ℕ → ℝ) (hχ : ∀ m, 0 ≤ χ m ∧ χ m ≤ 1) (hχμ : ∀ m, m < μ → χ m = 0) :
    MomentNonneg w (fun T z =>
      χ (Zeta23.zeroMult z) * locForm W ψ T μ H (fun i => (x i).eval L ψ T z) z) :=
  WPA.loc_smooth_aux hRH w W hψ hψ1 L hL ι x hx H hH μ χ hχ hχμ

theorem Jwin_eq_letter (W : Fin ν → Window) (j k : Fin ν) (hreal : ∀ u, (phiW W 1 j k u).im = 0)
    {ψ : ℝ} (hψ : 0 < ψ) (hψ1 : ψ ≤ 1) {T : ℝ} (hT : 1 < T) (s : ℂ) :
    Jwin W ψ T j k s = (Letter.J (fun u => if 0 < u then (phiW W 1 j k u).re else 0) 1).eval ψ T s :=
  Jwin_eq_letter_aux W j k hreal hψ hψ1 hT s

theorem witness_expand {n : ℕ} (hn : 1 ≤ n) (W : Fin ν → Window) (j k : Fin ν) {a b : ℕ}
    (ha : 1 ≤ a) (ha' : a ≤ n) (hb : 1 ≤ b) (hb' : b ≤ n)
    (hj : (W j).g = stepG ((a : ℝ) / n)) (hk : (W k).g = stepG ((b : ℝ) / n))
    {ψ : ℝ} (hψ : 0 < ψ) (hψ1 : ψ ≤ 1) {T : ℝ} (hT : 1 < T) (s : ℂ) :
    Qwin W ψ T j k s =
      ∑ m ∈ Finset.range n,
          ((max 0 (min (((a : ℝ) - m) / n) ((b : ℝ) / n)) : ℝ) : ℂ) * (hatLetter n m).eval ψ T s -
        ((min (a : ℝ) b / n / 2 : ℝ) : ℂ) :=
  witness_expand_aux hn W j k ha ha' hb hb' hj hk hψ hψ1 hT s

theorem half_relation {n : ℕ} (hn : 2 ≤ n) (heven : Even n) {ψ : ℝ} (hψ : 0 < ψ) (hψ1 : ψ ≤ 1)
    {T : ℝ} (hT : 1 < T) (s : ℂ) :
    letterY.eval ψ T s - 2 * letterX.eval ψ T s =
      ∑ m ∈ Finset.range (n / 2), ((1 - 2 * (m : ℝ) / n : ℝ) : ℂ) * (hatLetter n m).eval ψ T s :=
  half_relation_aux hn heven hψ hψ1 hT s

end Distinct67
end
end Src_Distinct67_MatrixIneq
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
