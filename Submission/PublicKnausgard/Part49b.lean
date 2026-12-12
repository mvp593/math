/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import Submission.PublicKnausgard.Part49a
section Src_Distinct67_WPC_Second
open MeasureTheory Filter
open scoped BigOperators Real
noncomputable section
set_option Elab.async false
open Distinct67.WPC
#gt_transport Distinct67.WPCSrc.AQ.hasDerivAt_GA1 Distinct67.WPCSrc.GA_facts Distinct67.WPCSrc.AQ.Ppoly_C2_bound
  Distinct67.WPCSrc.QQn_asymp Distinct67.WPCSrc.contDiff_AAm Distinct67.WPCSrc.norm_deriv_AAm_le
  Distinct67.WPCSrc.contDiff_QQm Distinct67.WPCSrc.norm_deriv_QQm_le
gt_theorem BHB.MTP.AQ.hasDerivAt_GA1 := Distinct67.WPC.Distinct67.WPCSrc.AQ.hasDerivAt_GA1
gt_theorem BHB.MTP.GA_facts := Distinct67.WPC.Distinct67.WPCSrc.GA_facts
gt_theorem BHB.MTP.AQ.Ppoly_C2_bound := Distinct67.WPC.Distinct67.WPCSrc.AQ.Ppoly_C2_bound
gt_theorem BHB.MTP.QQn_asymp := Distinct67.WPC.Distinct67.WPCSrc.QQn_asymp
gt_theorem BHB.MTP.contDiff_AAm := Distinct67.WPC.Distinct67.WPCSrc.contDiff_AAm
gt_theorem BHB.MTP.norm_deriv_AAm_le := Distinct67.WPC.Distinct67.WPCSrc.norm_deriv_AAm_le
gt_theorem BHB.MTP.contDiff_QQm := Distinct67.WPC.Distinct67.WPCSrc.contDiff_QQm
gt_theorem BHB.MTP.norm_deriv_QQm_le := Distinct67.WPC.Distinct67.WPCSrc.norm_deriv_QQm_le
#gt_transport Distinct67.WPCSrc.DDc_Glead Distinct67.WPCSrc.sqInt_exp_Xi Distinct67.WPCSrc.leadPoly_diag
  Distinct67.WPCSrc.leadPoly_approx Distinct67.WPCSrc.cM_add_cP
gt_theorem BHB.MTP.DDc_Glead := Distinct67.WPC.Distinct67.WPCSrc.DDc_Glead
gt_theorem BHB.MTP.sqInt_exp_Xi := Distinct67.WPC.Distinct67.WPCSrc.sqInt_exp_Xi
gt_theorem BHB.MTP.leadPoly_diag := Distinct67.WPC.Distinct67.WPCSrc.leadPoly_diag
gt_theorem BHB.MTP.leadPoly_approx := Distinct67.WPC.Distinct67.WPCSrc.leadPoly_approx
gt_theorem BHB.cM_add_cP := Distinct67.WPC.Distinct67.WPCSrc.cM_add_cP
#gt_transport Distinct67.WPCSrc.sum_integral_dF
gt_theorem BHB.M2.sum_integral_dF := Distinct67.WPC.Distinct67.WPCSrc.sum_integral_dF
#gt_transport Distinct67.WPCSrc.M2pred_asymp
gt_theorem BHB.M2.M2pred_asymp := Distinct67.WPC.Distinct67.WPCSrc.M2pred_asymp
#gt_transport BHB.S2_reduction BHB.PrimeLin_sub_MainP BHB.M2inf_asymp BHB.MainP_asymp BHB.Red.summable_S2
namespace Distinct67.WPC
theorem c2_eq_Dgram (g : Tap) {θ : ℝ} (hθ : 0 < θ) :
    Distinct67.WPC.BHB.c2 g θ * 1 = Distinct67.Dgram g.P g.P θ := by
  have e : Distinct67.WPC.BHB.c2 g θ = (g.P.eval 1) ^ 2 / 3
      + θ * g.P.eval 1 * (∫ x in (0 : ℝ)..1, g.P.eval x)
      + θ ^ 2 * (∫ x in (0 : ℝ)..1, g.P.eval x) ^ 2
      + (∫ x in (0 : ℝ)..1, g.P.derivative.eval x ^ 2) / (12 * θ) := rfl
  have e2 : (∫ x in (0 : ℝ)..1, g.P.derivative.eval x * g.P.derivative.eval x)
      = ∫ x in (0 : ℝ)..1, g.P.derivative.eval x ^ 2 :=
    intervalIntegral.integral_congr fun x _ => by ring
  rw [e, Distinct67.Dgram, Distinct67.mP, e2]
  field_simp
  ring
theorem detector_eq (g : Tap) (θ T : ℝ) (s : ℂ) :
    Distinct67.detector g.P θ T s
      = deriv riemannZeta s * Distinct67.WPC.BHB.Bmol g θ T s / (Real.log T : ℂ) := rfl
theorem second_moment (hRH : RiemannHypothesis) (g : Tap) (w : _root_.BHB.Weight) {θ : ℝ} (hθ : 0 < θ)
    (hθ' : θ < 1 / 2) :
    Distinct67.MomentLimit w.toHeightWeight
      (fun T z => (Distinct67.detector g.P θ T z * star (Distinct67.detector g.P θ T z)).re)
      (Distinct67.Dgram g.P g.P θ) := by
  rw [← c2_eq_Dgram g hθ, mul_one]
  intro ε hε
  set δ := ε / (8 * π) with hδdef
  have hδ : 0 < δ := by positivity
  filter_upwards [eventually_ge_atTop (2 : ℝ),
    eventually_atTop.mpr (Distinct67.WPC.BHB.S2_reduction g hRH w hθ hθ' δ hδ),
    eventually_atTop.mpr (Distinct67.WPC.BHB.PrimeLin_sub_MainP g w hθ hθ' δ hδ),
    eventually_atTop.mpr (Distinct67.WPC.BHB.M2inf_asymp g hRH w hθ hθ' δ hδ),
    eventually_atTop.mpr (Distinct67.WPC.BHB.MainP_asymp g hRH w hθ hθ' δ hδ)]
    with T hT h₁ h₂ h₃ h₄
  have hL : 0 < Real.log T := Real.log_pos (by linarith)
  have hL2 : 0 < Real.log T ^ 2 := by positivity
  have hπ := Real.pi_pos
  have hsum := (Distinct67.WPC.BHB.Red.summable_S2 g hRH w hθ hT).hasSum.div_const (Real.log T ^ 2)
  refine ⟨Distinct67.WPC.BHB.S2 g w.h θ T / Real.log T ^ 2, hsum.congr_fun ?_, ?_⟩
  · intro z
    rw [detector_eq]
    set a : ℂ := deriv riemannZeta (z : ℂ) * Distinct67.WPC.BHB.Bmol g θ T (z : ℂ)
    have hstar : star (a / (Real.log T : ℂ)) = (starRingEnd ℂ) (a / (Real.log T : ℂ)) := rfl
    rw [hstar, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq, norm_div,
      Complex.norm_real, Real.norm_eq_abs, abs_of_pos hL, div_pow]
    unfold TMA.cw
    ring
  · have hc := Distinct67.WPC.BHB.cM_add_cP g hθ.ne'
    have hr : ∀ z y : ℂ, |z.re - y.re| ≤ ‖z - y‖ := fun z y => by
      rw [← Complex.sub_re]
      exact Complex.abs_re_le_norm _
    have b2 := (hr _ _).trans h₂
    have key : |Distinct67.WPC.BHB.S2 g w.h θ T
        - Distinct67.WPC.BHB.c2 g θ * w.kap1 * T * Real.log T ^ 3 / (2 * π)|
        ≤ 4 * δ * T * Real.log T ^ 3 := by
      rw [← hc]
      have e : Distinct67.WPC.BHB.S2 g w.h θ T
          - (Distinct67.WPC.BHB.cM g θ + Distinct67.WPC.BHB.cP g θ) * w.kap1 * T * Real.log T ^ 3
            / (2 * π)
          = (Distinct67.WPC.BHB.S2 g w.h θ T - (Distinct67.WPC.BHB.M2inf g w.h θ T
              + (Distinct67.WPC.BHB.PrimeLin g w.h θ T).re))
            + ((Distinct67.WPC.BHB.PrimeLin g w.h θ T).re - (Distinct67.WPC.BHB.MainP g w.h θ T).re)
            + (Distinct67.WPC.BHB.M2inf g w.h θ T
              - Distinct67.WPC.BHB.cM g θ * w.kap1 * T * Real.log T ^ 3 / (2 * π))
            + ((Distinct67.WPC.BHB.MainP g w.h θ T).re
              - Distinct67.WPC.BHB.cP g θ * w.kap1 * T * Real.log T ^ 3 / (2 * π)) := by ring
      rw [e]
      refine (abs_add_le _ _).trans ?_
      refine (add_le_add (abs_add_le _ _) le_rfl).trans ?_
      refine (add_le_add (add_le_add (abs_add_le _ _) le_rfl) le_rfl).trans ?_
      linarith
    have e : Distinct67.WPC.BHB.S2 g w.h θ T / Real.log T ^ 2
        - w.kap1 * Distinct67.WPC.BHB.c2 g θ * TMA.Dsc T
        = (Distinct67.WPC.BHB.S2 g w.h θ T
          - Distinct67.WPC.BHB.c2 g θ * w.kap1 * T * Real.log T ^ 3 / (2 * π)) / Real.log T ^ 2 := by
      unfold TMA.Dsc
      field_simp
    rw [e, abs_div, abs_of_pos hL2, div_le_iff₀ hL2]
    refine key.trans (le_of_eq ?_)
    rw [hδdef]
    unfold TMA.Dsc
    field_simp
    ring
end Distinct67.WPC
end
end Src_Distinct67_WPC_Second
section Src_Distinct67_WPC_Polar
open MeasureTheory Filter Polynomial
open scoped BigOperators
noncomputable section
namespace Distinct67.WPC
def monoP (n : ℕ) : Polynomial ℝ := (1 / ((n : ℝ) + 1) ^ 2) • X ^ (n + 1)
theorem monoP_eval (n : ℕ) (x : ℝ) : (monoP n).eval x = x ^ (n + 1) / ((n : ℝ) + 1) ^ 2 := by
  simp [monoP]
  ring
theorem monoP_deriv_eval (n : ℕ) (x : ℝ) : (monoP n).derivative.eval x = x ^ n / ((n : ℝ) + 1) := by
  have hn : (n : ℝ) + 1 ≠ 0 := by positivity
  simp [monoP]
  field_simp
theorem monoP_dderiv_eval (n : ℕ) (x : ℝ) :
    (monoP n).derivative.derivative.eval x = (n : ℝ) * x ^ (n - 1) / ((n : ℝ) + 1) := by
  have hn : (n : ℝ) + 1 ≠ 0 := by positivity
  simp [monoP, Polynomial.derivative_X_pow]
  field_simp
def monoTap (n : ℕ) : Tap where
  P := monoP n
  zero := by simp [monoP]
  mem := by
    intro x hx
    rw [monoP_eval]
    have h1 : x ^ (n + 1) ≤ 1 := pow_le_one₀ hx.1 hx.2
    have h0 : 0 ≤ x ^ (n + 1) := pow_nonneg hx.1 _
    have hn : (1 : ℝ) ≤ ((n : ℝ) + 1) ^ 2 := one_le_pow₀ (by linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)])
    refine ⟨div_nonneg h0 (by positivity), ?_⟩
    rw [div_le_one (by positivity)]
    linarith
  dmem := by
    intro x hx
    rw [monoP_deriv_eval]
    have h1 : x ^ n ≤ 1 := pow_le_one₀ hx.1 hx.2
    have h0 : 0 ≤ x ^ n := pow_nonneg hx.1 _
    have hn : (1 : ℝ) ≤ (n : ℝ) + 1 := by linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
    refine ⟨div_nonneg h0 (by positivity), ?_⟩
    rw [div_le_iff₀ (by positivity)]
    nlinarith
  ddmem := by
    intro x hx
    rw [monoP_dderiv_eval]
    have h1 : x ^ (n - 1) ≤ 1 := pow_le_one₀ hx.1 hx.2
    have h0 : 0 ≤ x ^ (n - 1) := pow_nonneg hx.1 _
    have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    rw [abs_of_nonneg (div_nonneg (mul_nonneg hn0 h0) (by positivity)), div_le_one (by positivity)]
    nlinarith
def avgTap (g h : Tap) : Tap where
  P := (1 / 2 : ℝ) • (g.P + h.P)
  zero := by simp [g.zero, h.zero]
  mem := by
    intro x hx
    have a := g.mem x hx
    have b := h.mem x hx
    simp only [eval_smul, eval_add, smul_eq_mul]
    constructor <;> linarith [a.1, a.2, b.1, b.2]
  dmem := by
    intro x hx
    have a := g.dmem x hx
    have b := h.dmem x hx
    simp only [derivative_smul, derivative_add, eval_smul, eval_add, smul_eq_mul]
    constructor <;> linarith [a.1, a.2, b.1, b.2]
  ddmem := by
    intro x hx
    have a := g.ddmem x hx
    have b := h.ddmem x hx
    simp only [derivative_smul, derivative_add, eval_smul, eval_add, smul_eq_mul]
    rw [abs_le] at a b ⊢
    constructor <;> linarith [a.1, a.2, b.1, b.2]
theorem Bmol_add (P R : Polynomial ℝ) (θ T : ℝ) (s : ℂ) :
    Bmol (P + R) θ T s = Bmol P θ T s + Bmol R θ T s := by
  unfold Bmol
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp only [eval_add]
  push_cast
  ring
theorem Bmol_smul (c : ℝ) (P : Polynomial ℝ) (θ T : ℝ) (s : ℂ) :
    Bmol (c • P) θ T s = c * Bmol P θ T s := by
  unfold Bmol
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp only [eval_smul, smul_eq_mul]
  push_cast
  ring
theorem detector_add (P R : Polynomial ℝ) (θ T : ℝ) (s : ℂ) :
    detector (P + R) θ T s = detector P θ T s + detector R θ T s := by
  unfold detector
  rw [Bmol_add]
  ring
theorem detector_smul (c : ℝ) (P : Polynomial ℝ) (θ T : ℝ) (s : ℂ) :
    detector (c • P) θ T s = c * detector P θ T s := by
  unfold detector
  rw [Bmol_smul]
  ring
theorem detector_sum {ι : Type*} (S : Finset ι) (a : ι → ℝ) (Q : ι → Polynomial ℝ) (θ T : ℝ) (s : ℂ) :
    detector (∑ i ∈ S, a i • Q i) θ T s = ∑ i ∈ S, (a i : ℂ) * detector (Q i) θ T s := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    simpa using detector_smul 0 0 θ T s
  | insert b S hb ih =>
    rw [Finset.sum_insert hb, Finset.sum_insert hb, detector_add, detector_smul, ih]
theorem mP_add (P R : Polynomial ℝ) (θ : ℝ) : mP (P + R) θ = mP P θ + mP R θ := by
  unfold mP
  simp only [eval_add]
  rw [intervalIntegral.integral_add (P.continuous.intervalIntegrable 0 1)
    (R.continuous.intervalIntegrable 0 1)]
  ring
theorem mP_smul (c : ℝ) (P : Polynomial ℝ) (θ : ℝ) : mP (c • P) θ = c * mP P θ := by
  unfold mP
  simp only [eval_smul, smul_eq_mul]
  rw [intervalIntegral.integral_const_mul]
  ring
theorem Dgram_comm (P R : Polynomial ℝ) (θ : ℝ) : Dgram P R θ = Dgram R P θ := by
  unfold Dgram
  rw [mul_comm (mP P θ), mul_comm (P.eval 1)]
  congr 4
  exact intervalIntegral.integral_congr fun t _ => mul_comm _ _
theorem Dgram_add_left (P P' R : Polynomial ℝ) (θ : ℝ) :
    Dgram (P + P') R θ = Dgram P R θ + Dgram P' R θ := by
  unfold Dgram
  rw [mP_add]
  simp only [derivative_add, eval_add, add_mul]
  have i1 : IntervalIntegrable (fun x => P.derivative.eval x * R.derivative.eval x) volume 0 1 :=
    (P.derivative.continuous.mul R.derivative.continuous).intervalIntegrable 0 1
  have i2 : IntervalIntegrable (fun x => P'.derivative.eval x * R.derivative.eval x) volume 0 1 :=
    (P'.derivative.continuous.mul R.derivative.continuous).intervalIntegrable 0 1
  rw [intervalIntegral.integral_add i1 i2]
  ring
theorem Dgram_smul_left (c : ℝ) (P R : Polynomial ℝ) (θ : ℝ) :
    Dgram (c • P) R θ = c * Dgram P R θ := by
  unfold Dgram
  rw [mP_smul]
  simp only [derivative_smul, eval_smul, smul_eq_mul, mul_assoc]
  rw [intervalIntegral.integral_const_mul]
  ring
theorem Dgram_add_right (P R R' : Polynomial ℝ) (θ : ℝ) :
    Dgram P (R + R') θ = Dgram P R θ + Dgram P R' θ := by
  rw [Dgram_comm, Dgram_add_left, Dgram_comm R, Dgram_comm R']
theorem Dgram_smul_right (c : ℝ) (P R : Polynomial ℝ) (θ : ℝ) :
    Dgram P (c • R) θ = c * Dgram P R θ := by
  rw [Dgram_comm, Dgram_smul_left, Dgram_comm]
theorem Dgram_zero_left (R : Polynomial ℝ) (θ : ℝ) : Dgram 0 R θ = 0 := by
  have h := Dgram_smul_left 0 0 R θ
  simpa using h
theorem Dgram_sum_left {ι : Type*} (S : Finset ι) (a : ι → ℝ) (Q : ι → Polynomial ℝ) (R : Polynomial ℝ)
    (θ : ℝ) : Dgram (∑ i ∈ S, a i • Q i) R θ = ∑ i ∈ S, a i * Dgram (Q i) R θ := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using Dgram_zero_left R θ
  | insert b S hb ih =>
    rw [Finset.sum_insert hb, Finset.sum_insert hb, Dgram_add_left, Dgram_smul_left, ih]
theorem Dgram_sum_right {ι : Type*} (S : Finset ι) (b : ι → ℝ) (Q : ι → Polynomial ℝ) (P : Polynomial ℝ)
    (θ : ℝ) : Dgram P (∑ j ∈ S, b j • Q j) θ = ∑ j ∈ S, b j * Dgram P (Q j) θ := by
  rw [Dgram_comm, Dgram_sum_left]
  exact Finset.sum_congr rfl fun j _ => by rw [Dgram_comm]
theorem re_mul_star_polar (a b : ℂ) :
    (a * star b).re = 2 * ((a + b) / 2 * star ((a + b) / 2)).re - (a * star a).re / 2
      - (b * star b).re / 2 := by
  simp only [Complex.star_def, Complex.mul_re, Complex.conj_re, Complex.conj_im, Complex.add_re,
    Complex.add_im, Complex.div_ofNat_re, Complex.div_ofNat_im]
  ring
theorem cross_moment (hRH : RiemannHypothesis) (g h : Tap) (w : _root_.BHB.Weight) {θ : ℝ} (hθ : 0 < θ)
    (hθ' : θ < 1 / 2) :
    MomentLimit w.toHeightWeight
      (fun T z => (detector g.P θ T z * star (detector h.P θ T z)).re) (Dgram g.P h.P θ) := by
  have hM := second_moment hRH (avgTap g h) w hθ hθ'
  have hg := second_moment hRH g w hθ hθ'
  have hh := second_moment hRH h w hθ hθ'
  have hc := ((hM.const_mul 2).add (hg.const_mul (-(1 / 2)))).add (hh.const_mul (-(1 / 2)))
  have hval : 2 * Dgram (avgTap g h).P (avgTap g h).P θ + -(1 / 2) * Dgram g.P g.P θ
      + -(1 / 2) * Dgram h.P h.P θ = Dgram g.P h.P θ := by
    show 2 * Dgram ((1 / 2 : ℝ) • (g.P + h.P)) ((1 / 2 : ℝ) • (g.P + h.P)) θ + _ + _ = _
    rw [Dgram_smul_left, Dgram_smul_right, Dgram_add_left, Dgram_add_right, Dgram_add_right,
      Dgram_comm h.P g.P]
    ring
  rw [hval] at hc
  refine hc.congr fun T z => ?_
  have hd : detector (avgTap g h).P θ T z = (detector g.P θ T z + detector h.P θ T z) / 2 := by
    show detector ((1 / 2 : ℝ) • (g.P + h.P)) θ T z = _
    rw [detector_smul, detector_add]
    push_cast
    ring
  rw [hd, re_mul_star_polar (detector g.P θ T z) (detector h.P θ T z)]
  ring
theorem poly_eq_sum_mono (P : Polynomial ℝ) (hP : P.eval 0 = 0) :
    P = ∑ n ∈ Finset.range P.natDegree, (P.coeff (n + 1) * ((n : ℝ) + 1) ^ 2) • monoP n := by
  conv_lhs => rw [P.as_sum_range_C_mul_X_pow, Finset.sum_range_succ']
  have h0 : P.coeff 0 = 0 := by rw [Polynomial.coeff_zero_eq_eval_zero, hP]
  rw [h0, C_0, zero_mul, add_zero]
  refine Finset.sum_congr rfl fun n _ => ?_
  have hn : ((n : ℝ) + 1) ^ 2 ≠ 0 := by positivity
  rw [monoP, smul_smul, mul_assoc, mul_one_div_cancel hn, mul_one, Polynomial.smul_eq_C_mul]
theorem gram (hRH : RiemannHypothesis) (w : _root_.BHB.Weight) (P R : Polynomial ℝ) (hP : P.eval 0 = 0)
    (hR : R.eval 0 = 0) {θ : ℝ} (hθ : 0 < θ) (hθ' : θ < 1 / 2) :
    MomentLimit w.toHeightWeight (fun T z => (detector P θ T z * star (detector R θ T z)).re)
      (Dgram P R θ) := by
  set S := Finset.range P.natDegree
  set S' := Finset.range R.natDegree
  set a : ℕ → ℝ := fun n => P.coeff (n + 1) * ((n : ℝ) + 1) ^ 2
  set b : ℕ → ℝ := fun n => R.coeff (n + 1) * ((n : ℝ) + 1) ^ 2
  have eP := poly_eq_sum_mono P hP
  have eR := poly_eq_sum_mono R hR
  have hsum : MomentLimit w.toHeightWeight
      (fun T z => ∑ i ∈ S, ∑ j ∈ S', a i * b j *
        (detector (monoTap i).P θ T z * star (detector (monoTap j).P θ T z)).re)
      (∑ i ∈ S, ∑ j ∈ S', a i * b j * Dgram (monoTap i).P (monoTap j).P θ) :=
    MomentLimit.sum S fun i _ => MomentLimit.sum S' fun j _ =>
      (cross_moment hRH (monoTap i) (monoTap j) w hθ hθ').const_mul (a i * b j)
  have hval : ∑ i ∈ S, ∑ j ∈ S', a i * b j * Dgram (monoTap i).P (monoTap j).P θ = Dgram P R θ := by
    rw [eP, eR, Dgram_sum_left]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Dgram_sum_right, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    show a i * b j * Dgram (monoP i) (monoP j) θ = a i * (b j * Dgram (monoP i) (monoP j) θ)
    ring
  rw [hval] at hsum
  refine hsum.congr fun T z => ?_
  conv_rhs => rw [eP, eR, detector_sum, detector_sum]
  rw [star_sum, Finset.sum_mul_sum, Complex.re_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Complex.re_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  show a i * b j * (detector (monoP i) θ T z * star (detector (monoP j) θ T z)).re = _
  rw [star_mul', show star (b j : ℂ) = (b j : ℂ) from Complex.conj_ofReal _]
  rw [show (a i : ℂ) * detector (monoP i) θ T z * ((b j : ℂ) * star (detector (monoP j) θ T z))
      = ((a i * b j : ℝ) : ℂ) * (detector (monoP i) θ T z * star (detector (monoP j) θ T z)) by
    push_cast; ring]
  rw [Complex.re_ofReal_mul]
end Distinct67.WPC
end
end Src_Distinct67_WPC_Polar
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
