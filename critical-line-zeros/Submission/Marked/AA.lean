/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import Submission.Marked.Lead
set_option maxHeartbeats 4000000
section Src_MarkedMainTPAAQQ

open MeasureTheory Complex Polynomial
open scoped BigOperators ArithmeticFunction ArithmeticFunction.Moebius Nat Real
noncomputable section
namespace Distinct67.MarkedGram
open BHB BHB.MT BHB.MTP
def AAnPoly (P : Polynomial ℝ) (y : ℝ) (lam : ℂ) (n : ℕ) : ℂ :=
  ∑ a ∈ (Finset.Icc 1 ⌊y / n⌋₊).filter (fun a => Nat.Coprime a n),
    (μ a : ℂ) * (a : ℂ) ^ (-1 - lam)
      * ((P.eval (Real.log (y / ((n * a : ℕ) : ℝ)) / Real.log y) : ℝ) : ℂ)
def QQnPoly (P : Polynomial ℝ) (y : ℝ) (ε α ν β w : ℂ) (n : ℕ) : ℂ :=
  ∑ q ∈ (Finset.Icc 1 ⌊y / n⌋₊).filter (fun q => Nat.Coprime q n),
    (μ q : ℂ) * (∏ p ∈ q.primeFactors, taup ε α ν β w p) / (q : ℂ)
      * ((P.eval (Real.log (y / ((n * q : ℕ) : ℝ)) / Real.log y) : ℝ) : ℂ)
def AAnMk (t : MarkTerm) (y : ℝ) (lam : ℂ) (n : ℕ) : ℂ :=
  ∑ a ∈ (Finset.Icc 1 ⌊y / n⌋₊).filter (fun a => Nat.Coprime a n),
    (μ a : ℂ) * (a : ℂ) ^ (-1 - lam)
      * ((t.q.eval (Real.log (y / ((n * a : ℕ) : ℝ)) / Real.log y)
            * kapSum t.kh y (n * a) : ℝ) : ℂ)
def QQnMk (t : MarkTerm) (y : ℝ) (ε α ν β w : ℂ) (n : ℕ) : ℂ :=
  ∑ q ∈ (Finset.Icc 1 ⌊y / n⌋₊).filter (fun q => Nat.Coprime q n),
    (μ q : ℂ) * (∏ p ∈ q.primeFactors, taup ε α ν β w p) / (q : ℂ)
      * ((t.q.eval (Real.log (y / ((n * q : ℕ) : ℝ)) / Real.log y)
            * kapSum t.kh y (n * q) : ℝ) : ℂ)
def HAAm (t : MarkTerm) (ly : ℝ) (lam : ℂ) (V : ℝ) : ℂ :=
  ∫ v in (0 : ℝ)..V,
    ((1 / ly : ℝ) : ℂ) * ((t.kh.eval (v / ly) : ℝ) : ℂ)
      * exp (-lam * (v : ℂ)) * AAmPoly t.q ly lam (V - v)
def HQQm (t : MarkTerm) (ly : ℝ) (ε α ν β w : ℂ) (V : ℝ) : ℂ :=
  ∫ v in (0 : ℝ)..V,
    ((1 / ly : ℝ) : ℂ) * ((t.kh.eval (v / ly) : ℝ) : ℂ)
      * (1 - msh ε α ν β w v) * QQmPoly t.q ly ε α ν β w (V - v)
def errMk (y ρ : ℝ) (n : ℕ) : ℝ :=
  errQ y ρ n + (n : ℝ) / φ n * varpi n / Real.log y ^ 2
namespace TPA
theorem conv_sub_eq_Jfun (F k : ℝ → ℂ) :
    (fun V : ℝ => ∫ v in (0 : ℝ)..V, k v * F (V - v))
      = (Jfun (fun x => F (-x)) k 0) ∘ (fun V => -V) := by
  funext V
  simp only [Function.comp, Jfun]
  rw [show (0 : ℝ) - -V = V by ring]
  refine intervalIntegral.integral_congr fun v _ => ?_
  rw [show -(-V + v) = V - v by ring, mul_comm]
theorem contDiff_conv_sub {F k : ℝ → ℂ} (hF : ContDiff ℝ 1 F) (hk : Continuous k) :
    ContDiff ℝ 1 (fun V : ℝ => ∫ v in (0 : ℝ)..V, k v * F (V - v)) := by
  rw [conv_sub_eq_Jfun]
  exact (contDiff_Jfun (hF.comp contDiff_neg) hk 0).comp contDiff_neg
theorem hasDerivAt_conv_sub {F k : ℝ → ℂ} (hF : ContDiff ℝ 1 F) (hk : Continuous k) (V : ℝ) :
    HasDerivAt (fun V : ℝ => ∫ v in (0 : ℝ)..V, k v * F (V - v))
      (k V * F 0 + ∫ v in (0 : ℝ)..V, k v * deriv F (V - v)) V := by
  have hFn : ContDiff ℝ 1 (fun x : ℝ => F (-x)) := hF.comp contDiff_neg
  have hJ := hasDerivAt_Jfun hFn hk 0 (-V)
  have hcomp := hJ.scomp V (hasDerivAt_neg V)
  rw [conv_sub_eq_Jfun]
  refine hcomp.congr_deriv ?_
  rw [show (0 : ℝ) - -V = V by ring, neg_one_smul, neg_zero]
  have hd : ∀ x : ℝ, deriv (fun y : ℝ => F (-y)) x = -deriv F (-x) := fun x => by
    have h1 : HasDerivAt F (deriv F (-x)) (-x) :=
      (hF.differentiable one_ne_zero (-x)).hasDerivAt
    exact (h1.scomp x (hasDerivAt_neg x)).congr_deriv (neg_one_smul _ _) |>.deriv
  simp only [hd]
  have hi : (∫ u in (0 : ℝ)..V, (-deriv F (-(-V + u))) * k u)
      = -(∫ v in (0 : ℝ)..V, k v * deriv F (V - v)) := by
    rw [← intervalIntegral.integral_neg]
    refine intervalIntegral.integral_congr fun u _ => ?_
    rw [show -(-V + u) = V - u by ring]
    ring
  rw [hi]
  ring
theorem contDiff_poly_ofReal (P : Polynomial ℝ) (n : WithTop ℕ∞) :
    ContDiff ℝ n (fun x : ℝ => ((P.eval x : ℝ) : ℂ)) :=
  Complex.ofRealCLM.contDiff.comp (T2D.poly_contDiff P n)
theorem hasDerivAt_poly_div (P : Polynomial ℝ) (ly V : ℝ) :
    HasDerivAt (fun V : ℝ => ((P.eval (V / ly) : ℝ) : ℂ))
      (((P.derivative.eval (V / ly) / ly : ℝ) : ℂ)) V := by
  have h1 : HasDerivAt (fun V : ℝ => P.eval (V / ly)) (P.derivative.eval (V / ly) * (1 / ly)) V := by
    simpa [Function.comp_def] using
      (Polynomial.hasDerivAt P (V / ly)).comp V ((hasDerivAt_id' V).div_const ly)
  exact (h1.congr_deriv (by ring)).ofReal_comp
theorem contDiff_AAmPoly (P : Polynomial ℝ) (ly : ℝ) (lam : ℂ) :
    ContDiff ℝ 1 (AAmPoly P ly lam) := by
  unfold AAmPoly
  have h1 : ContDiff ℝ 1 (fun V : ℝ => ((P.derivative.eval (V / ly) / ly : ℝ) : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp
      (((T2D.poly_contDiff P.derivative 1).comp (contDiff_id.div_const ly)).div_const ly)
  have h2 : ContDiff ℝ 1 (fun V : ℝ => ((P.eval (V / ly) : ℝ) : ℂ)) :=
    (contDiff_poly_ofReal P 1).comp (contDiff_id.div_const ly)
  exact h1.add (contDiff_const.mul h2)
theorem hasDerivAt_AAmPoly (P : Polynomial ℝ) (ly : ℝ) (lam : ℂ) (V : ℝ) :
    HasDerivAt (AAmPoly P ly lam)
      (((P.derivative.derivative.eval (V / ly) / ly ^ 2 : ℝ) : ℂ)
        + lam * ((P.derivative.eval (V / ly) / ly : ℝ) : ℂ)) V := by
  have h1 : HasDerivAt (fun V : ℝ => ((P.derivative.eval (V / ly) / ly : ℝ) : ℂ))
      (((P.derivative.derivative.eval (V / ly) / ly ^ 2 : ℝ) : ℂ)) V := by
    have ha := ((hasDerivAt_poly_div P.derivative ly V).div_const (ly : ℂ))
    have heq : (fun V : ℝ => ((P.derivative.eval (V / ly) : ℝ) : ℂ) / (ly : ℂ))
        = (fun V : ℝ => ((P.derivative.eval (V / ly) / ly : ℝ) : ℂ)) := by
      funext x; push_cast; rfl
    rw [heq] at ha
    refine ha.congr_deriv ?_
    push_cast; ring
  have h2 := (hasDerivAt_poly_div P ly V).const_mul lam
  exact h1.add h2
theorem norm_deriv_AAmPoly_le {P : Polynomial ℝ} {M1 M2 ly : ℝ}
    (hdP : ∀ x ∈ Set.Icc (0 : ℝ) 1, |P.derivative.eval x| ≤ M1)
    (hddP : ∀ x ∈ Set.Icc (0 : ℝ) 1, |P.derivative.derivative.eval x| ≤ M2)
    (hly : 0 < ly) {lam : ℂ} (hlam : ‖lam‖ * ly ≤ 1) {V : ℝ} (hV : V ∈ Set.Icc 0 ly) :
    ‖deriv (AAmPoly P ly lam) V‖ ≤ (M2 + M1) / ly ^ 2 := by
  have hx : V / ly ∈ Set.Icc (0 : ℝ) 1 := ⟨div_nonneg hV.1 hly.le, (div_le_one hly).2 hV.2⟩
  have hlam' : ‖lam‖ ≤ 1 / ly := (le_div_iff₀ hly).2 hlam
  rw [(hasDerivAt_AAmPoly P ly lam V).deriv]
  have h1 : ‖((P.derivative.derivative.eval (V / ly) / ly ^ 2 : ℝ) : ℂ)‖ ≤ M2 / ly ^ 2 := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_div, abs_of_pos (sq_pos_of_pos hly)]
    exact div_le_div_of_nonneg_right (hddP _ hx) (sq_nonneg ly)
  have h2 : ‖lam * ((P.derivative.eval (V / ly) / ly : ℝ) : ℂ)‖ ≤ M1 / ly ^ 2 := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_div, abs_of_pos hly]
    calc ‖lam‖ * (|P.derivative.eval (V / ly)| / ly)
        ≤ (1 / ly) * (M1 / ly) :=
          mul_le_mul hlam' (div_le_div_of_nonneg_right (hdP _ hx) hly.le)
            (div_nonneg (abs_nonneg _) hly.le) (by positivity)
      _ = M1 / ly ^ 2 := by ring
  refine (norm_add_le _ _).trans ?_
  rw [add_div]
  linarith
theorem contDiff_QQmPoly (P : Polynomial ℝ) (ly : ℝ) (ε α ν β w : ℂ) :
    ContDiff ℝ 1 (QQmPoly P ly ε α ν β w) := by
  have hF : ContDiff ℝ 1 (fun x : ℝ => ((P.derivative.eval (x / ly) : ℝ) : ℂ)) :=
    (contDiff_poly_ofReal P.derivative 1).comp (contDiff_id.div_const ly)
  have hI : ContDiff ℝ 1 (fun V : ℝ =>
      ∫ s in (0 : ℝ)..V, ((P.derivative.eval ((V - s) / ly) : ℝ) : ℂ) * Dker ε α ν β w s) := by
    have heq : (fun V : ℝ =>
          ∫ s in (0 : ℝ)..V, ((P.derivative.eval ((V - s) / ly) : ℝ) : ℂ) * Dker ε α ν β w s)
        = fun V : ℝ => ∫ s in (0 : ℝ)..V, Dker ε α ν β w s * ((P.derivative.eval ((V - s) / ly) : ℝ) : ℂ) := by
      funext V
      exact intervalIntegral.integral_congr fun s _ => mul_comm _ _
    rw [heq]
    exact contDiff_conv_sub hF (continuous_Dker ε α ν β w)
  unfold QQmPoly
  exact contDiff_const.mul (hF.add hI)
theorem hasDerivAt_QQmPoly (P : Polynomial ℝ) (ly : ℝ) (ε α ν β w : ℂ) (V : ℝ) :
    HasDerivAt (QQmPoly P ly ε α ν β w)
      (((1 / ly : ℝ) : ℂ) * (((P.derivative.derivative.eval (V / ly) / ly : ℝ) : ℂ)
        + Dker ε α ν β w V * ((P.derivative.eval 0 : ℝ) : ℂ)
        + ∫ s in (0 : ℝ)..V,
            Dker ε α ν β w s * ((P.derivative.derivative.eval ((V - s) / ly) / ly : ℝ) : ℂ))) V := by
  have hF : ContDiff ℝ 1 (fun x : ℝ => ((P.derivative.eval (x / ly) : ℝ) : ℂ)) :=
    (contDiff_poly_ofReal P.derivative 1).comp (contDiff_id.div_const ly)
  have h1 := hasDerivAt_poly_div P.derivative ly V
  have h2 := hasDerivAt_conv_sub hF (continuous_Dker ε α ν β w) V
  have hd : ∀ x : ℝ, deriv (fun y : ℝ => ((P.derivative.eval (y / ly) : ℝ) : ℂ)) x
      = ((P.derivative.derivative.eval (x / ly) / ly : ℝ) : ℂ) :=
    fun x => (hasDerivAt_poly_div P.derivative ly x).deriv
  have h2' : HasDerivAt (fun V : ℝ =>
        ∫ s in (0 : ℝ)..V, ((P.derivative.eval ((V - s) / ly) : ℝ) : ℂ) * Dker ε α ν β w s)
      (Dker ε α ν β w V * ((P.derivative.eval 0 : ℝ) : ℂ)
        + ∫ s in (0 : ℝ)..V,
            Dker ε α ν β w s * ((P.derivative.derivative.eval ((V - s) / ly) / ly : ℝ) : ℂ)) V := by
    have heq : (fun V : ℝ =>
          ∫ s in (0 : ℝ)..V, ((P.derivative.eval ((V - s) / ly) : ℝ) : ℂ) * Dker ε α ν β w s)
        = fun V : ℝ => ∫ s in (0 : ℝ)..V, Dker ε α ν β w s * ((P.derivative.eval ((V - s) / ly) : ℝ) : ℂ) := by
      funext x
      exact intervalIntegral.integral_congr fun s _ => mul_comm _ _
    rw [heq]
    refine h2.congr_deriv ?_
    simp only [zero_div, hd]
  have hfun : QQmPoly P ly ε α ν β w = fun V : ℝ =>
      ((1 / ly : ℝ) : ℂ) * (((P.derivative.eval (V / ly) : ℝ) : ℂ)
        + ∫ s in (0 : ℝ)..V, ((P.derivative.eval ((V - s) / ly) : ℝ) : ℂ) * Dker ε α ν β w s) := rfl
  rw [hfun]
  exact ((h1.add h2').const_mul _).congr_deriv (by ring)
theorem norm_deriv_QQmPoly_le {P : Polynomial ℝ} {M1 M2 ρ ly : ℝ}
    (hM1 : 0 ≤ M1) (hM2 : 0 ≤ M2)
    (hdP : ∀ x ∈ Set.Icc (0 : ℝ) 1, |P.derivative.eval x| ≤ M1)
    (hddP : ∀ x ∈ Set.Icc (0 : ℝ) 1, |P.derivative.derivative.eval x| ≤ M2)
    (hly : 0 < ly) (hρ : 0 < ρ) (hρly : ρ * ly ≤ 1 / 100)
    {ε α ν β w : ℂ} (hε : ‖ε‖ ≤ 6 * ρ) (hα : ‖α‖ ≤ ρ) (hν : ‖ν‖ ≤ ρ) (hβ : ‖β‖ ≤ ρ)
    (hw : ‖w‖ ≤ ρ) {V : ℝ} (hV : V ∈ Set.Icc 0 ly) :
    ‖deriv (QQmPoly P ly ε α ν β w) V‖ ≤ (2 * M2 + M1) / ly ^ 2 := by
  have hx : V / ly ∈ Set.Icc (0 : ℝ) 1 := ⟨div_nonneg hV.1 hly.le, (div_le_one hly).2 hV.2⟩
  have h0 : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have hρV : ρ * V ≤ 1 / 100 := (mul_le_mul_of_nonneg_left hV.2 hρ.le).trans hρly
  have hρ' : ρ ≤ (1 / 100) / ly := (le_div_iff₀ hly).2 hρly
  rw [(hasDerivAt_QQmPoly P ly ε α ν β w V).deriv]
  have h1 : ‖((P.derivative.derivative.eval (V / ly) / ly : ℝ) : ℂ)‖ ≤ M2 / ly := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_div, abs_of_pos hly]
    exact div_le_div_of_nonneg_right (hddP _ hx) hly.le
  have h2 : ‖Dker ε α ν β w V * ((P.derivative.eval 0 : ℝ) : ℂ)‖ ≤ M1 / ly := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    have hD := norm_Dker_le hρ hρly hε hα hν hβ hw hV
    calc ‖Dker ε α ν β w V‖ * |P.derivative.eval 0|
        ≤ (20 * ρ) * M1 := mul_le_mul hD (hdP 0 h0) (abs_nonneg _) (by positivity)
      _ ≤ (20 * ((1 / 100) / ly)) * M1 :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hρ' (by norm_num)) hM1
      _ ≤ M1 / ly := by
          have : 0 ≤ M1 / ly := div_nonneg hM1 hly.le
          have e : 20 * ((1 / 100) / ly) * M1 = (1 / 5) * (M1 / ly) := by ring
          linarith
  have h3 : ‖∫ s in (0 : ℝ)..V,
      Dker ε α ν β w s * ((P.derivative.derivative.eval ((V - s) / ly) / ly : ℝ) : ℂ)‖
      ≤ M2 / ly := by
    have hint : ‖∫ s in (0 : ℝ)..V,
        Dker ε α ν β w s * ((P.derivative.derivative.eval ((V - s) / ly) / ly : ℝ) : ℂ)‖
        ≤ (20 * ρ) * (M2 / ly) * |V - 0| := by
      refine intervalIntegral.norm_integral_le_of_norm_le_const fun s hs => ?_
      rw [Set.uIoc_of_le hV.1] at hs
      have hxs : (V - s) / ly ∈ Set.Icc (0 : ℝ) 1 :=
        ⟨div_nonneg (by linarith [hs.2]) hly.le, (div_le_one hly).2 (by linarith [hs.1, hV.2])⟩
      have hD := norm_Dker_le hρ hρly hε hα hν hβ hw ⟨hs.1.le, hs.2.trans hV.2⟩
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_div, abs_of_pos hly]
      exact mul_le_mul hD (div_le_div_of_nonneg_right (hddP _ hxs) hly.le)
        (div_nonneg (abs_nonneg _) hly.le) (by positivity)
    rw [sub_zero, abs_of_nonneg hV.1] at hint
    have hM2ly : 0 ≤ M2 / ly := div_nonneg hM2 hly.le
    calc _ ≤ 20 * ρ * (M2 / ly) * V := hint
      _ = 20 * (ρ * V) * (M2 / ly) := by ring
      _ ≤ 20 * (1 / 100) * (M2 / ly) := mul_le_mul_of_nonneg_right (by linarith) hM2ly
      _ ≤ M2 / ly := by linarith
  have hsum : ‖((P.derivative.derivative.eval (V / ly) / ly : ℝ) : ℂ)
        + Dker ε α ν β w V * ((P.derivative.eval 0 : ℝ) : ℂ)
        + ∫ s in (0 : ℝ)..V,
            Dker ε α ν β w s * ((P.derivative.derivative.eval ((V - s) / ly) / ly : ℝ) : ℂ)‖
      ≤ (2 * M2 + M1) / ly := by
    have t1 := norm_add_le
      (((P.derivative.derivative.eval (V / ly) / ly : ℝ) : ℂ)
        + Dker ε α ν β w V * ((P.derivative.eval 0 : ℝ) : ℂ))
      (∫ s in (0 : ℝ)..V,
        Dker ε α ν β w s * ((P.derivative.derivative.eval ((V - s) / ly) / ly : ℝ) : ℂ))
    have t2 := norm_add_le
      ((P.derivative.derivative.eval (V / ly) / ly : ℝ) : ℂ)
      (Dker ε α ν β w V * ((P.derivative.eval 0 : ℝ) : ℂ))
    have e : M2 / ly + M1 / ly + M2 / ly = (2 * M2 + M1) / ly := by ring
    linarith
  rw [norm_mul, Complex.norm_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / ly)]
  calc 1 / ly * ‖_‖ ≤ 1 / ly * ((2 * M2 + M1) / ly) :=
        mul_le_mul_of_nonneg_left hsum (by positivity)
    _ = (2 * M2 + M1) / ly ^ 2 := by ring
theorem contDiff_HAAm (t : MarkTerm) (ly : ℝ) (lam : ℂ) : ContDiff ℝ 1 (HAAm t ly lam) := by
  have hk : Continuous (fun v : ℝ =>
      ((1 / ly : ℝ) : ℂ) * ((t.kh.eval (v / ly) : ℝ) : ℂ) * exp (-lam * (v : ℂ))) := by
    have h1 : Continuous (fun v : ℝ => ((t.kh.eval (v / ly) : ℝ) : ℂ)) :=
      Complex.continuous_ofReal.comp (t.kh.continuous.comp (continuous_id.div_const ly))
    exact (continuous_const.mul h1).mul (by fun_prop)
  exact contDiff_conv_sub (contDiff_AAmPoly t.q ly lam) hk
theorem hasDerivAt_HAAm (t : MarkTerm) (ly : ℝ) (lam : ℂ) (V : ℝ) :
    HasDerivAt (HAAm t ly lam)
      (((1 / ly : ℝ) : ℂ) * ((t.kh.eval (V / ly) : ℝ) : ℂ) * exp (-lam * (V : ℂ))
          * AAmPoly t.q ly lam 0
        + ∫ v in (0 : ℝ)..V,
            (((1 / ly : ℝ) : ℂ) * ((t.kh.eval (v / ly) : ℝ) : ℂ) * exp (-lam * (v : ℂ)))
              * deriv (AAmPoly t.q ly lam) (V - v)) V := by
  have hk : Continuous (fun v : ℝ =>
      ((1 / ly : ℝ) : ℂ) * ((t.kh.eval (v / ly) : ℝ) : ℂ) * exp (-lam * (v : ℂ))) := by
    have h1 : Continuous (fun v : ℝ => ((t.kh.eval (v / ly) : ℝ) : ℂ)) :=
      Complex.continuous_ofReal.comp (t.kh.continuous.comp (continuous_id.div_const ly))
    exact (continuous_const.mul h1).mul (by fun_prop)
  exact hasDerivAt_conv_sub (contDiff_AAmPoly t.q ly lam) hk V
theorem norm_exp_neg_lam_le_two {ly : ℝ} {lam : ℂ} (hlam : ‖lam‖ * ly ≤ 1 / 2)
    {v : ℝ} (hv : v ∈ Set.Icc 0 ly) : ‖exp (-lam * (v : ℂ))‖ ≤ 2 := by
  refine norm_exp_le_two_of_norm_le ?_
  rw [norm_mul, norm_neg, Complex.norm_of_nonneg hv.1]
  exact (mul_le_mul_of_nonneg_left hv.2 (norm_nonneg lam)).trans hlam
theorem norm_HAAm_le (t : MarkTerm) {ly : ℝ} (hly : 0 < ly) {lam : ℂ} (hlam : ‖lam‖ * ly ≤ 1 / 2)
    {V : ℝ} (hV : V ∈ Set.Icc 0 ly) :
    ‖HAAm t ly lam V‖ ≤ 2 * t.K0 * (t.M0 + t.M1) / ly := by
  have hlam1 : ‖lam‖ * ly ≤ 1 := by linarith
  have hint : ‖HAAm t ly lam V‖ ≤ (1 / ly) * t.K0 * 2 * ((t.M0 + t.M1) / ly) * |V - 0| := by
    unfold HAAm
    refine intervalIntegral.norm_integral_le_of_norm_le_const fun v hv => ?_
    rw [Set.uIoc_of_le hV.1] at hv
    have hv' : v ∈ Set.Icc 0 ly := ⟨hv.1.le, hv.2.trans hV.2⟩
    have hVv : V - v ∈ Set.Icc 0 ly := ⟨by linarith [hv.2], by linarith [hv.1, hV.2]⟩
    have htv : v / ly ∈ Set.Icc (0 : ℝ) 1 := ⟨div_nonneg hv'.1 hly.le, (div_le_one hly).2 hv'.2⟩
    have hA := norm_AAmPoly_le t.M0_nonneg t.M1_nonneg t.q_bound t.dq_bound hly hlam1 hVv
    have hE := norm_exp_neg_lam_le_two hlam hv'
    rw [norm_mul, norm_mul, norm_mul,
      Complex.norm_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / ly),
      Complex.norm_real, Real.norm_eq_abs]
    have h12 : (1 / ly) * |t.kh.eval (v / ly)| * ‖exp (-lam * (v : ℂ))‖ ≤ (1 / ly) * t.K0 * 2 :=
      mul_le_mul (mul_le_mul_of_nonneg_left (t.kh_bound _ htv) (by positivity))
        hE (norm_nonneg _) (mul_nonneg (by positivity) t.K0_nonneg)
    exact mul_le_mul h12 hA (norm_nonneg _)
      (mul_nonneg (mul_nonneg (by positivity) t.K0_nonneg) (by norm_num))
  rw [sub_zero, abs_of_nonneg hV.1] at hint
  have hc0 : 0 ≤ (1 / ly) * t.K0 * 2 * ((t.M0 + t.M1) / ly) :=
    mul_nonneg (mul_nonneg (mul_nonneg (by positivity) t.K0_nonneg) (by norm_num))
      (div_nonneg (add_nonneg t.M0_nonneg t.M1_nonneg) hly.le)
  calc ‖HAAm t ly lam V‖ ≤ (1 / ly) * t.K0 * 2 * ((t.M0 + t.M1) / ly) * V := hint
    _ ≤ (1 / ly) * t.K0 * 2 * ((t.M0 + t.M1) / ly) * ly := mul_le_mul_of_nonneg_left hV.2 hc0
    _ = 2 * t.K0 * (t.M0 + t.M1) / ly := by field_simp
theorem norm_deriv_HAAm_le (t : MarkTerm) {ly : ℝ} (hly : 0 < ly) {lam : ℂ}
    (hlam : ‖lam‖ * ly ≤ 1 / 2) {V : ℝ} (hV : V ∈ Set.Icc 0 ly) :
    ‖deriv (HAAm t ly lam) V‖ ≤ 2 * t.K0 * (t.M0 + 2 * t.M1 + t.M2) / ly ^ 2 := by
  have hlam1 : ‖lam‖ * ly ≤ 1 := by linarith
  have h0 : (0 : ℝ) ∈ Set.Icc 0 ly := ⟨le_rfl, hly.le⟩
  have htV : V / ly ∈ Set.Icc (0 : ℝ) 1 := ⟨div_nonneg hV.1 hly.le, (div_le_one hly).2 hV.2⟩
  rw [(hasDerivAt_HAAm t ly lam V).deriv]
  have h1 : ‖((1 / ly : ℝ) : ℂ) * ((t.kh.eval (V / ly) : ℝ) : ℂ) * exp (-lam * (V : ℂ))
        * AAmPoly t.q ly lam 0‖ ≤ 2 * t.K0 * (t.M0 + t.M1) / ly ^ 2 := by
    rw [norm_mul, norm_mul, norm_mul,
      Complex.norm_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / ly),
      Complex.norm_real, Real.norm_eq_abs]
    have hE := norm_exp_neg_lam_le_two hlam hV
    have hA := norm_AAmPoly_le t.M0_nonneg t.M1_nonneg t.q_bound t.dq_bound hly hlam1 h0
    have h12 : (1 / ly) * |t.kh.eval (V / ly)| * ‖exp (-lam * (V : ℂ))‖ ≤ (1 / ly) * t.K0 * 2 :=
      mul_le_mul (mul_le_mul_of_nonneg_left (t.kh_bound _ htV) (by positivity))
        hE (norm_nonneg _) (mul_nonneg (by positivity) t.K0_nonneg)
    calc _ ≤ (1 / ly) * t.K0 * 2 * ((t.M0 + t.M1) / ly) :=
          mul_le_mul h12 hA (norm_nonneg _)
            (mul_nonneg (mul_nonneg (by positivity) t.K0_nonneg) (by norm_num))
      _ = 2 * t.K0 * (t.M0 + t.M1) / ly ^ 2 := by ring
  have h2 : ‖∫ v in (0 : ℝ)..V,
        (((1 / ly : ℝ) : ℂ) * ((t.kh.eval (v / ly) : ℝ) : ℂ) * exp (-lam * (v : ℂ)))
          * deriv (AAmPoly t.q ly lam) (V - v)‖ ≤ 2 * t.K0 * (t.M2 + t.M1) / ly ^ 2 := by
    have hint : ‖∫ v in (0 : ℝ)..V,
          (((1 / ly : ℝ) : ℂ) * ((t.kh.eval (v / ly) : ℝ) : ℂ) * exp (-lam * (v : ℂ)))
            * deriv (AAmPoly t.q ly lam) (V - v)‖
        ≤ (1 / ly) * t.K0 * 2 * ((t.M2 + t.M1) / ly ^ 2) * |V - 0| := by
      refine intervalIntegral.norm_integral_le_of_norm_le_const fun v hv => ?_
      rw [Set.uIoc_of_le hV.1] at hv
      have hv' : v ∈ Set.Icc 0 ly := ⟨hv.1.le, hv.2.trans hV.2⟩
      have hVv : V - v ∈ Set.Icc 0 ly := ⟨by linarith [hv.2], by linarith [hv.1, hV.2]⟩
      have htv : v / ly ∈ Set.Icc (0 : ℝ) 1 := ⟨div_nonneg hv'.1 hly.le, (div_le_one hly).2 hv'.2⟩
      have hE := norm_exp_neg_lam_le_two hlam hv'
      have hdA := norm_deriv_AAmPoly_le t.dq_bound t.ddq_bound hly hlam1 hVv
      rw [norm_mul, norm_mul, norm_mul,
        Complex.norm_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / ly),
        Complex.norm_real, Real.norm_eq_abs]
      have h12 : (1 / ly) * |t.kh.eval (v / ly)| * ‖exp (-lam * (v : ℂ))‖ ≤ (1 / ly) * t.K0 * 2 :=
        mul_le_mul (mul_le_mul_of_nonneg_left (t.kh_bound _ htv) (by positivity))
          hE (norm_nonneg _) (mul_nonneg (by positivity) t.K0_nonneg)
      exact mul_le_mul h12 hdA (norm_nonneg _)
        (mul_nonneg (mul_nonneg (by positivity) t.K0_nonneg) (by norm_num))
    rw [sub_zero, abs_of_nonneg hV.1] at hint
    have hc0 : 0 ≤ (1 / ly) * t.K0 * 2 * ((t.M2 + t.M1) / ly ^ 2) :=
      mul_nonneg (mul_nonneg (mul_nonneg (by positivity) t.K0_nonneg) (by norm_num))
        (div_nonneg (add_nonneg t.M2_nonneg t.M1_nonneg) (sq_nonneg ly))
    calc _ ≤ (1 / ly) * t.K0 * 2 * ((t.M2 + t.M1) / ly ^ 2) * V := hint
      _ ≤ (1 / ly) * t.K0 * 2 * ((t.M2 + t.M1) / ly ^ 2) * ly := mul_le_mul_of_nonneg_left hV.2 hc0
      _ = 2 * t.K0 * (t.M2 + t.M1) / ly ^ 2 := by field_simp
  refine (norm_add_le _ _).trans ?_
  have e : 2 * t.K0 * (t.M0 + t.M1) / ly ^ 2 + 2 * t.K0 * (t.M2 + t.M1) / ly ^ 2
      = 2 * t.K0 * (t.M0 + 2 * t.M1 + t.M2) / ly ^ 2 := by ring
  linarith
theorem contDiff_HQQm (t : MarkTerm) (ly : ℝ) (ε α ν β w : ℂ) :
    ContDiff ℝ 1 (HQQm t ly ε α ν β w) := by
  have hk : Continuous (fun v : ℝ =>
      ((1 / ly : ℝ) : ℂ) * ((t.kh.eval (v / ly) : ℝ) : ℂ) * (1 - msh ε α ν β w v)) := by
    have h1 : Continuous (fun v : ℝ => ((t.kh.eval (v / ly) : ℝ) : ℂ)) :=
      Complex.continuous_ofReal.comp (t.kh.continuous.comp (continuous_id.div_const ly))
    have h2 : Continuous (fun v : ℝ => 1 - msh ε α ν β w v) :=
      continuous_const.sub (contDiff_msh ε α ν β w 1).continuous
    exact (continuous_const.mul h1).mul h2
  exact contDiff_conv_sub (contDiff_QQmPoly t.q ly ε α ν β w) hk
theorem hasDerivAt_HQQm (t : MarkTerm) (ly : ℝ) (ε α ν β w : ℂ) (V : ℝ) :
    HasDerivAt (HQQm t ly ε α ν β w)
      (((1 / ly : ℝ) : ℂ) * ((t.kh.eval (V / ly) : ℝ) : ℂ) * (1 - msh ε α ν β w V)
          * QQmPoly t.q ly ε α ν β w 0
        + ∫ v in (0 : ℝ)..V,
            (((1 / ly : ℝ) : ℂ) * ((t.kh.eval (v / ly) : ℝ) : ℂ) * (1 - msh ε α ν β w v))
              * deriv (QQmPoly t.q ly ε α ν β w) (V - v)) V := by
  have hk : Continuous (fun v : ℝ =>
      ((1 / ly : ℝ) : ℂ) * ((t.kh.eval (v / ly) : ℝ) : ℂ) * (1 - msh ε α ν β w v)) := by
    have h1 : Continuous (fun v : ℝ => ((t.kh.eval (v / ly) : ℝ) : ℂ)) :=
      Complex.continuous_ofReal.comp (t.kh.continuous.comp (continuous_id.div_const ly))
    have h2 : Continuous (fun v : ℝ => 1 - msh ε α ν β w v) :=
      continuous_const.sub (contDiff_msh ε α ν β w 1).continuous
    exact (continuous_const.mul h1).mul h2
  exact hasDerivAt_conv_sub (contDiff_QQmPoly t.q ly ε α ν β w) hk V
theorem norm_HQQm_le (t : MarkTerm) {ρ ly : ℝ} (hly : 0 < ly) (hρ : 0 < ρ)
    (hρly : ρ * ly ≤ 1 / 100) {ε α ν β w : ℂ} (hε : ‖ε‖ ≤ 6 * ρ) (hα : ‖α‖ ≤ ρ)
    (hν : ‖ν‖ ≤ ρ) (hβ : ‖β‖ ≤ ρ) (hw : ‖w‖ ≤ ρ) {V : ℝ} (hV : V ∈ Set.Icc 0 ly) :
    ‖HQQm t ly ε α ν β w V‖ ≤ 20 * t.K0 * t.M1 / ly := by
  have hint : ‖HQQm t ly ε α ν β w V‖ ≤ (1 / ly) * t.K0 * 10 * (2 * t.M1 / ly) * |V - 0| := by
    unfold HQQm
    refine intervalIntegral.norm_integral_le_of_norm_le_const fun v hv => ?_
    rw [Set.uIoc_of_le hV.1] at hv
    have hv' : v ∈ Set.Icc 0 ly := ⟨hv.1.le, hv.2.trans hV.2⟩
    have hVv : V - v ∈ Set.Icc 0 ly := ⟨by linarith [hv.2], by linarith [hv.1, hV.2]⟩
    have htv : v / ly ∈ Set.Icc (0 : ℝ) 1 := ⟨div_nonneg hv'.1 hly.le, (div_le_one hly).2 hv'.2⟩
    have hT := norm_one_sub_msh_le_ten hρ hρly hε hα hν hβ hw hv'
    have hQ := norm_QQmPoly_le t.M1_nonneg t.dq_bound hly hρ hρly hε hα hν hβ hw hVv
    rw [norm_mul, norm_mul, norm_mul,
      Complex.norm_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / ly),
      Complex.norm_real, Real.norm_eq_abs]
    have h12 : (1 / ly) * |t.kh.eval (v / ly)| * ‖1 - msh ε α ν β w v‖ ≤ (1 / ly) * t.K0 * 10 :=
      mul_le_mul (mul_le_mul_of_nonneg_left (t.kh_bound _ htv) (by positivity))
        hT (norm_nonneg _) (mul_nonneg (by positivity) t.K0_nonneg)
    exact mul_le_mul h12 hQ (norm_nonneg _)
      (mul_nonneg (mul_nonneg (by positivity) t.K0_nonneg) (by norm_num))
  rw [sub_zero, abs_of_nonneg hV.1] at hint
  have hc0 : 0 ≤ (1 / ly) * t.K0 * 10 * (2 * t.M1 / ly) :=
    mul_nonneg (mul_nonneg (mul_nonneg (by positivity) t.K0_nonneg) (by norm_num))
      (div_nonneg (mul_nonneg (by norm_num) t.M1_nonneg) hly.le)
  calc ‖HQQm t ly ε α ν β w V‖ ≤ (1 / ly) * t.K0 * 10 * (2 * t.M1 / ly) * V := hint
    _ ≤ (1 / ly) * t.K0 * 10 * (2 * t.M1 / ly) * ly := mul_le_mul_of_nonneg_left hV.2 hc0
    _ = 20 * t.K0 * t.M1 / ly := by field_simp; ring
theorem norm_deriv_HQQm_le (t : MarkTerm) {ρ ly : ℝ} (hly : 0 < ly) (hρ : 0 < ρ)
    (hρly : ρ * ly ≤ 1 / 100) {ε α ν β w : ℂ} (hε : ‖ε‖ ≤ 6 * ρ) (hα : ‖α‖ ≤ ρ)
    (hν : ‖ν‖ ≤ ρ) (hβ : ‖β‖ ≤ ρ) (hw : ‖w‖ ≤ ρ) {V : ℝ} (hV : V ∈ Set.Icc 0 ly) :
    ‖deriv (HQQm t ly ε α ν β w) V‖ ≤ 10 * t.K0 * (3 * t.M1 + 2 * t.M2) / ly ^ 2 := by
  have h0 : (0 : ℝ) ∈ Set.Icc 0 ly := ⟨le_rfl, hly.le⟩
  have htV : V / ly ∈ Set.Icc (0 : ℝ) 1 := ⟨div_nonneg hV.1 hly.le, (div_le_one hly).2 hV.2⟩
  rw [(hasDerivAt_HQQm t ly ε α ν β w V).deriv]
  have h1 : ‖((1 / ly : ℝ) : ℂ) * ((t.kh.eval (V / ly) : ℝ) : ℂ) * (1 - msh ε α ν β w V)
        * QQmPoly t.q ly ε α ν β w 0‖ ≤ 20 * t.K0 * t.M1 / ly ^ 2 := by
    rw [norm_mul, norm_mul, norm_mul,
      Complex.norm_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / ly),
      Complex.norm_real, Real.norm_eq_abs]
    have hT := norm_one_sub_msh_le_ten hρ hρly hε hα hν hβ hw hV
    have hQ := norm_QQmPoly_le t.M1_nonneg t.dq_bound hly hρ hρly hε hα hν hβ hw h0
    have h12 : (1 / ly) * |t.kh.eval (V / ly)| * ‖1 - msh ε α ν β w V‖ ≤ (1 / ly) * t.K0 * 10 :=
      mul_le_mul (mul_le_mul_of_nonneg_left (t.kh_bound _ htV) (by positivity))
        hT (norm_nonneg _) (mul_nonneg (by positivity) t.K0_nonneg)
    calc _ ≤ (1 / ly) * t.K0 * 10 * (2 * t.M1 / ly) :=
          mul_le_mul h12 hQ (norm_nonneg _)
            (mul_nonneg (mul_nonneg (by positivity) t.K0_nonneg) (by norm_num))
      _ = 20 * t.K0 * t.M1 / ly ^ 2 := by ring
  have h2 : ‖∫ v in (0 : ℝ)..V,
        (((1 / ly : ℝ) : ℂ) * ((t.kh.eval (v / ly) : ℝ) : ℂ) * (1 - msh ε α ν β w v))
          * deriv (QQmPoly t.q ly ε α ν β w) (V - v)‖
      ≤ 10 * t.K0 * (2 * t.M2 + t.M1) / ly ^ 2 := by
    have hint : ‖∫ v in (0 : ℝ)..V,
          (((1 / ly : ℝ) : ℂ) * ((t.kh.eval (v / ly) : ℝ) : ℂ) * (1 - msh ε α ν β w v))
            * deriv (QQmPoly t.q ly ε α ν β w) (V - v)‖
        ≤ (1 / ly) * t.K0 * 10 * ((2 * t.M2 + t.M1) / ly ^ 2) * |V - 0| := by
      refine intervalIntegral.norm_integral_le_of_norm_le_const fun v hv => ?_
      rw [Set.uIoc_of_le hV.1] at hv
      have hv' : v ∈ Set.Icc 0 ly := ⟨hv.1.le, hv.2.trans hV.2⟩
      have hVv : V - v ∈ Set.Icc 0 ly := ⟨by linarith [hv.2], by linarith [hv.1, hV.2]⟩
      have htv : v / ly ∈ Set.Icc (0 : ℝ) 1 := ⟨div_nonneg hv'.1 hly.le, (div_le_one hly).2 hv'.2⟩
      have hT := norm_one_sub_msh_le_ten hρ hρly hε hα hν hβ hw hv'
      have hdQ := norm_deriv_QQmPoly_le t.M1_nonneg t.M2_nonneg t.dq_bound t.ddq_bound
        hly hρ hρly hε hα hν hβ hw hVv
      rw [norm_mul, norm_mul, norm_mul,
        Complex.norm_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / ly),
        Complex.norm_real, Real.norm_eq_abs]
      have h12 : (1 / ly) * |t.kh.eval (v / ly)| * ‖1 - msh ε α ν β w v‖ ≤ (1 / ly) * t.K0 * 10 :=
        mul_le_mul (mul_le_mul_of_nonneg_left (t.kh_bound _ htv) (by positivity))
          hT (norm_nonneg _) (mul_nonneg (by positivity) t.K0_nonneg)
      exact mul_le_mul h12 hdQ (norm_nonneg _)
        (mul_nonneg (mul_nonneg (by positivity) t.K0_nonneg) (by norm_num))
    rw [sub_zero, abs_of_nonneg hV.1] at hint
    have hc0 : 0 ≤ (1 / ly) * t.K0 * 10 * ((2 * t.M2 + t.M1) / ly ^ 2) :=
      mul_nonneg (mul_nonneg (mul_nonneg (by positivity) t.K0_nonneg) (by norm_num))
        (div_nonneg (by linarith [t.M1_nonneg, t.M2_nonneg]) (sq_nonneg ly))
    calc _ ≤ (1 / ly) * t.K0 * 10 * ((2 * t.M2 + t.M1) / ly ^ 2) * V := hint
      _ ≤ (1 / ly) * t.K0 * 10 * ((2 * t.M2 + t.M1) / ly ^ 2) * ly := mul_le_mul_of_nonneg_left hV.2 hc0
      _ = 10 * t.K0 * (2 * t.M2 + t.M1) / ly ^ 2 := by field_simp
  refine (norm_add_le _ _).trans ?_
  have e : 20 * t.K0 * t.M1 / ly ^ 2 + 10 * t.K0 * (2 * t.M2 + t.M1) / ly ^ 2
      = 10 * t.K0 * (3 * t.M1 + 2 * t.M2) / ly ^ 2 := by ring
  linarith
def GAPoly (P : Polynomial ℝ) (ly : ℝ) (lam : ℂ) (V v : ℝ) : ℂ :=
  exp (-lam * (v : ℂ)) * ((P.eval ((V - v) / ly) : ℝ) : ℂ)
def GAPoly1 (P : Polynomial ℝ) (ly : ℝ) (lam : ℂ) (V v : ℝ) : ℂ :=
  -lam * exp (-lam * (v : ℂ)) * ((P.eval ((V - v) / ly) : ℝ) : ℂ)
    + exp (-lam * (v : ℂ)) * ((-(P.derivative.eval ((V - v) / ly) / ly) : ℝ) : ℂ)
def GAPoly2 (P : Polynomial ℝ) (ly : ℝ) (lam : ℂ) (V v : ℝ) : ℂ :=
  exp (-lam * (v : ℂ)) * (lam ^ 2 * ((P.eval ((V - v) / ly) : ℝ) : ℂ)
    + 2 * lam * ((P.derivative.eval ((V - v) / ly) / ly : ℝ) : ℂ)
    + ((P.derivative.derivative.eval ((V - v) / ly) / ly ^ 2 : ℝ) : ℂ))
theorem hasDerivAt_poly_sub_div (P : Polynomial ℝ) (ly V v : ℝ) :
    HasDerivAt (fun v : ℝ => ((P.eval ((V - v) / ly) : ℝ) : ℂ))
      ((-(P.derivative.eval ((V - v) / ly) / ly) : ℝ) : ℂ) v := by
  have h1 : HasDerivAt (fun v : ℝ => (V - v) / ly) (-1 / ly) v := by
    simpa using ((hasDerivAt_id' v).const_sub V).div_const ly
  have h0 : HasDerivAt (fun v : ℝ => P.eval ((V - v) / ly))
      (P.derivative.eval ((V - v) / ly) * (-1 / ly)) v := by
    simpa [Function.comp_def] using (Polynomial.hasDerivAt P ((V - v) / ly)).comp v h1
  exact (h0.congr_deriv (by ring)).ofReal_comp
theorem hasDerivAt_GAPoly (P : Polynomial ℝ) (ly : ℝ) (lam : ℂ) (V v : ℝ) :
    HasDerivAt (GAPoly P ly lam V) (GAPoly1 P ly lam V v) v :=
  (AQ.hasDerivAt_expNeg lam v).mul (hasDerivAt_poly_sub_div P ly V v)
theorem hasDerivAt_GAPoly1 (P : Polynomial ℝ) (ly : ℝ) (lam : ℂ) (V v : ℝ) :
    HasDerivAt (GAPoly1 P ly lam V) (GAPoly2 P ly lam V v) v := by
  have h1 := ((AQ.hasDerivAt_expNeg lam v).const_mul (-lam)).mul (hasDerivAt_poly_sub_div P ly V v)
  have h2_in : HasDerivAt (fun v : ℝ => ((-(P.derivative.eval ((V - v) / ly) / ly) : ℝ) : ℂ))
      (((P.derivative.derivative.eval ((V - v) / ly) / ly ^ 2 : ℝ) : ℂ)) v := by
    have ha := ((hasDerivAt_poly_sub_div P.derivative ly V v).div_const (ly : ℂ)).neg
    refine (ha.congr_of_eventuallyEq (Filter.Eventually.of_forall fun x => ?_)).congr_deriv ?_
    · simp only [Pi.neg_apply]; push_cast; ring
    · push_cast; ring
  have h2 := (AQ.hasDerivAt_expNeg lam v).mul h2_in
  have e : GAPoly1 P ly lam V = fun v : ℝ =>
      -lam * exp (-lam * (v : ℂ)) * ((P.eval ((V - v) / ly) : ℝ) : ℂ)
        + exp (-lam * (v : ℂ)) * ((-(P.derivative.eval ((V - v) / ly) / ly) : ℝ) : ℂ) := rfl
  rw [e]
  refine (h1.add h2).congr_deriv ?_
  unfold GAPoly2
  push_cast
  ring
theorem contDiff_GAPoly (P : Polynomial ℝ) (ly : ℝ) (lam : ℂ) (V : ℝ) :
    ContDiff ℝ 2 (GAPoly P ly lam V) := by
  have h1 : ContDiff ℝ 2 (fun v : ℝ => (v : ℂ)) := Complex.ofRealCLM.contDiff
  have h2 : ContDiff ℝ 2 (fun v : ℝ => exp (-lam * (v : ℂ))) :=
    Complex.contDiff_exp.comp (contDiff_const.mul h1)
  have h3 : ContDiff ℝ 2 (fun v : ℝ => ((P.eval ((V - v) / ly) : ℝ) : ℂ)) :=
    h1.comp ((T2D.poly_contDiff P 2).comp ((contDiff_const.sub contDiff_id).div_const ly))
  exact h2.mul h3
theorem AAnPoly_eq (P : Polynomial ℝ) {y : ℝ} (hy : 1 < y) (lam : ℂ) {n : ℕ} (hn : 1 ≤ n) :
    AAnPoly P y lam n
      = ∑ a ∈ (Finset.Icc 1 ⌊y / n⌋₊).filter (fun a => Nat.Coprime a n),
          (((μ a : ℝ) / a : ℝ) : ℂ) * GAPoly P (Real.log y) lam (Real.log (y / n)) (Real.log a) := by
  unfold AAnPoly GAPoly
  refine Finset.sum_congr rfl fun a ha => ?_
  have ha1 : 1 ≤ a := (Finset.mem_Icc.mp (Finset.mem_filter.mp ha).1).1
  have ha0 : (0 : ℝ) < a := by exact_mod_cast ha1
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hy0 : 0 < y := by linarith
  have haC : (a : ℂ) ≠ 0 := by exact_mod_cast ha0.ne'
  have e1 : (a : ℂ) ^ (-1 - lam) = (a : ℂ)⁻¹ * exp (-lam * ((Real.log a : ℝ) : ℂ)) := by
    rw [show (-1 - lam : ℂ) = -1 + -lam by ring, Complex.cpow_add _ _ haC, Complex.cpow_neg_one,
      Complex.cpow_def_of_ne_zero haC, Complex.natCast_log]
    congr 2; ring
  have e2 : Real.log (y / ((n * a : ℕ) : ℝ)) = Real.log (y / n) - Real.log a := by
    rw [Nat.cast_mul, ← div_div, Real.log_div (div_pos hy0 hn0).ne' ha0.ne']
  rw [e1, e2]
  push_cast
  ring
theorem AAnPoly_asymp {C₀ : ℝ} (hM : MobiusHyp C₀) (P : Polynomial ℝ) (hP0 : P.eval 0 = 0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ y : ℝ, 2 ≤ y → ∀ lam : ℂ, ‖lam‖ * Real.log y ≤ 1 / 10 →
      ∀ n : ℕ, 1 ≤ n → (n : ℝ) ≤ y →
        ‖AAnPoly P y lam n
            - (((n : ℝ) / φ n : ℝ) : ℂ) * AAmPoly P (Real.log y) lam (Real.log (y / n))‖
          ≤ C * errA y n := by
  obtain ⟨A, hA0, hA⟩ := mobius_moment_cplx hM
  obtain ⟨M0, hM0, hP⟩ := T2D.exists_bound_Icc_one (fun x => P.eval x) P.continuous
  obtain ⟨M1, hM1, hdP⟩ := T2D.exists_bound_Icc_one (fun x => P.derivative.eval x) P.derivative.continuous
  obtain ⟨M2, hM2, hddP⟩ := T2D.exists_bound_Icc_one (fun x => P.derivative.derivative.eval x)
    P.derivative.derivative.continuous
  set B : ℝ := 2 * (M0 + M1 + M2) with hB_def
  have hB0 : 0 ≤ B := by positivity
  refine ⟨A * B, mul_nonneg hA0 hB0, fun y hy lam hlam n hn hny => ?_⟩
  have hy0 : 0 < y := by linarith
  have hly : 0 < Real.log y := Real.log_pos (by linarith)
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hz : 1 ≤ y / n := (one_le_div hn0).mpr hny
  have hV : Real.log (y / n) ∈ Set.Icc 0 (Real.log y) :=
    ⟨Real.log_nonneg hz, Real.log_le_log (by positivity)
      (div_le_self hy0.le (by exact_mod_cast hn))⟩
  have hlamn : ‖lam‖ ≤ (1 / 10) / Real.log y := (le_div_iff₀ hly).2 hlam
  have hlam1 : ‖lam‖ * Real.log y ≤ 1 := by linarith
  have hGV : GAPoly P (Real.log y) lam (Real.log (y / n)) (Real.log (y / n)) = 0 := by
    unfold GAPoly; rw [sub_self, zero_div, hP0]; simp
  have hd1 : deriv (GAPoly P (Real.log y) lam (Real.log (y / n)))
      = GAPoly1 P (Real.log y) lam (Real.log (y / n)) :=
    funext fun v => (hasDerivAt_GAPoly P (Real.log y) lam (Real.log (y / n)) v).deriv
  have hd2 : ∀ v, deriv (deriv (GAPoly P (Real.log y) lam (Real.log (y / n)))) v
      = GAPoly2 P (Real.log y) lam (Real.log (y / n)) v :=
    fun v => by rw [hd1]; exact (hasDerivAt_GAPoly1 P (Real.log y) lam (Real.log (y / n)) v).deriv
  have hG0 : -(deriv (GAPoly P (Real.log y) lam (Real.log (y / n))) 0)
      = AAmPoly P (Real.log y) lam (Real.log (y / n)) := by
    rw [hd1]; unfold GAPoly1 AAmPoly
    simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero, sub_zero]
    push_cast; ring
  have hG0n : ‖deriv (GAPoly P (Real.log y) lam (Real.log (y / n))) 0‖ ≤ B / Real.log y := by
    have h1 : ‖AAmPoly P (Real.log y) lam (Real.log (y / n))‖ ≤ (M0 + M1) / Real.log y :=
      norm_AAmPoly_le hM0 hM1 hP hdP hly hlam1 hV
    rw [← norm_neg, hG0]
    refine h1.trans (div_le_div_of_nonneg_right ?_ hly.le)
    rw [hB_def]; linarith
  have hG2 : ∀ v ∈ Set.Icc 0 (Real.log (y / n)),
      ‖deriv (deriv (GAPoly P (Real.log y) lam (Real.log (y / n)))) v‖ ≤ B / Real.log y ^ 2 := by
    intro v hv
    rw [hd2 v]; unfold GAPoly2
    have hxv : (Real.log (y / n) - v) / Real.log y ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨div_nonneg (by linarith [hv.2]) hly.le, (div_le_one hly).2 (by linarith [hv.1, hV.2])⟩
    have hE := AQ.norm_expNeg_le hlam hv.1 (hv.2.trans hV.2)
    have h1 : ‖lam ^ 2 * ((P.eval ((Real.log (y / n) - v) / Real.log y) : ℝ) : ℂ)‖
        ≤ M0 / Real.log y ^ 2 := by
      rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs]
      have hsq : ‖lam‖ ^ 2 ≤ ((1 / 10) / Real.log y) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hlamn 2
      calc ‖lam‖ ^ 2 * |P.eval _| ≤ ((1 / 10) / Real.log y) ^ 2 * M0 :=
            mul_le_mul hsq (hP _ hxv) (abs_nonneg _) (by positivity)
        _ = (1 / 100) * (M0 / Real.log y ^ 2) := by ring
        _ ≤ M0 / Real.log y ^ 2 := by nlinarith [div_nonneg hM0 (sq_nonneg (Real.log y))]
    have h2 : ‖2 * lam * ((P.derivative.eval ((Real.log (y / n) - v) / Real.log y) / Real.log y : ℝ) : ℂ)‖
        ≤ M1 / Real.log y ^ 2 := by
      rw [norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_real, Real.norm_eq_abs, abs_div,
        abs_of_pos hly]
      calc 2 * ‖lam‖ * (|P.derivative.eval _| / Real.log y)
          ≤ 2 * ((1 / 10) / Real.log y) * (M1 / Real.log y) :=
            mul_le_mul (by linarith) (div_le_div_of_nonneg_right (hdP _ hxv) hly.le)
              (div_nonneg (abs_nonneg _) hly.le) (by positivity)
        _ = (1 / 5) * (M1 / Real.log y ^ 2) := by ring
        _ ≤ M1 / Real.log y ^ 2 := by nlinarith [div_nonneg hM1 (sq_nonneg (Real.log y))]
    have h3 : ‖((P.derivative.derivative.eval ((Real.log (y / n) - v) / Real.log y) / Real.log y ^ 2 : ℝ) : ℂ)‖
        ≤ M2 / Real.log y ^ 2 := by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_div, abs_of_pos (sq_pos_of_pos hly)]
      exact div_le_div_of_nonneg_right (hddP _ hxv) (sq_nonneg _)
    have h4 : ‖lam ^ 2 * ((P.eval ((Real.log (y / n) - v) / Real.log y) : ℝ) : ℂ)
          + 2 * lam * ((P.derivative.eval ((Real.log (y / n) - v) / Real.log y) / Real.log y : ℝ) : ℂ)
          + ((P.derivative.derivative.eval ((Real.log (y / n) - v) / Real.log y) / Real.log y ^ 2 : ℝ) : ℂ)‖
        ≤ (M0 + M1 + M2) / Real.log y ^ 2 := by
      have t1 := norm_add_le
        (lam ^ 2 * ((P.eval ((Real.log (y / n) - v) / Real.log y) : ℝ) : ℂ)
          + 2 * lam * ((P.derivative.eval ((Real.log (y / n) - v) / Real.log y) / Real.log y : ℝ) : ℂ))
        ((P.derivative.derivative.eval ((Real.log (y / n) - v) / Real.log y) / Real.log y ^ 2 : ℝ) : ℂ)
      have t2 := norm_add_le
        (lam ^ 2 * ((P.eval ((Real.log (y / n) - v) / Real.log y) : ℝ) : ℂ))
        (2 * lam * ((P.derivative.eval ((Real.log (y / n) - v) / Real.log y) / Real.log y : ℝ) : ℂ))
      have e : M0 / Real.log y ^ 2 + M1 / Real.log y ^ 2 + M2 / Real.log y ^ 2
          = (M0 + M1 + M2) / Real.log y ^ 2 := by ring
      linarith
    rw [norm_mul]
    calc ‖exp (-lam * (v : ℂ))‖ * ‖_‖
        ≤ (10 / 9) * ((M0 + M1 + M2) / Real.log y ^ 2) := mul_le_mul hE h4 (norm_nonneg _) (by norm_num)
      _ ≤ B / Real.log y ^ 2 := by
          rw [hB_def, ← mul_div_assoc]
          apply div_le_div_of_nonneg_right _ (sq_nonneg _)
          have : 0 ≤ M0 + M1 + M2 := by linarith
          linarith
  have key := hA n hn (y / n) hz (GAPoly P (Real.log y) lam (Real.log (y / n)))
    (contDiff_GAPoly P (Real.log y) lam (Real.log (y / n))) (B / Real.log y ^ 2) hG2
  rw [← AAnPoly_eq P (by linarith) lam hn, hGV, zero_mul, add_zero, hG0, mul_comm (AAmPoly _ _ _ _)] at key
  have hzr : (y / n) ^ (-(1 / 32) : ℝ) = ((n : ℝ) / y) ^ (1 / 32 : ℝ) := by
    rw [Real.rpow_neg (by positivity), ← Real.inv_rpow (by positivity), inv_div]
  rw [hzr] at key
  have hF : 0 < mobiusF (1 / 32) n := mobiusF_pos (by norm_num) n
  have hr : 0 ≤ ((n : ℝ) / y) ^ (1 / 32 : ℝ) := Real.rpow_nonneg (by positivity) _
  refine key.trans ?_
  unfold errA
  have h1 := mul_le_mul_of_nonneg_right hG0n hr
  calc A * mobiusF (1 / 32) n * (‖deriv (GAPoly P (Real.log y) lam (Real.log (y / n))) 0‖
        * ((n : ℝ) / y) ^ (1 / 32 : ℝ) + B / Real.log y ^ 2)
      ≤ A * mobiusF (1 / 32) n * (B / Real.log y * ((n : ℝ) / y) ^ (1 / 32 : ℝ) + B / Real.log y ^ 2) :=
        mul_le_mul_of_nonneg_left (by linarith) (mul_nonneg hA0 hF.le)
    _ = A * B * (mobiusF (1 / 32) n * (((n : ℝ) / y) ^ (1 / 32 : ℝ) / Real.log y + 1 / Real.log y ^ 2)) := by
        ring
theorem QQnPoly_eq_sum_LL (P : Polynomial ℝ) (y : ℝ) (ε α ν β w : ℂ) (n : ℕ) :
    QQnPoly P y ε α ν β w n
      = ∑ q₁ ∈ (Finset.Icc 1 ⌊y / n⌋₊).filter (fun q => Squarefree q ∧ Nat.Coprime q n),
          (∏ p ∈ q₁.primeFactors, (1 - taup ε α ν β w p)) / (q₁ : ℂ)
            * ((LLsum (fun x => P.eval x) y ((n : ℝ) * q₁) (n * q₁) 0 : ℝ) : ℂ) := by
  classical
  set N := ⌊y / n⌋₊ with hN
  set Fq : ℕ → ℕ → ℂ := fun q₁ l =>
      if Squarefree q₁ ∧ Nat.Coprime q₁ n ∧ Nat.Coprime l (n * q₁) then
        (∏ p ∈ q₁.primeFactors, (1 - taup ε α ν β w p)) / (q₁ : ℂ)
          * ((μ l : ℂ) / (l : ℂ)
              * ((P.eval (Real.log (y / ((n * q₁ * l : ℕ) : ℝ)) / Real.log y) : ℝ) : ℂ))
      else 0 with hFq
  have hR : ∑ q₁ ∈ (Finset.Icc 1 N).filter (fun q => Squarefree q ∧ Nat.Coprime q n),
          (∏ p ∈ q₁.primeFactors, (1 - taup ε α ν β w p)) / (q₁ : ℂ)
            * ((LLsum (fun x => P.eval x) y ((n : ℝ) * q₁) (n * q₁) 0 : ℝ) : ℂ)
      = ∑ q₁ ∈ Finset.Icc 1 N, ∑ l ∈ Finset.Icc 1 (N / q₁), Fq q₁ l := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun q₁ _ => ?_
    have hfl : ⌊y / ((n : ℝ) * q₁)⌋₊ = N / q₁ := by rw [← div_div, Nat.floor_div_natCast]
    split_ifs with hc
    · unfold LLsum
      rw [hfl, Complex.ofReal_sum, Finset.mul_sum, Finset.sum_filter]
      refine Finset.sum_congr rfl fun l _ => ?_
      simp only [hFq]
      split_ifs with hcl hcond hcond
      · simp only [pow_zero, mul_one]; push_cast; ring
      · exact absurd ⟨hc.1, hc.2, hcl⟩ hcond
      · exact absurd hcond.2.2 hcl
      · rfl
    · refine (Finset.sum_eq_zero fun l _ => ?_).symm
      simp only [hFq]
      split_ifs with hcond
      · exact absurd ⟨hcond.1, hcond.2.1⟩ hc
      · rfl
  have hL : QQnPoly P y ε α ν β w n = ∑ k ∈ Finset.Icc 1 N, ∑ d ∈ k.divisors, Fq d (k / d) := by
    unfold QQnPoly
    rw [← hN, Finset.sum_filter]
    refine Finset.sum_congr rfl fun k _ => ?_
    split_ifs with hc
    · by_cases hs : Squarefree k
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
        have hcond : Squarefree d ∧ Nat.Coprime d n ∧ Nat.Coprime (k / d) (n * d) :=
          ⟨hsd, hdn, Nat.Coprime.mul_right hen hcop.symm⟩
        simp only [hFq]
        split_ifs
        have hnk : n * d * (k / d) = n * k := by rw [mul_assoc, hdk']
        have hkC : (k : ℂ) = (d : ℂ) * ((k / d : ℕ) : ℂ) := by rw [← Nat.cast_mul, hdk']
        have hd0 : (d : ℂ) ≠ 0 := by
          have : d ≠ 0 := fun h => hk0 (by rw [h] at hdk; exact Nat.eq_zero_of_zero_dvd hdk)
          exact_mod_cast this
        have he0 : ((k / d : ℕ) : ℂ) ≠ 0 := by
          have : k / d ≠ 0 := fun h => hk0 (by rw [← hdk', h, mul_zero])
          exact_mod_cast this
        rw [hnk, hkC]
        field_simp
      · rw [ArithmeticFunction.moebius_eq_zero_of_not_squarefree hs]
        simp only [Int.cast_zero, zero_mul, zero_div]
        refine (Finset.sum_eq_zero fun d hd => ?_).symm
        simp only [hFq]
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
    · refine (Finset.sum_eq_zero fun d hd => ?_).symm
      simp only [hFq]
      split_ifs with hcond
      · exfalso
        have hdk' : d * (k / d) = k := Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors hd)
        apply hc
        rw [← hdk']
        exact Nat.Coprime.mul_left hcond.2.1 (Nat.Coprime.coprime_mul_right_right hcond.2.2)
      · rfl
  rw [hL, hR]
  exact AQ.sum_Icc_sum_divisors N Fq
theorem QQnPoly_main_eq (P : Polynomial ℝ) {y : ℝ} (hy : 1 < y) (ε α ν β w : ℂ)
    {n : ℕ} (hn : 1 ≤ n) :
    ∑ q₁ ∈ (Finset.Icc 1 ⌊y / n⌋₊).filter (fun q => Squarefree q ∧ Nat.Coprime q n),
        (∏ p ∈ q₁.primeFactors, (1 - taup ε α ν β w p)) / (q₁ : ℂ)
          * ((((n * q₁ : ℕ) : ℝ) / φ (n * q₁)
              * P.derivative.eval (Real.log (y / ((n : ℝ) * q₁)) / Real.log y) / Real.log y : ℝ) : ℂ)
      = (((n : ℝ) / φ n : ℝ) : ℂ) * ((1 / Real.log y : ℝ) : ℂ)
          * ∑ q₁ ∈ (Finset.Icc 1 ⌊y / n⌋₊).filter (fun q => Squarefree q ∧ Nat.Coprime q n),
              (∏ p ∈ q₁.primeFactors, (1 - taup ε α ν β w p) / ((p : ℂ) - 1))
                * ((P.derivative.eval ((Real.log (y / n) - Real.log q₁) / Real.log y) : ℝ) : ℂ) := by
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
theorem QQnPoly_asymp {C₀ : ℝ} (hM : MobiusHyp C₀) (P : Polynomial ℝ) (hP0 : P.eval 0 = 0) :
    ∃ C y₀ : ℝ, 0 ≤ C ∧ ∀ y ≥ y₀, ∀ ρ : ℝ, 0 < ρ → ρ * Real.log y ≤ 1 / 100 →
      ∀ ε α ν β w : ℂ, ‖ε‖ ≤ 6 * ρ → ‖α‖ ≤ ρ → ‖ν‖ ≤ ρ → ‖β‖ ≤ ρ → ‖w‖ ≤ ρ →
      ∀ n : ℕ, 1 ≤ n → (n : ℝ) ≤ y →
        ‖QQnPoly P y ε α ν β w n
            - (((n : ℝ) / φ n : ℝ) : ℂ) * QQmPoly P (Real.log y) ε α ν β w (Real.log (y / n))‖
          ≤ C * errQ y ρ n := by
  obtain ⟨A, hA⟩ := LLsum_asymp hM
  obtain ⟨Kd, hKd⟩ := norm_delta_le
  obtain ⟨Cd, hCd0, hCd⟩ := sum_delta_le Kd
  obtain ⟨Cp, hCp0, hCp⟩ := pert_sum
  obtain ⟨M0, hM0, hP⟩ := T2D.exists_bound_Icc_one (fun x => P.eval x) P.continuous
  obtain ⟨M1, hM1, hdP⟩ := T2D.exists_bound_Icc_one (fun x => P.derivative.eval x) P.derivative.continuous
  obtain ⟨M2, hM2, hddP⟩ := T2D.exists_bound_Icc_one (fun x => P.derivative.derivative.eval x)
    P.derivative.derivative.continuous
  set B : ℝ := M0 + M1 + M2 with hB_def
  have hB0 : 0 ≤ B := by positivity
  have hC2 : ∀ x ∈ Set.Icc (0 : ℝ) 1,
      |P.eval x| + |deriv (fun t => P.eval t) x| + |deriv (deriv (fun t => P.eval t)) x| ≤ B := by
    intro x hx
    have e1 : deriv (fun t => P.eval t) = fun t => P.derivative.eval t :=
      funext fun t => (Polynomial.hasDerivAt P t).deriv
    have e2 : deriv (deriv (fun t => P.eval t)) = fun t => P.derivative.derivative.eval t := by
      rw [e1]; exact funext fun t => (Polynomial.hasDerivAt P.derivative t).deriv
    rw [e2, e1, hB_def]
    linarith [hP x hx, hdP x hx, hddP x hx]
  refine ⟨B * |A| * (1 + 2 * Cd) + Cp * (M1 + M2), 3, by positivity, ?_⟩
  intro y hy ρ hρ hρly ε α ν β w hε hα hν hβ hw n hn hny
  have hy0 : 0 < y := by linarith
  have hy1 : (1 : ℝ) < y := by linarith
  have hy2 : (2 : ℝ) ≤ y := by linarith
  have hly1 : 1 ≤ Real.log y := by
    have h := Real.exp_one_lt_d9
    calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
      _ ≤ Real.log y := Real.log_le_log (Real.exp_pos 1) (by linarith)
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
      0 ≤ ‖1 - taup ε α ν β w p‖ ∧ ‖1 - taup ε α ν β w p‖ ≤ Kd * ρ * Real.log p := fun p hp hpl =>
    ⟨norm_nonneg _, hKd ρ p hp hρ ((mul_le_mul_of_nonneg_left hpl hρ.le).trans hρly)
      ε α ν β w hε hα hν hβ hw⟩
  obtain ⟨hT0, hT1⟩ := hCd (Real.log y) ρ (y / n) hly1 hρ hρly hz hVly
    (fun p => ‖1 - taup ε α ν β w p‖) hdl
  have hsub : (Finset.Icc 1 ⌊y / n⌋₊).filter (fun q => Squarefree q ∧ Nat.Coprime q n)
      ⊆ (Finset.Icc 1 ⌊y / n⌋₊).filter Squarefree := fun q hq => by
    rw [Finset.mem_filter] at hq ⊢; exact ⟨hq.1, hq.2.1⟩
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
            * ((LLsum (fun x => P.eval x) y ((n : ℝ) * q₁) (n * q₁) 0 : ℝ) : ℂ)
          - (∏ p ∈ q₁.primeFactors, (1 - taup ε α ν β w p)) / (q₁ : ℂ)
            * ((((n * q₁ : ℕ) : ℝ) / φ (n * q₁)
              * P.derivative.eval (Real.log (y / ((n : ℝ) * q₁)) / Real.log y) / Real.log y : ℝ) : ℂ)‖
        ≤ B * |A| * mobiusF (1 / 32) n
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
      rw [le_div_iff₀ hn0] at h1; linarith
    have hLL := (hA (fun x => P.eval x) B (T2D.poly_contDiff P 2) hP0 hC2 y hy2
      ((n : ℝ) * q₁) hkk1 hkky (n * q₁) (Nat.mul_pos hn hq1)).1
    have hder : deriv (fun x => P.eval x) (Real.log (y / ((n : ℝ) * q₁)) / Real.log y)
        = P.derivative.eval (Real.log (y / ((n : ℝ) * q₁)) / Real.log y) :=
      (Polynomial.hasDerivAt P _).deriv
    rw [hder] at hLL
    have hq0 : (0 : ℝ) < q₁ := by exact_mod_cast hq1
    have hFq0 : 0 < mobiusF (1 / 32) q₁ := mobiusF_pos (by norm_num) q₁
    have hFmul : mobiusF (1 / 32) (n * q₁) = mobiusF (1 / 32) n * mobiusF (1 / 32) q₁ := by
      simp only [mobiusF_eq_pprod]; exact pprod_mul_of_coprime _ hcop.symm
    have hpow : ((n : ℝ) * q₁ / y) ^ (1 / 32 : ℝ)
        = ((n : ℝ) / y) ^ (1 / 32 : ℝ) * (q₁ : ℝ) ^ (1 / 32 : ℝ) := by
      rw [show (n : ℝ) * q₁ / y = (n / y) * q₁ by ring,
        Real.mul_rpow (div_nonneg hn0.le hy0.le) hq0.le]
    rw [hFmul, hpow] at hLL
    have hqs : (q₁ : ℝ) ^ ((1 / 32 : ℝ) - 1) = (q₁ : ℝ) ^ (1 / 32 : ℝ) / q₁ :=
      Real.rpow_sub_one hq0.ne' _
    rw [← mul_sub, norm_mul, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, norm_div,
      Complex.norm_natCast, norm_prod, hqs]
    have hX0 : 0 ≤ ((n : ℝ) / y) ^ (1 / 32 : ℝ) * (q₁ : ℝ) ^ (1 / 32 : ℝ) / Real.log y
        + 1 / Real.log y ^ 2 := by positivity
    have hAA : A * B * (mobiusF (1 / 32) n * mobiusF (1 / 32) q₁)
        ≤ |A| * B * (mobiusF (1 / 32) n * mobiusF (1 / 32) q₁) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_abs_self A) hB0)
        (mul_nonneg hFn0.le hFq0.le)
    calc (∏ p ∈ q₁.primeFactors, ‖1 - taup ε α ν β w p‖) / (q₁ : ℝ) * |_|
        ≤ (∏ p ∈ q₁.primeFactors, ‖1 - taup ε α ν β w p‖) / (q₁ : ℝ)
            * (|A| * B * (mobiusF (1 / 32) n * mobiusF (1 / 32) q₁)
              * (((n : ℝ) / y) ^ (1 / 32 : ℝ) * (q₁ : ℝ) ^ (1 / 32 : ℝ) / Real.log y
                + 1 / Real.log y ^ 2)) :=
          mul_le_mul_of_nonneg_left (hLL.trans (mul_le_mul_of_nonneg_right hAA hX0))
            (div_nonneg (Finset.prod_nonneg fun p _ => norm_nonneg _) hq0.le)
      _ = _ := by ring
  have hE1 := AQ.err1_sum_le hterm hS1 hS0 hrz hρl
    (mul_nonneg (mul_nonneg hB0 (abs_nonneg A)) hFn0.le) hCd0 hrl hly2
  rw [Finset.sum_sub_distrib] at hE1
  have hF_cd : ContDiff ℝ 1
      (fun v : ℝ => ((P.derivative.eval ((Real.log (y / n) - v) / Real.log y) : ℝ) : ℂ)) :=
    (contDiff_poly_ofReal P.derivative 1).comp ((contDiff_const.sub contDiff_id).div_const _)
  have hP_pert := hCp (Real.log y) ρ hly1 hρ hρly ε α ν β w hε hα hν hβ hw n hn
    (Real.log (y / n)) ⟨hV0, hVly⟩
    (fun v : ℝ => ((P.derivative.eval ((Real.log (y / n) - v) / Real.log y) : ℝ) : ℂ))
    hF_cd M1 (M2 / Real.log y)
    (fun v hv => by
      have hxv : (Real.log (y / n) - v) / Real.log y ∈ Set.Icc (0 : ℝ) 1 :=
        ⟨div_nonneg (by linarith [hv.2]) hly.le, (div_le_one hly).2 (by linarith [hv.1])⟩
      rw [Complex.norm_real, Real.norm_eq_abs]; exact hdP _ hxv)
    (fun v hv => by
      have hxv : (Real.log (y / n) - v) / Real.log y ∈ Set.Icc (0 : ℝ) 1 :=
        ⟨div_nonneg (by linarith [hv.2]) hly.le, (div_le_one hly).2 (by linarith [hv.1])⟩
      rw [(hasDerivAt_poly_sub_div P.derivative (Real.log y) (Real.log (y / n)) v).deriv,
        Complex.norm_real, Real.norm_eq_abs, abs_neg, abs_div, abs_of_pos hly]
      exact div_le_div_of_nonneg_right (hddP _ hxv) hly.le)
  rw [Real.exp_log hz0] at hP_pert
  simp only [sub_zero] at hP_pert
  have hVl : Real.log (y / n) * (M2 / Real.log y) ≤ M2 := by
    calc Real.log (y / n) * (M2 / Real.log y) = (Real.log (y / n) / Real.log y) * M2 := by ring
      _ ≤ 1 * M2 := mul_le_mul_of_nonneg_right ((div_le_one hly).2 hVly) hM2
      _ = M2 := one_mul M2
  have hE2 : ‖(((n : ℝ) / φ n : ℝ) : ℂ) * ((1 / Real.log y : ℝ) : ℂ)
        * (∑ q₁ ∈ (Finset.Icc 1 ⌊y / n⌋₊).filter (fun q => Squarefree q ∧ Nat.Coprime q n),
            (∏ p ∈ q₁.primeFactors, (1 - taup ε α ν β w p) / ((p : ℂ) - 1))
              * ((P.derivative.eval ((Real.log (y / n) - Real.log q₁) / Real.log y) : ℝ) : ℂ)
          - (((P.derivative.eval (Real.log (y / n) / Real.log y) : ℝ) : ℂ)
              + ∫ v in (0 : ℝ)..Real.log (y / n),
                  ((P.derivative.eval ((Real.log (y / n) - v) / Real.log y) : ℝ) : ℂ)
                    * Dker ε α ν β w v))‖
      ≤ Cp * (M1 + M2) * ((n : ℝ) / φ n * (1 + varpi n) * ρ / Real.log y) := by
    rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
      Real.norm_eq_abs, abs_of_nonneg hc0, abs_of_nonneg hl0]
    have hstep : ‖∑ q₁ ∈ (Finset.Icc 1 ⌊y / n⌋₊).filter (fun q => Squarefree q ∧ Nat.Coprime q n),
          (∏ p ∈ q₁.primeFactors, (1 - taup ε α ν β w p) / ((p : ℂ) - 1))
            * ((P.derivative.eval ((Real.log (y / n) - Real.log q₁) / Real.log y) : ℝ) : ℂ)
        - (((P.derivative.eval (Real.log (y / n) / Real.log y) : ℝ) : ℂ)
            + ∫ v in (0 : ℝ)..Real.log (y / n),
                ((P.derivative.eval ((Real.log (y / n) - v) / Real.log y) : ℝ) : ℂ)
                  * Dker ε α ν β w v)‖ ≤ Cp * ρ * (1 + varpi n) * (M1 + M2) :=
      hP_pert.trans (mul_le_mul_of_nonneg_left (by linarith)
        (mul_nonneg (mul_nonneg hCp0 hρ.le) (by linarith)))
    calc (n : ℝ) / φ n * (1 / Real.log y) * ‖_‖
        ≤ (n : ℝ) / φ n * (1 / Real.log y) * (Cp * ρ * (1 + varpi n) * (M1 + M2)) :=
          mul_le_mul_of_nonneg_left hstep (mul_nonneg hc0 hl0)
      _ = Cp * (M1 + M2) * ((n : ℝ) / φ n * (1 + varpi n) * ρ / Real.log y) := by ring
  have hE1' := hE1.trans_eq (show B * |A| * mobiusF (1 / 32) n * (1 + 2 * Cd)
      * (((n : ℝ) / y) ^ (1 / 32 : ℝ) / Real.log y + 1 / Real.log y ^ 2)
      = B * |A| * (1 + 2 * Cd) * errA y n by unfold errA; ring)
  unfold errQ
  exact AQ.final_le (Qm := QQmPoly P (Real.log y) ε α ν β w (Real.log (y / n)))
    (QQnPoly_eq_sum_LL P y ε α ν β w n) (QQnPoly_main_eq P hy1 ε α ν β w hn) rfl
    hE1' hE2 (by positivity) (by positivity) (SN.errA_nonneg hy1.le n)
    (div_nonneg (mul_nonneg (mul_nonneg hc0 (by linarith)) hρ.le) hly.le)
theorem AAnMk_eq (t : MarkTerm) {y : ℝ} (_hy : 0 ≤ y) (lam : ℂ) {n : ℕ} (hn : 1 ≤ n) :
    AAnMk t y lam n
      = ((kapSum t.kh y n : ℝ) : ℂ) * AAnPoly t.q y lam n
        - ∑ p ∈ (Finset.Icc 1 (⌊y⌋₊ / n)).filter (fun p => p.Prime ∧ ¬ p ∣ n),
            (((Real.log (p : ℝ) / Real.log y) * t.kh.eval (Real.log (p : ℝ) / Real.log y) : ℝ) : ℂ)
              * (p : ℂ) ^ (-1 - lam) * AAnPoly t.q y lam (n * p) := by
  have hn0 : n ≠ 0 := by omega
  have hflN : ⌊y / n⌋₊ = ⌊y⌋₊ / n := Nat.floor_div_natCast y n
  set Nn := ⌊y⌋₊ / n
  have hsplit : AAnMk t y lam n
      = ((kapSum t.kh y n : ℝ) : ℂ) * AAnPoly t.q y lam n
        + ∑ a ∈ (Finset.Icc 1 Nn).filter (fun a => Nat.Coprime a n),
            ((μ a : ℂ) * (a : ℂ) ^ (-1 - lam)
              * ((t.q.eval (Real.log (y / ((n * a : ℕ) : ℝ)) / Real.log y) : ℝ) : ℂ))
              * ((kapSum t.kh y a : ℝ) : ℂ) := by
    unfold AAnMk AAnPoly
    rw [hflN, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a ha => ?_
    obtain ⟨ha1, hcop⟩ := Finset.mem_filter.mp ha
    have ha0 : a ≠ 0 := by have := (Finset.mem_Icc.mp ha1).1; omega
    have hdisj : Disjoint n.primeFactors a.primeFactors := by
      rw [Finset.disjoint_left]
      intro p hpn hpa
      have hp := Nat.prime_of_mem_primeFactors hpn
      exact hp.one_lt.ne' (Nat.eq_one_of_dvd_one
        (hcop ▸ Nat.dvd_gcd (Nat.dvd_of_mem_primeFactors hpa) (Nat.dvd_of_mem_primeFactors hpn)))
    have hkap : kapSum t.kh y (n * a) = kapSum t.kh y n + kapSum t.kh y a := by
      unfold kapSum; rw [Nat.primeFactors_mul hn0 ha0, Finset.sum_union hdisj]
    rw [hkap]; push_cast; ring
  have hcomm : ∀ (a p : ℕ),
      a ∈ (Finset.Icc 1 Nn).filter (fun a => Nat.Coprime a n) ∧ p ∈ a.primeFactors ↔
      a ∈ (Finset.Icc 1 Nn).filter (fun a => Nat.Coprime a n ∧ p ∣ a)
        ∧ p ∈ (Finset.Icc 1 Nn).filter (fun p => p.Prime ∧ ¬ p ∣ n) := by
    intro a p
    simp only [Finset.mem_filter, Finset.mem_Icc, Nat.mem_primeFactors]
    constructor
    · rintro ⟨⟨⟨ha1, haN⟩, hcop⟩, hp, hpa, -⟩
      refine ⟨⟨⟨ha1, haN⟩, hcop, hpa⟩, ⟨hp.pos, (Nat.le_of_dvd ha1 hpa).trans haN⟩, hp, ?_⟩
      intro hpn
      exact hp.one_lt.ne' (Nat.eq_one_of_dvd_one (hcop ▸ Nat.dvd_gcd hpa hpn))
    · rintro ⟨⟨⟨ha1, haN⟩, hcop, hpa⟩, -, hp, -⟩
      exact ⟨⟨⟨ha1, haN⟩, hcop⟩, hp, hpa, by omega⟩
  have h1 : ∑ a ∈ (Finset.Icc 1 Nn).filter (fun a => Nat.Coprime a n),
        ((μ a : ℂ) * (a : ℂ) ^ (-1 - lam)
          * ((t.q.eval (Real.log (y / ((n * a : ℕ) : ℝ)) / Real.log y) : ℝ) : ℂ))
          * ((kapSum t.kh y a : ℝ) : ℂ)
      = ∑ a ∈ (Finset.Icc 1 Nn).filter (fun a => Nat.Coprime a n), ∑ p ∈ a.primeFactors,
        ((μ a : ℂ) * (a : ℂ) ^ (-1 - lam)
          * ((t.q.eval (Real.log (y / ((n * a : ℕ) : ℝ)) / Real.log y) : ℝ) : ℂ))
          * (((Real.log (p : ℝ) / Real.log y) * t.kh.eval (Real.log (p : ℝ) / Real.log y) : ℝ) : ℂ) :=
    Finset.sum_congr rfl fun a _ => by
      unfold kapSum; rw [Complex.ofReal_sum, Finset.mul_sum]
  have h2 : ∑ a ∈ (Finset.Icc 1 Nn).filter (fun a => Nat.Coprime a n),
        ((μ a : ℂ) * (a : ℂ) ^ (-1 - lam)
          * ((t.q.eval (Real.log (y / ((n * a : ℕ) : ℝ)) / Real.log y) : ℝ) : ℂ))
          * ((kapSum t.kh y a : ℝ) : ℂ)
      = -(∑ p ∈ (Finset.Icc 1 Nn).filter (fun p => p.Prime ∧ ¬ p ∣ n),
          (((Real.log (p : ℝ) / Real.log y) * t.kh.eval (Real.log (p : ℝ) / Real.log y) : ℝ) : ℂ)
            * (p : ℂ) ^ (-1 - lam) * AAnPoly t.q y lam (n * p)) := by
    rw [h1, Finset.sum_comm' hcomm, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun p hp => ?_
    have hpp : p.Prime := (Finset.mem_filter.mp hp).2.1
    have hpn : ¬ p ∣ n := (Finset.mem_filter.mp hp).2.2
    have hbij : ∑ a ∈ (Finset.Icc 1 Nn).filter (fun a => Nat.Coprime a n ∧ p ∣ a),
          ((μ a : ℂ) * (a : ℂ) ^ (-1 - lam)
            * ((t.q.eval (Real.log (y / ((n * a : ℕ) : ℝ)) / Real.log y) : ℝ) : ℂ))
            * (((Real.log (p : ℝ) / Real.log y) * t.kh.eval (Real.log (p : ℝ) / Real.log y) : ℝ) : ℂ)
        = ∑ b ∈ (Finset.Icc 1 (Nn / p)).filter (fun b => Nat.Coprime b n),
          ((μ (p * b) : ℂ) * ((p * b : ℕ) : ℂ) ^ (-1 - lam)
            * ((t.q.eval (Real.log (y / ((n * (p * b) : ℕ) : ℝ)) / Real.log y) : ℝ) : ℂ))
            * (((Real.log (p : ℝ) / Real.log y) * t.kh.eval (Real.log (p : ℝ) / Real.log y) : ℝ) : ℂ) := by
      refine Finset.sum_nbij' (fun a => a / p) (fun b => p * b) ?_ ?_ ?_ ?_ ?_
      · intro a ha
        obtain ⟨ha1, hcop, hpa⟩ := Finset.mem_filter.mp ha
        obtain ⟨ha1, haN⟩ := Finset.mem_Icc.mp ha1
        rw [Finset.mem_filter, Finset.mem_Icc]
        exact ⟨⟨Nat.div_pos (Nat.le_of_dvd ha1 hpa) hpp.pos, Nat.div_le_div_right haN⟩,
          hcop.coprime_dvd_left (Nat.div_dvd_of_dvd hpa)⟩
      · intro b hb
        obtain ⟨hb1, hcop⟩ := Finset.mem_filter.mp hb
        obtain ⟨hb1, hbN⟩ := Finset.mem_Icc.mp hb1
        rw [Finset.mem_filter, Finset.mem_Icc]
        have hcop_p : Nat.Coprime p n := (Nat.Prime.coprime_iff_not_dvd hpp).mpr hpn
        refine ⟨⟨Nat.mul_pos hpp.pos hb1, ?_⟩, hcop_p.mul_left hcop, dvd_mul_right p b⟩
        have := (Nat.le_div_iff_mul_le hpp.pos).mp hbN
        rwa [mul_comm]
      · intro a ha; exact Nat.mul_div_cancel' (Finset.mem_filter.mp ha).2.2
      · intro b _; exact Nat.mul_div_cancel_left b hpp.pos
      · intro a ha; rw [Nat.mul_div_cancel' (Finset.mem_filter.mp ha).2.2]
    rw [hbij]
    have hfl : ⌊y / ((n * p : ℕ) : ℝ)⌋₊ = Nn / p := by
      rw [Nat.floor_div_natCast, Nat.div_div_eq_div_mul]
    unfold AAnPoly
    rw [hfl, ← neg_mul, Finset.mul_sum, Finset.sum_filter, Finset.sum_filter]
    refine Finset.sum_congr rfl fun b _ => ?_
    split_ifs with hcb hcop_np hcop_np
    · have hcop_bp : Nat.Coprime b p := hcop_np.coprime_dvd_right (dvd_mul_left p n)
      rw [ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime hcop_bp.symm,
        ArithmeticFunction.moebius_apply_prime hpp, Nat.cast_mul,
        Complex.natCast_mul_natCast_cpow, mul_assoc n p b]
      push_cast; ring
    · have hpb : p ∣ b := by
        by_contra hnpb
        exact hcop_np (hcb.mul_right ((Nat.Prime.coprime_iff_not_dvd hpp).mpr hnpb).symm)
      have hnsq : ¬ Squarefree (p * b) := fun h =>
        hpp.one_lt.ne' ((Nat.squarefree_mul_iff.mp h).1.eq_one_of_dvd hpb)
      rw [ArithmeticFunction.moebius_eq_zero_of_not_squarefree hnsq]; simp
    · exact absurd (hcop_np.coprime_dvd_right (dvd_mul_right n p)) hcb
    · rfl
  rw [hsplit, h2]
  ring
theorem QQnMk_eq (t : MarkTerm) {y : ℝ} (_hy : 0 ≤ y) (ε α ν β w : ℂ) {n : ℕ} (hn : 1 ≤ n) :
    QQnMk t y ε α ν β w n
      = ((kapSum t.kh y n : ℝ) : ℂ) * QQnPoly t.q y ε α ν β w n
        - ∑ p ∈ (Finset.Icc 1 (⌊y⌋₊ / n)).filter (fun p => p.Prime ∧ ¬ p ∣ n),
            (((Real.log (p : ℝ) / Real.log y) * t.kh.eval (Real.log (p : ℝ) / Real.log y) : ℝ) : ℂ)
              * (taup ε α ν β w p / (p : ℂ)) * QQnPoly t.q y ε α ν β w (n * p) := by
  have hn0 : n ≠ 0 := by omega
  have hflN : ⌊y / n⌋₊ = ⌊y⌋₊ / n := Nat.floor_div_natCast y n
  set Nn := ⌊y⌋₊ / n
  have hsplit : QQnMk t y ε α ν β w n
      = ((kapSum t.kh y n : ℝ) : ℂ) * QQnPoly t.q y ε α ν β w n
        + ∑ q ∈ (Finset.Icc 1 Nn).filter (fun q => Nat.Coprime q n),
            ((μ q : ℂ) * (∏ r ∈ q.primeFactors, taup ε α ν β w r) / (q : ℂ)
              * ((t.q.eval (Real.log (y / ((n * q : ℕ) : ℝ)) / Real.log y) : ℝ) : ℂ))
              * ((kapSum t.kh y q : ℝ) : ℂ) := by
    unfold QQnMk QQnPoly
    rw [hflN, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun q hq => ?_
    obtain ⟨hq1, hcop⟩ := Finset.mem_filter.mp hq
    have hq0 : q ≠ 0 := by have := (Finset.mem_Icc.mp hq1).1; omega
    have hdisj : Disjoint n.primeFactors q.primeFactors := by
      rw [Finset.disjoint_left]
      intro p hpn hpq
      have hp := Nat.prime_of_mem_primeFactors hpn
      exact hp.one_lt.ne' (Nat.eq_one_of_dvd_one
        (hcop ▸ Nat.dvd_gcd (Nat.dvd_of_mem_primeFactors hpq) (Nat.dvd_of_mem_primeFactors hpn)))
    have hkap : kapSum t.kh y (n * q) = kapSum t.kh y n + kapSum t.kh y q := by
      unfold kapSum; rw [Nat.primeFactors_mul hn0 hq0, Finset.sum_union hdisj]
    rw [hkap]; push_cast; ring
  rw [hsplit, sub_eq_add_neg]
  congr 1
  have hcomm : ∀ (q p : ℕ),
      q ∈ (Finset.Icc 1 Nn).filter (fun q => Nat.Coprime q n) ∧ p ∈ q.primeFactors ↔
      q ∈ (Finset.Icc 1 Nn).filter (fun q => Nat.Coprime q n ∧ p ∣ q)
        ∧ p ∈ (Finset.Icc 1 Nn).filter (fun p => p.Prime ∧ ¬ p ∣ n) := by
    intro q p
    simp only [Finset.mem_filter, Finset.mem_Icc, Nat.mem_primeFactors]
    constructor
    · rintro ⟨⟨⟨hq1, hqN⟩, hcop⟩, hp, hpq, -⟩
      refine ⟨⟨⟨hq1, hqN⟩, hcop, hpq⟩, ⟨hp.pos, (Nat.le_of_dvd hq1 hpq).trans hqN⟩, hp, ?_⟩
      intro hpn
      exact hp.one_lt.ne' (Nat.eq_one_of_dvd_one (hcop ▸ Nat.dvd_gcd hpq hpn))
    · rintro ⟨⟨⟨hq1, hqN⟩, hcop, hpq⟩, -, hp, -⟩
      exact ⟨⟨⟨hq1, hqN⟩, hcop⟩, hp, hpq, by omega⟩
  have h1 : ∑ q ∈ (Finset.Icc 1 Nn).filter (fun q => Nat.Coprime q n),
        ((μ q : ℂ) * (∏ r ∈ q.primeFactors, taup ε α ν β w r) / (q : ℂ)
          * ((t.q.eval (Real.log (y / ((n * q : ℕ) : ℝ)) / Real.log y) : ℝ) : ℂ))
          * ((kapSum t.kh y q : ℝ) : ℂ)
      = ∑ q ∈ (Finset.Icc 1 Nn).filter (fun q => Nat.Coprime q n), ∑ p ∈ q.primeFactors,
        ((μ q : ℂ) * (∏ r ∈ q.primeFactors, taup ε α ν β w r) / (q : ℂ)
          * ((t.q.eval (Real.log (y / ((n * q : ℕ) : ℝ)) / Real.log y) : ℝ) : ℂ))
          * (((Real.log (p : ℝ) / Real.log y) * t.kh.eval (Real.log (p : ℝ) / Real.log y) : ℝ) : ℂ) :=
    Finset.sum_congr rfl fun q _ => by
      unfold kapSum; rw [Complex.ofReal_sum, Finset.mul_sum]
  rw [h1, Finset.sum_comm' hcomm, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun p hp => ?_
  have hpp : p.Prime := (Finset.mem_filter.mp hp).2.1
  have hpn : ¬ p ∣ n := (Finset.mem_filter.mp hp).2.2
  have hp0 : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hpp.ne_zero
  have hbij : ∑ q ∈ (Finset.Icc 1 Nn).filter (fun q => Nat.Coprime q n ∧ p ∣ q),
        ((μ q : ℂ) * (∏ r ∈ q.primeFactors, taup ε α ν β w r) / (q : ℂ)
          * ((t.q.eval (Real.log (y / ((n * q : ℕ) : ℝ)) / Real.log y) : ℝ) : ℂ))
          * (((Real.log (p : ℝ) / Real.log y) * t.kh.eval (Real.log (p : ℝ) / Real.log y) : ℝ) : ℂ)
      = ∑ b ∈ (Finset.Icc 1 (Nn / p)).filter (fun b => Nat.Coprime b n),
        ((μ (p * b) : ℂ) * (∏ r ∈ (p * b).primeFactors, taup ε α ν β w r) / ((p * b : ℕ) : ℂ)
          * ((t.q.eval (Real.log (y / ((n * (p * b) : ℕ) : ℝ)) / Real.log y) : ℝ) : ℂ))
          * (((Real.log (p : ℝ) / Real.log y) * t.kh.eval (Real.log (p : ℝ) / Real.log y) : ℝ) : ℂ) := by
    refine Finset.sum_nbij' (fun q => q / p) (fun b => p * b) ?_ ?_ ?_ ?_ ?_
    · intro q hq
      obtain ⟨hq1, hcop, hpq⟩ := Finset.mem_filter.mp hq
      obtain ⟨hq1, hqN⟩ := Finset.mem_Icc.mp hq1
      rw [Finset.mem_filter, Finset.mem_Icc]
      exact ⟨⟨Nat.div_pos (Nat.le_of_dvd hq1 hpq) hpp.pos, Nat.div_le_div_right hqN⟩,
        hcop.coprime_dvd_left (Nat.div_dvd_of_dvd hpq)⟩
    · intro b hb
      obtain ⟨hb1, hcop⟩ := Finset.mem_filter.mp hb
      obtain ⟨hb1, hbN⟩ := Finset.mem_Icc.mp hb1
      rw [Finset.mem_filter, Finset.mem_Icc]
      have hcop_p : Nat.Coprime p n := (Nat.Prime.coprime_iff_not_dvd hpp).mpr hpn
      refine ⟨⟨Nat.mul_pos hpp.pos hb1, ?_⟩, hcop_p.mul_left hcop, dvd_mul_right p b⟩
      have := (Nat.le_div_iff_mul_le hpp.pos).mp hbN
      rwa [mul_comm]
    · intro q hq; exact Nat.mul_div_cancel' (Finset.mem_filter.mp hq).2.2
    · intro b _; exact Nat.mul_div_cancel_left b hpp.pos
    · intro q hq; rw [Nat.mul_div_cancel' (Finset.mem_filter.mp hq).2.2]
  rw [hbij]
  have hfl : ⌊y / ((n * p : ℕ) : ℝ)⌋₊ = Nn / p := by
    rw [Nat.floor_div_natCast, Nat.div_div_eq_div_mul]
  unfold QQnPoly
  rw [hfl, ← neg_mul, Finset.mul_sum, Finset.sum_filter, Finset.sum_filter]
  refine Finset.sum_congr rfl fun b hb => ?_
  have hb0 : (b : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by have := (Finset.mem_Icc.mp hb).1; omega)
  split_ifs with hcb hcop_np hcop_np
  · have hcop_bp : Nat.Coprime b p := hcop_np.coprime_dvd_right (dvd_mul_left p n)
    have hpf : (p * b).primeFactors = insert p b.primeFactors := by
      rw [hcop_bp.symm.primeFactors_mul, hpp.primeFactors]
      rfl
    have hnot : p ∉ b.primeFactors := fun h =>
      hpp.one_lt.ne' (Nat.eq_one_of_dvd_one (hcop_bp ▸ Nat.dvd_gcd (Nat.dvd_of_mem_primeFactors h) dvd_rfl))
    rw [ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime hcop_bp.symm,
      ArithmeticFunction.moebius_apply_prime hpp, hpf, Finset.prod_insert hnot,
      Nat.cast_mul, mul_assoc n p b]
    push_cast
    field_simp
  · have hpb : p ∣ b := by
      by_contra hnpb
      exact hcop_np (hcb.mul_right ((Nat.Prime.coprime_iff_not_dvd hpp).mpr hnpb).symm)
    have hnsq : ¬ Squarefree (p * b) := fun h =>
      hpp.one_lt.ne' ((Nat.squarefree_mul_iff.mp h).1.eq_one_of_dvd hpb)
    rw [ArithmeticFunction.moebius_eq_zero_of_not_squarefree hnsq]; simp
  · exact absurd (hcop_np.coprime_dvd_right (dvd_mul_right n p)) hcb
  · rfl
theorem div_totient_le_mobiusF {n : ℕ} (hn : 1 ≤ n) :
    (n : ℝ) / φ n ≤ mobiusF (1 / 32) n := by
  rw [div_totient_eq_pprod hn, mobiusF_eq_pprod]
  unfold pprod
  refine Finset.prod_le_prod (fun p hp => by
    have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).two_le
    have hp1 : (0 : ℝ) < (p : ℝ) - 1 := by linarith
    linarith [show (0 : ℝ) ≤ 1 / ((p : ℝ) - 1) by positivity]) fun p hp => ?_
  have hpp := Nat.prime_of_mem_primeFactors hp
  have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hpp.two_le
  have hp0 : (0 : ℝ) < p := by linarith
  have hpow : (p : ℝ) ^ (-1 : ℝ) ≤ (p : ℝ) ^ ((1 / 32 : ℝ) - 1) :=
    Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
  have hpow1 : (p : ℝ) ^ ((1 / 32 : ℝ) - 1) < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg (by linarith) (by norm_num)
  have h1 : 1 + 1 / ((p : ℝ) - 1) = (1 - (p : ℝ) ^ (-1 : ℝ))⁻¹ := by
    rw [Real.rpow_neg_one]
    have hp1 : (p : ℝ) - 1 ≠ 0 := by linarith
    field_simp
    ring
  rw [h1]
  show (1 - (p : ℝ) ^ (-1 : ℝ))⁻¹ ≤ 1 + ((1 - (p : ℝ) ^ ((1 / 32 : ℝ) - 1))⁻¹ - 1)
  rw [add_sub_cancel]
  exact inv_anti₀ (by linarith) (by linarith)
theorem mobiusF_mul_prime_le {n p : ℕ} (hp : p.Prime) (hpn : ¬ p ∣ n) :
    mobiusF (1 / 32) (n * p) ≤ 3 * mobiusF (1 / 32) n := by
  have hcop : Nat.Coprime n p := ((Nat.Prime.coprime_iff_not_dvd hp).mpr hpn).symm
  have hmul : mobiusF (1 / 32) (n * p) = mobiusF (1 / 32) n * mobiusF (1 / 32) p := by
    simp only [mobiusF_eq_pprod]
    exact pprod_mul_of_coprime _ hcop
  have hFp : mobiusF (1 / 32) p = (1 - (p : ℝ) ^ ((1 / 32 : ℝ) - 1))⁻¹ := by
    unfold mobiusF
    rw [hp.primeFactors, Finset.prod_singleton]
  have hFn : 0 ≤ mobiusF (1 / 32) n := (mobiusF_pos (by norm_num) n).le
  rw [hmul, hFp, mul_comm (3 : ℝ)]
  exact mul_le_mul_of_nonneg_left (AQ.mobiusF_factor_le hp).2 hFn
theorem varpi_mul_prime {n p : ℕ} (_hn : 1 ≤ n) (hp : p.Prime) (hpn : ¬ p ∣ n) :
    varpi (n * p) = varpi n + Real.log p / ((p : ℝ) - 1) := by
  have hcop : Nat.Coprime n p := ((Nat.Prime.coprime_iff_not_dvd hp).mpr hpn).symm
  unfold varpi
  rw [hcop.primeFactors_mul, Finset.sum_union hcop.disjoint_primeFactors, hp.primeFactors,
    Finset.sum_singleton]
theorem sum_prime_errA_le : ∃ C : ℝ, 0 ≤ C ∧ ∀ y : ℝ, Real.exp 1 ≤ y →
    ∀ n : ℕ, 1 ≤ n → (n : ℝ) ≤ y →
      ∑ p ∈ (Finset.Icc 1 (⌊y⌋₊ / n)).filter (fun p => p.Prime ∧ ¬ p ∣ n),
          (Real.log (p : ℝ) / (Real.log y * p)) * errA y (n * p)
        ≤ C * mobiusF (1 / 32) n / Real.log y ^ 2 := by
  obtain ⟨A₁, hA₁0, hA₁⟩ := sum_prime_log_div_le
  set B' : ℝ := 1 / (1 / 32 : ℝ) + 2 * (Real.log 4 + 4) with hB'_def
  have hB'0 : 0 ≤ B' := by
    have := Real.log_nonneg (show (1 : ℝ) ≤ 4 by norm_num)
    rw [hB'_def]; positivity
  refine ⟨3 * (B' + 1 + A₁), by positivity, fun y hy n hn hny => ?_⟩
  have hy0 : 0 < y := lt_of_lt_of_le (Real.exp_pos 1) hy
  have hly : 1 ≤ Real.log y := (Real.le_log_iff_exp_le hy0).mpr hy
  have hly0 : 0 < Real.log y := by linarith
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hz : 1 ≤ y / n := (one_le_div hn0).mpr hny
  have hz0 : 0 < y / n := by linarith
  have hfl : ⌊y⌋₊ / n = ⌊y / n⌋₊ := (Nat.floor_div_natCast y n).symm
  have hF0 : 0 ≤ mobiusF (1 / 32) n := (mobiusF_pos (by norm_num) n).le
  have hsub : (Finset.Icc 1 ⌊y / n⌋₊).filter (fun p => p.Prime ∧ ¬ p ∣ n)
      ⊆ (Finset.Icc 1 ⌊y / n⌋₊).filter Nat.Prime := fun p hp => by
    rw [Finset.mem_filter] at hp ⊢; exact ⟨hp.1, hp.2.1⟩
  have hpt : ∀ p ∈ (Finset.Icc 1 (⌊y⌋₊ / n)).filter (fun p => p.Prime ∧ ¬ p ∣ n),
      (Real.log (p : ℝ) / (Real.log y * p)) * errA y (n * p)
        ≤ 3 * mobiusF (1 / 32) n
            * (((n : ℝ) / y) ^ (1 / 32 : ℝ) / Real.log y ^ 2 * (Real.log (p : ℝ) * (p : ℝ) ^ ((1 / 32 : ℝ) - 1))
              + (1 / Real.log y ^ 3) * (Real.log (p : ℝ) / p)) := by
    intro p hp
    obtain ⟨_, hpp, hpn⟩ := Finset.mem_filter.mp hp
    have hp0 : (0 : ℝ) < p := by exact_mod_cast hpp.pos
    have hlp : 0 ≤ Real.log (p : ℝ) := Real.log_natCast_nonneg p
    have hFm := mobiusF_mul_prime_le hpp hpn
    have hpow : (((n * p : ℕ) : ℝ) / y) ^ (1 / 32 : ℝ)
        = ((n : ℝ) / y) ^ (1 / 32 : ℝ) * (p : ℝ) ^ (1 / 32 : ℝ) := by
      rw [Nat.cast_mul, show (n : ℝ) * p / y = (n / y) * p by ring,
        Real.mul_rpow (div_nonneg hn0.le hy0.le) hp0.le]
    have hps : (p : ℝ) ^ ((1 / 32 : ℝ) - 1) = (p : ℝ) ^ (1 / 32 : ℝ) / p :=
      Real.rpow_sub_one hp0.ne' _
    unfold errA
    rw [hpow, hps]
    have hnonneg : 0 ≤ ((n : ℝ) / y) ^ (1 / 32 : ℝ) * (p : ℝ) ^ (1 / 32 : ℝ) / Real.log y
        + 1 / Real.log y ^ 2 := by positivity
    calc (Real.log (p : ℝ) / (Real.log y * p)) * (mobiusF (1 / 32) (n * p) * _)
        ≤ (Real.log (p : ℝ) / (Real.log y * p)) * (3 * mobiusF (1 / 32) n * _) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hFm hnonneg) (by positivity)
      _ = _ := by ring
  have hS1 : ∑ p ∈ (Finset.Icc 1 ⌊y / n⌋₊).filter Nat.Prime,
        Real.log (p : ℝ) * (p : ℝ) ^ ((1 / 32 : ℝ) - 1) ≤ B' * (y / n) ^ (1 / 32 : ℝ) := by
    simpa [hB'_def] using AQ.sum_prime_log_rpow_le (δ := 1 / 32) (by norm_num) hz
  have hS2 : ∑ p ∈ (Finset.Icc 1 ⌊y / n⌋₊).filter Nat.Prime, Real.log (p : ℝ) / p
      ≤ (1 + A₁) * Real.log y := by
    have h1 := hA₁ (y / n) hz
    have h2 : Real.log (y / n) ≤ Real.log y :=
      Real.log_le_log hz0 (div_le_self hy0.le (by exact_mod_cast hn))
    nlinarith
  have hrz : ((n : ℝ) / y) ^ (1 / 32 : ℝ) * (y / n) ^ (1 / 32 : ℝ) = 1 := by
    rw [← Real.mul_rpow (div_nonneg hn0.le hy0.le) hz0.le, div_mul_div_comm, mul_comm (n : ℝ) y,
      div_self (by positivity), Real.one_rpow]
  calc ∑ p ∈ (Finset.Icc 1 (⌊y⌋₊ / n)).filter (fun p => p.Prime ∧ ¬ p ∣ n),
        (Real.log (p : ℝ) / (Real.log y * p)) * errA y (n * p)
      ≤ ∑ p ∈ (Finset.Icc 1 (⌊y⌋₊ / n)).filter (fun p => p.Prime ∧ ¬ p ∣ n),
          3 * mobiusF (1 / 32) n
            * (((n : ℝ) / y) ^ (1 / 32 : ℝ) / Real.log y ^ 2 * (Real.log (p : ℝ) * (p : ℝ) ^ ((1 / 32 : ℝ) - 1))
              + (1 / Real.log y ^ 3) * (Real.log (p : ℝ) / p)) := Finset.sum_le_sum hpt
    _ = 3 * mobiusF (1 / 32) n
          * (((n : ℝ) / y) ^ (1 / 32 : ℝ) / Real.log y ^ 2
              * ∑ p ∈ (Finset.Icc 1 ⌊y / n⌋₊).filter (fun p => p.Prime ∧ ¬ p ∣ n),
                  Real.log (p : ℝ) * (p : ℝ) ^ ((1 / 32 : ℝ) - 1)
            + (1 / Real.log y ^ 3)
              * ∑ p ∈ (Finset.Icc 1 ⌊y / n⌋₊).filter (fun p => p.Prime ∧ ¬ p ∣ n),
                  Real.log (p : ℝ) / p) := by
        rw [hfl, ← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    _ ≤ 3 * mobiusF (1 / 32) n
          * (((n : ℝ) / y) ^ (1 / 32 : ℝ) / Real.log y ^ 2 * (B' * (y / n) ^ (1 / 32 : ℝ))
            + (1 / Real.log y ^ 3) * ((1 + A₁) * Real.log y)) := by
        refine mul_le_mul_of_nonneg_left (add_le_add ?_ ?_) (by positivity)
        · refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          exact (Finset.sum_le_sum_of_subset_of_nonneg hsub fun p _ _ =>
            mul_nonneg (Real.log_natCast_nonneg p) (Real.rpow_nonneg (Nat.cast_nonneg p) _)).trans hS1
        · refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          exact (Finset.sum_le_sum_of_subset_of_nonneg hsub fun p _ _ =>
            div_nonneg (Real.log_natCast_nonneg p) (Nat.cast_nonneg p)).trans hS2
    _ = 3 * mobiusF (1 / 32) n
          * (B' * (((n : ℝ) / y) ^ (1 / 32 : ℝ) * (y / n) ^ (1 / 32 : ℝ)) / Real.log y ^ 2
            + (1 + A₁) / Real.log y ^ 2) := by field_simp
    _ = 3 * (B' + 1 + A₁) * mobiusF (1 / 32) n / Real.log y ^ 2 := by rw [hrz]; ring
theorem sum_prime_errQ_le : ∃ C : ℝ, 0 ≤ C ∧ ∀ y : ℝ, Real.exp 1 ≤ y → ∀ ρ : ℝ, 0 < ρ →
    ∀ n : ℕ, 1 ≤ n → (n : ℝ) ≤ y →
      ∑ p ∈ (Finset.Icc 1 (⌊y⌋₊ / n)).filter (fun p => p.Prime ∧ ¬ p ∣ n),
          (Real.log (p : ℝ) / (Real.log y * p)) * errQ y ρ (n * p)
        ≤ C * errQ y ρ n := by
  obtain ⟨CA, hCA0, hCA⟩ := sum_prime_errA_le
  obtain ⟨A₁, hA₁0, hA₁⟩ := sum_prime_log_div_le
  obtain ⟨A₂, hA₂0, hA₂⟩ := sum_prime_log_sq_div_le
  refine ⟨CA + 2 * (1 + A₁ + A₂), by positivity, fun y hy ρ hρ n hn hny => ?_⟩
  have hy0 : 0 < y := lt_of_lt_of_le (Real.exp_pos 1) hy
  have hly : 1 ≤ Real.log y := (Real.le_log_iff_exp_le hy0).mpr hy
  have hly0 : 0 < Real.log y := by linarith
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hz : 1 ≤ y / n := (one_le_div hn0).mpr hny
  have hz0 : 0 < y / n := by linarith
  have hfl : ⌊y⌋₊ / n = ⌊y / n⌋₊ := (Nat.floor_div_natCast y n).symm
  have hsub : (Finset.Icc 1 ⌊y / n⌋₊).filter (fun p => p.Prime ∧ ¬ p ∣ n)
      ⊆ (Finset.Icc 1 ⌊y / n⌋₊).filter Nat.Prime := fun p hp => by
    rw [Finset.mem_filter] at hp ⊢; exact ⟨hp.1, hp.2.1⟩
  have hsplit : ∑ p ∈ (Finset.Icc 1 (⌊y⌋₊ / n)).filter (fun p => p.Prime ∧ ¬ p ∣ n),
        (Real.log (p : ℝ) / (Real.log y * p)) * errQ y ρ (n * p)
      = (∑ p ∈ (Finset.Icc 1 (⌊y⌋₊ / n)).filter (fun p => p.Prime ∧ ¬ p ∣ n),
          (Real.log (p : ℝ) / (Real.log y * p)) * errA y (n * p))
        + ∑ p ∈ (Finset.Icc 1 (⌊y⌋₊ / n)).filter (fun p => p.Prime ∧ ¬ p ∣ n),
          (Real.log (p : ℝ) / (Real.log y * p))
            * (((n * p : ℕ) : ℝ) / φ (n * p) * (1 + varpi (n * p)) * ρ / Real.log y) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun p _ => by unfold errQ; ring
  have hpart1 : ∑ p ∈ (Finset.Icc 1 (⌊y⌋₊ / n)).filter (fun p => p.Prime ∧ ¬ p ∣ n),
        (Real.log (p : ℝ) / (Real.log y * p)) * errA y (n * p) ≤ CA * errA y n := by
    refine (hCA y hy n hn hny).trans ?_
    unfold errA
    have hFn0 : 0 ≤ mobiusF (1 / 32) n := (mobiusF_pos (by norm_num) n).le
    have hr0 : 0 ≤ ((n : ℝ) / y) ^ (1 / 32 : ℝ) / Real.log y := by positivity
    have hge : 0 ≤ CA * mobiusF (1 / 32) n * (((n : ℝ) / y) ^ (1 / 32 : ℝ) / Real.log y) :=
      mul_nonneg (mul_nonneg hCA0 hFn0) hr0
    have e : CA * (mobiusF (1 / 32) n * (((n : ℝ) / y) ^ (1 / 32 : ℝ) / Real.log y + 1 / Real.log y ^ 2))
        = CA * mobiusF (1 / 32) n * (((n : ℝ) / y) ^ (1 / 32 : ℝ) / Real.log y)
          + CA * mobiusF (1 / 32) n / Real.log y ^ 2 := by ring
    linarith
  have hpart2 : ∑ p ∈ (Finset.Icc 1 (⌊y⌋₊ / n)).filter (fun p => p.Prime ∧ ¬ p ∣ n),
        (Real.log (p : ℝ) / (Real.log y * p))
          * (((n * p : ℕ) : ℝ) / φ (n * p) * (1 + varpi (n * p)) * ρ / Real.log y)
      ≤ 2 * (1 + A₁ + A₂) * ((n : ℝ) / φ n * (1 + varpi n) * ρ / Real.log y) := by
    have hpt : ∀ p ∈ (Finset.Icc 1 (⌊y⌋₊ / n)).filter (fun p => p.Prime ∧ ¬ p ∣ n),
        (Real.log (p : ℝ) / (Real.log y * p))
          * (((n * p : ℕ) : ℝ) / φ (n * p) * (1 + varpi (n * p)) * ρ / Real.log y)
          ≤ 2 * ((n : ℝ) / φ n * ρ / Real.log y ^ 2)
            * ((1 + varpi n) * (Real.log (p : ℝ) / p)
              + Real.log (p : ℝ) ^ 2 / ((p : ℝ) * ((p : ℝ) - 1))) := by
      intro p hp
      obtain ⟨_, hpp, hpn⟩ := Finset.mem_filter.mp hp
      have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hpp.two_le
      have hp0 : (0 : ℝ) < p := by linarith
      have hcop : Nat.Coprime n p := ((Nat.Prime.coprime_iff_not_dvd hpp).mpr hpn).symm
      have htot : ((n * p : ℕ) : ℝ) / φ (n * p) = ((n : ℝ) / φ n) * ((p : ℝ) / ((p : ℝ) - 1)) := by
        have hφn : ((φ n : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.totient_pos.mpr hn).ne'
        have hp1 : (p : ℝ) - 1 ≠ 0 := by linarith
        rw [Nat.totient_mul hcop, Nat.totient_prime hpp, Nat.cast_mul, Nat.cast_mul,
          Nat.cast_sub hpp.one_le, Nat.cast_one]
        field_simp
      have htle : (p : ℝ) / ((p : ℝ) - 1) ≤ 2 := by
        rw [div_le_iff₀ (by linarith)]; linarith
      have hvp := varpi_mul_prime hn hpp hpn
      have h1vp : 0 ≤ 1 + varpi (n * p) := by linarith [AQ.varpi_nonneg (n * p)]
      have hN0 : 0 ≤ (n : ℝ) / φ n := by positivity
      have hlp : 0 ≤ Real.log (p : ℝ) := Real.log_natCast_nonneg p
      rw [htot]
      calc (Real.log (p : ℝ) / (Real.log y * p))
            * ((n : ℝ) / φ n * ((p : ℝ) / ((p : ℝ) - 1)) * (1 + varpi (n * p)) * ρ / Real.log y)
          ≤ (Real.log (p : ℝ) / (Real.log y * p))
            * ((n : ℝ) / φ n * 2 * (1 + varpi (n * p)) * ρ / Real.log y) := by
              refine mul_le_mul_of_nonneg_left ?_ (by positivity)
              refine div_le_div_of_nonneg_right ?_ hly0.le
              refine mul_le_mul_of_nonneg_right ?_ hρ.le
              refine mul_le_mul_of_nonneg_right ?_ h1vp
              exact mul_le_mul_of_nonneg_left htle hN0
        _ = 2 * ((n : ℝ) / φ n * ρ / Real.log y ^ 2)
            * ((1 + varpi n) * (Real.log (p : ℝ) / p)
              + Real.log (p : ℝ) ^ 2 / ((p : ℝ) * ((p : ℝ) - 1))) := by
              rw [hvp]; field_simp; ring
    have hS1 : ∑ p ∈ (Finset.Icc 1 ⌊y / n⌋₊).filter Nat.Prime, Real.log (p : ℝ) / p
        ≤ (1 + A₁) * Real.log y := by
      have h1 := hA₁ (y / n) hz
      have h2 : Real.log (y / n) ≤ Real.log y :=
        Real.log_le_log hz0 (div_le_self hy0.le (by exact_mod_cast hn))
      nlinarith
    have hS2 : ∑ p ∈ (Finset.Icc 1 ⌊y / n⌋₊).filter Nat.Prime,
        Real.log (p : ℝ) ^ 2 / ((p : ℝ) * ((p : ℝ) - 1)) ≤ A₂ := hA₂ ⌊y / n⌋₊
    have hvp0 : 0 ≤ varpi n := AQ.varpi_nonneg n
    calc ∑ p ∈ (Finset.Icc 1 (⌊y⌋₊ / n)).filter (fun p => p.Prime ∧ ¬ p ∣ n),
          (Real.log (p : ℝ) / (Real.log y * p))
            * (((n * p : ℕ) : ℝ) / φ (n * p) * (1 + varpi (n * p)) * ρ / Real.log y)
        ≤ ∑ p ∈ (Finset.Icc 1 (⌊y⌋₊ / n)).filter (fun p => p.Prime ∧ ¬ p ∣ n),
            2 * ((n : ℝ) / φ n * ρ / Real.log y ^ 2)
              * ((1 + varpi n) * (Real.log (p : ℝ) / p)
                + Real.log (p : ℝ) ^ 2 / ((p : ℝ) * ((p : ℝ) - 1))) := Finset.sum_le_sum hpt
      _ = 2 * ((n : ℝ) / φ n * ρ / Real.log y ^ 2)
            * ((1 + varpi n) * ∑ p ∈ (Finset.Icc 1 ⌊y / n⌋₊).filter (fun p => p.Prime ∧ ¬ p ∣ n),
                  Real.log (p : ℝ) / p
              + ∑ p ∈ (Finset.Icc 1 ⌊y / n⌋₊).filter (fun p => p.Prime ∧ ¬ p ∣ n),
                  Real.log (p : ℝ) ^ 2 / ((p : ℝ) * ((p : ℝ) - 1))) := by
          rw [hfl, ← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum]
      _ ≤ 2 * ((n : ℝ) / φ n * ρ / Real.log y ^ 2)
            * ((1 + varpi n) * ((1 + A₁) * Real.log y) + A₂) := by
          refine mul_le_mul_of_nonneg_left (add_le_add ?_ ?_) (by positivity)
          · refine mul_le_mul_of_nonneg_left ?_ (by linarith)
            exact (Finset.sum_le_sum_of_subset_of_nonneg hsub fun p _ _ =>
              div_nonneg (Real.log_natCast_nonneg p) (Nat.cast_nonneg p)).trans hS1
          · exact (Finset.sum_le_sum_of_subset_of_nonneg hsub fun p hp _ => by
              have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (Finset.mem_filter.mp hp).2.two_le
              exact div_nonneg (sq_nonneg _) (by nlinarith)).trans hS2
      _ ≤ 2 * ((n : ℝ) / φ n * ρ / Real.log y ^ 2)
            * ((1 + A₁ + A₂) * (1 + varpi n) * Real.log y) := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          have hA2le : A₂ ≤ A₂ * (1 + varpi n) * Real.log y := by
            have h1 : 1 ≤ (1 + varpi n) * Real.log y := by nlinarith
            nlinarith
          nlinarith
      _ = 2 * (1 + A₁ + A₂) * ((n : ℝ) / φ n * (1 + varpi n) * ρ / Real.log y) := by
          field_simp
  rw [hsplit]
  have hEA0 : 0 ≤ errA y n := SN.errA_nonneg (by linarith [Real.add_one_le_exp (1 : ℝ)]) n
  have hEQ2 : 0 ≤ (n : ℝ) / φ n * (1 + varpi n) * ρ / Real.log y := by
    have := AQ.varpi_nonneg n; positivity
  unfold errQ
  nlinarith
theorem prime_sum_HAAm_approx (t : MarkTerm) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ y : ℝ, Real.exp 1 ≤ y → ∀ lam : ℂ, ‖lam‖ * Real.log y ≤ 1 / 10 →
      ∀ n : ℕ, 1 ≤ n → (n : ℝ) ≤ y →
        ‖∑ p ∈ (Finset.Icc 1 (⌊y⌋₊ / n)).filter (fun p => p.Prime ∧ ¬ p ∣ n),
            (((Real.log (p : ℝ) / Real.log y) * t.kh.eval (Real.log (p : ℝ) / Real.log y) : ℝ) : ℂ)
              * (p : ℂ) ^ (-1 - lam) * ((((n * p : ℕ) : ℝ) / φ (n * p) : ℝ) : ℂ)
              * AAmPoly t.q (Real.log y) lam (Real.log (y / ((n * p : ℕ) : ℝ)))
          - (((n : ℝ) / φ n : ℝ) : ℂ) * HAAm t (Real.log y) lam (Real.log (y / n))‖
          ≤ C * ((n : ℝ) / φ n * (1 + varpi n) / Real.log y ^ 2) := by
  obtain ⟨A_p, hAp0, hAp⟩ := sum_prime_log_div_C1_cplx
  obtain ⟨A_c, hAc0, hAc⟩ := T2D.sum_prime_log_div_mul_sub_one_le
  obtain ⟨K1, hK10, hK1⟩ := T2D.exists_bound_Icc_one (fun x => t.kh.derivative.eval x)
    t.kh.derivative.continuous
  set M_a : ℝ := t.M0 + t.M1 with hMa_def
  set M_d : ℝ := t.M2 + t.M1 with hMd_def
  have hMa0 : 0 ≤ M_a := add_nonneg t.M0_nonneg t.M1_nonneg
  have hMd0 : 0 ≤ M_d := add_nonneg t.M2_nonneg t.M1_nonneg
  have hK0' := t.K0_nonneg
  have hM0' := t.M0_nonneg
  have hM1' := t.M1_nonneg
  have hM2' := t.M2_nonneg
  set C1 : ℝ := 2 * t.K0 * M_a * A_c
  set C2 : ℝ := 2 * t.K0 * M_a
  set C3 : ℝ := A_p * (2 * t.K0 * M_a + 2 * (K1 * M_a + t.K0 * M_a + t.K0 * M_d))
  refine ⟨C1 + C2 + C3, by positivity, fun y hy lam hlam n hn hny => ?_⟩
  have hy0 : 0 < y := lt_of_lt_of_le (Real.exp_pos 1) hy
  have hly : 1 ≤ Real.log y := (Real.le_log_iff_exp_le hy0).mpr hy
  have hly0 : 0 < Real.log y := by linarith
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hz : 1 ≤ y / n := (one_le_div hn0).mpr hny
  have hz0 : 0 < y / n := by linarith
  have hV : Real.log (y / n) ∈ Set.Icc 0 (Real.log y) :=
    ⟨Real.log_nonneg hz, Real.log_le_log hz0 (div_le_self hy0.le (by exact_mod_cast hn))⟩
  have hlam2 : ‖lam‖ * Real.log y ≤ 1 / 2 := by linarith
  have hlam1 : ‖lam‖ * Real.log y ≤ 1 := by linarith
  have hlam' : ‖lam‖ ≤ 1 / Real.log y := (le_div_iff₀ hly0).2 hlam1
  have hfl : ⌊y⌋₊ / n = ⌊y / n⌋₊ := (Nat.floor_div_natCast y n).symm
  set Nn := ⌊y / n⌋₊
  set G : ℝ → ℂ := fun v =>
    ((1 / Real.log y : ℝ) : ℂ) * ((t.kh.eval (v / Real.log y) : ℝ) : ℂ)
      * exp (-lam * (v : ℂ)) * AAmPoly t.q (Real.log y) lam (Real.log (y / n) - v) with hG_def
  have hfactor : ∑ p ∈ (Finset.Icc 1 (⌊y⌋₊ / n)).filter (fun p => p.Prime ∧ ¬ p ∣ n),
        (((Real.log (p : ℝ) / Real.log y) * t.kh.eval (Real.log (p : ℝ) / Real.log y) : ℝ) : ℂ)
          * (p : ℂ) ^ (-1 - lam) * ((((n * p : ℕ) : ℝ) / φ (n * p) : ℝ) : ℂ)
          * AAmPoly t.q (Real.log y) lam (Real.log (y / ((n * p : ℕ) : ℝ)))
      = (((n : ℝ) / φ n : ℝ) : ℂ)
        * ∑ p ∈ (Finset.Icc 1 Nn).filter (fun p => p.Prime ∧ ¬ p ∣ n),
            ((Real.log (p : ℝ) / ((p : ℝ) - 1) : ℝ) : ℂ) * G (Real.log (p : ℝ)) := by
    rw [hfl, Finset.mul_sum]
    refine Finset.sum_congr rfl fun p hp => ?_
    obtain ⟨_, hpp, hpn⟩ := Finset.mem_filter.mp hp
    have hp0 : (0 : ℝ) < p := by exact_mod_cast hpp.pos
    have hpC : (p : ℂ) ≠ 0 := by exact_mod_cast hp0.ne'
    have hcop : Nat.Coprime n p := ((Nat.Prime.coprime_iff_not_dvd hpp).mpr hpn).symm
    have htot : ((n * p : ℕ) : ℝ) / φ (n * p) = ((n : ℝ) / φ n) * ((p : ℝ) / ((p : ℝ) - 1)) := by
      have hφn : ((φ n : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.totient_pos.mpr hn).ne'
      have hp1 : (p : ℝ) - 1 ≠ 0 := by
        have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hpp.two_le
        linarith
      rw [Nat.totient_mul hcop, Nat.totient_prime hpp, Nat.cast_mul, Nat.cast_mul,
        Nat.cast_sub hpp.one_le, Nat.cast_one]
      field_simp
    have hcp : (p : ℂ) ^ (-1 - lam) = (p : ℂ)⁻¹ * exp (-lam * ((Real.log (p : ℝ) : ℝ) : ℂ)) := by
      rw [show (-1 - lam : ℂ) = -1 + -lam by ring, Complex.cpow_add _ _ hpC, Complex.cpow_neg_one,
        Complex.cpow_def_of_ne_zero hpC, Complex.natCast_log]
      congr 2; ring
    have hlog : Real.log (y / ((n * p : ℕ) : ℝ)) = Real.log (y / n) - Real.log (p : ℝ) := by
      rw [Nat.cast_mul, ← div_div, Real.log_div hz0.ne' hp0.ne']
    rw [htot, hcp, hlog, hG_def]
    push_cast
    field_simp
  have hG_bd : ∀ v ∈ Set.Icc 0 (Real.log (y / n)), ‖G v‖ ≤ 2 * t.K0 * M_a / Real.log y ^ 2 := by
    intro v hv
    have hv' : v ∈ Set.Icc 0 (Real.log y) := ⟨hv.1, hv.2.trans hV.2⟩
    have hVv : Real.log (y / n) - v ∈ Set.Icc 0 (Real.log y) :=
      ⟨by linarith [hv.2], by linarith [hv.1, hV.2]⟩
    have htv : v / Real.log y ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨div_nonneg hv'.1 hly0.le, (div_le_one hly0).2 hv'.2⟩
    rw [hG_def, norm_mul, norm_mul, norm_mul,
      Complex.norm_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / Real.log y),
      Complex.norm_real, Real.norm_eq_abs]
    have h12 : (1 / Real.log y) * |t.kh.eval (v / Real.log y)| * ‖exp (-lam * (v : ℂ))‖
        ≤ (1 / Real.log y) * t.K0 * 2 :=
      mul_le_mul (mul_le_mul_of_nonneg_left (t.kh_bound _ htv) (by positivity))
        (norm_exp_neg_lam_le_two hlam2 hv') (norm_nonneg _) (mul_nonneg (by positivity) t.K0_nonneg)
    have hA := norm_AAmPoly_le t.M0_nonneg t.M1_nonneg t.q_bound t.dq_bound hly0 hlam1 hVv
    calc _ ≤ (1 / Real.log y) * t.K0 * 2 * (M_a / Real.log y) :=
          mul_le_mul h12 hA (norm_nonneg _) (by positivity)
      _ = 2 * t.K0 * M_a / Real.log y ^ 2 := by ring
  have hG_cd : ContDiff ℝ 1 G := by
    rw [hG_def]
    have h1 : ContDiff ℝ 1 (fun v : ℝ => ((t.kh.eval (v / Real.log y) : ℝ) : ℂ)) :=
      (contDiff_poly_ofReal t.kh 1).comp (contDiff_id.div_const _)
    have h2 : ContDiff ℝ 1 (fun v : ℝ => exp (-lam * (v : ℂ))) :=
      Complex.contDiff_exp.comp (contDiff_const.mul Complex.ofRealCLM.contDiff)
    have h3 : ContDiff ℝ 1 (fun v : ℝ => AAmPoly t.q (Real.log y) lam (Real.log (y / n) - v)) :=
      (contDiff_AAmPoly t.q (Real.log y) lam).comp (contDiff_const.sub contDiff_id)
    exact ((contDiff_const.mul h1).mul h2).mul h3
  have hG_d_bd : ∀ v ∈ Set.Icc 0 (Real.log (y / n)),
      ‖deriv G v‖ ≤ 2 * (K1 * M_a + t.K0 * M_a + t.K0 * M_d) / Real.log y ^ 3 := by
    intro v hv
    have hv' : v ∈ Set.Icc 0 (Real.log y) := ⟨hv.1, hv.2.trans hV.2⟩
    have hVv : Real.log (y / n) - v ∈ Set.Icc 0 (Real.log y) :=
      ⟨by linarith [hv.2], by linarith [hv.1, hV.2]⟩
    have htv : v / Real.log y ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨div_nonneg hv'.1 hly0.le, (div_le_one hly0).2 hv'.2⟩
    have hd_kh := hasDerivAt_poly_div t.kh (Real.log y) v
    have hd_e := AQ.hasDerivAt_expNeg lam v
    have hd_A : HasDerivAt (fun v : ℝ => AAmPoly t.q (Real.log y) lam (Real.log (y / n) - v))
        (-deriv (AAmPoly t.q (Real.log y) lam) (Real.log (y / n) - v)) v := by
      have h1 : HasDerivAt (AAmPoly t.q (Real.log y) lam)
          (deriv (AAmPoly t.q (Real.log y) lam) (Real.log (y / n) - v)) (Real.log (y / n) - v) :=
        ((contDiff_AAmPoly t.q (Real.log y) lam).differentiable one_ne_zero _).hasDerivAt
      have h2 : HasDerivAt (fun v : ℝ => Real.log (y / n) - v) (-1) v := by
        simpa using (hasDerivAt_id v).const_sub (Real.log (y / n))
      exact (h1.scomp v h2).congr_deriv (neg_one_smul _ _)
    have hdG : HasDerivAt G
        (((1 / Real.log y : ℝ) : ℂ) *
          ((((t.kh.derivative.eval (v / Real.log y) / Real.log y : ℝ) : ℂ)
              * exp (-lam * (v : ℂ)) * AAmPoly t.q (Real.log y) lam (Real.log (y / n) - v))
            + (((t.kh.eval (v / Real.log y) : ℝ) : ℂ) * (-lam * exp (-lam * (v : ℂ)))
                * AAmPoly t.q (Real.log y) lam (Real.log (y / n) - v))
            + (((t.kh.eval (v / Real.log y) : ℝ) : ℂ) * exp (-lam * (v : ℂ))
                * (-deriv (AAmPoly t.q (Real.log y) lam) (Real.log (y / n) - v))))) v := by
      have h := (((hd_kh.const_mul ((1 / Real.log y : ℝ) : ℂ)).mul hd_e).mul hd_A)
      refine h.congr_deriv ?_
      simp only [Pi.mul_apply]
      ring
    rw [hdG.deriv, norm_mul, Complex.norm_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / Real.log y)]
    have hE := norm_exp_neg_lam_le_two hlam2 hv'
    have hA := norm_AAmPoly_le t.M0_nonneg t.M1_nonneg t.q_bound t.dq_bound hly0 hlam1 hVv
    have hdA := norm_deriv_AAmPoly_le t.dq_bound t.ddq_bound hly0 hlam1 hVv
    have b1 : ‖((t.kh.derivative.eval (v / Real.log y) / Real.log y : ℝ) : ℂ)
          * exp (-lam * (v : ℂ)) * AAmPoly t.q (Real.log y) lam (Real.log (y / n) - v)‖
        ≤ 2 * K1 * M_a / Real.log y ^ 2 := by
      rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_div, abs_of_pos hly0]
      have h12 : |t.kh.derivative.eval (v / Real.log y)| / Real.log y * ‖exp (-lam * (v : ℂ))‖
          ≤ (K1 / Real.log y) * 2 :=
        mul_le_mul (div_le_div_of_nonneg_right (hK1 _ htv) hly0.le) hE (norm_nonneg _) (by positivity)
      calc _ ≤ (K1 / Real.log y) * 2 * (M_a / Real.log y) :=
            mul_le_mul h12 hA (norm_nonneg _) (by positivity)
        _ = 2 * K1 * M_a / Real.log y ^ 2 := by ring
    have b2 : ‖((t.kh.eval (v / Real.log y) : ℝ) : ℂ) * (-lam * exp (-lam * (v : ℂ)))
          * AAmPoly t.q (Real.log y) lam (Real.log (y / n) - v)‖
        ≤ 2 * t.K0 * M_a / Real.log y ^ 2 := by
      rw [norm_mul, norm_mul, norm_mul, norm_neg, Complex.norm_real, Real.norm_eq_abs]
      have hle : ‖lam‖ * ‖exp (-lam * (v : ℂ))‖ ≤ (1 / Real.log y) * 2 :=
        mul_le_mul hlam' hE (norm_nonneg _) (by positivity)
      have h12 : |t.kh.eval (v / Real.log y)| * (‖lam‖ * ‖exp (-lam * (v : ℂ))‖)
          ≤ t.K0 * ((1 / Real.log y) * 2) :=
        mul_le_mul (t.kh_bound _ htv) hle (by positivity) t.K0_nonneg
      calc _ ≤ t.K0 * ((1 / Real.log y) * 2) * (M_a / Real.log y) :=
            mul_le_mul h12 hA (norm_nonneg _) (by positivity)
        _ = 2 * t.K0 * M_a / Real.log y ^ 2 := by ring
    have b3 : ‖((t.kh.eval (v / Real.log y) : ℝ) : ℂ) * exp (-lam * (v : ℂ))
          * (-deriv (AAmPoly t.q (Real.log y) lam) (Real.log (y / n) - v))‖
        ≤ 2 * t.K0 * M_d / Real.log y ^ 2 := by
      rw [norm_mul, norm_mul, norm_neg, Complex.norm_real, Real.norm_eq_abs]
      have h12 : |t.kh.eval (v / Real.log y)| * ‖exp (-lam * (v : ℂ))‖ ≤ t.K0 * 2 :=
        mul_le_mul (t.kh_bound _ htv) hE (norm_nonneg _) t.K0_nonneg
      calc _ ≤ t.K0 * 2 * (M_d / Real.log y ^ 2) :=
            mul_le_mul h12 hdA (norm_nonneg _) (by positivity)
        _ = 2 * t.K0 * M_d / Real.log y ^ 2 := by ring
    have b123 : ‖(((t.kh.derivative.eval (v / Real.log y) / Real.log y : ℝ) : ℂ)
            * exp (-lam * (v : ℂ)) * AAmPoly t.q (Real.log y) lam (Real.log (y / n) - v))
          + (((t.kh.eval (v / Real.log y) : ℝ) : ℂ) * (-lam * exp (-lam * (v : ℂ)))
              * AAmPoly t.q (Real.log y) lam (Real.log (y / n) - v))
          + (((t.kh.eval (v / Real.log y) : ℝ) : ℂ) * exp (-lam * (v : ℂ))
              * (-deriv (AAmPoly t.q (Real.log y) lam) (Real.log (y / n) - v)))‖
        ≤ 2 * (K1 * M_a + t.K0 * M_a + t.K0 * M_d) / Real.log y ^ 2 := by
      refine ((norm_add_le _ _).trans
        (add_le_add ((norm_add_le _ _).trans (add_le_add b1 b2)) b3)).trans_eq ?_
      ring
    calc 1 / Real.log y * ‖_‖
        ≤ 1 / Real.log y * (2 * (K1 * M_a + t.K0 * M_a + t.K0 * M_d) / Real.log y ^ 2) :=
          mul_le_mul_of_nonneg_left b123 (by positivity)
      _ = 2 * (K1 * M_a + t.K0 * M_a + t.K0 * M_d) / Real.log y ^ 3 := by ring
  have hlog_mem : ∀ p ∈ (Finset.Icc 1 Nn).filter Nat.Prime,
      Real.log (p : ℝ) ∈ Set.Icc 0 (Real.log (y / n)) := fun p hp => by
    have h1 := (Finset.mem_filter.mp hp).1
    have h2 : (p : ℝ) ≤ y / n := (Nat.cast_le.mpr (Finset.mem_Icc.mp h1).2).trans (Nat.floor_le hz0.le)
    exact ⟨Real.log_natCast_nonneg p, Real.log_le_log (by exact_mod_cast (Finset.mem_Icc.mp h1).1) h2⟩
  have hE1 : ‖∑ p ∈ (Finset.Icc 1 Nn).filter (fun p => p.Prime ∧ ¬ p ∣ n),
        ((Real.log (p : ℝ) / ((p : ℝ) - 1) : ℝ) : ℂ) * G (Real.log (p : ℝ))
      - ∑ p ∈ (Finset.Icc 1 Nn).filter (fun p => p.Prime ∧ ¬ p ∣ n),
        ((Real.log (p : ℝ) / (p : ℝ) : ℝ) : ℂ) * G (Real.log (p : ℝ))‖
      ≤ C1 / Real.log y ^ 2 := by
    rw [← Finset.sum_sub_distrib]
    refine (norm_sum_le _ _).trans ?_
    have hsub : (Finset.Icc 1 Nn).filter (fun p => p.Prime ∧ ¬ p ∣ n)
        ⊆ (Finset.Icc 1 Nn).filter Nat.Prime := fun p hp => by
      rw [Finset.mem_filter] at hp ⊢; exact ⟨hp.1, hp.2.1⟩
    calc ∑ p ∈ (Finset.Icc 1 Nn).filter (fun p => p.Prime ∧ ¬ p ∣ n), ‖_‖
        ≤ ∑ p ∈ (Finset.Icc 1 Nn).filter (fun p => p.Prime ∧ ¬ p ∣ n),
            (Real.log (p : ℝ) / ((p : ℝ) * ((p : ℝ) - 1))) * (2 * t.K0 * M_a / Real.log y ^ 2) := by
          refine Finset.sum_le_sum fun p hp => ?_
          have hpp : p.Prime := (Finset.mem_filter.mp hp).2.1
          have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hpp.two_le
          have hdiff : ((Real.log (p : ℝ) / ((p : ℝ) - 1) : ℝ) : ℂ) * G (Real.log (p : ℝ))
                - ((Real.log (p : ℝ) / (p : ℝ) : ℝ) : ℂ) * G (Real.log (p : ℝ))
              = ((Real.log (p : ℝ) / ((p : ℝ) * ((p : ℝ) - 1)) : ℝ) : ℂ) * G (Real.log (p : ℝ)) := by
            have hp0 : (p : ℝ) ≠ 0 := by linarith
            have hp1 : (p : ℝ) - 1 ≠ 0 := by linarith
            rw [← sub_mul, ← Complex.ofReal_sub]
            congr 2; field_simp; ring
          rw [hdiff, norm_mul, Complex.norm_of_nonneg (div_nonneg (Real.log_natCast_nonneg p) (by nlinarith))]
          exact mul_le_mul_of_nonneg_left (hG_bd _ (hlog_mem p (hsub hp)))
            (div_nonneg (Real.log_natCast_nonneg p) (by nlinarith))
      _ ≤ (∑ p ∈ (Finset.Icc 1 Nn).filter Nat.Prime, Real.log (p : ℝ) / ((p : ℝ) * ((p : ℝ) - 1)))
            * (2 * t.K0 * M_a / Real.log y ^ 2) := by
          rw [← Finset.sum_mul]
          refine mul_le_mul_of_nonneg_right (Finset.sum_le_sum_of_subset_of_nonneg hsub fun p hp _ => ?_) (by positivity)
          have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (Finset.mem_filter.mp hp).2.two_le
          exact div_nonneg (Real.log_natCast_nonneg p) (by nlinarith)
      _ ≤ A_c * (2 * t.K0 * M_a / Real.log y ^ 2) := mul_le_mul_of_nonneg_right (hAc Nn) (by positivity)
      _ = C1 / Real.log y ^ 2 := by simp only [C1]; ring
  have hE2 : ‖∑ p ∈ (Finset.Icc 1 Nn).filter (fun p => p.Prime ∧ ¬ p ∣ n),
        ((Real.log (p : ℝ) / (p : ℝ) : ℝ) : ℂ) * G (Real.log (p : ℝ))
      - ∑ p ∈ (Finset.Icc 1 Nn).filter Nat.Prime,
        ((Real.log (p : ℝ) / (p : ℝ) : ℝ) : ℂ) * G (Real.log (p : ℝ))‖
      ≤ C2 * varpi n / Real.log y ^ 2 := by
    have hsp : ∑ p ∈ (Finset.Icc 1 Nn).filter Nat.Prime,
          ((Real.log (p : ℝ) / (p : ℝ) : ℝ) : ℂ) * G (Real.log (p : ℝ))
        = (∑ p ∈ (Finset.Icc 1 Nn).filter (fun p => p.Prime ∧ ¬ p ∣ n),
            ((Real.log (p : ℝ) / (p : ℝ) : ℝ) : ℂ) * G (Real.log (p : ℝ)))
          + ∑ p ∈ (Finset.Icc 1 Nn).filter (fun p => p.Prime ∧ p ∣ n),
            ((Real.log (p : ℝ) / (p : ℝ) : ℝ) : ℂ) * G (Real.log (p : ℝ)) := by
      have h1 := Finset.sum_filter_add_sum_filter_not ((Finset.Icc 1 Nn).filter Nat.Prime)
        (fun p => ¬ p ∣ n) (fun p => ((Real.log (p : ℝ) / (p : ℝ) : ℝ) : ℂ) * G (Real.log (p : ℝ)))
      simp only [Finset.filter_filter, Classical.not_not] at h1
      exact h1.symm
    have hdiff : (∑ p ∈ (Finset.Icc 1 Nn).filter (fun p => p.Prime ∧ ¬ p ∣ n),
            ((Real.log (p : ℝ) / (p : ℝ) : ℝ) : ℂ) * G (Real.log (p : ℝ)))
          - ∑ p ∈ (Finset.Icc 1 Nn).filter Nat.Prime,
            ((Real.log (p : ℝ) / (p : ℝ) : ℝ) : ℂ) * G (Real.log (p : ℝ))
        = -(∑ p ∈ (Finset.Icc 1 Nn).filter (fun p => p.Prime ∧ p ∣ n),
            ((Real.log (p : ℝ) / (p : ℝ) : ℝ) : ℂ) * G (Real.log (p : ℝ))) := by
      rw [hsp]; ring
    rw [hdiff, norm_neg]
    have hsub_pf : (Finset.Icc 1 Nn).filter (fun p => p.Prime ∧ p ∣ n) ⊆ n.primeFactors := fun p hp => by
      obtain ⟨_, hpp, hpd⟩ := Finset.mem_filter.mp hp
      exact Nat.mem_primeFactors.mpr ⟨hpp, hpd, by omega⟩
    have hsub_pr : (Finset.Icc 1 Nn).filter (fun p => p.Prime ∧ p ∣ n)
        ⊆ (Finset.Icc 1 Nn).filter Nat.Prime := fun p hp => by
      rw [Finset.mem_filter] at hp ⊢; exact ⟨hp.1, hp.2.1⟩
    calc ‖∑ p ∈ (Finset.Icc 1 Nn).filter (fun p => p.Prime ∧ p ∣ n), _‖
        ≤ ∑ p ∈ (Finset.Icc 1 Nn).filter (fun p => p.Prime ∧ p ∣ n),
            (Real.log (p : ℝ) / ((p : ℝ) - 1)) * (2 * t.K0 * M_a / Real.log y ^ 2) := by
          refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun p hp => ?_)
          have hpp : p.Prime := (Finset.mem_filter.mp hp).2.1
          have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hpp.two_le
          have hlp : 0 ≤ Real.log (p : ℝ) := Real.log_natCast_nonneg p
          rw [norm_mul, Complex.norm_of_nonneg (div_nonneg hlp (by linarith))]
          have hle : Real.log (p : ℝ) / (p : ℝ) ≤ Real.log (p : ℝ) / ((p : ℝ) - 1) :=
            div_le_div_of_nonneg_left hlp (by linarith) (by linarith)
          exact mul_le_mul hle (hG_bd _ (hlog_mem p (hsub_pr hp))) (norm_nonneg _)
            (div_nonneg hlp (by linarith))
      _ ≤ (∑ p ∈ n.primeFactors, Real.log (p : ℝ) / ((p : ℝ) - 1)) * (2 * t.K0 * M_a / Real.log y ^ 2) := by
          rw [← Finset.sum_mul]
          refine mul_le_mul_of_nonneg_right (Finset.sum_le_sum_of_subset_of_nonneg hsub_pf fun p hp _ => ?_) (by positivity)
          have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).two_le
          exact div_nonneg (Real.log_natCast_nonneg p) (by linarith)
      _ = C2 * varpi n / Real.log y ^ 2 := by unfold varpi; simp only [C2]; ring
  have hE3 : ‖∑ p ∈ (Finset.Icc 1 Nn).filter Nat.Prime,
        ((Real.log (p : ℝ) / (p : ℝ) : ℝ) : ℂ) * G (Real.log (p : ℝ))
      - HAAm t (Real.log y) lam (Real.log (y / n))‖ ≤ C3 / Real.log y ^ 2 := by
    have h := hAp G hG_cd (Real.log (y / n)) hV.1
      (2 * t.K0 * M_a / Real.log y ^ 2)
      (2 * (K1 * M_a + t.K0 * M_a + t.K0 * M_d) / Real.log y ^ 3) hG_bd hG_d_bd
    rw [Real.exp_log hz0] at h
    have hVm : Real.log (y / n) * (2 * (K1 * M_a + t.K0 * M_a + t.K0 * M_d) / Real.log y ^ 3)
        ≤ 2 * (K1 * M_a + t.K0 * M_a + t.K0 * M_d) / Real.log y ^ 2 := by
      have hc0 : 0 ≤ 2 * (K1 * M_a + t.K0 * M_a + t.K0 * M_d) / Real.log y ^ 3 := by positivity
      calc _ ≤ Real.log y * (2 * (K1 * M_a + t.K0 * M_a + t.K0 * M_d) / Real.log y ^ 3) :=
            mul_le_mul_of_nonneg_right hV.2 hc0
        _ = 2 * (K1 * M_a + t.K0 * M_a + t.K0 * M_d) / Real.log y ^ 2 := by field_simp
    refine h.trans ?_
    calc A_p * (2 * t.K0 * M_a / Real.log y ^ 2 + _)
        ≤ A_p * (2 * t.K0 * M_a / Real.log y ^ 2
            + 2 * (K1 * M_a + t.K0 * M_a + t.K0 * M_d) / Real.log y ^ 2) :=
          mul_le_mul_of_nonneg_left (by linarith) hAp0
      _ = C3 / Real.log y ^ 2 := by simp only [C3]; ring
  rw [hfactor, ← mul_sub, norm_mul, Complex.norm_of_nonneg (by positivity : (0 : ℝ) ≤ (n : ℝ) / φ n)]
  set S_a := ∑ p ∈ (Finset.Icc 1 Nn).filter (fun p => p.Prime ∧ ¬ p ∣ n),
      ((Real.log (p : ℝ) / ((p : ℝ) - 1) : ℝ) : ℂ) * G (Real.log (p : ℝ))
  set S_b := ∑ p ∈ (Finset.Icc 1 Nn).filter (fun p => p.Prime ∧ ¬ p ∣ n),
      ((Real.log (p : ℝ) / (p : ℝ) : ℝ) : ℂ) * G (Real.log (p : ℝ))
  set S_c := ∑ p ∈ (Finset.Icc 1 Nn).filter Nat.Prime,
      ((Real.log (p : ℝ) / (p : ℝ) : ℝ) : ℂ) * G (Real.log (p : ℝ))
  set S_d := HAAm t (Real.log y) lam (Real.log (y / n))
  have htri : ‖S_a - S_d‖ ≤ (C1 + C2 + C3) * (1 + varpi n) / Real.log y ^ 2 := by
    have hde : S_a - S_d = (S_a - S_b) + (S_b - S_c) + (S_c - S_d) := by ring
    rw [hde]
    have ht1 : ‖(S_a - S_b) + (S_b - S_c) + (S_c - S_d)‖
        ≤ ‖S_a - S_b‖ + ‖S_b - S_c‖ + ‖S_c - S_d‖ :=
      (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
    have hvp0 : 0 ≤ varpi n := AQ.varpi_nonneg n
    have hC10 : 0 ≤ C1 := by positivity
    have hC20 : 0 ≤ C2 := by positivity
    have hC30 : 0 ≤ C3 := by positivity
    have hsum_le : C1 / Real.log y ^ 2 + C2 * varpi n / Real.log y ^ 2 + C3 / Real.log y ^ 2
        ≤ (C1 + C2 + C3) * (1 + varpi n) / Real.log y ^ 2 := by
      rw [← add_div, ← add_div]
      apply div_le_div_of_nonneg_right _ (sq_nonneg _)
      nlinarith
    linarith [ht1, hE1, hE2, hE3]
  calc (n : ℝ) / φ n * ‖S_a - S_d‖
      ≤ (n : ℝ) / φ n * ((C1 + C2 + C3) * (1 + varpi n) / Real.log y ^ 2) :=
        mul_le_mul_of_nonneg_left htri (by positivity)
    _ = (C1 + C2 + C3) * ((n : ℝ) / φ n * (1 + varpi n) / Real.log y ^ 2) := by ring
theorem AAnMk_asymp {C₀ : ℝ} (hM : MobiusHyp C₀) (t : MarkTerm) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ y : ℝ, Real.exp 1 ≤ y → ∀ lam : ℂ, ‖lam‖ * Real.log y ≤ 1 / 10 →
      ∀ n : ℕ, Squarefree n → (n : ℝ) ≤ y →
        ‖AAnMk t y lam n
            - (((n : ℝ) / φ n : ℝ) : ℂ)
                * (((kapSum t.kh y n : ℝ) : ℂ) * AAmPoly t.q (Real.log y) lam (Real.log (y / n))
                    - HAAm t (Real.log y) lam (Real.log (y / n)))‖
          ≤ C * (errA y n + (n : ℝ) / φ n * varpi n / Real.log y ^ 2) := by
  obtain ⟨CA, hCA0, hA⟩ := AAnPoly_asymp hM t.q t.q_zero
  obtain ⟨CE, hCE0, hE⟩ := sum_prime_errA_le
  obtain ⟨CH, hCH0, hH⟩ := prime_sum_HAAm_approx t
  obtain ⟨K, hK0, hK⟩ := T2D.abs_kapSum_le t.kh
  have hK0' := t.K0_nonneg
  refine ⟨K * CA + 2 * t.K0 * CA * CE + CH, by positivity, fun y hy lam hlam n hsq hny => ?_⟩
  have hy0 : 0 < y := lt_of_lt_of_le (Real.exp_pos 1) hy
  have hy2 : 2 ≤ y := by linarith [Real.add_one_le_exp (1 : ℝ)]
  have hly : 1 ≤ Real.log y := (Real.le_log_iff_exp_le hy0).mpr hy
  have hly0 : 0 < Real.log y := by linarith
  have hn : 1 ≤ n := Nat.pos_of_ne_zero hsq.ne_zero
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hlam2 : ‖lam‖ * Real.log y ≤ 1 / 2 := by linarith
  rw [AAnMk_eq t hy0.le lam hn]
  have hsplit : ((kapSum t.kh y n : ℝ) : ℂ) * AAnPoly t.q y lam n
        - (∑ p ∈ (Finset.Icc 1 (⌊y⌋₊ / n)).filter (fun p => p.Prime ∧ ¬ p ∣ n),
            (((Real.log (p : ℝ) / Real.log y) * t.kh.eval (Real.log (p : ℝ) / Real.log y) : ℝ) : ℂ)
              * (p : ℂ) ^ (-1 - lam) * AAnPoly t.q y lam (n * p))
        - (((n : ℝ) / φ n : ℝ) : ℂ)
            * (((kapSum t.kh y n : ℝ) : ℂ) * AAmPoly t.q (Real.log y) lam (Real.log (y / n))
                - HAAm t (Real.log y) lam (Real.log (y / n)))
      = ((kapSum t.kh y n : ℝ) : ℂ)
            * (AAnPoly t.q y lam n
                - (((n : ℝ) / φ n : ℝ) : ℂ) * AAmPoly t.q (Real.log y) lam (Real.log (y / n)))
        - (∑ p ∈ (Finset.Icc 1 (⌊y⌋₊ / n)).filter (fun p => p.Prime ∧ ¬ p ∣ n),
            (((Real.log (p : ℝ) / Real.log y) * t.kh.eval (Real.log (p : ℝ) / Real.log y) : ℝ) : ℂ)
              * (p : ℂ) ^ (-1 - lam)
              * (AAnPoly t.q y lam (n * p)
                  - ((((n * p : ℕ) : ℝ) / φ (n * p) : ℝ) : ℂ)
                      * AAmPoly t.q (Real.log y) lam (Real.log (y / ((n * p : ℕ) : ℝ)))))
        - (∑ p ∈ (Finset.Icc 1 (⌊y⌋₊ / n)).filter (fun p => p.Prime ∧ ¬ p ∣ n),
            (((Real.log (p : ℝ) / Real.log y) * t.kh.eval (Real.log (p : ℝ) / Real.log y) : ℝ) : ℂ)
              * (p : ℂ) ^ (-1 - lam) * ((((n * p : ℕ) : ℝ) / φ (n * p) : ℝ) : ℂ)
              * AAmPoly t.q (Real.log y) lam (Real.log (y / ((n * p : ℕ) : ℝ)))
          - (((n : ℝ) / φ n : ℝ) : ℂ) * HAAm t (Real.log y) lam (Real.log (y / n))) := by
    simp only [mul_sub, Finset.sum_sub_distrib, mul_assoc]; ring
  rw [hsplit]
  have b1 : ‖((kapSum t.kh y n : ℝ) : ℂ)
        * (AAnPoly t.q y lam n
            - (((n : ℝ) / φ n : ℝ) : ℂ) * AAmPoly t.q (Real.log y) lam (Real.log (y / n)))‖
      ≤ K * CA * errA y n := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    calc |kapSum t.kh y n| * ‖_‖ ≤ K * (CA * errA y n) :=
          mul_le_mul (hK y hy2 n hsq hny) (hA y hy2 lam hlam n hn hny) (norm_nonneg _) hK0
      _ = K * CA * errA y n := by ring
  have b2 : ‖∑ p ∈ (Finset.Icc 1 (⌊y⌋₊ / n)).filter (fun p => p.Prime ∧ ¬ p ∣ n),
        (((Real.log (p : ℝ) / Real.log y) * t.kh.eval (Real.log (p : ℝ) / Real.log y) : ℝ) : ℂ)
          * (p : ℂ) ^ (-1 - lam)
          * (AAnPoly t.q y lam (n * p)
              - ((((n * p : ℕ) : ℝ) / φ (n * p) : ℝ) : ℂ)
                  * AAmPoly t.q (Real.log y) lam (Real.log (y / ((n * p : ℕ) : ℝ))))‖
      ≤ 2 * t.K0 * CA * CE * errA y n := by
    refine (norm_sum_le _ _).trans ?_
    have hpt : ∀ p ∈ (Finset.Icc 1 (⌊y⌋₊ / n)).filter (fun p => p.Prime ∧ ¬ p ∣ n),
        ‖(((Real.log (p : ℝ) / Real.log y) * t.kh.eval (Real.log (p : ℝ) / Real.log y) : ℝ) : ℂ)
          * (p : ℂ) ^ (-1 - lam)
          * (AAnPoly t.q y lam (n * p)
              - ((((n * p : ℕ) : ℝ) / φ (n * p) : ℝ) : ℂ)
                  * AAmPoly t.q (Real.log y) lam (Real.log (y / ((n * p : ℕ) : ℝ))))‖
          ≤ (2 * t.K0 * CA) * ((Real.log (p : ℝ) / (Real.log y * p)) * errA y (n * p)) := by
      intro p hp
      obtain ⟨hpI, hpp, _⟩ := Finset.mem_filter.mp hp
      have hp0 : (0 : ℝ) < p := by exact_mod_cast hpp.pos
      have hpC : (p : ℂ) ≠ 0 := by exact_mod_cast hp0.ne'
      have hnpy : ((n * p : ℕ) : ℝ) ≤ y := by
        have h1 : p ≤ ⌊y / n⌋₊ := by rw [Nat.floor_div_natCast]; exact (Finset.mem_Icc.mp hpI).2
        have h2 : (p : ℝ) ≤ y / n := (Nat.cast_le.mpr h1).trans (Nat.floor_le (by positivity))
        rw [Nat.cast_mul, mul_comm]; exact (le_div_iff₀ hn0).mp h2
      have hn1' : (1 : ℝ) ≤ n := by exact_mod_cast hn
      have hpy : (p : ℝ) ≤ y := (le_mul_of_one_le_left hp0.le hn1').trans
        (by rwa [Nat.cast_mul] at hnpy)
      have hlp_mem : Real.log (p : ℝ) ∈ Set.Icc 0 (Real.log y) :=
        ⟨Real.log_natCast_nonneg p, Real.log_le_log hp0 hpy⟩
      have htp : Real.log (p : ℝ) / Real.log y ∈ Set.Icc (0 : ℝ) 1 :=
        ⟨div_nonneg hlp_mem.1 hly0.le, (div_le_one hly0).2 hlp_mem.2⟩
      have hcp : ‖(p : ℂ) ^ (-1 - lam)‖ ≤ 2 / p := by
        have e : (p : ℂ) ^ (-1 - lam) = (p : ℂ)⁻¹ * exp (-lam * ((Real.log (p : ℝ) : ℝ) : ℂ)) := by
          rw [show (-1 - lam : ℂ) = -1 + -lam by ring, Complex.cpow_add _ _ hpC, Complex.cpow_neg_one,
            Complex.cpow_def_of_ne_zero hpC, Complex.natCast_log]; congr 2; ring
        rw [e, norm_mul, norm_inv, Complex.norm_natCast]
        calc (p : ℝ)⁻¹ * ‖exp (-lam * ((Real.log (p : ℝ) : ℝ) : ℂ))‖
            ≤ (p : ℝ)⁻¹ * 2 := mul_le_mul_of_nonneg_left (norm_exp_neg_lam_le_two hlam2 hlp_mem) (by positivity)
          _ = 2 / p := by ring
      have hAp := hA y hy2 lam hlam (n * p) (Nat.mul_pos hn hpp.pos) hnpy
      rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_mul,
        abs_of_nonneg htp.1]
      have h12 : (Real.log (p : ℝ) / Real.log y) * |t.kh.eval (Real.log (p : ℝ) / Real.log y)|
            * ‖(p : ℂ) ^ (-1 - lam)‖
          ≤ (Real.log (p : ℝ) / Real.log y) * t.K0 * (2 / p) :=
        mul_le_mul (mul_le_mul_of_nonneg_left (t.kh_bound _ htp) htp.1) hcp (norm_nonneg _)
          (mul_nonneg htp.1 t.K0_nonneg)
      calc _ ≤ (Real.log (p : ℝ) / Real.log y) * t.K0 * (2 / p) * (CA * errA y (n * p)) :=
            mul_le_mul h12 hAp (norm_nonneg _) (by positivity)
        _ = (2 * t.K0 * CA) * ((Real.log (p : ℝ) / (Real.log y * p)) * errA y (n * p)) := by ring
    calc ∑ p ∈ (Finset.Icc 1 (⌊y⌋₊ / n)).filter (fun p => p.Prime ∧ ¬ p ∣ n),
          ‖(((Real.log (p : ℝ) / Real.log y) * t.kh.eval (Real.log (p : ℝ) / Real.log y) : ℝ) : ℂ)
            * (p : ℂ) ^ (-1 - lam)
            * (AAnPoly t.q y lam (n * p)
                - ((((n * p : ℕ) : ℝ) / φ (n * p) : ℝ) : ℂ)
                    * AAmPoly t.q (Real.log y) lam (Real.log (y / ((n * p : ℕ) : ℝ))))‖
        ≤ (2 * t.K0 * CA)
            * ∑ p ∈ (Finset.Icc 1 (⌊y⌋₊ / n)).filter (fun p => p.Prime ∧ ¬ p ∣ n),
                (Real.log (p : ℝ) / (Real.log y * p)) * errA y (n * p) := by
          rw [Finset.mul_sum]; exact Finset.sum_le_sum hpt
      _ ≤ (2 * t.K0 * CA) * (CE * mobiusF (1 / 32) n / Real.log y ^ 2) :=
          mul_le_mul_of_nonneg_left (hE y hy n hn hny) (by positivity)
      _ ≤ 2 * t.K0 * CA * CE * errA y n := by
          unfold errA
          have hFn0 : 0 ≤ mobiusF (1 / 32) n := (mobiusF_pos (by norm_num) n).le
          have hr0 : 0 ≤ ((n : ℝ) / y) ^ (1 / 32 : ℝ) / Real.log y := by positivity
          have hc0 : 0 ≤ 2 * t.K0 * CA * CE := by positivity
          have hge : 0 ≤ 2 * t.K0 * CA * CE * mobiusF (1 / 32) n
              * (((n : ℝ) / y) ^ (1 / 32 : ℝ) / Real.log y) :=
            mul_nonneg (mul_nonneg hc0 hFn0) hr0
          have e : 2 * t.K0 * CA * CE
                * (mobiusF (1 / 32) n * (((n : ℝ) / y) ^ (1 / 32 : ℝ) / Real.log y + 1 / Real.log y ^ 2))
              = 2 * t.K0 * CA * CE * mobiusF (1 / 32) n * (((n : ℝ) / y) ^ (1 / 32 : ℝ) / Real.log y)
                + 2 * t.K0 * CA * (CE * mobiusF (1 / 32) n / Real.log y ^ 2) := by ring
          linarith
  have b3 : ‖(∑ p ∈ (Finset.Icc 1 (⌊y⌋₊ / n)).filter (fun p => p.Prime ∧ ¬ p ∣ n),
          (((Real.log (p : ℝ) / Real.log y) * t.kh.eval (Real.log (p : ℝ) / Real.log y) : ℝ) : ℂ)
            * (p : ℂ) ^ (-1 - lam) * ((((n * p : ℕ) : ℝ) / φ (n * p) : ℝ) : ℂ)
            * AAmPoly t.q (Real.log y) lam (Real.log (y / ((n * p : ℕ) : ℝ))))
        - (((n : ℝ) / φ n : ℝ) : ℂ) * HAAm t (Real.log y) lam (Real.log (y / n))‖
      ≤ CH * (errA y n + (n : ℝ) / φ n * varpi n / Real.log y ^ 2) := by
    refine (hH y hy lam hlam n hn hny).trans ?_
    refine mul_le_mul_of_nonneg_left ?_ hCH0
    have hdivF := div_totient_le_mobiusF hn
    have h1 : (n : ℝ) / φ n / Real.log y ^ 2 ≤ errA y n := by
      unfold errA
      have hr0 : 0 ≤ ((n : ℝ) / y) ^ (1 / 32 : ℝ) / Real.log y := by positivity
      have hFn0 : 0 ≤ mobiusF (1 / 32) n := (mobiusF_pos (by norm_num) n).le
      have hle : (n : ℝ) / φ n / Real.log y ^ 2 ≤ mobiusF (1 / 32) n / Real.log y ^ 2 :=
        div_le_div_of_nonneg_right hdivF (sq_nonneg _)
      have e : mobiusF (1 / 32) n * (1 / Real.log y ^ 2) = mobiusF (1 / 32) n / Real.log y ^ 2 := by ring
      nlinarith
    have e2 : (n : ℝ) / φ n * (1 + varpi n) / Real.log y ^ 2
        = (n : ℝ) / φ n / Real.log y ^ 2 + (n : ℝ) / φ n * varpi n / Real.log y ^ 2 := by ring
    linarith
  set X1 := ((kapSum t.kh y n : ℝ) : ℂ)
      * (AAnPoly t.q y lam n
          - (((n : ℝ) / φ n : ℝ) : ℂ) * AAmPoly t.q (Real.log y) lam (Real.log (y / n)))
  set X2 := ∑ p ∈ (Finset.Icc 1 (⌊y⌋₊ / n)).filter (fun p => p.Prime ∧ ¬ p ∣ n),
      (((Real.log (p : ℝ) / Real.log y) * t.kh.eval (Real.log (p : ℝ) / Real.log y) : ℝ) : ℂ)
        * (p : ℂ) ^ (-1 - lam)
        * (AAnPoly t.q y lam (n * p)
            - ((((n * p : ℕ) : ℝ) / φ (n * p) : ℝ) : ℂ)
                * AAmPoly t.q (Real.log y) lam (Real.log (y / ((n * p : ℕ) : ℝ))))
  set X3 := (∑ p ∈ (Finset.Icc 1 (⌊y⌋₊ / n)).filter (fun p => p.Prime ∧ ¬ p ∣ n),
        (((Real.log (p : ℝ) / Real.log y) * t.kh.eval (Real.log (p : ℝ) / Real.log y) : ℝ) : ℂ)
          * (p : ℂ) ^ (-1 - lam) * ((((n * p : ℕ) : ℝ) / φ (n * p) : ℝ) : ℂ)
          * AAmPoly t.q (Real.log y) lam (Real.log (y / ((n * p : ℕ) : ℝ))))
      - (((n : ℝ) / φ n : ℝ) : ℂ) * HAAm t (Real.log y) lam (Real.log (y / n))
  have htri : ‖X1 - X2 - X3‖ ≤ ‖X1‖ + ‖X2‖ + ‖X3‖ :=
    (norm_sub_le (X1 - X2) X3).trans (add_le_add (norm_sub_le X1 X2) le_rfl)
  have hv0 : 0 ≤ (n : ℝ) / φ n * varpi n / Real.log y ^ 2 := by
    have := AQ.varpi_nonneg n; positivity
  have hEA0 : 0 ≤ errA y n := SN.errA_nonneg (by linarith) n
  have hle : (K * CA + 2 * t.K0 * CA * CE) * errA y n
      ≤ (K * CA + 2 * t.K0 * CA * CE) * (errA y n + (n : ℝ) / φ n * varpi n / Real.log y ^ 2) :=
    mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  calc ‖X1 - X2 - X3‖ ≤ ‖X1‖ + ‖X2‖ + ‖X3‖ := htri
    _ ≤ K * CA * errA y n + 2 * t.K0 * CA * CE * errA y n
        + CH * (errA y n + (n : ℝ) / φ n * varpi n / Real.log y ^ 2) := add_le_add (add_le_add b1 b2) b3
    _ = (K * CA + 2 * t.K0 * CA * CE) * errA y n
        + CH * (errA y n + (n : ℝ) / φ n * varpi n / Real.log y ^ 2) := by ring
    _ ≤ (K * CA + 2 * t.K0 * CA * CE) * (errA y n + (n : ℝ) / φ n * varpi n / Real.log y ^ 2)
        + CH * (errA y n + (n : ℝ) / φ n * varpi n / Real.log y ^ 2) := add_le_add hle le_rfl
    _ = (K * CA + 2 * t.K0 * CA * CE + CH) * (errA y n + (n : ℝ) / φ n * varpi n / Real.log y ^ 2) := by ring
theorem prime_sum_HQQm_E1 (t : MarkTerm) {C_dm A_c A_2 : ℝ}
    (hAc : ∀ N : ℕ, ∑ p ∈ (Finset.Icc 1 N).filter Nat.Prime, Real.log (p : ℝ) / ((p : ℝ) * ((p : ℝ) - 1)) ≤ A_c)
    (hA2 : ∀ N : ℕ, ∑ p ∈ (Finset.Icc 1 N).filter Nat.Prime, Real.log (p : ℝ) ^ 2 / ((p : ℝ) * ((p : ℝ) - 1)) ≤ A_2)
    (hCdm : ∀ ρ : ℝ, ∀ p : ℕ, p.Prime → 0 < ρ → ρ * Real.log p ≤ 1 / 100 →
      ∀ ε α ν β w : ℂ, ‖ε‖ ≤ 6 * ρ → ‖α‖ ≤ ρ → ‖ν‖ ≤ ρ → ‖β‖ ≤ ρ → ‖w‖ ≤ ρ →
        ‖1 - taup ε α ν β w p - msh ε α ν β w (Real.log p)‖ ≤ C_dm * ρ * Real.log p / p)
    {y ρ : ℝ} (hy : Real.exp 1 ≤ y) (hρ : 0 < ρ) (hρly : ρ * Real.log y ≤ 1 / 100)
    {ε α ν β w : ℂ} (hε : ‖ε‖ ≤ 6 * ρ) (hα : ‖α‖ ≤ ρ) (hν : ‖ν‖ ≤ ρ) (hβ : ‖β‖ ≤ ρ) (hw : ‖w‖ ≤ ρ)
    {n : ℕ} (hn : 1 ≤ n) (hny : (n : ℝ) ≤ y) :
    ‖∑ p ∈ (Finset.Icc 1 ⌊y / n⌋₊).filter (fun p => p.Prime ∧ ¬ p ∣ n),
        ((Real.log (p : ℝ) : ℝ) : ℂ) * (taup ε α ν β w p / ((p : ℂ) - 1))
          * (((1 / Real.log y : ℝ) : ℂ) * ((t.kh.eval (Real.log (p : ℝ) / Real.log y) : ℝ) : ℂ)
              * QQmPoly t.q (Real.log y) ε α ν β w (Real.log (y / n) - Real.log (p : ℝ)))
      - ∑ p ∈ (Finset.Icc 1 ⌊y / n⌋₊).filter (fun p => p.Prime ∧ ¬ p ∣ n),
        ((Real.log (p : ℝ) / (p : ℝ) : ℝ) : ℂ)
          * (((1 / Real.log y : ℝ) : ℂ) * ((t.kh.eval (Real.log (p : ℝ) / Real.log y) : ℝ) : ℂ)
              * (1 - msh ε α ν β w (Real.log (p : ℝ)))
              * QQmPoly t.q (Real.log y) ε α ν β w (Real.log (y / n) - Real.log (p : ℝ)))‖
      ≤ 2 * t.K0 * t.M1 * (|C_dm| * A_2 + 10 * A_c) / Real.log y ^ 2 := by
  have hK0' := t.K0_nonneg
  have hM1' := t.M1_nonneg
  have hy0 : 0 < y := lt_of_lt_of_le (Real.exp_pos 1) hy
  have hly : 1 ≤ Real.log y := (Real.le_log_iff_exp_le hy0).mpr hy
  have hly0 : 0 < Real.log y := by linarith
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hz : 1 ≤ y / n := (one_le_div hn0).mpr hny
  have hz0 : 0 < y / n := by linarith
  have hV : Real.log (y / n) ∈ Set.Icc 0 (Real.log y) :=
    ⟨Real.log_nonneg hz, Real.log_le_log hz0 (div_le_self hy0.le (by exact_mod_cast hn))⟩
  set Nn := ⌊y / n⌋₊
  set F0 : ℝ → ℂ := fun v =>
    ((1 / Real.log y : ℝ) : ℂ) * ((t.kh.eval (v / Real.log y) : ℝ) : ℂ)
      * QQmPoly t.q (Real.log y) ε α ν β w (Real.log (y / n) - v) with hF0_def
  have hlog_mem : ∀ p ∈ (Finset.Icc 1 Nn).filter Nat.Prime,
      Real.log (p : ℝ) ∈ Set.Icc 0 (Real.log (y / n)) := fun p hp => by
    have h1 := (Finset.mem_filter.mp hp).1
    have h2 : (p : ℝ) ≤ y / n := (Nat.cast_le.mpr (Finset.mem_Icc.mp h1).2).trans (Nat.floor_le hz0.le)
    exact ⟨Real.log_natCast_nonneg p, Real.log_le_log (by exact_mod_cast (Finset.mem_Icc.mp h1).1) h2⟩
  have hF0_bd : ∀ v ∈ Set.Icc 0 (Real.log (y / n)), ‖F0 v‖ ≤ 2 * t.K0 * t.M1 / Real.log y ^ 2 := by
    intro v hv
    have hv' : v ∈ Set.Icc 0 (Real.log y) := ⟨hv.1, hv.2.trans hV.2⟩
    have hVv : Real.log (y / n) - v ∈ Set.Icc 0 (Real.log y) :=
      ⟨by linarith [hv.2], by linarith [hv.1, hV.2]⟩
    have htv : v / Real.log y ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨div_nonneg hv'.1 hly0.le, (div_le_one hly0).2 hv'.2⟩
    rw [hF0_def, norm_mul, norm_mul,
      Complex.norm_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / Real.log y),
      Complex.norm_real, Real.norm_eq_abs]
    have hQ := norm_QQmPoly_le t.M1_nonneg t.dq_bound hly0 hρ hρly hε hα hν hβ hw hVv
    calc _ ≤ (1 / Real.log y) * t.K0 * (2 * t.M1 / Real.log y) :=
          mul_le_mul (mul_le_mul_of_nonneg_left (t.kh_bound _ htv) (by positivity))
            hQ (norm_nonneg _) (mul_nonneg (by positivity) t.K0_nonneg)
      _ = 2 * t.K0 * t.M1 / Real.log y ^ 2 := by ring
  rw [← Finset.sum_sub_distrib]
  refine (norm_sum_le _ _).trans ?_
  have hsub : (Finset.Icc 1 Nn).filter (fun p => p.Prime ∧ ¬ p ∣ n)
      ⊆ (Finset.Icc 1 Nn).filter Nat.Prime := fun p hp => by
    rw [Finset.mem_filter] at hp ⊢; exact ⟨hp.1, hp.2.1⟩
  have hρ1 : ρ ≤ 1 := by nlinarith
  calc ∑ p ∈ (Finset.Icc 1 Nn).filter (fun p => p.Prime ∧ ¬ p ∣ n), ‖_‖
      ≤ ∑ p ∈ (Finset.Icc 1 Nn).filter (fun p => p.Prime ∧ ¬ p ∣ n),
          (|C_dm| * (Real.log (p : ℝ) ^ 2 / ((p : ℝ) * ((p : ℝ) - 1)))
            + 10 * (Real.log (p : ℝ) / ((p : ℝ) * ((p : ℝ) - 1))))
            * (2 * t.K0 * t.M1 / Real.log y ^ 2) := by
        refine Finset.sum_le_sum fun p hp => ?_
        have hpp : p.Prime := (Finset.mem_filter.mp hp).2.1
        have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hpp.two_le
        have hp0 : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hpp.ne_zero
        have hp1 : (p : ℂ) - 1 ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hpp.ne_one)
        have hlp_mem := hlog_mem p (hsub hp)
        have hlp_y : Real.log (p : ℝ) ≤ Real.log y := hlp_mem.2.trans hV.2
        have hρp : ρ * Real.log (p : ℝ) ≤ 1 / 100 :=
          (mul_le_mul_of_nonneg_left hlp_y hρ.le).trans hρly
        have hdiff : ((Real.log (p : ℝ) : ℝ) : ℂ) * (taup ε α ν β w p / ((p : ℂ) - 1)) * F0 (Real.log (p : ℝ))
              - ((Real.log (p : ℝ) / (p : ℝ) : ℝ) : ℂ)
                * (((1 / Real.log y : ℝ) : ℂ) * ((t.kh.eval (Real.log (p : ℝ) / Real.log y) : ℝ) : ℂ)
                    * (1 - msh ε α ν β w (Real.log (p : ℝ)))
                    * QQmPoly t.q (Real.log y) ε α ν β w (Real.log (y / n) - Real.log (p : ℝ)))
            = ((Real.log (p : ℝ) : ℝ) : ℂ) *
                ((taup ε α ν β w p - (1 - msh ε α ν β w (Real.log (p : ℝ)))) / ((p : ℂ) - 1)
                  + (1 - msh ε α ν β w (Real.log (p : ℝ))) / ((p : ℂ) * ((p : ℂ) - 1)))
                * F0 (Real.log (p : ℝ)) := by
          rw [hF0_def]; push_cast; field_simp; ring
        rw [hdiff, norm_mul, norm_mul, Complex.norm_of_nonneg hlp_mem.1]
        have hdm := hCdm ρ p hpp hρ hρp ε α ν β w hε hα hν hβ hw
        have hdm' : ‖taup ε α ν β w p - (1 - msh ε α ν β w (Real.log (p : ℝ)))‖
            ≤ |C_dm| * Real.log (p : ℝ) / (p : ℝ) := by
          have heq : taup ε α ν β w p - (1 - msh ε α ν β w (Real.log (p : ℝ)))
              = -((1 - taup ε α ν β w p) - msh ε α ν β w (Real.log (p : ℝ))) := by ring
          rw [heq, norm_neg]
          refine hdm.trans ?_
          have : C_dm * ρ * Real.log (p : ℝ) ≤ |C_dm| * Real.log (p : ℝ) := by
            have h1 : C_dm * (ρ * Real.log (p : ℝ)) ≤ |C_dm| * (ρ * Real.log (p : ℝ)) :=
              mul_le_mul_of_nonneg_right (le_abs_self _) (mul_nonneg hρ.le hlp_mem.1)
            have h2 : |C_dm| * (ρ * Real.log (p : ℝ)) ≤ |C_dm| * (1 * Real.log (p : ℝ)) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hρ1 hlp_mem.1) (abs_nonneg _)
            linarith
          exact div_le_div_of_nonneg_right this (by linarith)
        have hnp1 : ‖(p : ℂ) - 1‖ = (p : ℝ) - 1 := by
          have e : (p : ℂ) - 1 = (((p : ℝ) - 1 : ℝ) : ℂ) := by push_cast; ring
          rw [e, Complex.norm_of_nonneg (by linarith)]
        have hT := norm_one_sub_msh_le_ten hρ hρly hε hα hν hβ hw ⟨hlp_mem.1, hlp_y⟩
        have hmid : Real.log (p : ℝ)
            * ‖(taup ε α ν β w p - (1 - msh ε α ν β w (Real.log (p : ℝ)))) / ((p : ℂ) - 1)
              + (1 - msh ε α ν β w (Real.log (p : ℝ))) / ((p : ℂ) * ((p : ℂ) - 1))‖
            ≤ |C_dm| * (Real.log (p : ℝ) ^ 2 / ((p : ℝ) * ((p : ℝ) - 1)))
              + 10 * (Real.log (p : ℝ) / ((p : ℝ) * ((p : ℝ) - 1))) := by
          have t1 : ‖(taup ε α ν β w p - (1 - msh ε α ν β w (Real.log (p : ℝ)))) / ((p : ℂ) - 1)‖
              ≤ |C_dm| * Real.log (p : ℝ) / ((p : ℝ) * ((p : ℝ) - 1)) := by
            rw [norm_div, hnp1]
            calc _ ≤ (|C_dm| * Real.log (p : ℝ) / (p : ℝ)) / ((p : ℝ) - 1) :=
                  div_le_div_of_nonneg_right hdm' (by linarith)
              _ = |C_dm| * Real.log (p : ℝ) / ((p : ℝ) * ((p : ℝ) - 1)) := by rw [div_div]
          have t2 : ‖(1 - msh ε α ν β w (Real.log (p : ℝ))) / ((p : ℂ) * ((p : ℂ) - 1))‖
              ≤ 10 / ((p : ℝ) * ((p : ℝ) - 1)) := by
            rw [norm_div, norm_mul, Complex.norm_natCast, hnp1]
            exact div_le_div_of_nonneg_right hT (by nlinarith)
          calc Real.log (p : ℝ) * ‖_ + _‖
              ≤ Real.log (p : ℝ) * (|C_dm| * Real.log (p : ℝ) / ((p : ℝ) * ((p : ℝ) - 1))
                  + 10 / ((p : ℝ) * ((p : ℝ) - 1))) :=
                mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans (add_le_add t1 t2)) hlp_mem.1
            _ = _ := by ring
        exact mul_le_mul hmid (hF0_bd _ hlp_mem) (norm_nonneg _) (by
          have : (0 : ℝ) < (p : ℝ) * ((p : ℝ) - 1) := by nlinarith
          positivity)
    _ = (|C_dm| * (∑ p ∈ (Finset.Icc 1 Nn).filter (fun p => p.Prime ∧ ¬ p ∣ n),
            Real.log (p : ℝ) ^ 2 / ((p : ℝ) * ((p : ℝ) - 1)))
          + 10 * (∑ p ∈ (Finset.Icc 1 Nn).filter (fun p => p.Prime ∧ ¬ p ∣ n),
            Real.log (p : ℝ) / ((p : ℝ) * ((p : ℝ) - 1))))
        * (2 * t.K0 * t.M1 / Real.log y ^ 2) := by
        rw [← Finset.sum_mul, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    _ ≤ (|C_dm| * A_2 + 10 * A_c) * (2 * t.K0 * t.M1 / Real.log y ^ 2) := by
        refine mul_le_mul_of_nonneg_right (add_le_add ?_ ?_) (by positivity)
        · refine mul_le_mul_of_nonneg_left ((Finset.sum_le_sum_of_subset_of_nonneg hsub fun p hp _ => ?_).trans (hA2 Nn)) (abs_nonneg _)
          have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (Finset.mem_filter.mp hp).2.two_le
          exact div_nonneg (sq_nonneg _) (by nlinarith)
        · refine mul_le_mul_of_nonneg_left ((Finset.sum_le_sum_of_subset_of_nonneg hsub fun p hp _ => ?_).trans (hAc Nn)) (by norm_num)
          have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (Finset.mem_filter.mp hp).2.two_le
          exact div_nonneg (Real.log_natCast_nonneg p) (by nlinarith)
    _ = 2 * t.K0 * t.M1 * (|C_dm| * A_2 + 10 * A_c) / Real.log y ^ 2 := by ring
theorem prime_sum_HQQm_approx (t : MarkTerm) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ y : ℝ, Real.exp 1 ≤ y → ∀ ρ : ℝ, 0 < ρ →
      ρ * Real.log y ≤ 1 / 100 → ∀ ε α ν β w : ℂ, ‖ε‖ ≤ 6 * ρ → ‖α‖ ≤ ρ → ‖ν‖ ≤ ρ →
      ‖β‖ ≤ ρ → ‖w‖ ≤ ρ → ∀ n : ℕ, 1 ≤ n → (n : ℝ) ≤ y →
        ‖∑ p ∈ (Finset.Icc 1 (⌊y⌋₊ / n)).filter (fun p => p.Prime ∧ ¬ p ∣ n),
            (((Real.log (p : ℝ) / Real.log y) * t.kh.eval (Real.log (p : ℝ) / Real.log y) : ℝ) : ℂ)
              * (taup ε α ν β w p / (p : ℂ)) * ((((n * p : ℕ) : ℝ) / φ (n * p) : ℝ) : ℂ)
              * QQmPoly t.q (Real.log y) ε α ν β w (Real.log (y / ((n * p : ℕ) : ℝ)))
          - (((n : ℝ) / φ n : ℝ) : ℂ) * HQQm t (Real.log y) ε α ν β w (Real.log (y / n))‖
          ≤ C * ((n : ℝ) / φ n * (1 + varpi n) / Real.log y ^ 2) := by
  obtain ⟨A_p, hAp0, hAp⟩ := sum_prime_log_div_C1_cplx
  obtain ⟨A_c, hAc0, hAc⟩ := T2D.sum_prime_log_div_mul_sub_one_le
  obtain ⟨A_2, hA20, hA2⟩ := sum_prime_log_sq_div_le
  obtain ⟨C_dm, hCdm⟩ := norm_delta_sub_msh_le
  obtain ⟨K1, hK10, hK1⟩ := T2D.exists_bound_Icc_one (fun x => t.kh.derivative.eval x)
    t.kh.derivative.continuous
  have hK0' := t.K0_nonneg
  have hM1' := t.M1_nonneg
  have hM2' := t.M2_nonneg
  set C1 : ℝ := 2 * t.K0 * t.M1 * (|C_dm| * A_2 + 10 * A_c)
  set C2 : ℝ := 20 * t.K0 * t.M1
  set C3 : ℝ := A_p * (20 * t.K0 * t.M1 + (20 * K1 * t.M1 + 40 * t.K0 * t.M1
      + 10 * t.K0 * (2 * t.M2 + t.M1)))
  refine ⟨C1 + C2 + C3, by positivity, fun y hy ρ hρ hρly ε α ν β w hε hα hν hβ hw n hn hny => ?_⟩
  have hy0 : 0 < y := lt_of_lt_of_le (Real.exp_pos 1) hy
  have hly : 1 ≤ Real.log y := (Real.le_log_iff_exp_le hy0).mpr hy
  have hly0 : 0 < Real.log y := by linarith
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hz : 1 ≤ y / n := (one_le_div hn0).mpr hny
  have hz0 : 0 < y / n := by linarith
  have hV : Real.log (y / n) ∈ Set.Icc 0 (Real.log y) :=
    ⟨Real.log_nonneg hz, Real.log_le_log hz0 (div_le_self hy0.le (by exact_mod_cast hn))⟩
  have hfl : ⌊y⌋₊ / n = ⌊y / n⌋₊ := (Nat.floor_div_natCast y n).symm
  set Nn := ⌊y / n⌋₊
  set G : ℝ → ℂ := fun v =>
    ((1 / Real.log y : ℝ) : ℂ) * ((t.kh.eval (v / Real.log y) : ℝ) : ℂ)
      * (1 - msh ε α ν β w v) * QQmPoly t.q (Real.log y) ε α ν β w (Real.log (y / n) - v) with hG_def
  set F0 : ℝ → ℂ := fun v =>
    ((1 / Real.log y : ℝ) : ℂ) * ((t.kh.eval (v / Real.log y) : ℝ) : ℂ)
      * QQmPoly t.q (Real.log y) ε α ν β w (Real.log (y / n) - v) with hF0_def
  have hfactor : ∑ p ∈ (Finset.Icc 1 (⌊y⌋₊ / n)).filter (fun p => p.Prime ∧ ¬ p ∣ n),
        (((Real.log (p : ℝ) / Real.log y) * t.kh.eval (Real.log (p : ℝ) / Real.log y) : ℝ) : ℂ)
          * (taup ε α ν β w p / (p : ℂ)) * ((((n * p : ℕ) : ℝ) / φ (n * p) : ℝ) : ℂ)
          * QQmPoly t.q (Real.log y) ε α ν β w (Real.log (y / ((n * p : ℕ) : ℝ)))
      = (((n : ℝ) / φ n : ℝ) : ℂ)
        * ∑ p ∈ (Finset.Icc 1 Nn).filter (fun p => p.Prime ∧ ¬ p ∣ n),
            ((Real.log (p : ℝ) : ℝ) : ℂ) * (taup ε α ν β w p / ((p : ℂ) - 1)) * F0 (Real.log (p : ℝ)) := by
    rw [hfl, Finset.mul_sum]
    refine Finset.sum_congr rfl fun p hp => ?_
    obtain ⟨_, hpp, hpn⟩ := Finset.mem_filter.mp hp
    have hp0 : (0 : ℝ) < p := by exact_mod_cast hpp.pos
    have hpC : (p : ℂ) ≠ 0 := by exact_mod_cast hp0.ne'
    have hcop : Nat.Coprime n p := ((Nat.Prime.coprime_iff_not_dvd hpp).mpr hpn).symm
    have htot : ((n * p : ℕ) : ℝ) / φ (n * p) = ((n : ℝ) / φ n) * ((p : ℝ) / ((p : ℝ) - 1)) := by
      have hφn : ((φ n : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.totient_pos.mpr hn).ne'
      have hp1 : (p : ℝ) - 1 ≠ 0 := by
        have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hpp.two_le
        linarith
      rw [Nat.totient_mul hcop, Nat.totient_prime hpp, Nat.cast_mul, Nat.cast_mul,
        Nat.cast_sub hpp.one_le, Nat.cast_one]
      field_simp
    have hlog : Real.log (y / ((n * p : ℕ) : ℝ)) = Real.log (y / n) - Real.log (p : ℝ) := by
      rw [Nat.cast_mul, ← div_div, Real.log_div hz0.ne' hp0.ne']
    rw [htot, hlog, hF0_def]
    push_cast
    field_simp
  have hlog_mem : ∀ p ∈ (Finset.Icc 1 Nn).filter Nat.Prime,
      Real.log (p : ℝ) ∈ Set.Icc 0 (Real.log (y / n)) := fun p hp => by
    have h1 := (Finset.mem_filter.mp hp).1
    have h2 : (p : ℝ) ≤ y / n := (Nat.cast_le.mpr (Finset.mem_Icc.mp h1).2).trans (Nat.floor_le hz0.le)
    exact ⟨Real.log_natCast_nonneg p, Real.log_le_log (by exact_mod_cast (Finset.mem_Icc.mp h1).1) h2⟩
  have hF0_bd : ∀ v ∈ Set.Icc 0 (Real.log (y / n)), ‖F0 v‖ ≤ 2 * t.K0 * t.M1 / Real.log y ^ 2 := by
    intro v hv
    have hv' : v ∈ Set.Icc 0 (Real.log y) := ⟨hv.1, hv.2.trans hV.2⟩
    have hVv : Real.log (y / n) - v ∈ Set.Icc 0 (Real.log y) :=
      ⟨by linarith [hv.2], by linarith [hv.1, hV.2]⟩
    have htv : v / Real.log y ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨div_nonneg hv'.1 hly0.le, (div_le_one hly0).2 hv'.2⟩
    rw [hF0_def, norm_mul, norm_mul,
      Complex.norm_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / Real.log y),
      Complex.norm_real, Real.norm_eq_abs]
    have hQ := norm_QQmPoly_le t.M1_nonneg t.dq_bound hly0 hρ hρly hε hα hν hβ hw hVv
    calc _ ≤ (1 / Real.log y) * t.K0 * (2 * t.M1 / Real.log y) :=
          mul_le_mul (mul_le_mul_of_nonneg_left (t.kh_bound _ htv) (by positivity))
            hQ (norm_nonneg _) (mul_nonneg (by positivity) t.K0_nonneg)
      _ = 2 * t.K0 * t.M1 / Real.log y ^ 2 := by ring
  have hG_bd : ∀ v ∈ Set.Icc 0 (Real.log (y / n)), ‖G v‖ ≤ 20 * t.K0 * t.M1 / Real.log y ^ 2 := by
    intro v hv
    have hv' : v ∈ Set.Icc 0 (Real.log y) := ⟨hv.1, hv.2.trans hV.2⟩
    have hGeq : G v = (1 - msh ε α ν β w v) * F0 v := by rw [hG_def, hF0_def]; ring
    rw [hGeq, norm_mul]
    calc ‖1 - msh ε α ν β w v‖ * ‖F0 v‖ ≤ 10 * (2 * t.K0 * t.M1 / Real.log y ^ 2) :=
          mul_le_mul (norm_one_sub_msh_le_ten hρ hρly hε hα hν hβ hw hv') (hF0_bd v hv)
            (norm_nonneg _) (by norm_num)
      _ = 20 * t.K0 * t.M1 / Real.log y ^ 2 := by ring
  have hG_cd : ContDiff ℝ 1 G := by
    rw [hG_def]
    have h1 : ContDiff ℝ 1 (fun v : ℝ => ((t.kh.eval (v / Real.log y) : ℝ) : ℂ)) :=
      (contDiff_poly_ofReal t.kh 1).comp (contDiff_id.div_const _)
    have h2 : ContDiff ℝ 1 (fun v : ℝ => 1 - msh ε α ν β w v) :=
      contDiff_const.sub (contDiff_msh ε α ν β w 1)
    have h3 : ContDiff ℝ 1 (fun v : ℝ => QQmPoly t.q (Real.log y) ε α ν β w (Real.log (y / n) - v)) :=
      (contDiff_QQmPoly t.q (Real.log y) ε α ν β w).comp (contDiff_const.sub contDiff_id)
    exact ((contDiff_const.mul h1).mul h2).mul h3
  have hG_d_bd : ∀ v ∈ Set.Icc 0 (Real.log (y / n)),
      ‖deriv G v‖ ≤ (20 * K1 * t.M1 + 40 * t.K0 * t.M1
          + 10 * t.K0 * (2 * t.M2 + t.M1)) / Real.log y ^ 3 := by
    intro v hv
    have hv' : v ∈ Set.Icc 0 (Real.log y) := ⟨hv.1, hv.2.trans hV.2⟩
    have hVv : Real.log (y / n) - v ∈ Set.Icc 0 (Real.log y) :=
      ⟨by linarith [hv.2], by linarith [hv.1, hV.2]⟩
    have htv : v / Real.log y ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨div_nonneg hv'.1 hly0.le, (div_le_one hly0).2 hv'.2⟩
    have hρ' : ρ ≤ 1 / Real.log y := (le_div_iff₀ hly0).2 (by linarith)
    have hd_kh := hasDerivAt_poly_div t.kh (Real.log y) v
    have hd_m : HasDerivAt (fun v : ℝ => 1 - msh ε α ν β w v) (-deriv (msh ε α ν β w) v) v := by
      have hm := ((contDiff_msh ε α ν β w 1).differentiable one_ne_zero v).hasDerivAt
      simpa using hm.const_sub (1 : ℂ)
    have hd_Q : HasDerivAt (fun v : ℝ => QQmPoly t.q (Real.log y) ε α ν β w (Real.log (y / n) - v))
        (-deriv (QQmPoly t.q (Real.log y) ε α ν β w) (Real.log (y / n) - v)) v := by
      have h1 : HasDerivAt (QQmPoly t.q (Real.log y) ε α ν β w)
          (deriv (QQmPoly t.q (Real.log y) ε α ν β w) (Real.log (y / n) - v)) (Real.log (y / n) - v) :=
        ((contDiff_QQmPoly t.q (Real.log y) ε α ν β w).differentiable one_ne_zero _).hasDerivAt
      have h2 : HasDerivAt (fun v : ℝ => Real.log (y / n) - v) (-1) v := by
        simpa using (hasDerivAt_id v).const_sub (Real.log (y / n))
      exact (h1.scomp v h2).congr_deriv (neg_one_smul _ _)
    have hdG : HasDerivAt G
        (((1 / Real.log y : ℝ) : ℂ) *
          ((((t.kh.derivative.eval (v / Real.log y) / Real.log y : ℝ) : ℂ)
              * (1 - msh ε α ν β w v) * QQmPoly t.q (Real.log y) ε α ν β w (Real.log (y / n) - v))
            + (((t.kh.eval (v / Real.log y) : ℝ) : ℂ) * (-deriv (msh ε α ν β w) v)
                * QQmPoly t.q (Real.log y) ε α ν β w (Real.log (y / n) - v))
            + (((t.kh.eval (v / Real.log y) : ℝ) : ℂ) * (1 - msh ε α ν β w v)
                * (-deriv (QQmPoly t.q (Real.log y) ε α ν β w) (Real.log (y / n) - v))))) v :=
      (((hd_kh.const_mul ((1 / Real.log y : ℝ) : ℂ)).mul hd_m).mul hd_Q).congr_deriv
        (by simp only [Pi.mul_apply]; ring)
    rw [hdG.deriv, norm_mul, Complex.norm_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / Real.log y)]
    have hT := norm_one_sub_msh_le_ten hρ hρly hε hα hν hβ hw hv'
    have hdm := norm_deriv_msh_le hρ hρly hε hα hν hβ hw hv'
    have hQ := norm_QQmPoly_le t.M1_nonneg t.dq_bound hly0 hρ hρly hε hα hν hβ hw hVv
    have hdQ := norm_deriv_QQmPoly_le t.M1_nonneg t.M2_nonneg t.dq_bound t.ddq_bound
      hly0 hρ hρly hε hα hν hβ hw hVv
    have b1 : ‖((t.kh.derivative.eval (v / Real.log y) / Real.log y : ℝ) : ℂ)
          * (1 - msh ε α ν β w v) * QQmPoly t.q (Real.log y) ε α ν β w (Real.log (y / n) - v)‖
        ≤ 20 * K1 * t.M1 / Real.log y ^ 2 := by
      rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_div, abs_of_pos hly0]
      have h12 : |t.kh.derivative.eval (v / Real.log y)| / Real.log y * ‖1 - msh ε α ν β w v‖
          ≤ (K1 / Real.log y) * 10 :=
        mul_le_mul (div_le_div_of_nonneg_right (hK1 _ htv) hly0.le) hT (norm_nonneg _) (by positivity)
      calc _ ≤ (K1 / Real.log y) * 10 * (2 * t.M1 / Real.log y) :=
            mul_le_mul h12 hQ (norm_nonneg _) (by positivity)
        _ = 20 * K1 * t.M1 / Real.log y ^ 2 := by ring
    have b2 : ‖((t.kh.eval (v / Real.log y) : ℝ) : ℂ) * (-deriv (msh ε α ν β w) v)
          * QQmPoly t.q (Real.log y) ε α ν β w (Real.log (y / n) - v)‖
        ≤ 40 * t.K0 * t.M1 / Real.log y ^ 2 := by
      rw [norm_mul, norm_mul, norm_neg, Complex.norm_real, Real.norm_eq_abs]
      have h12 : |t.kh.eval (v / Real.log y)| * ‖deriv (msh ε α ν β w) v‖
          ≤ t.K0 * (20 / Real.log y) :=
        mul_le_mul (t.kh_bound _ htv)
          (hdm.trans (by calc 20 * ρ ≤ 20 * (1 / Real.log y) := by linarith
            _ = 20 / Real.log y := by ring)) (norm_nonneg _) t.K0_nonneg
      calc _ ≤ t.K0 * (20 / Real.log y) * (2 * t.M1 / Real.log y) :=
            mul_le_mul h12 hQ (norm_nonneg _) (by positivity)
        _ = 40 * t.K0 * t.M1 / Real.log y ^ 2 := by ring
    have b3 : ‖((t.kh.eval (v / Real.log y) : ℝ) : ℂ) * (1 - msh ε α ν β w v)
          * (-deriv (QQmPoly t.q (Real.log y) ε α ν β w) (Real.log (y / n) - v))‖
        ≤ 10 * t.K0 * (2 * t.M2 + t.M1) / Real.log y ^ 2 := by
      rw [norm_mul, norm_mul, norm_neg, Complex.norm_real, Real.norm_eq_abs]
      have h12 : |t.kh.eval (v / Real.log y)| * ‖1 - msh ε α ν β w v‖ ≤ t.K0 * 10 :=
        mul_le_mul (t.kh_bound _ htv) hT (norm_nonneg _) t.K0_nonneg
      calc _ ≤ t.K0 * 10 * ((2 * t.M2 + t.M1) / Real.log y ^ 2) :=
            mul_le_mul h12 hdQ (norm_nonneg _) (by positivity)
        _ = 10 * t.K0 * (2 * t.M2 + t.M1) / Real.log y ^ 2 := by ring
    have b123 : ‖(((t.kh.derivative.eval (v / Real.log y) / Real.log y : ℝ) : ℂ)
            * (1 - msh ε α ν β w v) * QQmPoly t.q (Real.log y) ε α ν β w (Real.log (y / n) - v))
          + (((t.kh.eval (v / Real.log y) : ℝ) : ℂ) * (-deriv (msh ε α ν β w) v)
              * QQmPoly t.q (Real.log y) ε α ν β w (Real.log (y / n) - v))
          + (((t.kh.eval (v / Real.log y) : ℝ) : ℂ) * (1 - msh ε α ν β w v)
              * (-deriv (QQmPoly t.q (Real.log y) ε α ν β w) (Real.log (y / n) - v)))‖
        ≤ (20 * K1 * t.M1 + 40 * t.K0 * t.M1 + 10 * t.K0 * (2 * t.M2 + t.M1)) / Real.log y ^ 2 := by
      refine ((norm_add_le _ _).trans
        (add_le_add ((norm_add_le _ _).trans (add_le_add b1 b2)) b3)).trans_eq ?_
      ring
    calc 1 / Real.log y * ‖_‖
        ≤ 1 / Real.log y * ((20 * K1 * t.M1 + 40 * t.K0 * t.M1
            + 10 * t.K0 * (2 * t.M2 + t.M1)) / Real.log y ^ 2) :=
          mul_le_mul_of_nonneg_left b123 (by positivity)
      _ = _ := by ring
  have hE1 : ‖∑ p ∈ (Finset.Icc 1 Nn).filter (fun p => p.Prime ∧ ¬ p ∣ n),
        ((Real.log (p : ℝ) : ℝ) : ℂ) * (taup ε α ν β w p / ((p : ℂ) - 1)) * F0 (Real.log (p : ℝ))
      - ∑ p ∈ (Finset.Icc 1 Nn).filter (fun p => p.Prime ∧ ¬ p ∣ n),
        ((Real.log (p : ℝ) / (p : ℝ) : ℝ) : ℂ) * G (Real.log (p : ℝ))‖
      ≤ C1 / Real.log y ^ 2 :=
    prime_sum_HQQm_E1 t hAc hA2 hCdm hy hρ hρly hε hα hν hβ hw hn hny
  have hE2 : ‖∑ p ∈ (Finset.Icc 1 Nn).filter (fun p => p.Prime ∧ ¬ p ∣ n),
        ((Real.log (p : ℝ) / (p : ℝ) : ℝ) : ℂ) * G (Real.log (p : ℝ))
      - ∑ p ∈ (Finset.Icc 1 Nn).filter Nat.Prime,
        ((Real.log (p : ℝ) / (p : ℝ) : ℝ) : ℂ) * G (Real.log (p : ℝ))‖
      ≤ C2 * varpi n / Real.log y ^ 2 := by
    have hsp : ∑ p ∈ (Finset.Icc 1 Nn).filter Nat.Prime,
          ((Real.log (p : ℝ) / (p : ℝ) : ℝ) : ℂ) * G (Real.log (p : ℝ))
        = (∑ p ∈ (Finset.Icc 1 Nn).filter (fun p => p.Prime ∧ ¬ p ∣ n),
            ((Real.log (p : ℝ) / (p : ℝ) : ℝ) : ℂ) * G (Real.log (p : ℝ)))
          + ∑ p ∈ (Finset.Icc 1 Nn).filter (fun p => p.Prime ∧ p ∣ n),
            ((Real.log (p : ℝ) / (p : ℝ) : ℝ) : ℂ) * G (Real.log (p : ℝ)) := by
      have h1 := Finset.sum_filter_add_sum_filter_not ((Finset.Icc 1 Nn).filter Nat.Prime)
        (fun p => ¬ p ∣ n) (fun p => ((Real.log (p : ℝ) / (p : ℝ) : ℝ) : ℂ) * G (Real.log (p : ℝ)))
      simp only [Finset.filter_filter, Classical.not_not] at h1
      exact h1.symm
    have hdiff : (∑ p ∈ (Finset.Icc 1 Nn).filter (fun p => p.Prime ∧ ¬ p ∣ n),
            ((Real.log (p : ℝ) / (p : ℝ) : ℝ) : ℂ) * G (Real.log (p : ℝ)))
          - ∑ p ∈ (Finset.Icc 1 Nn).filter Nat.Prime,
            ((Real.log (p : ℝ) / (p : ℝ) : ℝ) : ℂ) * G (Real.log (p : ℝ))
        = -(∑ p ∈ (Finset.Icc 1 Nn).filter (fun p => p.Prime ∧ p ∣ n),
            ((Real.log (p : ℝ) / (p : ℝ) : ℝ) : ℂ) * G (Real.log (p : ℝ))) := by
      rw [hsp]; ring
    rw [hdiff, norm_neg]
    have hsub_pf : (Finset.Icc 1 Nn).filter (fun p => p.Prime ∧ p ∣ n) ⊆ n.primeFactors := fun p hp => by
      obtain ⟨_, hpp, hpd⟩ := Finset.mem_filter.mp hp
      exact Nat.mem_primeFactors.mpr ⟨hpp, hpd, by omega⟩
    have hsub_pr : (Finset.Icc 1 Nn).filter (fun p => p.Prime ∧ p ∣ n)
        ⊆ (Finset.Icc 1 Nn).filter Nat.Prime := fun p hp => by
      rw [Finset.mem_filter] at hp ⊢; exact ⟨hp.1, hp.2.1⟩
    calc ‖∑ p ∈ (Finset.Icc 1 Nn).filter (fun p => p.Prime ∧ p ∣ n), _‖
        ≤ ∑ p ∈ (Finset.Icc 1 Nn).filter (fun p => p.Prime ∧ p ∣ n),
            (Real.log (p : ℝ) / ((p : ℝ) - 1)) * (20 * t.K0 * t.M1 / Real.log y ^ 2) := by
          refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun p hp => ?_)
          have hpp : p.Prime := (Finset.mem_filter.mp hp).2.1
          have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hpp.two_le
          have hlp : 0 ≤ Real.log (p : ℝ) := Real.log_natCast_nonneg p
          rw [norm_mul, Complex.norm_of_nonneg (div_nonneg hlp (by linarith))]
          have hle : Real.log (p : ℝ) / (p : ℝ) ≤ Real.log (p : ℝ) / ((p : ℝ) - 1) :=
            div_le_div_of_nonneg_left hlp (by linarith) (by linarith)
          exact mul_le_mul hle (hG_bd _ (hlog_mem p (hsub_pr hp))) (norm_nonneg _)
            (div_nonneg hlp (by linarith))
      _ ≤ (∑ p ∈ n.primeFactors, Real.log (p : ℝ) / ((p : ℝ) - 1)) * (20 * t.K0 * t.M1 / Real.log y ^ 2) := by
          rw [← Finset.sum_mul]
          refine mul_le_mul_of_nonneg_right (Finset.sum_le_sum_of_subset_of_nonneg hsub_pf fun p hp _ => ?_) (by positivity)
          have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).two_le
          exact div_nonneg (Real.log_natCast_nonneg p) (by linarith)
      _ = C2 * varpi n / Real.log y ^ 2 := by unfold varpi; simp only [C2]; ring
  have hE3 : ‖∑ p ∈ (Finset.Icc 1 Nn).filter Nat.Prime,
        ((Real.log (p : ℝ) / (p : ℝ) : ℝ) : ℂ) * G (Real.log (p : ℝ))
      - HQQm t (Real.log y) ε α ν β w (Real.log (y / n))‖ ≤ C3 / Real.log y ^ 2 := by
    have h := hAp G hG_cd (Real.log (y / n)) hV.1
      (20 * t.K0 * t.M1 / Real.log y ^ 2)
      ((20 * K1 * t.M1 + 40 * t.K0 * t.M1 + 10 * t.K0 * (2 * t.M2 + t.M1)) / Real.log y ^ 3)
      hG_bd hG_d_bd
    rw [Real.exp_log hz0] at h
    have hVm : Real.log (y / n)
          * ((20 * K1 * t.M1 + 40 * t.K0 * t.M1 + 10 * t.K0 * (2 * t.M2 + t.M1)) / Real.log y ^ 3)
        ≤ (20 * K1 * t.M1 + 40 * t.K0 * t.M1 + 10 * t.K0 * (2 * t.M2 + t.M1)) / Real.log y ^ 2 := by
      have hc0 : 0 ≤ (20 * K1 * t.M1 + 40 * t.K0 * t.M1 + 10 * t.K0 * (2 * t.M2 + t.M1))
          / Real.log y ^ 3 := by
        have := t.K0_nonneg; have := t.M1_nonneg; have := t.M2_nonneg; positivity
      calc _ ≤ Real.log y * ((20 * K1 * t.M1 + 40 * t.K0 * t.M1
              + 10 * t.K0 * (2 * t.M2 + t.M1)) / Real.log y ^ 3) :=
            mul_le_mul_of_nonneg_right hV.2 hc0
        _ = _ := by field_simp
    refine h.trans ?_
    calc A_p * (20 * t.K0 * t.M1 / Real.log y ^ 2 + _)
        ≤ A_p * (20 * t.K0 * t.M1 / Real.log y ^ 2
            + (20 * K1 * t.M1 + 40 * t.K0 * t.M1 + 10 * t.K0 * (2 * t.M2 + t.M1))
                / Real.log y ^ 2) :=
          mul_le_mul_of_nonneg_left (by linarith) hAp0
      _ = C3 / Real.log y ^ 2 := by simp only [C3]; ring
  rw [hfactor, ← mul_sub, norm_mul, Complex.norm_of_nonneg (by positivity : (0 : ℝ) ≤ (n : ℝ) / φ n)]
  set S_a := ∑ p ∈ (Finset.Icc 1 Nn).filter (fun p => p.Prime ∧ ¬ p ∣ n),
      ((Real.log (p : ℝ) : ℝ) : ℂ) * (taup ε α ν β w p / ((p : ℂ) - 1)) * F0 (Real.log (p : ℝ))
  set S_b := ∑ p ∈ (Finset.Icc 1 Nn).filter (fun p => p.Prime ∧ ¬ p ∣ n),
      ((Real.log (p : ℝ) / (p : ℝ) : ℝ) : ℂ) * G (Real.log (p : ℝ))
  set S_c := ∑ p ∈ (Finset.Icc 1 Nn).filter Nat.Prime,
      ((Real.log (p : ℝ) / (p : ℝ) : ℝ) : ℂ) * G (Real.log (p : ℝ))
  set S_d := HQQm t (Real.log y) ε α ν β w (Real.log (y / n))
  have htri : ‖S_a - S_d‖ ≤ (C1 + C2 + C3) * (1 + varpi n) / Real.log y ^ 2 := by
    have hde : S_a - S_d = (S_a - S_b) + (S_b - S_c) + (S_c - S_d) := by ring
    rw [hde]
    have ht1 : ‖(S_a - S_b) + (S_b - S_c) + (S_c - S_d)‖
        ≤ ‖S_a - S_b‖ + ‖S_b - S_c‖ + ‖S_c - S_d‖ :=
      (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
    have hvp0 : 0 ≤ varpi n := AQ.varpi_nonneg n
    have hC10 : 0 ≤ C1 := by positivity
    have hC20 : 0 ≤ C2 := by positivity
    have hC30 : 0 ≤ C3 := by positivity
    have hsum_le : C1 / Real.log y ^ 2 + C2 * varpi n / Real.log y ^ 2 + C3 / Real.log y ^ 2
        ≤ (C1 + C2 + C3) * (1 + varpi n) / Real.log y ^ 2 := by
      rw [← add_div, ← add_div]
      apply div_le_div_of_nonneg_right _ (sq_nonneg _)
      nlinarith
    linarith [ht1, hE1, hE2, hE3]
  calc (n : ℝ) / φ n * ‖S_a - S_d‖
      ≤ (n : ℝ) / φ n * ((C1 + C2 + C3) * (1 + varpi n) / Real.log y ^ 2) :=
        mul_le_mul_of_nonneg_left htri (by positivity)
    _ = (C1 + C2 + C3) * ((n : ℝ) / φ n * (1 + varpi n) / Real.log y ^ 2) := by ring
theorem QQnMk_asymp {C₀ : ℝ} (hM : MobiusHyp C₀) (t : MarkTerm) :
    ∃ C y₀ : ℝ, 0 ≤ C ∧ ∀ y ≥ y₀, ∀ ρ : ℝ, 0 < ρ → ρ * Real.log y ≤ 1 / 100 →
      ∀ ε α ν β w : ℂ, ‖ε‖ ≤ 6 * ρ → ‖α‖ ≤ ρ → ‖ν‖ ≤ ρ → ‖β‖ ≤ ρ → ‖w‖ ≤ ρ →
      ∀ n : ℕ, Squarefree n → (n : ℝ) ≤ y →
        ‖QQnMk t y ε α ν β w n
            - (((n : ℝ) / φ n : ℝ) : ℂ)
                * (((kapSum t.kh y n : ℝ) : ℂ)
                      * QQmPoly t.q (Real.log y) ε α ν β w (Real.log (y / n))
                    - HQQm t (Real.log y) ε α ν β w (Real.log (y / n)))‖
          ≤ C * errMk y ρ n := by
  obtain ⟨CQ, yQ, hCQ0, hQ⟩ := QQnPoly_asymp hM t.q t.q_zero
  obtain ⟨CE, hCE0, hE⟩ := sum_prime_errQ_le
  obtain ⟨CH, hCH0, hH⟩ := prime_sum_HQQm_approx t
  obtain ⟨Kd, hKd⟩ := norm_delta_le
  obtain ⟨K, hK0, hK⟩ := T2D.abs_kapSum_le t.kh
  set Cτ : ℝ := 1 + |Kd| / 100 with hCτ_def
  have hCτ0 : 0 ≤ Cτ := by positivity
  have hK0' := t.K0_nonneg
  refine ⟨K * CQ + Cτ * t.K0 * CQ * CE + CH, max yQ (Real.exp 1), by positivity,
    fun y hy ρ hρ hρly ε α ν β w hε hα hν hβ hw n hsq hny => ?_⟩
  have hyQ : yQ ≤ y := le_trans (le_max_left _ _) hy
  have hyexp : Real.exp 1 ≤ y := le_trans (le_max_right _ _) hy
  have hy0 : 0 < y := lt_of_lt_of_le (Real.exp_pos 1) hyexp
  have hy2 : 2 ≤ y := by linarith [Real.add_one_le_exp (1 : ℝ)]
  have hly : 1 ≤ Real.log y := (Real.le_log_iff_exp_le hy0).mpr hyexp
  have hly0 : 0 < Real.log y := by linarith
  have hn : 1 ≤ n := Nat.pos_of_ne_zero hsq.ne_zero
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  rw [QQnMk_eq t hy0.le ε α ν β w hn]
  have hsplit : ((kapSum t.kh y n : ℝ) : ℂ) * QQnPoly t.q y ε α ν β w n
        - (∑ p ∈ (Finset.Icc 1 (⌊y⌋₊ / n)).filter (fun p => p.Prime ∧ ¬ p ∣ n),
            (((Real.log (p : ℝ) / Real.log y) * t.kh.eval (Real.log (p : ℝ) / Real.log y) : ℝ) : ℂ)
              * (taup ε α ν β w p / (p : ℂ)) * QQnPoly t.q y ε α ν β w (n * p))
        - (((n : ℝ) / φ n : ℝ) : ℂ)
            * (((kapSum t.kh y n : ℝ) : ℂ)
                  * QQmPoly t.q (Real.log y) ε α ν β w (Real.log (y / n))
                - HQQm t (Real.log y) ε α ν β w (Real.log (y / n)))
      = ((kapSum t.kh y n : ℝ) : ℂ)
            * (QQnPoly t.q y ε α ν β w n
                - (((n : ℝ) / φ n : ℝ) : ℂ)
                    * QQmPoly t.q (Real.log y) ε α ν β w (Real.log (y / n)))
        - (∑ p ∈ (Finset.Icc 1 (⌊y⌋₊ / n)).filter (fun p => p.Prime ∧ ¬ p ∣ n),
            (((Real.log (p : ℝ) / Real.log y) * t.kh.eval (Real.log (p : ℝ) / Real.log y) : ℝ) : ℂ)
              * (taup ε α ν β w p / (p : ℂ))
              * (QQnPoly t.q y ε α ν β w (n * p)
                  - ((((n * p : ℕ) : ℝ) / φ (n * p) : ℝ) : ℂ)
                      * QQmPoly t.q (Real.log y) ε α ν β w (Real.log (y / ((n * p : ℕ) : ℝ)))))
        - (∑ p ∈ (Finset.Icc 1 (⌊y⌋₊ / n)).filter (fun p => p.Prime ∧ ¬ p ∣ n),
            (((Real.log (p : ℝ) / Real.log y) * t.kh.eval (Real.log (p : ℝ) / Real.log y) : ℝ) : ℂ)
              * (taup ε α ν β w p / (p : ℂ)) * ((((n * p : ℕ) : ℝ) / φ (n * p) : ℝ) : ℂ)
              * QQmPoly t.q (Real.log y) ε α ν β w (Real.log (y / ((n * p : ℕ) : ℝ)))
          - (((n : ℝ) / φ n : ℝ) : ℂ) * HQQm t (Real.log y) ε α ν β w (Real.log (y / n))) := by
    simp only [mul_sub, Finset.sum_sub_distrib, mul_assoc]; ring
  rw [hsplit]
  have b1 : ‖((kapSum t.kh y n : ℝ) : ℂ)
        * (QQnPoly t.q y ε α ν β w n
            - (((n : ℝ) / φ n : ℝ) : ℂ)
                * QQmPoly t.q (Real.log y) ε α ν β w (Real.log (y / n)))‖
      ≤ K * CQ * errQ y ρ n := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    calc |kapSum t.kh y n| * ‖_‖ ≤ K * (CQ * errQ y ρ n) :=
          mul_le_mul (hK y hy2 n hsq hny)
            (hQ y hyQ ρ hρ hρly ε α ν β w hε hα hν hβ hw n hn hny) (norm_nonneg _) hK0
      _ = K * CQ * errQ y ρ n := by ring
  have b2 : ‖∑ p ∈ (Finset.Icc 1 (⌊y⌋₊ / n)).filter (fun p => p.Prime ∧ ¬ p ∣ n),
        (((Real.log (p : ℝ) / Real.log y) * t.kh.eval (Real.log (p : ℝ) / Real.log y) : ℝ) : ℂ)
          * (taup ε α ν β w p / (p : ℂ))
          * (QQnPoly t.q y ε α ν β w (n * p)
              - ((((n * p : ℕ) : ℝ) / φ (n * p) : ℝ) : ℂ)
                  * QQmPoly t.q (Real.log y) ε α ν β w (Real.log (y / ((n * p : ℕ) : ℝ))))‖
      ≤ Cτ * t.K0 * CQ * CE * errQ y ρ n := by
    refine (norm_sum_le _ _).trans ?_
    have hpt : ∀ p ∈ (Finset.Icc 1 (⌊y⌋₊ / n)).filter (fun p => p.Prime ∧ ¬ p ∣ n),
        ‖(((Real.log (p : ℝ) / Real.log y) * t.kh.eval (Real.log (p : ℝ) / Real.log y) : ℝ) : ℂ)
          * (taup ε α ν β w p / (p : ℂ))
          * (QQnPoly t.q y ε α ν β w (n * p)
              - ((((n * p : ℕ) : ℝ) / φ (n * p) : ℝ) : ℂ)
                  * QQmPoly t.q (Real.log y) ε α ν β w (Real.log (y / ((n * p : ℕ) : ℝ))))‖
          ≤ (Cτ * t.K0 * CQ) * ((Real.log (p : ℝ) / (Real.log y * p)) * errQ y ρ (n * p)) := by
      intro p hp
      obtain ⟨hpI, hpp, _⟩ := Finset.mem_filter.mp hp
      have hp0 : (0 : ℝ) < p := by exact_mod_cast hpp.pos
      have hnpy : ((n * p : ℕ) : ℝ) ≤ y := by
        have h1 : p ≤ ⌊y / n⌋₊ := by rw [Nat.floor_div_natCast]; exact (Finset.mem_Icc.mp hpI).2
        have h2 : (p : ℝ) ≤ y / n := (Nat.cast_le.mpr h1).trans (Nat.floor_le (by positivity))
        rw [Nat.cast_mul, mul_comm]; exact (le_div_iff₀ hn0).mp h2
      have hn1' : (1 : ℝ) ≤ n := by exact_mod_cast hn
      have hpy : (p : ℝ) ≤ y := (le_mul_of_one_le_left hp0.le hn1').trans
        (by rwa [Nat.cast_mul] at hnpy)
      have hlp_mem : Real.log (p : ℝ) ∈ Set.Icc 0 (Real.log y) :=
        ⟨Real.log_natCast_nonneg p, Real.log_le_log hp0 hpy⟩
      have htp : Real.log (p : ℝ) / Real.log y ∈ Set.Icc (0 : ℝ) 1 :=
        ⟨div_nonneg hlp_mem.1 hly0.le, (div_le_one hly0).2 hlp_mem.2⟩
      have hρp : ρ * Real.log (p : ℝ) ≤ 1 / 100 :=
        (mul_le_mul_of_nonneg_left hlp_mem.2 hρ.le).trans hρly
      have htau : ‖taup ε α ν β w p‖ ≤ Cτ := by
        have hd := hKd ρ p hpp hρ hρp ε α ν β w hε hα hν hβ hw
        have heq : taup ε α ν β w p = 1 - (1 - taup ε α ν β w p) := by ring
        rw [heq]
        refine (norm_sub_le _ _).trans ?_
        rw [norm_one, hCτ_def]
        have h1 : Kd * (ρ * Real.log (p : ℝ)) ≤ |Kd| * (ρ * Real.log (p : ℝ)) :=
          mul_le_mul_of_nonneg_right (le_abs_self _) (mul_nonneg hρ.le hlp_mem.1)
        have h2 : |Kd| * (ρ * Real.log (p : ℝ)) ≤ |Kd| * (1 / 100) :=
          mul_le_mul_of_nonneg_left hρp (abs_nonneg _)
        linarith
      have hQp := hQ y hyQ ρ hρ hρly ε α ν β w hε hα hν hβ hw (n * p) (Nat.mul_pos hn hpp.pos) hnpy
      rw [norm_mul, norm_mul, norm_div, Complex.norm_natCast, Complex.norm_real, Real.norm_eq_abs,
        abs_mul, abs_of_nonneg htp.1]
      have h12 : (Real.log (p : ℝ) / Real.log y) * |t.kh.eval (Real.log (p : ℝ) / Real.log y)|
            * (‖taup ε α ν β w p‖ / p)
          ≤ (Real.log (p : ℝ) / Real.log y) * t.K0 * (Cτ / p) :=
        mul_le_mul (mul_le_mul_of_nonneg_left (t.kh_bound _ htp) htp.1)
          (div_le_div_of_nonneg_right htau hp0.le) (by positivity) (mul_nonneg htp.1 t.K0_nonneg)
      calc _ ≤ (Real.log (p : ℝ) / Real.log y) * t.K0 * (Cτ / p) * (CQ * errQ y ρ (n * p)) :=
            mul_le_mul h12 hQp (norm_nonneg _) (by positivity)
        _ = (Cτ * t.K0 * CQ) * ((Real.log (p : ℝ) / (Real.log y * p)) * errQ y ρ (n * p)) := by ring
    calc ∑ p ∈ (Finset.Icc 1 (⌊y⌋₊ / n)).filter (fun p => p.Prime ∧ ¬ p ∣ n),
          ‖(((Real.log (p : ℝ) / Real.log y) * t.kh.eval (Real.log (p : ℝ) / Real.log y) : ℝ) : ℂ)
            * (taup ε α ν β w p / (p : ℂ))
            * (QQnPoly t.q y ε α ν β w (n * p)
                - ((((n * p : ℕ) : ℝ) / φ (n * p) : ℝ) : ℂ)
                    * QQmPoly t.q (Real.log y) ε α ν β w (Real.log (y / ((n * p : ℕ) : ℝ))))‖
        ≤ (Cτ * t.K0 * CQ)
            * ∑ p ∈ (Finset.Icc 1 (⌊y⌋₊ / n)).filter (fun p => p.Prime ∧ ¬ p ∣ n),
                (Real.log (p : ℝ) / (Real.log y * p)) * errQ y ρ (n * p) := by
          rw [Finset.mul_sum]; exact Finset.sum_le_sum hpt
      _ ≤ (Cτ * t.K0 * CQ) * (CE * errQ y ρ n) :=
          mul_le_mul_of_nonneg_left (hE y hyexp ρ hρ n hn hny) (by positivity)
      _ = Cτ * t.K0 * CQ * CE * errQ y ρ n := by ring
  have b3 : ‖(∑ p ∈ (Finset.Icc 1 (⌊y⌋₊ / n)).filter (fun p => p.Prime ∧ ¬ p ∣ n),
          (((Real.log (p : ℝ) / Real.log y) * t.kh.eval (Real.log (p : ℝ) / Real.log y) : ℝ) : ℂ)
            * (taup ε α ν β w p / (p : ℂ)) * ((((n * p : ℕ) : ℝ) / φ (n * p) : ℝ) : ℂ)
            * QQmPoly t.q (Real.log y) ε α ν β w (Real.log (y / ((n * p : ℕ) : ℝ))))
        - (((n : ℝ) / φ n : ℝ) : ℂ) * HQQm t (Real.log y) ε α ν β w (Real.log (y / n))‖
      ≤ CH * errMk y ρ n := by
    refine (hH y hyexp ρ hρ hρly ε α ν β w hε hα hν hβ hw n hn hny).trans ?_
    refine mul_le_mul_of_nonneg_left ?_ hCH0
    have hdivF := div_totient_le_mobiusF hn
    have h1 : (n : ℝ) / φ n / Real.log y ^ 2 ≤ errQ y ρ n := by
      refine le_trans ?_ (SN.errA_le_errQ (by linarith) hρ.le n)
      unfold errA
      have hr0 : 0 ≤ ((n : ℝ) / y) ^ (1 / 32 : ℝ) / Real.log y := by positivity
      have hFn0 : 0 ≤ mobiusF (1 / 32) n := (mobiusF_pos (by norm_num) n).le
      have hle : (n : ℝ) / φ n / Real.log y ^ 2 ≤ mobiusF (1 / 32) n / Real.log y ^ 2 :=
        div_le_div_of_nonneg_right hdivF (sq_nonneg _)
      have e : mobiusF (1 / 32) n * (1 / Real.log y ^ 2) = mobiusF (1 / 32) n / Real.log y ^ 2 := by ring
      nlinarith
    unfold errMk
    have e2 : (n : ℝ) / φ n * (1 + varpi n) / Real.log y ^ 2
        = (n : ℝ) / φ n / Real.log y ^ 2 + (n : ℝ) / φ n * varpi n / Real.log y ^ 2 := by ring
    linarith
  set X1 := ((kapSum t.kh y n : ℝ) : ℂ)
      * (QQnPoly t.q y ε α ν β w n
          - (((n : ℝ) / φ n : ℝ) : ℂ)
              * QQmPoly t.q (Real.log y) ε α ν β w (Real.log (y / n)))
  set X2 := ∑ p ∈ (Finset.Icc 1 (⌊y⌋₊ / n)).filter (fun p => p.Prime ∧ ¬ p ∣ n),
      (((Real.log (p : ℝ) / Real.log y) * t.kh.eval (Real.log (p : ℝ) / Real.log y) : ℝ) : ℂ)
        * (taup ε α ν β w p / (p : ℂ))
        * (QQnPoly t.q y ε α ν β w (n * p)
            - ((((n * p : ℕ) : ℝ) / φ (n * p) : ℝ) : ℂ)
                * QQmPoly t.q (Real.log y) ε α ν β w (Real.log (y / ((n * p : ℕ) : ℝ))))
  set X3 := (∑ p ∈ (Finset.Icc 1 (⌊y⌋₊ / n)).filter (fun p => p.Prime ∧ ¬ p ∣ n),
        (((Real.log (p : ℝ) / Real.log y) * t.kh.eval (Real.log (p : ℝ) / Real.log y) : ℝ) : ℂ)
          * (taup ε α ν β w p / (p : ℂ)) * ((((n * p : ℕ) : ℝ) / φ (n * p) : ℝ) : ℂ)
          * QQmPoly t.q (Real.log y) ε α ν β w (Real.log (y / ((n * p : ℕ) : ℝ))))
      - (((n : ℝ) / φ n : ℝ) : ℂ) * HQQm t (Real.log y) ε α ν β w (Real.log (y / n))
  have htri : ‖X1 - X2 - X3‖ ≤ ‖X1‖ + ‖X2‖ + ‖X3‖ :=
    (norm_sub_le (X1 - X2) X3).trans (add_le_add (norm_sub_le X1 X2) le_rfl)
  have hv0 : 0 ≤ (n : ℝ) / φ n * varpi n / Real.log y ^ 2 := by
    have := AQ.varpi_nonneg n; positivity
  have hEQ0 : 0 ≤ errQ y ρ n :=
    (SN.errA_nonneg (by linarith) n).trans (SN.errA_le_errQ (by linarith) hρ.le n)
  have hle_mk : errQ y ρ n ≤ errMk y ρ n := by unfold errMk; linarith
  have h1 : (K * CQ + Cτ * t.K0 * CQ * CE) * errQ y ρ n
      ≤ (K * CQ + Cτ * t.K0 * CQ * CE) * errMk y ρ n :=
    mul_le_mul_of_nonneg_left hle_mk (by positivity)
  calc ‖X1 - X2 - X3‖ ≤ ‖X1‖ + ‖X2‖ + ‖X3‖ := htri
    _ ≤ K * CQ * errQ y ρ n + Cτ * t.K0 * CQ * CE * errQ y ρ n + CH * errMk y ρ n :=
        add_le_add (add_le_add b1 b2) b3
    _ = (K * CQ + Cτ * t.K0 * CQ * CE) * errQ y ρ n + CH * errMk y ρ n := by ring
    _ ≤ (K * CQ + Cτ * t.K0 * CQ * CE) * errMk y ρ n + CH * errMk y ρ n := add_le_add h1 le_rfl
    _ = (K * CQ + Cτ * t.K0 * CQ * CE + CH) * errMk y ρ n := by ring
end TPA
end Distinct67.MarkedGram
end
end Src_MarkedMainTPAAQQ
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
