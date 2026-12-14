/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import Submission.Marked.Sound
set_option maxHeartbeats 4000000
section Src_Distinct67_MarkedInputs

open MeasureTheory Filter Complex Matrix
open scoped BigOperators Real ComplexOrder
noncomputable section
namespace Distinct67
structure LocM (nL : ℕ) where
  p : MvPolynomial (Fin nL) ℝ
  q : MvPolynomial (Fin nL) ℝ
namespace LocM
def eval {nL : ℕ} (L : Fin nL → Letter) (ψ T : ℝ) (s : ℂ) (x : LocM nL) : ℂ :=
  lpEval L ψ T s x.p * star (lpEval L ψ T s x.q)
def prod {nL : ℕ} (x : LocM nL) : MvPolynomial (Fin nL) ℝ := x.p * x.q
theorem norm_eval {nL : ℕ} (L : Fin nL → Letter) (ψ T : ℝ) (s : ℂ) (x : LocM nL) :
    ‖x.eval L ψ T s‖ = ‖lpEval L ψ T s x.prod‖ := by
  simp only [eval, prod, lpEval_mul, norm_mul, norm_star]
theorem norm_eval_sq {nL : ℕ} (L : Fin nL → Letter) (x : LocM nL) (ψ T : ℝ) (s : ℂ) :
    ‖x.eval L ψ T s‖ ^ 2 = (lpEval L ψ T s x.prod * star (lpEval L ψ T s x.prod)).re := by
  rw [re_mul_star_self, norm_eval]
end LocM
set_option maxHeartbeats 2000000 in
theorem loc_smooth_mixed (hRH : RiemannHypothesis) (w : TMA.HeightWeight) {ν : ℕ} (W : Fin ν → Window)
    {ψ : ℝ} (hψ : 0 < ψ) (hψ1 : ψ < 1) {nL : ℕ} (L : Fin nL → Letter) (hL : ∀ i, (L i).Regular)
    (ι : Type) [Fintype ι] (x : ι → LocM nL) (hx : ∀ i, lpLenLE L (x i).prod 1)
    (H : Matrix (Fin ν × ι) (Fin ν × ι) ℝ) (hH : H.PosSemidef)
    (μ : ℕ) (χ : ℕ → ℝ) (hχ : ∀ m, 0 ≤ χ m ∧ χ m ≤ 1) (hχμ : ∀ m, m < μ → χ m = 0) :
    MomentNonneg w (fun T z =>
      χ (Zeta23.zeroMult z) * locForm W ψ T μ H (fun i => (x i).eval L ψ T z) z) := by
  classical
  intro ε hε
  obtain ⟨K, hK, hErr⟩ := WPA.Mfull_err hRH
  obtain ⟨A₀, hA₀, hcnt⟩ := WPA.count_le
  obtain ⟨Cw, hCw, hcwev⟩ := WPA.sum_cw_le hRH w
  obtain ⟨B, hB0, hB⟩ := WPA.h_small' w
  obtain ⟨Ch, hCh, hhl⟩ := WPA.h_large w
  obtain ⟨Kd, hKd, hdy⟩ := WPA.dyadic_tail w hCh hhl
  choose Cs Ts hCs hTs using fun i => loc_sup L hL hψ hψ1 (x i).prod (hx i)
  choose Cm Tm hCm hTm using fun i => loc_mean_square hRH w L hL hψ hψ1 (x i).prod (hx i)
  set Cx := ∑ i, Cs i ^ 2
  set CX := ∑ i, Cm i
  have hCx : 0 ≤ Cx := by positivity
  have hCX : 0 ≤ CX := Finset.sum_nonneg fun i _ => hCm i
  have hevnorm : ∀ i T (z : ℂ), ‖(x i).eval L ψ T z‖ = ‖lpEval L ψ T z (x i).prod‖ :=
    fun i T z => LocM.norm_eval L ψ T z (x i)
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
  have ev0 := WPA.eventually_small (a := 0) (by norm_num) c₀ 0 hε'
  have ev1 := WPA.eventually_small (a := ψ - 1 / 2) (by linarith) (trH * A * Cx * (c₁ * c₃)) 0 hε'
  have ev2 := WPA.eventually_small (a := ψ + δ) (by rw [hδdef]; linarith) (trH * A * Cx * (c₂ * c₃)) 1 hε'
  have ev3 := Real.tendsto_log_atTop.eventually_ge_atTop (c₄ / ε')
  filter_upwards [eventually_ge_atTop T₀, hcwev, ev0, ev1, ev2, ev3] with T hT hcwT h0 h1 h2 h3
  have hT5 : 5 ≤ T := le_trans hT₀5 hT
  have hT0 : 0 < T := by linarith
  have hT1 : 1 < T := by linarith
  obtain ⟨hL1, hϱ, hexp, hℓ, hNc⟩ := WPA.crude_T hψ hψ1.le hT5
  set Lg := Real.log T
  have hTψ2 : 1 ≤ T ^ (ψ / 2) := Real.one_le_rpow hT1.le (by positivity)
  have hsq : ∀ i (z : Zeta23.zetaZeroConfig.carrier), ‖(x i).eval L ψ T z‖ ^ 2 ≤ Cs i ^ 2 * T ^ ψ := by
    intro i z
    have hre : (z : ℂ).re = 1 / 2 := Zeta23.RH_implies_on_line hRH z.2
    rw [hevnorm]
    have h := hTs i T (le_trans (hTs₀ i) hT) (z : ℂ) hre
    have hp : (T ^ (ψ / 2)) ^ 2 = T ^ ψ := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hT0.le]; norm_num
    calc ‖lpEval L ψ T (z : ℂ) (x i).prod‖ ^ 2 ≤ (Cs i * T ^ (ψ / 2)) ^ 2 :=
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
    refine (WPA.norm_Mo_sub_le W hψ hT1 μ hre j k).trans ?_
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
    have hlf := WPA.abs_locForm_le W ψ T μ H (fun i => (x i).eval L ψ T z) z (hMo z)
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
        trH * A * (TMA.cw w.h T z * (X z * WPA.errProf K ψ T (z : ℂ).im))) ≤ TMA.cw w.h T z * f z := by
      intro z hz
      have hγ : 2 ≤ |(z : ℂ).im| := not_lt.mp (Finset.mem_filter.mp hz).2
      have hE : ∀ j k, ‖WPA.Emat W ψ T (lambdaGamma T (z : ℂ).im) z j k‖ ≤
          (π * (W j).bvNorm) * (π * (W k).bvNorm) * WPA.errProf K ψ T (z : ℂ).im := fun j k => by
        unfold WPA.Emat; rw [Matrix.of_apply]; exact hErr W j k hψ hT1 z hγ
      have h := WPA.pointwise_lower W hψ hT1 hK μ χ hχ hχμ H hH (fun i => (x i).eval L ψ T z) z hγ hE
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
      have hi : ∑ z ∈ s₂, TMA.cw w.h T z * (X z * WPA.errProf K ψ T (z : ℂ).im) ≤
          Cx * (c₁ * c₃ * T ^ (ψ - 1 / 2) * Lg + c₂ * c₃ * T ^ (ψ + δ) * Lg ^ 2) := by
        set E₁ := 2 * Real.exp (ψ * Lg / 2) * (2 * π / (ψ * Lg)) ^ 2 + K * (2 * π / (ψ * Lg))
        set E₂ := K * (2 * π / (ψ * Lg)) ^ 2 * (1 + 2 / δ + Real.log (1 + ψ * Lg / (2 * π)))
        obtain ⟨hE₁', hE₂'⟩ := WPA.E_bounds (K := K) (δ := δ) hψ hψ1.le hT5 hK hδ
        have hE₁ : 0 ≤ E₁ := by positivity
        have hE₂ : 0 ≤ E₂ := by
          have := Real.log_nonneg (show (1 : ℝ) ≤ 1 + ψ * Lg / (2 * π) by
            have : 0 ≤ ψ * Lg / (2 * π) := by positivity
            linarith)
          positivity
        have hsplit : ∀ z ∈ s₂, TMA.cw w.h T z * (X z * WPA.errProf K ψ T (z : ℂ).im) ≤
            Cx * T ^ ψ * (TMA.cw w.h T z * (E₁ / ((z : ℂ).im) ^ 2 + E₂ * |(z : ℂ).im| ^ (δ - 1))) := by
          intro z hz
          have hγ : 2 ≤ |(z : ℂ).im| := not_lt.mp (Finset.mem_filter.mp hz).2
          have he := WPA.errProf_split hK hψ hT1 hγ hδ hδ1
          have he0 := WPA.errProf_nonneg hK hψ hT1 hγ
          calc TMA.cw w.h T z * (X z * WPA.errProf K ψ T (z : ℂ).im)
              ≤ TMA.cw w.h T z * (Cx * T ^ ψ * (E₁ / ((z : ℂ).im) ^ 2 + E₂ * |(z : ℂ).im| ^ (δ - 1))) :=
                mul_le_mul_of_nonneg_left (mul_le_mul (hXb z) he he0 (by positivity)) (hcw0 z)
            _ = _ := by ring
        refine (Finset.sum_le_sum hsplit).trans ?_
        rw [← Finset.mul_sum]
        have hS := WPA.sum_errProf_le w hB0 hB (by linarith) hδ hδ1 hE₁ hE₂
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
        exact WPA.err_alg hT0 hCx hE₁ hE₂ hN0 hc₁ hc₂ (by linarith) hE₁' hE₂' hNc'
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
  exact WPA.final_arith hε hT0 hL1 h0' hG1 hc4
theorem Q_spec_real_comm (s₁ s₂ : MarkedMixed.DetectorSpec) (θ : ℝ) :
    MarkedGram.Q_spec_real s₁ s₂ θ = MarkedGram.Q_spec_real s₂ s₁ θ := by
  unfold MarkedGram.Q_spec_real
  rw [MarkedGram.c2MarkedPolar_comm]
  ring
theorem specValid_j_pos {s : MarkedMixed.DetectorSpec} (hs : MarkedGram.specValid s) :
    match s with | .std j => 1 ≤ j | .mk1 j _ => 1 ≤ j := by
  cases s with
  | std j => exact hs
  | mk1 j c => exact hs.1
theorem DdG_continuousOn {P κ : Polynomial ℝ} (hP0 : P.eval 0 = 0) {θ : ℝ} (hθ : 0 < θ) (d : ℕ) :
    ContinuousOn (MarkedMixed.DdG P κ θ d) (Set.Ici 0) :=
  (MarkedMixed.DdGC_continuous P κ hθ d).continuousOn.congr fun _ hu =>
    MarkedMixed.DdG_eq_DdGC hP0 hθ hu
theorem integrableOn_dilate_mul_DdG {P κ : Polynomial ℝ} (hP0 : P.eval 0 = 0) {θ : ℝ} (hθ : 0 < θ)
    {ψ : ℝ} (hψ : 0 < ψ) {K : Kern} (hK : K.Regular) (r : ℕ) :
    IntegrableOn (fun u => (K.dilate ψ).f r u * MarkedMixed.DdG P κ θ r u) (Set.Ici 0) := by
  obtain ⟨C, hC⟩ := (hK.reg r).bdd
  obtain ⟨R, hR⟩ := (hK.reg r).supp
  have hD := DdG_continuousOn (κ := κ) hP0 hθ r
  obtain ⟨M, hM⟩ := (isCompact_Icc (a := (0 : Fin r → ℝ)) (b := fun _ => ψ * R)).exists_bound_of_continuousOn
    (hD.mono Set.Icc_subset_Ici_self)
  have hmeasK : Measurable fun u : Fin r → ℝ => (K.dilate ψ).f r u :=
    measurable_const.mul ((hK.reg r).meas.comp (Measurable.of_eval fun i => by fun_prop))
  have hC0 : 0 ≤ C := (abs_nonneg _).trans (hC 0)
  refine integrableOn_Ici_of_bdd (C := |ψ⁻¹ ^ r| * C * M) (R := ψ * R)
    (hmeasK.aestronglyMeasurable.mul (hD.aestronglyMeasurable measurableSet_Ici)) ?_ ?_
  · intro x hx
    have hxB : x ∈ Set.Icc (0 : Fin r → ℝ) (fun _ => ψ * R) := ⟨fun i => (hx i).1, fun i => (hx i).2⟩
    have h1 := hM x hxB
    rw [Real.norm_eq_abs] at h1
    rw [abs_mul]
    simp only [Kern.dilate, abs_mul]
    exact mul_le_mul (mul_le_mul_of_nonneg_left (hC _) (abs_nonneg _)) h1 (abs_nonneg _)
      (mul_nonneg (abs_nonneg _) hC0)
  · intro x hx i
    have h1 : K.f r (fun i => x i / ψ) ≠ 0 := fun h => hx (by simp [Kern.dilate, h])
    obtain ⟨h2, h3⟩ := hR _ h1 i
    have e : x i = ψ * (x i / ψ) := by field_simp
    rw [e]
    exact ⟨mul_nonneg hψ.le h2, mul_le_mul_of_nonneg_left h3 hψ.le⟩
theorem summable_DeltaG_term (P κ : Polynomial ℝ) (θ ψ : ℝ) {K : Kern} (hK : K.Regular) :
    Summable fun r : ℕ => (r.factorial : ℝ)⁻¹ *
      ∫ u in Set.Ici (0 : Fin r → ℝ), (K.dilate ψ).f r u * MarkedMixed.DdG P κ θ r u := by
  obtain ⟨N, hN⟩ := hK.deg
  refine summable_of_ne_finset_zero (s := Finset.range (N + 1)) fun r hr => ?_
  have : ∀ u, (K.dilate ψ).f r u = 0 := fun u => by
    simp [Kern.dilate, hN r (by simp at hr; omega)]
  simp [this]
theorem DeltaG_add_kern {P κ : Polynomial ℝ} (hP0 : P.eval 0 = 0) {θ : ℝ} (hθ : 0 < θ) {ψ : ℝ}
    (hψ : 0 < ψ) {K K' : Kern} (hK : K.Regular) (hK' : K'.Regular) :
    MarkedMixed.DeltaG P κ θ ψ (K + K') =
      MarkedMixed.DeltaG P κ θ ψ K + MarkedMixed.DeltaG P κ θ ψ K' := by
  unfold MarkedMixed.DeltaG
  rw [← (summable_DeltaG_term P κ θ ψ hK).tsum_add (summable_DeltaG_term P κ θ ψ hK')]
  congr 1; ext r
  rw [Kern.dilate_add, ← mul_add, ← integral_add (integrableOn_dilate_mul_DdG hP0 hθ hψ hK r)
    (integrableOn_dilate_mul_DdG hP0 hθ hψ hK' r)]
  congr 2; ext u; simp only [Kern.add_f]; ring
theorem DeltaG_smul_kern (P κ : Polynomial ℝ) (θ ψ c : ℝ) (K : Kern) :
    MarkedMixed.DeltaG P κ θ ψ (c • K) = c * MarkedMixed.DeltaG P κ θ ψ K := by
  unfold MarkedMixed.DeltaG
  rw [← tsum_mul_left]
  congr 1; ext r
  rw [Kern.dilate_smul]
  simp only [Kern.smul_f, mul_assoc]
  rw [integral_const_mul]; ring
theorem DeltaG_zero_kern (P κ : Polynomial ℝ) (θ ψ : ℝ) :
    MarkedMixed.DeltaG P κ θ ψ 0 = 0 := by
  have := DeltaG_smul_kern P κ θ ψ 0 0
  rwa [zero_smul, zero_mul] at this
theorem DeltaG_sum_kern {P κ : Polynomial ℝ} (hP0 : P.eval 0 = 0) {θ : ℝ} (hθ : 0 < θ) {ψ : ℝ}
    (hψ : 0 < ψ) {ι : Type*} (s : Finset ι) (K : ι → Kern) (hK : ∀ i ∈ s, (K i).Regular) :
    MarkedMixed.DeltaG P κ θ ψ (∑ i ∈ s, K i) = ∑ i ∈ s, MarkedMixed.DeltaG P κ θ ψ (K i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using DeltaG_zero_kern P κ θ ψ
  | insert a s ha ih =>
    have hs : ∀ i ∈ s, (K i).Regular := fun i hi => hK i (Finset.mem_insert_of_mem hi)
    rw [Finset.sum_insert ha, Finset.sum_insert ha,
      DeltaG_add_kern hP0 hθ hψ (hK a (Finset.mem_insert_self a s)) (Kern.Regular.sum s K hs), ih hs]
theorem DeltaSpec_smul_kern (spec : MarkedMixed.DetectorSpec) (θ ψ c : ℝ) (K : Kern) :
    MarkedMixed.DeltaSpec spec θ ψ (c • K) = c * MarkedMixed.DeltaSpec spec θ ψ K := by
  cases spec with
  | std j => exact Delta_smul _ θ ψ c K
  | mk1 j c' => exact DeltaG_smul_kern _ _ θ ψ c K
theorem DeltaSpec_add_kern {spec : MarkedMixed.DetectorSpec} (hs : MarkedGram.specValid spec)
    {θ : ℝ} (hθ : 0 < θ) {ψ : ℝ} (hψ : 0 < ψ) {K K' : Kern} (hK : K.Regular) (hK' : K'.Regular) :
    MarkedMixed.DeltaSpec spec θ ψ (K + K') =
      MarkedMixed.DeltaSpec spec θ ψ K + MarkedMixed.DeltaSpec spec θ ψ K' := by
  cases spec with
  | std j =>
    exact Delta_add (by simp [zero_pow (show j ≠ 0 by exact Nat.pos_iff_ne_zero.mp hs)]) hθ hψ hK hK'
  | mk1 j c =>
    exact DeltaG_add_kern (MarkedMixed.monoTapPoly_eval_zero hs.1 θ) hθ hψ hK hK'
theorem DeltaSpec_zero_kern (spec : MarkedMixed.DetectorSpec) (θ ψ : ℝ) :
    MarkedMixed.DeltaSpec spec θ ψ 0 = 0 := by
  have := DeltaSpec_smul_kern spec θ ψ 0 0
  rwa [zero_smul, zero_mul] at this
theorem DeltaSpec_sum_kern {spec : MarkedMixed.DetectorSpec} (hs : MarkedGram.specValid spec)
    {θ : ℝ} (hθ : 0 < θ) {ψ : ℝ} (hψ : 0 < ψ) {ι : Type*} (s : Finset ι) (K : ι → Kern)
    (hK : ∀ i ∈ s, (K i).Regular) :
    MarkedMixed.DeltaSpec spec θ ψ (∑ i ∈ s, K i) = ∑ i ∈ s, MarkedMixed.DeltaSpec spec θ ψ (K i) := by
  cases spec with
  | std j =>
    exact Delta_sum (by simp [zero_pow (show j ≠ 0 by exact Nat.pos_iff_ne_zero.mp hs)]) hθ hψ s K hK
  | mk1 j c =>
    exact DeltaG_sum_kern (MarkedMixed.monoTapPoly_eval_zero hs.1 θ) hθ hψ s K hK
structure InputsM : Prop extends Inputs where
  loc_mixed : ∀ (w : TMA.HeightWeight) {ν : ℕ} (W : Fin ν → Window) {ψ : ℝ}, 0 < ψ → ψ < 1 →
    ∀ {nL : ℕ} (L : Fin nL → Letter), (∀ i, (L i).Regular) →
    ∀ (ι : Type) [Fintype ι] (x : ι → LocM nL), (∀ i, lpLenLE L (x i).prod 1) →
    ∀ (H : Matrix (Fin ν × ι) (Fin ν × ι) ℝ), H.PosSemidef →
    ∀ (μ : ℕ) (χ : ℕ → ℝ), (∀ m, 0 ≤ χ m ∧ χ m ≤ 1) → (∀ m, m < μ → χ m = 0) →
    MomentNonneg w (fun T z =>
      χ (Zeta23.zeroMult z) * locForm W ψ T μ H (fun i => (x i).eval L ψ T z) z)
  detector_gram_spec : ∀ (w : BHB.Weight) (s₁ s₂ : MarkedMixed.DetectorSpec),
    MarkedGram.specValid s₁ → MarkedGram.specValid s₂ →
    ∀ {θ : ℝ}, 0 < θ → θ < 1 / 2 →
    MomentLimit w.toHeightWeight
      (fun T z => (MarkedMixed.detectorSpec s₁ θ T z * star (MarkedMixed.detectorSpec s₂ θ T z)).re)
      (MarkedGram.Q_spec_real s₁ s₂ θ)
  mixed_spec : ∀ (w : BHB.Weight) (spec : MarkedMixed.DetectorSpec), MarkedGram.specValid spec →
    ∀ {θ ψ : ℝ}, 0 < θ → θ < 1 / 2 → 0 < ψ → ψ < 1 → ∀ A : Word, A.Regular → A.len ≤ 1 →
    MomentLimit w.toHeightWeight
      (fun T z => (MarkedMixed.detectorSpec spec θ T z * star (A.eval ψ T z)).re)
      (MarkedMixed.DeltaSpec spec θ ψ A.kern)
theorem inputsM_of_RH (hRH : RiemannHypothesis) : InputsM where
  toInputs := inputs_of_RH hRH
  loc_mixed w _ W _ hψ hψ1 _ L hL ι _ x hx H hH μ χ hχ hχμ :=
    loc_smooth_mixed hRH w W hψ hψ1 L hL ι x hx H hH μ χ hχ hχμ
  detector_gram_spec w s₁ s₂ hs₁ hs₂ _ hθ hθ' :=
    MarkedGram.marked_gram_limit_spec hRH w s₁ s₂ hs₁ hs₂ hθ hθ'
  mixed_spec w spec hs _ _ hθ hθ' hψ hψ1 A hA hlA :=
    MarkedGram.detectorSpec_mixed_limit_uncond_RH hRH w spec hs hθ hθ' hψ hψ1 A hA hlA
theorem re_detectorSpec_mul_star_lpEval {nL : ℕ} (L : Fin nL → Letter)
    (spec : MarkedMixed.DetectorSpec) (θ ψ T : ℝ) (s : ℂ) (p : MvPolynomial (Fin nL) ℝ) :
    (MarkedMixed.detectorSpec spec θ T s * star (lpEval L ψ T s p)).re =
      ∑ m ∈ p.support, p.coeff m *
        (MarkedMixed.detectorSpec spec θ T s * star ((monoWord L m).eval ψ T s)).re := by
  rw [lpEval_eq_sum, star_sum, Finset.mul_sum, Complex.re_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [star_mul', Complex.star_def, Complex.conj_ofReal, ← Complex.star_def]
  have : MarkedMixed.detectorSpec spec θ T s *
        (((p.coeff m : ℝ) : ℂ) * star ((monoWord L m).eval ψ T s)) =
      ((p.coeff m : ℝ) : ℂ) *
        (MarkedMixed.detectorSpec spec θ T s * star ((monoWord L m).eval ψ T s)) := by ring
  rw [this, Complex.re_ofReal_mul]
theorem poly_mixed_spec {nL : ℕ} (L : Fin nL → Letter) (I : InputsM) (w : BHB.Weight)
    (spec : MarkedMixed.DetectorSpec) (hs : MarkedGram.specValid spec) {θ ψ : ℝ}
    (hθ : 0 < θ) (hθ' : θ < 1 / 2) (hψ : 0 < ψ) (hψ1 : ψ < 1) (hL : ∀ i, (L i).Regular)
    (p : MvPolynomial (Fin nL) ℝ) (hp : lpLenLE L p 1) :
    MomentLimit w.toHeightWeight
      (fun T z => (MarkedMixed.detectorSpec spec θ T z * star (lpEval L ψ T z p)).re)
      (MarkedMixed.DeltaSpec spec θ ψ (lpKern L p)) := by
  have hreg : ∀ m, ((monoWord L m).kern).Regular := fun m => Word.kern_regular (monoWord_regular L hL m)
  rw [lpKern_eq_sum, DeltaSpec_sum_kern hs hθ hψ _ _ (fun m _ => (hreg m).smul _)]
  simp only [DeltaSpec_smul_kern]
  refine MomentLimit.congr (fun T z => (re_detectorSpec_mul_star_lpEval L spec θ ψ T z p).symm) ?_
  refine MomentLimit.sum _ fun m hm => MomentLimit.const_mul _ ?_
  refine I.mixed_spec w spec hs hθ hθ' hψ hψ1 _ (monoWord_regular L hL m) ?_
  rw [monoWord_len]; exact hp m hm
end Distinct67
end
end Src_Distinct67_MarkedInputs
section Src_Distinct67_Limit
open MeasureTheory Filter Complex Topology
open scoped BigOperators Real ComplexOrder Matrix
noncomputable section
namespace Distinct67
structure SPoly (nL : ℕ) where
  n : ℕ
  c : Fin n → ℝ
  A : Fin n → (Fin nL →₀ ℕ)
  B : Fin n → (Fin nL →₀ ℕ)
namespace SPoly
variable {nL : ℕ} (L : Fin nL → Letter)
def wordEval (ψ T : ℝ) (s : ℂ) (m : Fin nL →₀ ℕ) : ℂ := (monoWord L m).eval ψ T s
def eval (U : SPoly nL) (ψ T : ℝ) (s : ℂ) : ℂ :=
  ∑ i, (U.c i : ℂ) * wordEval L ψ T s (U.A i) * star (wordEval L ψ T s (U.B i))
def Short (U : SPoly nL) : Prop := ∀ i j, monoLen L (U.A i) + monoLen L (U.B j) ≤ 1
def meanSq (U : SPoly nL) (ψ : ℝ) : ℝ :=
  ∑ i, ∑ j, U.c i * U.c j *
    pairing ((monoWord L (U.A i + U.B j)).kern.dilate ψ) ((monoWord L (U.A j + U.B i)).kern.dilate ψ)
end SPoly
def locMeanSq {nL : ℕ} (L : Fin nL → Letter) (x : LocM nL) (ψ : ℝ) : ℝ :=
  pairing ((lpKern L x.prod).dilate ψ) ((lpKern L x.prod).dilate ψ)
def locFormQ {ν : ℕ} (W : Fin ν → Window) (ψ T : ℝ) (μ : ℕ) {ι : Type*} [Fintype ι]
    (H : Matrix (Fin ν × ι) (Fin ν × ι) ℝ) (x : ι → ℂ) (s : ℂ) : ℝ :=
  ∑ p, ∑ q, H p q *
    ((-Qwin W ψ T p.1 q.1 s - star (Qwin W ψ T q.1 p.1 s) - (μ : ℂ) * (cvec W p.1 * star (cvec W q.1))) *
      x p.2 * star (x q.2)).re
structure DualData where
  nL : ℕ
  L : Fin nL → Letter
  ν : ℕ
  W : Fin ν → Window
  K : ℕ
  detSpec : Fin K → MarkedMixed.DetectorSpec
  N : ℕ
  v : Fin N → MvPolynomial (Fin nL) ℝ
  Z0 : Matrix (Fin N) (Fin N) ℝ
  nu : Fin 3 → ℕ
  u : (c : Fin 3) → Fin (nu c) → ℝ → ℝ → ℂ → ℂ
  Zu : (c : Fin 3) → Matrix (Fin (nu c)) (Fin (nu c)) ℝ
  nx : Fin 3 → ℕ
  x : (c : Fin 3) → Fin (nx c) → LocM nL
  H : (c : Fin 3) → Matrix (Fin ν × Fin (nx c)) (Fin ν × Fin (nx c)) ℝ
  nF : ℕ
  sF : Fin nF → ℝ
  MF : Fin nF → (Fin nL →₀ ℕ) × (Fin nL →₀ ℕ)
  nR : Fin 3 → ℕ
  e : (c : Fin 3) → Fin (nR c) → ℝ
  U : (c : Fin 3) → Fin (nR c) → SPoly nL
  V : (c : Fin 3) → Fin (nR c) → SPoly nL
namespace DualData
variable (D : DualData)
def DeltaMat (θ ψ : ℝ) : Matrix (Fin D.K) (Fin D.N) ℝ :=
  Matrix.of fun i a => MarkedMixed.DeltaSpec (D.detSpec i) θ ψ (lpKern D.L (D.v a))
def DMat (θ : ℝ) : Matrix (Fin D.K) (Fin D.K) ℝ :=
  Matrix.of fun i l => MarkedGram.Q_spec_real (D.detSpec i) (D.detSpec l) θ
structure WellFormed : Prop where
  letters : ∀ i, (D.L i).Regular
  detValid : ∀ i, MarkedGram.specValid (D.detSpec i)
  DMat_half_unit : IsUnit (D.DMat (1 / 2)).det
  vlen : ∀ a, lpLenLE D.L (D.v a) 1
  Flen : ∀ i, monoLen D.L (D.MF i).1 ≤ 1 ∧ monoLen D.L (D.MF i).2 ≤ 1
  Ushort : ∀ c k, (D.U c k).Short D.L
  Vshort : ∀ c k, (D.V c k).Short D.L
  xlen : ∀ c i, lpLenLE D.L (D.x c i).prod 1
  Z0psd : D.Z0.PosSemidef
  Zupsd : ∀ c, (D.Zu c).PosSemidef
  Hpsd : ∀ c, (D.H c).PosSemidef
def S0 (ψ T : ℝ) (s : ℂ) : ℝ :=
  ∑ a, ∑ b, D.Z0 a b * (star (lpEval D.L ψ T s (D.v a)) * lpEval D.L ψ T s (D.v b)).re
def Sc (c : Fin 3) (ψ T : ℝ) (s : ℂ) : ℝ :=
  (∑ i, ∑ l, D.Zu c i l * (star (D.u c i ψ T s) * D.u c l ψ T s).re) +
    locFormQ D.W ψ T (classMu c) (D.H c) (fun i => (D.x c i).eval D.L ψ T s) s
def Fval (ψ T : ℝ) (s : ℂ) : ℝ :=
  ∑ i, D.sF i * (SPoly.wordEval D.L ψ T s (D.MF i).1 * star (SPoly.wordEval D.L ψ T s (D.MF i).2)).re
def Rval (c : Fin 3) (ψ T : ℝ) (s : ℂ) : ℝ :=
  ∑ k, D.e c k * ((D.U c k).eval D.L ψ T s * star ((D.V c k).eval D.L ψ T s)).re
def Identities : Prop :=
  ∀ ψ : ℝ, 0 < ψ → ψ < 1 → ∀ T : ℝ, 1 < T → ∀ z : Zeta23.zetaZeroConfig.carrier,
    D.S0 ψ T z + D.Sc 0 ψ T z = 1 + D.Fval ψ T z + D.Rval 0 ψ T z ∧
    D.Sc 1 ψ T z = 1 / 2 + D.Fval ψ T z + D.Rval 1 ψ T z ∧
    D.Sc 2 ψ T z = D.Fval ψ T z + D.Rval 2 ψ T z
def sigma (ψ : ℝ) : ℝ :=
  ∑ i, D.sF i * pairing ((monoWord D.L (D.MF i).1).kern.dilate ψ) ((monoWord D.L (D.MF i).2).kern.dilate ψ)
def epsR (ψ : ℝ) : ℝ :=
  ∑ c, ∑ k, |D.e c k| * Real.sqrt ((D.U c k).meanSq D.L ψ * (D.V c k).meanSq D.L ψ)
def gramNorm : ℝ := Real.sqrt (∑ j, ∑ k, ‖∫ z, (D.W j).g z * star ((D.W k).g z)‖ ^ 2)
def bfun (θ ψ : ℝ) : ℝ :=
  Matrix.trace (D.Z0 * ((D.DeltaMat θ ψ)ᵀ * (D.DMat θ)⁻¹ * D.DeltaMat θ ψ)) - D.sigma ψ - D.epsR ψ -
    (ψ⁻¹ - 1) * D.gramNorm * ∑ c, (D.H c).trace * ∑ i, locMeanSq D.L (D.x c i) ψ
def bound : ℝ := D.bfun (1 / 2) 1
end DualData
theorem classInd_zero_or_one (c : Fin 3) (m : ℕ) : classInd c m = 0 ∨ classInd c m = 1 := by
  fin_cases c <;> simp only [classInd] <;> split_ifs <;> simp
theorem classInd_nonneg (c : Fin 3) (m : ℕ) : 0 ≤ classInd c m := by
  rcases classInd_zero_or_one c m with h | h <;> rw [h] <;> norm_num
theorem classInd_le_one (c : Fin 3) (m : ℕ) : classInd c m ≤ 1 := by
  rcases classInd_zero_or_one c m with h | h <;> rw [h] <;> norm_num
namespace SPoly
variable {nL : ℕ} (L : Fin nL → Letter)
theorem wordEval_add (ψ T : ℝ) (s : ℂ) (m m' : Fin nL →₀ ℕ) :
    wordEval L ψ T s (m + m') = wordEval L ψ T s m * wordEval L ψ T s m' := by
  simp only [wordEval, monoWord_add, Word.eval_add]
theorem norm_eval_sq (U : SPoly nL) (ψ T : ℝ) (s : ℂ) :
    ‖U.eval L ψ T s‖ ^ 2 = ∑ i, ∑ j, U.c i * U.c j *
      (wordEval L ψ T s (U.A i + U.B j) * star (wordEval L ψ T s (U.A j + U.B i))).re := by
  rw [← re_mul_star_self, eval, star_sum, Finset.sum_mul, Complex.re_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum, Complex.re_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [wordEval_add, wordEval_add]
  have : (U.c i : ℂ) * wordEval L ψ T s (U.A i) * star (wordEval L ψ T s (U.B i)) *
      star ((U.c j : ℂ) * wordEval L ψ T s (U.A j) * star (wordEval L ψ T s (U.B j))) =
      ((U.c i * U.c j : ℝ) : ℂ) * (wordEval L ψ T s (U.A i) * wordEval L ψ T s (U.B j) *
        star (wordEval L ψ T s (U.A j) * wordEval L ψ T s (U.B i))) := by
    simp only [star_mul', Complex.star_def, Complex.conj_ofReal, Complex.conj_conj]
    push_cast
    ring
  rw [this, Complex.re_ofReal_mul]
theorem mean_sq (I : Inputs) (w : TMA.HeightWeight) {ψ : ℝ} (hψ : 0 < ψ) (hψ1 : ψ < 1)
    (hL : ∀ i, (L i).Regular) (U : SPoly nL) (hU : U.Short L) :
    MomentLimit w (fun T z => ‖U.eval L ψ T z‖ ^ 2) (U.meanSq L ψ) := by
  refine MomentLimit.congr (fun T z => (norm_eval_sq L U ψ T z).symm) ?_
  refine MomentLimit.sum _ fun i _ => MomentLimit.sum _ fun j _ => MomentLimit.const_mul _ ?_
  refine I.word_mean w hψ hψ1 _ _ (monoWord_regular L hL _) (monoWord_regular L hL _) ?_ ?_
  · rw [monoWord_len, monoLen_add]; exact hU i j
  · rw [monoWord_len, monoLen_add]; exact hU j i
end SPoly
theorem star_integral_mul_star (a b : ℝ → ℂ) :
    star (∫ z, a z * star (b z)) = ∫ z, b z * star (a z) := by
  rw [Complex.star_def, ← integral_conj]
  congr 1
  funext z
  simp [Complex.star_def, mul_comm]
theorem locForm_eq_locFormQ {ν : ℕ} (W : Fin ν → Window) (ψ T : ℝ) (μ : ℕ) {ι : Type*} [Fintype ι]
    (H : Matrix (Fin ν × ι) (Fin ν × ι) ℝ) (x : ι → ℂ) (s : ℂ) :
    locForm W ψ T μ H x s = locFormQ W ψ T μ H x s +
      (ψ⁻¹ - 1) * ∑ p, ∑ q, H p q *
        ((∫ z, (W p.1).g z * star ((W q.1).g z)) * x p.2 * star (x q.2)).re := by
  unfold locForm locFormQ
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun q _ => ?_
  have hentry : (Mo W ψ T s - (μ : ℂ) • ccStar W) p.1 q.1 =
      (-Qwin W ψ T p.1 q.1 s - star (Qwin W ψ T q.1 p.1 s) - (μ : ℂ) * (cvec W p.1 * star (cvec W q.1))) +
        (((ψ⁻¹ - 1 : ℝ)) : ℂ) * ∫ z, (W p.1).g z * star ((W q.1).g z) := by
    simp only [Matrix.sub_apply, Matrix.smul_apply, Mo, Matrix.of_apply, Gmat, phiW, ccStar,
      Matrix.vecMulVec_apply, Qwin, star_sub, star_mul', zero_div, sub_zero, Pi.star_apply, smul_eq_mul,
      star_integral_mul_star]
    have h12 : star (1 / 2 : ℂ) = 1 / 2 := by
      rw [Complex.star_def, map_div₀, map_one, map_ofNat]
    rw [h12]
    push_cast
    ring
  rw [hentry]
  have : ((-Qwin W ψ T p.1 q.1 s - star (Qwin W ψ T q.1 p.1 s) - (μ : ℂ) * (cvec W p.1 * star (cvec W q.1))) +
      (((ψ⁻¹ - 1 : ℝ)) : ℂ) * ∫ z, (W p.1).g z * star ((W q.1).g z)) * x p.2 * star (x q.2) =
      (-Qwin W ψ T p.1 q.1 s - star (Qwin W ψ T q.1 p.1 s) - (μ : ℂ) * (cvec W p.1 * star (cvec W q.1))) *
        x p.2 * star (x q.2) +
      (((ψ⁻¹ - 1 : ℝ)) : ℂ) * ((∫ z, (W p.1).g z * star ((W q.1).g z)) * x p.2 * star (x q.2)) := by ring
  rw [this, Complex.add_re, Complex.re_ofReal_mul]
  ring
namespace DualData
variable (D : DualData)
def gram (j k : Fin D.ν) : ℂ := ∫ z, (D.W j).g z * star ((D.W k).g z)
theorem gramNorm_nonneg : 0 ≤ D.gramNorm := Real.sqrt_nonneg _
theorem gram_term_le {ι : Type*} [Fintype ι] {H : Matrix (Fin D.ν × ι) (Fin D.ν × ι) ℝ} (hH : H.PosSemidef)
    (x : ι → ℂ) :
    ∑ p, ∑ q, H p q * (D.gram p.1 q.1 * x p.2 * star (x q.2)).re ≤
      D.gramNorm * (H.trace * ∑ i, ‖x i‖ ^ 2) := by
  have h1 := psd_inner_le_frob_trace hH (fun p q => (D.gram p.1 q.1 * x p.2 * star (x q.2)).re)
  have h2 := frob_kron_le D.gram x
  have htr := hH.trace_nonneg
  have hx : 0 ≤ ∑ i, ‖x i‖ ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg _
  have h3 : Real.sqrt (∑ p : Fin D.ν × ι, ∑ q : Fin D.ν × ι, ((D.gram p.1 q.1 * x p.2 * star (x q.2)).re) ^ 2) ≤
      D.gramNorm * ∑ i, ‖x i‖ ^ 2 := by
    calc _ ≤ Real.sqrt ((∑ j, ∑ k, ‖D.gram j k‖ ^ 2) * (∑ i, ‖x i‖ ^ 2) ^ 2) := Real.sqrt_le_sqrt h2
      _ = _ := by rw [Real.sqrt_mul (Finset.sum_nonneg fun j _ => Finset.sum_nonneg fun k _ => sq_nonneg _),
          Real.sqrt_sq hx]; rfl
  calc _ ≤ _ := h1
    _ ≤ D.gramNorm * (∑ i, ‖x i‖ ^ 2) * H.trace := mul_le_mul_of_nonneg_right h3 htr
    _ = _ := by ring
def det (θ T : ℝ) (s : ℂ) (i : Fin D.K) : ℂ := MarkedMixed.detectorSpec (D.detSpec i) θ T s
def vval (ψ T : ℝ) (s : ℂ) (a : Fin D.N) : ℂ := lpEval D.L ψ T s (D.v a)
def Bmat (θ ψ : ℝ) : Matrix (Fin D.K) (Fin D.N) ℝ := (D.DMat θ)⁻¹ * D.DeltaMat θ ψ
def G1 (θ ψ T : ℝ) (s : ℂ) : ℝ :=
  2 * (∑ x, ∑ y, D.Z0 x y * ∑ i, D.Bmat θ ψ i x * (D.det θ T s i * star (D.vval ψ T s y)).re) -
    ∑ x, ∑ y, D.Z0 x y * ∑ i, ∑ l, D.Bmat θ ψ i x * D.Bmat θ ψ l y * (D.det θ T s i * star (D.det θ T s l)).re
def G2 (c : Fin 3) (ψ T : ℝ) (s : ℂ) : ℝ :=
  classInd c (Zeta23.zeroMult s) * locForm D.W ψ T (classMu c) (D.H c) (fun i => (D.x c i).eval D.L ψ T s) s
def xsq (c : Fin 3) (ψ T : ℝ) (s : ℂ) : ℝ := ∑ i, ‖(D.x c i).eval D.L ψ T s‖ ^ 2
def UV (c : Fin 3) (k : Fin (D.nR c)) (ψ T : ℝ) (s : ℂ) : ℝ :=
  ‖(D.U c k).eval D.L ψ T s‖ * ‖(D.V c k).eval D.L ψ T s‖
def lower (θ ψ T : ℝ) (s : ℂ) : ℝ :=
  D.G1 θ ψ T s + ∑ c, D.G2 c ψ T s - (ψ⁻¹ - 1) * D.gramNorm * ∑ c, (D.H c).trace * D.xsq c ψ T s -
    D.Fval ψ T s - ∑ c, ∑ k, |D.e c k| * D.UV c k ψ T s
theorem DMat_transpose (θ : ℝ) : (D.DMat θ)ᵀ = D.DMat θ := by
  ext i l
  simp only [Matrix.transpose_apply, DMat, Matrix.of_apply]
  exact Q_spec_real_comm (D.detSpec l) (D.detSpec i) θ
theorem lower_le (hD : D.WellFormed) (hid : D.Identities) {θ ψ : ℝ} (hψ : 0 < ψ) (hψ1 : ψ < 1) {T : ℝ}
    (hT : 1 < T) (z : Zc) : D.lower θ ψ T z ≤ 1 / (Zeta23.zeroMult z : ℝ) := by
  set m := Zeta23.zeroMult z with hmdef
  have hm : 1 ≤ m := one_le_zeroMult z
  set κG := (ψ⁻¹ - 1) * D.gramNorm
  have hκG : 0 ≤ κG := mul_nonneg (by rw [sub_nonneg, one_le_inv₀ hψ]; exact hψ1.le) D.gramNorm_nonneg
  have hxsq : ∀ c, 0 ≤ D.xsq c ψ T z := fun c => Finset.sum_nonneg fun i _ => sq_nonneg _
  have htr : ∀ c, 0 ≤ (D.H c).trace := fun c => (hD.Hpsd c).trace_nonneg
  set ee : Fin 3 → ℝ := fun c => κG * ((D.H c).trace * D.xsq c ψ T z) -
    locForm D.W ψ T (classMu c) (D.H c) (fun i => (D.x c i).eval D.L ψ T z) z
  have hS : ∀ c, classInd c m = 1 → -ee c ≤ D.Sc c ψ T z := by
    intro c _
    have hu := psd_re_form_nonneg (hD.Zupsd c) (fun i => D.u c i ψ T z)
    have hE := D.gram_term_le (hD.Hpsd c) (fun i => (D.x c i).eval D.L ψ T z)
    have hl := locForm_eq_locFormQ D.W ψ T (classMu c) (D.H c) (fun i => (D.x c i).eval D.L ψ T z) z
    have hmul := mul_le_mul_of_nonneg_left hE (show 0 ≤ ψ⁻¹ - 1 by
      rw [sub_nonneg, one_le_inv₀ hψ]; exact hψ1.le)
    simp only [ee, Sc, κG, xsq]
    unfold gram at hmul
    nlinarith
  have hpt := cert_pointwise hm (D.S0 ψ T z) (D.Fval ψ T z) (fun c => D.Sc c ψ T z)
    (fun c => D.Rval c ψ T z) ee hS (hid ψ hψ hψ1 T hT z)
  have hc : D.G1 θ ψ T z ≤ classInd 0 m * D.S0 ψ T z := by
    by_cases h1 : m = 1
    · have : classInd 0 m = 1 := by simp [classInd, h1]
      rw [this, one_mul]
      exact psd_completed_square hD.Z0psd (D.vval ψ T z) (D.det θ T z) (D.Bmat θ ψ)
    · have : classInd 0 m = 0 := by simp [classInd, h1]
      rw [this, zero_mul]
      have hd : ∀ i, D.det θ T z i = 0 := fun i =>
        MarkedMixed.detectorSpec_eq_zero_of_mult_ne_one (D.detSpec i) θ T z h1
      simp [G1, hd]
  have he : ∀ c, classInd c m * D.Rval c ψ T z ≤ ∑ k, |D.e c k| * D.UV c k ψ T z := by
    intro c
    have h0 := classInd_nonneg c m
    have h1 := classInd_le_one c m
    have hR : |D.Rval c ψ T z| ≤ ∑ k, |D.e c k| * D.UV c k ψ T z := by
      unfold Rval UV
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ => ?_)
      rw [abs_mul]
      refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
      refine (Complex.abs_re_le_norm _).trans ?_
      rw [norm_mul, norm_star]
    calc classInd c m * D.Rval c ψ T z ≤ classInd c m * |D.Rval c ψ T z| :=
          mul_le_mul_of_nonneg_left (le_abs_self _) h0
      _ ≤ 1 * |D.Rval c ψ T z| := mul_le_mul_of_nonneg_right h1 (abs_nonneg _)
      _ ≤ _ := by rw [one_mul]; exact hR
  have hee : ∀ c, classInd c m * ee c ≤ κG * ((D.H c).trace * D.xsq c ψ T z) - D.G2 c ψ T z := by
    intro c
    have h1 := classInd_le_one c m
    have hpos : 0 ≤ κG * ((D.H c).trace * D.xsq c ψ T z) := mul_nonneg hκG (mul_nonneg (htr c) (hxsq c))
    simp only [ee, G2, mul_sub]
    rw [← hmdef]
    nlinarith [classInd_nonneg c m]
  simp only [Fin.sum_univ_three] at hpt he hee ⊢
  unfold lower
  simp only [Fin.sum_univ_three, Finset.mul_sum, mul_add]
  have he0 := he 0; have he1 := he 1; have he2 := he 2
  have hee0 := hee 0; have hee1 := hee 1; have hee2 := hee 2
  linarith
theorem G1_mean (I : InputsM) (hD : D.WellFormed) {θ ψ : ℝ} (hθ : 0 < θ) (hθ' : θ < 1 / 2) (hψ : 0 < ψ)
    (hψ1 : ψ < 1) (w : BHB.Weight) :
    MomentLimit w.toHeightWeight (D.G1 θ ψ)
      (2 * (∑ x, ∑ y, D.Z0 x y * ∑ i, D.Bmat θ ψ i x * D.DeltaMat θ ψ i y) -
        ∑ x, ∑ y, D.Z0 x y * ∑ i, ∑ l, D.Bmat θ ψ i x * D.Bmat θ ψ l y * D.DMat θ i l) := by
  refine MomentLimit.sub (MomentLimit.const_mul 2 ?_) ?_
  · refine MomentLimit.sum _ fun x _ => MomentLimit.sum _ fun y _ => MomentLimit.const_mul _ ?_
    refine MomentLimit.sum _ fun i _ => MomentLimit.const_mul _ ?_
    exact poly_mixed_spec D.L I w (D.detSpec i) (hD.detValid i) hθ hθ' hψ hψ1 hD.letters (D.v y) (hD.vlen y)
  · refine MomentLimit.sum _ fun x _ => MomentLimit.sum _ fun y _ => MomentLimit.const_mul _ ?_
    refine MomentLimit.sum _ fun i _ => MomentLimit.sum _ fun l _ => MomentLimit.const_mul _ ?_
    exact I.detector_gram_spec w (D.detSpec i) (D.detSpec l) (hD.detValid i) (hD.detValid l) hθ hθ'
theorem xsq_mean (I : Inputs) (hD : D.WellFormed) {ψ : ℝ} (hψ : 0 < ψ) (hψ1 : ψ < 1) (w : TMA.HeightWeight)
    (c : Fin 3) : MomentLimit w (D.xsq c ψ) (∑ i, locMeanSq D.L (D.x c i) ψ) := by
  refine MomentLimit.congr (fun T z => ?_) (MomentLimit.sum _ fun i _ =>
    poly_mean D.L I w hψ hψ1 hD.letters (D.x c i).prod (D.x c i).prod (hD.xlen c i) (hD.xlen c i))
  simp only [xsq, LocM.norm_eval_sq]
theorem F_mean (I : Inputs) (hD : D.WellFormed) {ψ : ℝ} (hψ : 0 < ψ) (hψ1 : ψ < 1) (w : TMA.HeightWeight) :
    MomentLimit w (D.Fval ψ) (D.sigma ψ) := by
  refine MomentLimit.sum _ fun i _ => MomentLimit.const_mul _ ?_
  refine I.word_mean w hψ hψ1 _ _ (monoWord_regular D.L hD.letters _) (monoWord_regular D.L hD.letters _) ?_ ?_
  · rw [monoWord_len]; exact (hD.Flen i).1
  · rw [monoWord_len]; exact (hD.Flen i).2
theorem UV_avg_le {w : TMA.HeightWeight} {f g : ℝ → ℂ → ℝ} {T : ℝ} (hT : 1 < T)
    (hf : Smb w (fun T z => f T z ^ 2) T) (hg : Smb w (fun T z => g T z ^ 2) T) :
    Smb w (fun T z => |f T z * g T z|) T ∧
      avg w (fun T z => |f T z * g T z|) T ≤
        Real.sqrt (avg w (fun T z => f T z ^ 2) T * avg w (fun T z => g T z ^ 2) T) := by
  have hD := dsc_pos hT
  obtain ⟨hs, hle⟩ := tsum_weighted_cs (fun z : Zc => cw_nonneg w T z) hf hg
  refine ⟨hs, ?_⟩
  unfold avg
  rw [div_mul_div_comm, Real.sqrt_div' _ (by positivity), Real.sqrt_mul_self hD.le]
  exact div_le_div_of_nonneg_right hle hD.le
theorem main_estimate (I : InputsM) (hD : D.WellFormed) (hid : D.Identities) {θ ψ : ℝ} (hθ : 0 < θ)
    (hθ' : θ < 1 / 2) (hψ : 0 < ψ) (hψ1 : ψ < 1) (hU : IsUnit (D.DMat θ).det) (w : BHB.Weight)
    {η : ℝ} (hη : 0 < η) :
    ∀ᶠ T : ℝ in atTop,
      w.kap1 * D.bfun θ ψ - η ≤ avg w.toHeightWeight (fun _ z => 1 / (Zeta23.zeroMult z : ℝ)) T := by
  set W := w.toHeightWeight with hW
  have hL := hD.letters
  have hG1 := D.G1_mean I hD hθ hθ' hψ hψ1 w
  have hG2 : ∀ c, MomentNonneg W (D.G2 c ψ) := fun c =>
    I.loc_mixed W D.W hψ hψ1 D.L hL (Fin (D.nx c)) (D.x c) (hD.xlen c) (D.H c) (hD.Hpsd c) (classMu c)
      (classInd c) (fun m => ⟨classInd_nonneg c m, classInd_le_one c m⟩) (fun m hm => classInd_eq_zero_of_lt hm)
  have hx := D.xsq_mean I.toInputs hD hψ hψ1 W
  have hF := D.F_mean I.toInputs hD hψ hψ1 W
  have hU' : ∀ c k, MomentLimit W (fun T z => ‖(D.U c k).eval D.L ψ T z‖ ^ 2) ((D.U c k).meanSq D.L ψ) :=
    fun c k => SPoly.mean_sq D.L I.toInputs W hψ hψ1 hL _ (hD.Ushort c k)
  have hV' : ∀ c k, MomentLimit W (fun T z => ‖(D.V c k).eval D.L ψ T z‖ ^ 2) ((D.V c k).meanSq D.L ψ) :=
    fun c k => SPoly.mean_sq D.L I.toInputs W hψ hψ1 hL _ (hD.Vshort c k)
  have hmass := I.mass W
  set κG := (ψ⁻¹ - 1) * D.gramNorm
  set Lf : ℝ → ℝ := fun T => avg W (D.G1 θ ψ) T - κG * ∑ c, (D.H c).trace * avg W (D.xsq c ψ) T -
    avg W (D.Fval ψ) T - ∑ c, ∑ k, |D.e c k| *
      Real.sqrt (avg W (fun T z => ‖(D.U c k).eval D.L ψ T z‖ ^ 2) T *
        avg W (fun T z => ‖(D.V c k).eval D.L ψ T z‖ ^ 2) T)
  have hLf : Tendsto Lf atTop (𝓝 (W.kap1 * D.bfun θ ψ)) := by
    have t1 := hG1.tendsto
    have t2 : Tendsto (fun T => κG * ∑ c, (D.H c).trace * avg W (D.xsq c ψ) T) atTop
        (𝓝 (κG * ∑ c, (D.H c).trace * (W.kap1 * ∑ i, locMeanSq D.L (D.x c i) ψ))) :=
      tendsto_const_nhds.mul (tendsto_finsetSum _ fun c _ => tendsto_const_nhds.mul (hx c).tendsto)
    have t3 := hF.tendsto
    have t4 : Tendsto (fun T => ∑ c, ∑ k, |D.e c k| *
        Real.sqrt (avg W (fun T z => ‖(D.U c k).eval D.L ψ T z‖ ^ 2) T *
          avg W (fun T z => ‖(D.V c k).eval D.L ψ T z‖ ^ 2) T)) atTop
        (𝓝 (∑ c, ∑ k, |D.e c k| * Real.sqrt (W.kap1 * (D.U c k).meanSq D.L ψ *
          (W.kap1 * (D.V c k).meanSq D.L ψ)))) :=
      tendsto_finsetSum _ fun c _ => tendsto_finsetSum _ fun k _ =>
        tendsto_const_nhds.mul (((hU' c k).tendsto.mul (hV' c k).tendsto).sqrt)
    have h := ((t1.sub t2).sub t3).sub t4
    have hk := kap1_pos W
    have hsq : ∀ c k, Real.sqrt (W.kap1 * (D.U c k).meanSq D.L ψ * (W.kap1 * (D.V c k).meanSq D.L ψ)) =
        W.kap1 * Real.sqrt ((D.U c k).meanSq D.L ψ * (D.V c k).meanSq D.L ψ) := by
      intro c k
      rw [show W.kap1 * (D.U c k).meanSq D.L ψ * (W.kap1 * (D.V c k).meanSq D.L ψ) =
        W.kap1 ^ 2 * ((D.U c k).meanSq D.L ψ * (D.V c k).meanSq D.L ψ) by ring,
        Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hk.le]
    have htrace := trace_form_eq D.Z0 (D.DeltaMat θ ψ) (D.DMat θ) hU (D.DMat_transpose θ)
    have hval : W.kap1 * D.bfun θ ψ =
        W.kap1 * (2 * (∑ x, ∑ y, D.Z0 x y * ∑ i, D.Bmat θ ψ i x * D.DeltaMat θ ψ i y) -
          ∑ x, ∑ y, D.Z0 x y * ∑ i, ∑ l, D.Bmat θ ψ i x * D.Bmat θ ψ l y * D.DMat θ i l) -
        κG * ∑ c, (D.H c).trace * (W.kap1 * ∑ i, locMeanSq D.L (D.x c i) ψ) -
        W.kap1 * D.sigma ψ -
        ∑ c, ∑ k, |D.e c k| * Real.sqrt (W.kap1 * (D.U c k).meanSq D.L ψ *
          (W.kap1 * (D.V c k).meanSq D.L ψ)) := by
      have r1 : ∑ c, (D.H c).trace * (W.kap1 * ∑ i, locMeanSq D.L (D.x c i) ψ) =
          W.kap1 * ∑ c, (D.H c).trace * ∑ i, locMeanSq D.L (D.x c i) ψ := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun c _ => by ring
      have r2 : ∑ c, ∑ k, |D.e c k| * (W.kap1 *
          Real.sqrt ((D.U c k).meanSq D.L ψ * (D.V c k).meanSq D.L ψ)) =
          W.kap1 * ∑ c, ∑ k, |D.e c k| * Real.sqrt ((D.U c k).meanSq D.L ψ * (D.V c k).meanSq D.L ψ) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun c _ => ?_
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun k _ => by ring
      simp only [hsq]
      rw [r1, r2]
      unfold bfun epsR
      rw [Bmat, htrace]
      simp only [κG]
      ring
    rw [hval]
    exact h
  have hsmb1 : ∀ᶠ T : ℝ in atTop, Smb W (fun _ z => 1 / (Zeta23.zeroMult z : ℝ)) T := by
    filter_upwards [hmass.eventually_summable] with T hT
    refine Summable.of_nonneg_of_le (fun z => mul_nonneg (cw_nonneg W T z) (by positivity))
      (fun z => ?_) (by simpa using hT)
    have h1 : (1 : ℝ) ≤ Zeta23.zeroMult z := by exact_mod_cast one_le_zeroMult z
    calc TMA.cw W.h T z * (1 / (Zeta23.zeroMult z : ℝ)) ≤ TMA.cw W.h T z * 1 :=
          mul_le_mul_of_nonneg_left (by rw [div_le_one (by linarith)]; exact h1) (cw_nonneg W T z)
      _ = TMA.cw W.h T z := mul_one _
  have hG2ev : ∀ c, ∀ᶠ T : ℝ in atTop, Smb W (D.G2 c ψ) T ∧ -(η / 6) ≤ avg W (D.G2 c ψ) T := fun c =>
    ((hG2 c).eventually_summable).and ((hG2 c).eventually_ge (by positivity))
  have hUVev : ∀ c k, ∀ᶠ T : ℝ in atTop,
      Smb W (fun T z => ‖(D.U c k).eval D.L ψ T z‖ ^ 2) T ∧
        Smb W (fun T z => ‖(D.V c k).eval D.L ψ T z‖ ^ 2) T := fun c k =>
    ((hU' c k).eventually_summable).and ((hV' c k).eventually_summable)
  have hUVall : ∀ᶠ T : ℝ in atTop, ∀ c k,
      Smb W (fun T z => ‖(D.U c k).eval D.L ψ T z‖ ^ 2) T ∧
        Smb W (fun T z => ‖(D.V c k).eval D.L ψ T z‖ ^ 2) T := by
    exact eventually_all.mpr fun c => eventually_all.mpr (hUVev c)
  have hxall : ∀ᶠ T : ℝ in atTop, ∀ c, Smb W (D.xsq c ψ) T :=
    eventually_all.mpr fun c => (hx c).eventually_summable
  filter_upwards [hLf.eventually (lt_mem_nhds (show W.kap1 * D.bfun θ ψ - η / 2 < W.kap1 * D.bfun θ ψ by
      linarith)), hG2ev 0, hG2ev 1, hG2ev 2, hUVall, hxall, hG1.eventually_summable, hF.eventually_summable,
      hsmb1, eventually_gt_atTop (1 : ℝ)]
    with T hLT h0 h1 h2 hUVT hxT hG1T' hFT' hsT hT
  have hG1T : Smb W (D.G1 θ ψ) T := hG1T'
  have hFT : Smb W (D.Fval ψ) T := hFT'
  have hUVs : ∀ c k, Smb W (D.UV c k ψ) T ∧ avg W (D.UV c k ψ) T ≤
      Real.sqrt (avg W (fun T z => ‖(D.U c k).eval D.L ψ T z‖ ^ 2) T *
        avg W (fun T z => ‖(D.V c k).eval D.L ψ T z‖ ^ 2) T) := by
    intro c k
    have := UV_avg_le (f := fun T z => ‖(D.U c k).eval D.L ψ T z‖) (g := fun T z => ‖(D.V c k).eval D.L ψ T z‖)
      hT (hUVT c k).1 (hUVT c k).2
    have e : (fun T z => |‖(D.U c k).eval D.L ψ T z‖ * ‖(D.V c k).eval D.L ψ T z‖|) = D.UV c k ψ := by
      funext T z; unfold UV; exact abs_of_nonneg (by positivity)
    rw [e] at this
    exact this
  have hG2s : Smb W (fun T z => ∑ c, D.G2 c ψ T z) T :=
    Smb.sum _ fun c _ => by fin_cases c; exacts [h0.1, h1.1, h2.1]
  have hxs : Smb W (fun T z => κG * ∑ c, (D.H c).trace * D.xsq c ψ T z) T :=
    Smb.const_mul _ (Smb.sum _ fun c _ => Smb.const_mul _ (hxT c))
  have hUVsum : Smb W (fun T z => ∑ c, ∑ k, |D.e c k| * D.UV c k ψ T z) T :=
    Smb.sum _ fun c _ => Smb.sum _ fun k _ => Smb.const_mul _ (hUVs c k).1
  have hlow : Smb W (D.lower θ ψ) T :=
    Smb.sub (Smb.sub (Smb.sub (Smb.add hG1T hG2s) hxs) hFT) hUVsum
  have hmono := avg_mono hT hlow hsT (fun z => D.lower_le hD hid hψ hψ1 hT z)
  have hsplit : avg W (D.lower θ ψ) T = avg W (D.G1 θ ψ) T + ∑ c, avg W (D.G2 c ψ) T -
      κG * ∑ c, (D.H c).trace * avg W (D.xsq c ψ) T - avg W (D.Fval ψ) T -
      ∑ c, ∑ k, |D.e c k| * avg W (D.UV c k ψ) T := by
    have e1 : avg W (D.lower θ ψ) T = avg W (fun T z => D.G1 θ ψ T z + ∑ c, D.G2 c ψ T z -
        κG * ∑ c, (D.H c).trace * D.xsq c ψ T z - D.Fval ψ T z - ∑ c, ∑ k, |D.e c k| * D.UV c k ψ T z) T := rfl
    rw [e1, avg_sub (Smb.sub (Smb.sub (Smb.add hG1T hG2s) hxs) hFT) hUVsum,
      avg_sub (Smb.sub (Smb.add hG1T hG2s) hxs) hFT,
      avg_sub (Smb.add hG1T hG2s) hxs, avg_add hG1T hG2s, avg_const_mul,
      avg_sum _ (fun c _ => by fin_cases c; exacts [h0.1, h1.1, h2.1]),
      avg_sum _ (fun c _ => Smb.const_mul _ (hxT c)),
      avg_sum _ (fun c _ => Smb.sum _ fun k _ => Smb.const_mul _ (hUVs c k).1)]
    have r3 : ∀ c, avg W (fun T z => ∑ k, |D.e c k| * D.UV c k ψ T z) T =
        ∑ k, |D.e c k| * avg W (D.UV c k ψ) T := fun c => by
      rw [avg_sum _ (fun k _ => Smb.const_mul _ (hUVs c k).1)]
      simp only [avg_const_mul]
    simp only [avg_const_mul, r3]
  have hUVle : ∑ c, ∑ k, |D.e c k| * avg W (D.UV c k ψ) T ≤ ∑ c, ∑ k, |D.e c k| *
      Real.sqrt (avg W (fun T z => ‖(D.U c k).eval D.L ψ T z‖ ^ 2) T *
        avg W (fun T z => ‖(D.V c k).eval D.L ψ T z‖ ^ 2) T) :=
    Finset.sum_le_sum fun c _ => Finset.sum_le_sum fun k _ =>
      mul_le_mul_of_nonneg_left (hUVs c k).2 (abs_nonneg _)
  have hLT' : W.kap1 * D.bfun θ ψ - η / 2 < Lf T := hLT
  simp only [Lf] at hLT'
  rw [hsplit] at hmono
  simp only [Fin.sum_univ_three] at hmono hLT' hUVle ⊢
  have := h0.2; have := h1.2; have := h2.2
  show w.kap1 * D.bfun θ ψ - η ≤ _
  have hk : w.kap1 = W.kap1 := rfl
  rw [hk]
  linarith
end DualData
theorem avg_one_sub_inv {w : TMA.HeightWeight} {T : ℝ} (h1 : Smb w (fun _ _ => 1) T)
    (h2 : Smb w (fun _ z => 1 / (Zeta23.zeroMult z : ℝ)) T) :
    avg w (fun _ z => 1 - 1 / (Zeta23.zeroMult z : ℝ)) T =
      avg w (fun _ _ => 1) T - avg w (fun _ z => 1 / (Zeta23.zeroMult z : ℝ)) T :=
  avg_sub (f := fun _ _ => 1) (g := fun _ z => 1 / (Zeta23.zeroMult z : ℝ)) h1 h2
theorem bfun_continuous (D : DualData) (hD : D.WellFormed) :
    ContinuousWithinAt (fun q : ℝ × ℝ => D.bfun q.1 q.2) (Set.Ioc 0 (1 / 2) ×ˢ Set.Ioc 0 1) (1 / 2, 1) := by
  refine ContinuousAt.continuousWithinAt ?_
  have hθ : (0 : ℝ) < 1 / 2 := by norm_num
  have hψ : (0 : ℝ) < 1 := one_pos
  have hW : ∀ m : Fin D.nL →₀ ℕ, (monoWord D.L m).kern.Regular := fun m =>
    Word.kern_regular fun x hx => by
      obtain ⟨i, -, rfl⟩ := Multiset.mem_map.mp hx
      exact hD.letters i
  have hpair : ∀ A C : Kern, A.Regular → C.Regular →
      ContinuousAt (fun q : ℝ × ℝ => pairing (A.dilate q.2) (C.dilate q.2)) (1 / 2, 1) := fun A C hA hC =>
    ContinuousAt.comp (g := fun ψ => pairing (A.dilate ψ) (C.dilate ψ)) (f := Prod.snd)
      (pairing_dilate_continuousAt hA hC hψ) continuous_snd.continuousAt
  have hDelta : ContinuousAt (fun q : ℝ × ℝ => D.DeltaMat q.1 q.2) (1 / 2, 1) :=
    continuousAt_pi.2 fun i => continuousAt_pi.2 fun a =>
      MarkedMixed.DeltaSpec_continuousAt (D.detSpec i)
        (by
          have hv := hD.detValid i
          cases h : D.detSpec i with
          | std j => rw [h] at hv; exact hv
          | mk1 j c => rw [h] at hv; exact hv.1)
        (lpKern_regular D.L hD.letters (D.v a)) hθ hψ
  have hDM : ContinuousAt (fun q : ℝ × ℝ => D.DMat q.1) (1 / 2, 1) :=
    ContinuousAt.comp (g := fun θ => D.DMat θ) (f := Prod.fst)
      (continuousAt_pi.2 fun i => continuousAt_pi.2 fun l =>
        MarkedGram.continuousAt_Q_spec_real (D.detSpec i) (D.detSpec l) hθ.ne')
      continuous_fst.continuousAt
  have hinv : ContinuousAt (fun q : ℝ × ℝ => (D.DMat q.1)⁻¹) (1 / 2, 1) :=
    continuousAt_matrix_inv_of_isUnit hDM hD.DMat_half_unit
  have hΦ : Continuous fun p : Matrix (Fin D.K) (Fin D.N) ℝ × Matrix (Fin D.K) (Fin D.K) ℝ =>
      Matrix.trace (D.Z0 * (p.1ᵀ * p.2 * p.1)) :=
    (continuous_const.matrix_mul
      ((continuous_fst.matrix_transpose.matrix_mul continuous_snd).matrix_mul continuous_fst)).matrix_trace
  have htr : ContinuousAt (fun q : ℝ × ℝ =>
      Matrix.trace (D.Z0 * ((D.DeltaMat q.1 q.2)ᵀ * (D.DMat q.1)⁻¹ * D.DeltaMat q.1 q.2))) (1 / 2, 1) :=
    ContinuousAt.comp (f := fun q : ℝ × ℝ => (D.DeltaMat q.1 q.2, (D.DMat q.1)⁻¹)) hΦ.continuousAt
      (hDelta.prodMk hinv)
  have hsig : ContinuousAt (fun q : ℝ × ℝ => D.sigma q.2) (1 / 2, 1) :=
    tendsto_finsetSum _ fun i _ => continuousAt_const.mul (hpair _ _ (hW _) (hW _))
  have hmean : ∀ U : SPoly D.nL, ContinuousAt (fun q : ℝ × ℝ => U.meanSq D.L q.2) (1 / 2, 1) := fun U =>
    tendsto_finsetSum _ fun i _ => tendsto_finsetSum _ fun j _ =>
      continuousAt_const.mul (hpair _ _ (hW _) (hW _))
  have heps : ContinuousAt (fun q : ℝ × ℝ => D.epsR q.2) (1 / 2, 1) :=
    tendsto_finsetSum _ fun c _ => tendsto_finsetSum _ fun k _ => continuousAt_const.mul
      (Real.continuous_sqrt.continuousAt.comp ((hmean _).mul (hmean _)))
  have hinvψ : ContinuousAt (fun q : ℝ × ℝ => q.2⁻¹) (1 / 2, 1) :=
    ContinuousAt.comp (g := fun ψ : ℝ => ψ⁻¹) (f := Prod.snd) (continuousAt_inv₀ one_ne_zero)
      continuous_snd.continuousAt
  have hloc : ContinuousAt (fun q : ℝ × ℝ =>
      (q.2⁻¹ - 1) * D.gramNorm * ∑ c, (D.H c).trace * ∑ i, locMeanSq D.L (D.x c i) q.2) (1 / 2, 1) :=
    ((hinvψ.sub continuousAt_const).mul continuousAt_const).mul
      (tendsto_finsetSum _ fun c _ => continuousAt_const.mul (tendsto_finsetSum _ fun i _ =>
        hpair _ _ (lpKern_regular D.L hD.letters _) (lpKern_regular D.L hD.letters _)))
  exact ((htr.sub hsig).sub heps).sub hloc
theorem cor63_fixed (I : InputsM) (D : DualData) (hD : D.WellFormed) (hid : D.Identities)
    {θ ψ : ℝ} (hθ : 0 < θ) (hθ' : θ < 1 / 2) (hψ : 0 < ψ) (hψ1 : ψ < 1)
    (hU : IsUnit (D.DMat θ).det) :
    DistinctBound (D.bfun θ ψ) := by
  intro η hη
  set b := D.bfun θ ψ
  set ε := η / (4 * (|1 - b| + 1)) with hεdef
  have hεpos : 0 < ε := by positivity
  obtain ⟨w, hw⟩ := I.weight ε hεpos
  refine ⟨w.toHeightWeight, ?_⟩
  have hk1 := kap1_ge_one w.toHeightWeight
  have hmass := I.mass w.toHeightWeight
  have hmain := D.main_estimate I hD hid hθ hθ' hψ hψ1 hU w (show 0 < η / 4 by positivity)
  have hmt := hmass.tendsto
  filter_upwards [hmain, hmt.eventually (gt_mem_nhds (show w.toHeightWeight.kap1 * 1 <
      w.toHeightWeight.kap1 * 1 + η / 4 by linarith)), hmass.eventually_summable, eventually_gt_atTop (1 : ℝ)]
    with T h1 h2 hs1 hT
  have hs2 : Smb w.toHeightWeight (fun _ z => 1 / (Zeta23.zeroMult z : ℝ)) T := by
    refine Summable.of_nonneg_of_le (fun z => mul_nonneg (cw_nonneg _ T z) (by positivity))
      (fun z => ?_) (by simpa using hs1)
    have h1 : (1 : ℝ) ≤ Zeta23.zeroMult z := by exact_mod_cast one_le_zeroMult z
    calc TMA.cw w.h T z * (1 / (Zeta23.zeroMult z : ℝ)) ≤ TMA.cw w.h T z * 1 :=
          mul_le_mul_of_nonneg_left (by rw [div_le_one (by linarith)]; exact h1) (cw_nonneg _ T z)
      _ = TMA.cw w.h T z := mul_one _
  have hs1' : Smb w.toHeightWeight (fun _ _ => 1) T := hs1
  have hs : Smb w.toHeightWeight (fun _ z => 1 - 1 / (Zeta23.zeroMult z : ℝ)) T := Smb.sub hs1' hs2
  refine ⟨_, hs.hasSum, ?_⟩
  have hD := dsc_pos hT
  have e := avg_mul_dsc (w := w.toHeightWeight) (f := fun _ z => 1 - 1 / (Zeta23.zeroMult z : ℝ)) hT
  have e2 := avg_one_sub_inv (w := w.toHeightWeight) (T := T) hs1' hs2
  have hkb : w.kap1 * (1 - b) ≤ (1 - b) + η / 4 := by
    have ha : (w.kap1 - 1) * (1 - b) ≤ (w.kap1 - 1) * |1 - b| :=
      mul_le_mul_of_nonneg_left (le_abs_self _) (by linarith)
    have hb : (w.kap1 - 1) * |1 - b| ≤ ε * |1 - b| :=
      mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)
    have hc : ε * |1 - b| ≤ η / 4 := by
      rw [hεdef, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
      nlinarith [abs_nonneg (1 - b)]
    nlinarith
  have hfin : avg w.toHeightWeight (fun _ _ => 1) T - avg w.toHeightWeight
      (fun _ z => 1 / (Zeta23.zeroMult z : ℝ)) T ≤ 1 - b + η := by
    have : w.kap1 = w.toHeightWeight.kap1 := rfl
    simp only [mul_one] at h2
    nlinarith
  calc _ = avg w.toHeightWeight (fun _ z => 1 - 1 / (Zeta23.zeroMult z : ℝ)) T * TMA.Dsc T := e.symm
    _ ≤ _ := by rw [e2]; exact mul_le_mul_of_nonneg_right hfin hD.le
theorem cor63 (I : InputsM) (D : DualData) (hD : D.WellFormed) (hid : D.Identities) :
    DistinctBound D.bound := by
  apply DistinctBound.of_lt
  intro κ' hκ'
  have hc := bfun_continuous D hD
  have hne : (𝓝[Set.Ioo 0 (1 / 2) ×ˢ Set.Ioo 0 1] ((1 : ℝ) / 2, (1 : ℝ))).NeBot := by
    rw [← mem_closure_iff_nhdsWithin_neBot, closure_prod_eq, closure_Ioo (by norm_num),
      closure_Ioo (by norm_num)]
    exact ⟨⟨by norm_num, le_rfl⟩, ⟨by norm_num, le_rfl⟩⟩
  have hDM : ContinuousAt (fun q : ℝ × ℝ => D.DMat q.1) (1 / 2, 1) :=
    ContinuousAt.comp (g := fun θ => D.DMat θ) (f := Prod.fst)
      (continuousAt_pi.2 fun i => continuousAt_pi.2 fun l =>
        MarkedGram.continuousAt_Q_spec_real (D.detSpec i) (D.detSpec l) (by norm_num))
      continuous_fst.continuousAt
  have hdetCont : ContinuousAt (fun q : ℝ × ℝ => (D.DMat q.1).det) (1 / 2, 1) :=
    (continuous_id.matrix_det).continuousAt.comp hDM
  have hUev : ∀ᶠ q in 𝓝[Set.Ioo 0 (1 / 2) ×ˢ Set.Ioo 0 1] ((1 : ℝ) / 2, (1 : ℝ)),
      IsUnit (D.DMat q.1).det :=
    ((hdetCont.eventually_ne hD.DMat_half_unit.ne_zero).mono fun _ h =>
      isUnit_iff_ne_zero.mpr h).filter_mono nhdsWithin_le_nhds
  have h1 : ∀ᶠ q in 𝓝[Set.Ioc 0 (1 / 2) ×ˢ Set.Ioc 0 1] ((1 : ℝ) / 2, (1 : ℝ)), κ' < D.bfun q.1 q.2 :=
    hc.eventually (lt_mem_nhds hκ')
  have hev : ∀ᶠ q in 𝓝[Set.Ioo 0 (1 / 2) ×ˢ Set.Ioo 0 1] ((1 : ℝ) / 2, (1 : ℝ)),
      κ' < D.bfun q.1 q.2 ∧ IsUnit (D.DMat q.1).det ∧ q ∈ Set.Ioo 0 (1 / 2) ×ˢ Set.Ioo 0 1 :=
    (h1.filter_mono (nhdsWithin_mono _ (Set.prod_mono Set.Ioo_subset_Ioc_self
      Set.Ioo_subset_Ioc_self))).and (hUev.and self_mem_nhdsWithin)
  obtain ⟨q, hq, hqU, hq'⟩ := hev.exists
  exact (cor63_fixed I D hD hid hq'.1.1 hq'.1.2 hq'.2.1 hq'.2.2 hqU).mono hq.le
end Distinct67
end
end Src_Distinct67_Limit
section Src_Distinct67_WPE_Reduce
open MeasureTheory Filter
open scoped BigOperators Matrix
noncomputable section
namespace Distinct67
theorem pairing_one_one : pairing 1 1 = 1 := by
  unfold pairing
  rw [tsum_eq_single 0]
  · simp only [pairTerm, pairT1, pairT2, Kern.one_f, Nat.factorial_zero, Nat.cast_one, inv_one, one_mul]
    simp only [Finset.univ_eq_empty, Finset.prod_empty, if_true, mul_one, one_ne_zero, if_false,
      zero_mul, add_zero, Nat.zero_add, integral_zero, sub_zero]
    have hIci : Set.Ici (0 : Fin 0 → ℝ) = Set.univ := Set.eq_univ_of_forall fun x => fun i => i.elim0
    rw [hIci, Measure.restrict_univ, integral_const, smul_eq_mul, mul_one]
    have : (volume : Measure (Fin 0 → ℝ)) = Measure.dirac (fun i => i.elim0) := by
      rw [MeasureTheory.volume_pi]
      exact Measure.pi_of_empty _ _
    simp [this]
  · intro r hr
    have h1 : ∀ u : Fin r → ℝ, pairT1 1 1 r u = 0 := fun u => by
      simp [pairT1, Kern.one_f, hr]
    have h2 : ∀ w : Fin (r + 1) → ℝ, pairT2 1 1 r w = 0 := fun w => by
      simp [pairT2, Kern.one_f, hr]
    simp only [pairTerm, h1, h2, integral_zero, sub_zero, mul_zero]
section Len
variable {nL : ℕ} (L : Fin nL → Letter)
theorem lpLenLE_zero (a : ℝ) : lpLenLE L 0 a := fun m hm => by simp at hm
theorem lpLenLE_one {a : ℝ} (ha : 0 ≤ a) : lpLenLE L 1 a := by
  intro m hm
  classical
  rw [MvPolynomial.support_one] at hm
  have : m = 0 := by simpa using hm
  rw [this, monoLen_zero]
  exact ha
theorem lpLenLE.add' {p q : MvPolynomial (Fin nL) ℝ} {a : ℝ} (hp : lpLenLE L p a) (hq : lpLenLE L q a) :
    lpLenLE L (p + q) a := by
  classical
  intro m hm
  rcases Finset.mem_union.mp (MvPolynomial.support_add hm) with h | h
  · exact hp m h
  · exact hq m h
theorem lpLenLE.sum' {ι : Type*} (s : Finset ι) {p : ι → MvPolynomial (Fin nL) ℝ} {a : ℝ}
    (hp : ∀ i ∈ s, lpLenLE L (p i) a) : lpLenLE L (∑ i ∈ s, p i) a := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using lpLenLE_zero L a
  | insert b s hb ih =>
    rw [Finset.sum_insert hb]
    exact (hp b (Finset.mem_insert_self b s)).add' L (ih fun i hi => hp i (Finset.mem_insert_of_mem hi))
theorem lpLenLE.smul {p : MvPolynomial (Fin nL) ℝ} {a : ℝ} (c : ℝ) (hp : lpLenLE L p a) :
    lpLenLE L (c • p) a := by
  intro m hm
  exact hp m (MvPolynomial.support_smul hm)
theorem lpLenLE.pow {p : MvPolynomial (Fin nL) ℝ} {a : ℝ} (ha : 0 ≤ a) (hp : lpLenLE L p a) (k : ℕ) :
    lpLenLE L (p ^ k) (k * a) := by
  induction k with
  | zero => simpa using lpLenLE_one L le_rfl
  | succ k ih =>
    rw [pow_succ]
    have := ih.mul L hp
    refine this.mono L (le_of_eq ?_)
    push_cast; ring
theorem lpLenLE.finsuppProd {ι : Type*} [DecidableEq ι] (G : ι →₀ ℕ) {p : ι → MvPolynomial (Fin nL) ℝ}
    {a : ι → ℝ} (ha : ∀ i, 0 ≤ a i) (hp : ∀ i, lpLenLE L (p i) (a i)) :
    lpLenLE L (G.prod fun i k => p i ^ k) (G.sum fun i k => k * a i) := by
  unfold Finsupp.prod Finsupp.sum
  induction G.support using Finset.induction_on with
  | empty => simpa using lpLenLE_one L le_rfl
  | insert b s hb ih =>
    rw [Finset.prod_insert hb, Finset.sum_insert hb]
    exact ((hp b).pow L (ha b) (G b)).mul L ih
end Len
theorem sum_equivFin {α β : Type*} [AddCommMonoid β] (S : Finset α) (f : α → β) :
    ∑ i : Fin S.card, f (S.equivFin.symm i).1 = ∑ x ∈ S, f x := by
  rw [← Finset.sum_coe_sort S f]
  exact Fintype.sum_equiv S.equivFin.symm _ _ fun _ => rfl
namespace SPoly
variable {nL : ℕ} (L : Fin nL → Letter)
def ofProd (p q : MvPolynomial (Fin nL) ℝ) : SPoly nL where
  n := (p.support ×ˢ q.support).card
  c i := p.coeff ((p.support ×ˢ q.support).equivFin.symm i).1.1 *
    q.coeff ((p.support ×ˢ q.support).equivFin.symm i).1.2
  A i := ((p.support ×ˢ q.support).equivFin.symm i).1.1
  B i := ((p.support ×ˢ q.support).equivFin.symm i).1.2
theorem ofProd_eval (p q : MvPolynomial (Fin nL) ℝ) (ψ T : ℝ) (s : ℂ) :
    (ofProd p q).eval L ψ T s = lpEval L ψ T s p * star (lpEval L ψ T s q) := by
  unfold eval ofProd
  simp only
  rw [sum_equivFin (p.support ×ˢ q.support) (fun x => ((p.coeff x.1 *
    q.coeff x.2 : ℝ) : ℂ) * wordEval L ψ T s x.1 * star (wordEval L ψ T s x.2)),
    Finset.sum_product, lpEval_eq_sum, lpEval_eq_sum, star_sum, Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun m' _ => ?_
  rw [star_ofReal_mul]
  unfold wordEval
  push_cast
  ring
theorem ofProd_short {p q : MvPolynomial (Fin nL) ℝ} {a b : ℝ} (hp : lpLenLE L p a) (hq : lpLenLE L q b)
    (hab : a + b ≤ 1) : (ofProd p q).Short L := by
  intro i j
  have hi := ((p.support ×ˢ q.support).equivFin.symm i).2
  have hj := ((p.support ×ˢ q.support).equivFin.symm j).2
  rw [Finset.mem_product] at hi hj
  exact (add_le_add (hp _ hi.1) (hq _ hj.2)).trans hab
theorem ofProd_meanSq_one (hL : ∀ i, (L i).Regular) (p q : MvPolynomial (Fin nL) ℝ) :
    (ofProd p q).meanSq L 1 = pairing (lpKern L (p * q)) (lpKern L (p * q)) := by
  set K : (Fin nL →₀ ℕ) → Kern := fun m => (monoWord L m).kern with hK
  have hreg : ∀ m, (K m).Regular := fun m => Word.kern_regular (monoWord_regular L hL m)
  have hkm : ∀ m m', (monoWord L (m + m')).kern = K m * K m' := fun m m' => by
    simp only [hK, monoWord_add, Word.kern_add]
  have hl : (ofProd p q).meanSq L 1 = ∑ m ∈ p.support, ∑ n ∈ q.support, ∑ m' ∈ p.support, ∑ n' ∈ q.support,
      p.coeff m * q.coeff n * (p.coeff m' * q.coeff n') *
        pairing (K m * K n') (K m' * K n) := by
    unfold meanSq ofProd
    simp only [Kern.dilate_one, hkm]
    rw [sum_equivFin (p.support ×ˢ q.support) (fun x => ∑ j : Fin (p.support ×ˢ q.support).card,
      p.coeff x.1 * q.coeff x.2 *
        (p.coeff ((p.support ×ˢ q.support).equivFin.symm j).1.1 *
          q.coeff ((p.support ×ˢ q.support).equivFin.symm j).1.2) *
        pairing (K x.1 * K ((p.support ×ˢ q.support).equivFin.symm j).1.2)
          (K ((p.support ×ˢ q.support).equivFin.symm j).1.1 * K x.2)), Finset.sum_product]
    refine Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun n _ => ?_
    rw [sum_equivFin (p.support ×ˢ q.support) (fun y => p.coeff m * q.coeff n *
      (p.coeff y.1 * q.coeff y.2) * pairing (K m * K y.2) (K y.1 * K n)),
      Finset.sum_product]
  have hkern : lpKern L (p * q) = ∑ m ∈ p.support, ∑ n ∈ q.support,
      (p.coeff m * q.coeff n) • (K m * K n) := by
    rw [lpKern_mul, lpKern_eq_sum, lpKern_eq_sum, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun n _ => ?_
    rw [smul_mul_smul_comm]
  have hreg2 : ∀ m n (c : ℝ), (c • (K m * K n)).Regular := fun m n c => ((hreg m).mul (hreg n)).smul c
  have hsumreg : ∀ (S : Finset (Fin nL →₀ ℕ)) (S' : Finset (Fin nL →₀ ℕ)) (f : (Fin nL →₀ ℕ) → (Fin nL →₀ ℕ) → ℝ),
      (∑ m ∈ S, ∑ n ∈ S', f m n • (K m * K n)).Regular := fun S S' f =>
    Kern.Regular.sum _ _ fun m _ => Kern.Regular.sum _ _ fun n _ => hreg2 m n _
  have hr : pairing (lpKern L (p * q)) (lpKern L (p * q)) = ∑ m ∈ p.support, ∑ n ∈ q.support,
      ∑ m' ∈ p.support, ∑ n' ∈ q.support,
      p.coeff m * q.coeff n * (p.coeff m' * q.coeff n') *
        pairing (K m * K n) (K m' * K n') := by
    rw [hkern, pairing_sum_left _ _ (fun m _ => Kern.Regular.sum _ _ fun n _ => hreg2 m n _) (hsumreg _ _ _)]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [pairing_sum_left _ _ (fun n _ => hreg2 m n _) (hsumreg _ _ _)]
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [pairing_sum_right _ _ (hreg2 m n _) (fun m' _ => Kern.Regular.sum _ _ fun n' _ => hreg2 m' n' _)]
    refine Finset.sum_congr rfl fun m' _ => ?_
    rw [pairing_sum_right _ _ (hreg2 m n _) (fun n' _ => hreg2 m' n' _)]
    refine Finset.sum_congr rfl fun n' _ => ?_
    rw [pairing_smul_left, pairing_smul_right]
    ring
  rw [hl, hr]
  refine Finset.sum_congr rfl fun m _ => ?_
  conv_lhs => arg 2; ext n; rw [Finset.sum_comm]
  conv_lhs => rw [Finset.sum_comm]
  conv_lhs => arg 2; ext n'; rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun m' _ => Finset.sum_congr rfl fun b _ => by
    ring
end SPoly
theorem sum4_comm {α β γ δ : Type*} [Fintype α] [Fintype β] [Fintype γ] [Fintype δ]
    (F : α → β → γ → δ → ℝ) :
    ∑ a, ∑ b, ∑ c, ∑ d, F a b c d = ∑ c, ∑ d, ∑ a, ∑ b, F a b c d := by
  calc ∑ a, ∑ b, ∑ c, ∑ d, F a b c d = ∑ a, ∑ c, ∑ b, ∑ d, F a b c d :=
        Finset.sum_congr rfl fun a _ => Finset.sum_comm
    _ = ∑ c, ∑ a, ∑ b, ∑ d, F a b c d := Finset.sum_comm
    _ = ∑ c, ∑ a, ∑ d, ∑ b, F a b c d :=
        Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun a _ => Finset.sum_comm
    _ = ∑ c, ∑ d, ∑ a, ∑ b, F a b c d := Finset.sum_congr rfl fun c _ => Finset.sum_comm
section Blocks
variable {ν : ℕ} {nb : ℕ} {nl : Fin nb → ℕ}
def blockEmb (row : (b : Fin nb) → Fin (nl b) → Fin ν) (b : Fin nb) :
    Matrix (Fin (nl b)) (Fin ν × Fin (∑ b, nl b)) ℝ :=
  fun p P => if P = (row b p, finSigmaFinEquiv ⟨b, p⟩) then 1 else 0
def blockMat (row : (b : Fin nb) → Fin (nl b) → Fin ν) (Hb : (b : Fin nb) → Matrix (Fin (nl b)) (Fin (nl b)) ℝ) :
    Matrix (Fin ν × Fin (∑ b, nl b)) (Fin ν × Fin (∑ b, nl b)) ℝ :=
  ∑ b, (blockEmb row b)ᵀ * Hb b * blockEmb row b
theorem blockMat_posSemidef (row : (b : Fin nb) → Fin (nl b) → Fin ν)
    {Hb : (b : Fin nb) → Matrix (Fin (nl b)) (Fin (nl b)) ℝ} (hH : ∀ b, (Hb b).PosSemidef) :
    (blockMat row Hb).PosSemidef := by
  unfold blockMat
  refine Matrix.posSemidef_sum _ fun b _ => ?_
  have := (hH b).conjTranspose_mul_mul_same (blockEmb row b)
  rwa [Matrix.conjTranspose_eq_transpose_of_trivial] at this
theorem blockMat_sum (row : (b : Fin nb) → Fin (nl b) → Fin ν)
    (Hb : (b : Fin nb) → Matrix (Fin (nl b)) (Fin (nl b)) ℝ)
    (f : Fin ν × Fin (∑ b, nl b) → Fin ν × Fin (∑ b, nl b) → ℝ) :
    ∑ P, ∑ Q, blockMat row Hb P Q * f P Q =
      ∑ b, ∑ p, ∑ q, Hb b p q * f (row b p, finSigmaFinEquiv ⟨b, p⟩) (row b q, finSigmaFinEquiv ⟨b, q⟩) := by
  have hentry : ∀ b P Q, ((blockEmb row b)ᵀ * Hb b * blockEmb row b) P Q =
      ∑ p, ∑ q, blockEmb row b p P * Hb b p q * blockEmb row b q Q := by
    intro b P Q
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul]
    rw [Finset.sum_comm]
  unfold blockMat
  simp only [Matrix.sum_apply, hentry, Finset.sum_mul]
  calc ∑ P, ∑ Q, ∑ b, ∑ p, ∑ q, blockEmb row b p P * Hb b p q * blockEmb row b q Q * f P Q =
      ∑ b, ∑ P, ∑ Q, ∑ p, ∑ q, blockEmb row b p P * Hb b p q * blockEmb row b q Q * f P Q := by
        conv_lhs => arg 2; ext P; rw [Finset.sum_comm]
        rw [Finset.sum_comm]
    _ = _ := by
        refine Finset.sum_congr rfl fun b _ => ?_
        rw [sum4_comm]
        refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
        simp only [blockEmb, ite_mul, one_mul, zero_mul, mul_ite, mul_one, mul_zero]
        rw [Finset.sum_eq_single (row b p, finSigmaFinEquiv ⟨b, p⟩)]
        · rw [Finset.sum_eq_single (row b q, finSigmaFinEquiv ⟨b, q⟩)]
          · simp
          · intro Q _ hQ; simp [hQ]
          · intro h; exact absurd (Finset.mem_univ _) h
        · intro P _ hP
          refine Finset.sum_eq_zero fun Q _ => ?_
          simp [hP]
        · intro h; exact absurd (Finset.mem_univ _) h
end Blocks
end Distinct67
end
end Src_Distinct67_WPE_Reduce
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
