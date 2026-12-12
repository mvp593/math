/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import Submission.PublicKnausgard.Part47b
section Src_Distinct67_WPA_LocSmooth
open MeasureTheory Filter Complex Matrix
open scoped BigOperators Real ComplexOrder
noncomputable section
namespace Distinct67
namespace WPA
variable {ν : ℕ}
theorem loc_sq_aux {ψ T : ℝ} (hT0 : 0 < T) (hψ : 0 < ψ)
    {ι : Type} [Fintype ι] {nL : ℕ} (L : Fin nL → Letter)
    (x : ι → Loc nL) (Cs Ts : ι → ℝ) (hTs₀ : ∀ i, Ts i ≤ T)
    (hTs : ∀ i, ∀ T' ≥ Ts i, ∀ s : ℂ, s.re = 1 / 2 → ‖lpEval L ψ T' s (x i).p‖ ≤ Cs i * T' ^ (ψ / 2))
    (hevnorm : ∀ i T' (z : ℂ), ‖(x i).eval L ψ T' z‖ = ‖lpEval L ψ T' z (x i).p‖)
    (hRH : RiemannHypothesis) :
    (∀ i (z : Zeta23.zetaZeroConfig.carrier), ‖(x i).eval L ψ T z‖ ^ 2 ≤ Cs i ^ 2 * T ^ ψ) ∧
    (∀ z : Zeta23.zetaZeroConfig.carrier, 0 ≤ ∑ i, ‖(x i).eval L ψ T z‖ ^ 2) ∧
    (∀ z : Zeta23.zetaZeroConfig.carrier, (∑ i, ‖(x i).eval L ψ T z‖ ^ 2) ≤ (∑ i, Cs i ^ 2) * T ^ ψ) := by
  have hsq : ∀ i (z : Zeta23.zetaZeroConfig.carrier), ‖(x i).eval L ψ T z‖ ^ 2 ≤ Cs i ^ 2 * T ^ ψ := by
    intro i z
    have hre : (z : ℂ).re = 1 / 2 := Zeta23.RH_implies_on_line hRH z.2
    rw [hevnorm]
    have h := hTs i T (hTs₀ i) (z : ℂ) hre
    have hp : (T ^ (ψ / 2)) ^ 2 = T ^ ψ := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hT0.le]; norm_num
    calc ‖lpEval L ψ T (z : ℂ) (x i).p‖ ^ 2 ≤ (Cs i * T ^ (ψ / 2)) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) h 2
      _ = Cs i ^ 2 * T ^ ψ := by rw [mul_pow, hp]
  have hX0 : ∀ z : Zeta23.zetaZeroConfig.carrier, 0 ≤ ∑ i, ‖(x i).eval L ψ T z‖ ^ 2 := fun z => by positivity
  have hXb : ∀ z : Zeta23.zetaZeroConfig.carrier, (∑ i, ‖(x i).eval L ψ T z‖ ^ 2) ≤ (∑ i, Cs i ^ 2) * T ^ ψ := fun z => by simp only [Finset.sum_mul]; exact Finset.sum_le_sum fun i _ => hsq i z
  exact ⟨hsq, hX0, hXb⟩

theorem loc_Mo_aux {ν : ℕ} (W : Fin ν → Window) {ψ T : ℝ} (hψ : 0 < ψ) (hT1 : 1 < T) (hT0 : 0 < T)
    (hL1 : 1 ≤ Real.log T) (μ : ℕ) (hRH : RiemannHypothesis) :
    ∀ (z : Zeta23.zetaZeroConfig.carrier) j k,
      ‖(Mo W ψ T z - (μ : ℂ) • ccStar W) j k‖ ≤
        (∑ j, ∑ k, (2 * π * ψ⁻¹ * (W j).bvNorm * (W k).bvNorm * (1 + 2 * (2 * Real.log 4 + 16)) +
          μ * (W j).bvNorm * (W k).bvNorm)) * T ^ (ψ / 2) := by
  intro z j k
  have hre : (z : ℂ).re = 1 / 2 := Zeta23.RH_implies_on_line hRH z.2
  refine (norm_Mo_sub_le W hψ hT1 μ hre j k).trans ?_
  have hsqrt : Real.sqrt (T ^ ψ) = T ^ (ψ / 2) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hT0.le]; ring_nf
  rw [hsqrt]
  have hTψ2 : 1 ≤ T ^ (ψ / 2) := Real.one_le_rpow hT1.le (by positivity)
  set c := 2 * π * ψ⁻¹ * (W j).bvNorm * (W k).bvNorm
  have hc : 0 ≤ c := by have := (W j).bvNorm_nonneg; have := (W k).bvNorm_nonneg; positivity
  have hterm : c * (1 + 2 / Real.log T * ((2 * Real.log 4 + 16) * T ^ (ψ / 2))) + μ * (W j).bvNorm * (W k).bvNorm ≤
      (c * (1 + 2 * (2 * Real.log 4 + 16)) + μ * (W j).bvNorm * (W k).bvNorm) * T ^ (ψ / 2) := by
    have h2L : 2 / Real.log T ≤ 2 := by rw [div_le_iff₀ (by linarith)]; linarith
    have hμ0 : 0 ≤ (μ : ℝ) * (W j).bvNorm * (W k).bvNorm := by have := (W j).bvNorm_nonneg; have := (W k).bvNorm_nonneg; positivity
    have hA4 : 0 ≤ 2 * Real.log 4 + 16 := by positivity
    have : 2 / Real.log T * ((2 * Real.log 4 + 16) * T ^ (ψ / 2)) ≤ 2 * (2 * Real.log 4 + 16) * T ^ (ψ / 2) := by
      rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right (by nlinarith) (by positivity)
    nlinarith [mul_le_mul_of_nonneg_left this hc]
  refine hterm.trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
  have hj := Finset.single_le_sum (f := fun j => ∑ k, (2 * π * ψ⁻¹ * (W j).bvNorm * (W k).bvNorm *
    (1 + 2 * (2 * Real.log 4 + 16)) + μ * (W j).bvNorm * (W k).bvNorm)) (fun j _ =>
      Finset.sum_nonneg fun k _ => by have := (W j).bvNorm_nonneg; have := (W k).bvNorm_nonneg; positivity) (Finset.mem_univ j)
  have hk := Finset.single_le_sum (f := fun k => (2 * π * ψ⁻¹ * (W j).bvNorm * (W k).bvNorm *
    (1 + 2 * (2 * Real.log 4 + 16)) + μ * (W j).bvNorm * (W k).bvNorm)) (fun k _ => by
      have := (W j).bvNorm_nonneg; have := (W k).bvNorm_nonneg; positivity) (Finset.mem_univ k)
  exact hk.trans hj

theorem loc_summ_aux {ν : ℕ} (hRH : RiemannHypothesis) (w : TMA.HeightWeight) (W : Fin ν → Window)
    {ψ T : ℝ} (hψ : 0 < ψ) (hT0 : 0 < T) (μ : ℕ) (χ : ℕ → ℝ) (hχ : ∀ m, 0 ≤ χ m ∧ χ m ≤ 1)
    {ι : Type} [Fintype ι] {nL : ℕ} (L : Fin nL → Letter) (x : ι → Loc nL)
    (H : Matrix (Fin ν × ι) (Fin ν × ι) ℝ)
    (Hs Mc Cx : ℝ)
    (hMo : ∀ (z : Zeta23.zetaZeroConfig.carrier) j k,
      ‖(Mo W ψ T z - (μ : ℂ) • ccStar W) j k‖ ≤ Mc * T ^ (ψ / 2))
    (hMc : 0 ≤ Mc) (hCx : 0 ≤ Cx)
    (hXb : ∀ z : Zeta23.zetaZeroConfig.carrier, (∑ i, ‖(x i).eval L ψ T z‖ ^ 2) ≤ Cx * T ^ ψ)
    (hHsdef : Hs = ∑ p, ∑ q, |H p q|) :
    (∀ z : Zeta23.zetaZeroConfig.carrier, |(χ (Zeta23.zeroMult z) * locForm W ψ T μ H (fun i => (x i).eval L ψ T z) z)| ≤
      Hs * (Mc * T ^ (ψ / 2)) * (Cx * T ^ ψ)) ∧
    Summable fun z : Zeta23.zetaZeroConfig.carrier =>
      TMA.cw w.h T z * (χ (Zeta23.zeroMult z) * locForm W ψ T μ H (fun i => (x i).eval L ψ T z) z) := by
  set X : Zeta23.zetaZeroConfig.carrier → ℝ := fun z => ∑ i, ‖(x i).eval L ψ T z‖ ^ 2
  subst hHsdef
  set f : Zeta23.zetaZeroConfig.carrier → ℝ := fun z =>
    χ (Zeta23.zeroMult z) * locForm W ψ T μ H (fun i => (x i).eval L ψ T z) z
  have hfb : ∀ z, |f z| ≤ (∑ p, ∑ q, |H p q|) * (Mc * T ^ (ψ / 2)) * (Cx * T ^ ψ) := by
    intro z
    obtain ⟨hχ0, hχ1⟩ := hχ (Zeta23.zeroMult z)
    have hlf := abs_locForm_le W ψ T μ H (fun i => (x i).eval L ψ T z) z (hMo z)
    simp only [f, abs_mul, abs_of_nonneg hχ0]
    have hl0 := abs_nonneg (locForm W ψ T μ H (fun i => (x i).eval L ψ T z) z)
    calc χ (Zeta23.zeroMult z) * |locForm W ψ T μ H (fun i => (x i).eval L ψ T z) z|
        ≤ 1 * |locForm W ψ T μ H (fun i => (x i).eval L ψ T z) z| := by gcongr
      _ ≤ (∑ p, ∑ q, |H p q|) * (Mc * T ^ (ψ / 2)) * X z := by rw [one_mul]; exact hlf
      _ ≤ (∑ p, ∑ q, |H p q|) * (Mc * T ^ (ψ / 2)) * (Cx * T ^ ψ) := by exact mul_le_mul_of_nonneg_left (hXb z) (by positivity)
  have hcw0 : ∀ z : Zeta23.zetaZeroConfig.carrier, 0 ≤ TMA.cw w.h T z := fun z =>
    mul_nonneg (Nat.cast_nonneg _) (w.h_nonneg _)
  have hsumm : Summable fun z : Zeta23.zetaZeroConfig.carrier => TMA.cw w.h T z * f z := by
    refine ((TMA.summable_cw hRH w hT0).mul_right ((∑ p, ∑ q, |H p q|) * (Mc * T ^ (ψ / 2)) * (Cx * T ^ ψ))).of_norm_bounded
      fun z => ?_
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hcw0 z)]
    exact mul_le_mul_of_nonneg_left (hfb z) (hcw0 z)
  refine ⟨hfb, hsumm⟩
end WPA
end Distinct67
end
end Src_Distinct67_WPA_LocSmooth
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
