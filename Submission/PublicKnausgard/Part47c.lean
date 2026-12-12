/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import Submission.PublicKnausgard.Part47c4
import Submission.PublicKnausgard.Part47c1
section Src_Distinct67_WPA_LocSmooth
open MeasureTheory Filter Complex Matrix
open scoped BigOperators Real ComplexOrder
noncomputable section
namespace Distinct67
namespace WPA
variable {ν : ℕ}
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

  obtain ⟨-, hX0', hXb'⟩ := loc_sq_aux hT0 hψ L x Cs Ts (fun i => le_trans (hTs₀ i) hT) hTs hevnorm hRH
  have hMo : ∀ (z : Zeta23.zetaZeroConfig.carrier) j k,
      ‖(Mo W ψ T z - (μ : ℂ) • ccStar W) j k‖ ≤ Mc * T ^ (ψ / 2) := loc_Mo_aux W hψ hT1 hT0 hL1 μ hRH
  set f : Zeta23.zetaZeroConfig.carrier → ℝ := fun z =>
    χ (Zeta23.zeroMult z) * locForm W ψ T μ H (fun i => (x i).eval L ψ T z) z
  obtain ⟨hfb', hsumm'⟩ := loc_summ_aux hRH w W hψ hT0 μ χ hχ L x H Hs Mc Cx hMo hMc hCx hXb' (by rfl)
  have hcw0 : ∀ z : Zeta23.zetaZeroConfig.carrier, 0 ≤ TMA.cw w.h T z := fun z =>
    mul_nonneg (Nat.cast_nonneg _) (w.h_nonneg _)
  refine ⟨_, hsumm'.hasSum, ?_⟩
  set G1 := trH * A * Cx * (c₁ * c₃ * T ^ (ψ - 1 / 2) * Lg + c₂ * c₃ * T ^ (ψ + δ) * Lg ^ 2)

  have hLg1tmp : 1 ≤ Real.log T := hL1
  have hA₀1 : 1 ≤ A₀ := hA₀
  have hA₀0 : 0 ≤ A₀ := by linarith
  have hTm₀T : ∀ i, Tm i ≤ T := fun i => le_trans (hTm₀ i) hT
  have hCXdef : CX = ∑ i, Cm i := rfl
  have hcGdef : cG = ∑ j, ∑ k, ‖Gmat W ψ j k‖ := rfl
  have hAdef : A = ∑ j, ∑ k, (π * (W j).bvNorm) * (π * (W k).bvNorm) := rfl
  have htrHdef : trH = H.trace := rfl
  have hG1def : G1 = trH * A * Cx * (c₁ * c₃ * T ^ (ψ - 1 / 2) * Real.log T + c₂ * c₃ * T ^ (ψ + δ) * Real.log T ^ 2) := by show G1 = trH * A * Cx * (c₁ * c₃ * T ^ (ψ - 1 / 2) * Lg + c₂ * c₃ * T ^ (ψ + δ) * Lg ^ 2); rfl
  have hc₁def : c₁ = 2 * (2 * π / ψ) ^ 2 + K * (2 * π / ψ) := rfl
  have hc₂def : c₂ = K * (2 * π / ψ) ^ 2 * (2 + 2 / δ) := rfl
  have hc₃def : c₃ = B * (6 * A₀) + Cw := rfl
  have hc₄def : c₄ = trH * cG * Kd * Ch * CX := rfl
  have hN₂def : N₂ = (2 * 2 + 5) * A₀ * Real.log (2 + 5) := rfl
  have hc₀def : c₀ = N₂ * (4 * B) * (Hs * Mc * Cx) := rfl
  have hfin : ∀ s : Finset Zeta23.zetaZeroConfig.carrier,
      -(c₀ + G1 + c₄ * T) ≤ ∑ z ∈ s, TMA.cw w.h T z * f z :=
    loc_fin_aux hRH w W hψ hψ1 hT1 hT5 hT0 hK μ χ hχ hχμ L x H hH Hs Mc Cx B A₀ N₂ c₀ c₁ c₂ c₃ c₄ G1 cG trH A Kd Ch CX Cw
      hLg1tmp htr hcG hA hδ hδ1 hCx hc₁ hc₂ hCX hB0 hA₀0 hA₀1 hCw hMc hHs hN₂ hB hcnt hN₂def hc₀def hc₁def hc₂def hc₃def hc₄def hG1def hErr hdy Cm Tm hCm hTm hTm₀T hcwT hNc hX0' hXb' hfb' hcw0 hCXdef hcGdef hAdef htrHdef hevnorm
  have hv : -(c₀ + G1 + c₄ * T) ≤ ∑' z : Zeta23.zetaZeroConfig.carrier, TMA.cw w.h T z * f z :=
    ge_of_tendsto hsumm'.hasSum (Eventually.of_forall hfin)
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
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
