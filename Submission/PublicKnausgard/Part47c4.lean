/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import Submission.PublicKnausgard.Part47c3
import Submission.PublicKnausgard.Part47c2
section Src_Distinct67_WPA_LocSmooth
open MeasureTheory Filter Complex Matrix
open scoped BigOperators Real ComplexOrder
noncomputable section
namespace Distinct67
namespace WPA
variable {ν : ℕ}
theorem loc_fin_aux {ν : ℕ} (hRH : RiemannHypothesis) (w : TMA.HeightWeight) (W : Fin ν → Window)
    {ψ T K δ : ℝ} (hψ : 0 < ψ) (hψ1 : ψ < 1) (hT1 : 1 < T) (hT5 : 5 ≤ T) (hT0 : 0 < T) (hK : 0 ≤ K)
    (μ : ℕ) (χ : ℕ → ℝ) (hχ : ∀ m, 0 ≤ χ m ∧ χ m ≤ 1) (hχμ : ∀ m, m < μ → χ m = 0)
    {ι : Type} [Fintype ι] {nL : ℕ} (L : Fin nL → Letter) (x : ι → Loc nL)
    (H : Matrix (Fin ν × ι) (Fin ν × ι) ℝ) (hH : H.PosSemidef)
    (Hs Mc Cx B A₀ N₂ c₀ c₁ c₂ c₃ c₄ G1 cG trH A Kd Ch CX Cw : ℝ)
    (hLg1 : 1 ≤ Real.log T) (htrH : 0 ≤ trH) (hcG : 0 ≤ cG) (hA' : 0 ≤ A) (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hCx : 0 ≤ Cx) (hc₁ : 0 ≤ c₁) (hc₂ : 0 ≤ c₂) (hCX : 0 ≤ CX)
    (hB0 : 0 ≤ B) (hA₀ : 0 ≤ A₀) (hA₀1 : 1 ≤ A₀) (hCw : 0 ≤ Cw) (hMc : 0 ≤ Mc) (hHs : 0 ≤ Hs) (hN₂ : 0 ≤ N₂)
    (hB : ∀ x_1, |x_1| ≤ 1 → w.h x_1 ≤ B * x_1 ^ 2)
    (hcnt : ∀ (Y : ℝ), 0 ≤ Y → ∀ s : Finset Zeta23.zetaZeroConfig.carrier,
      (∀ z ∈ s, |(z : ℂ).im| ≤ Y) →
        ∑ z ∈ s, (Zeta23.zeroMult (z : ℂ) : ℝ) ≤ (2 * Y + 5) * A₀ * Real.log (Y + 5))
    (hN₂def : N₂ = (2 * 2 + 5) * A₀ * Real.log (2 + 5))
    (hc₀def : c₀ = N₂ * (4 * B) * (Hs * Mc * Cx))
    (hc₁def : c₁ = 2 * (2 * π / ψ) ^ 2 + K * (2 * π / ψ))
    (hc₂def : c₂ = K * (2 * π / ψ) ^ 2 * (2 + 2 / δ))
    (hc₃def : c₃ = B * (6 * A₀) + Cw)
    (hc₄def : c₄ = trH * cG * Kd * Ch * CX)
    (hG1def : G1 = trH * A * Cx * (c₁ * c₃ * T ^ (ψ - 1 / 2) * Real.log T + c₂ * c₃ * T ^ (ψ + δ) * Real.log T ^ 2))
    (hErr : ∀ {ν' : ℕ} (W' : Fin ν' → Window) (j k : Fin ν') {ψ' T' : ℝ}, 0 < ψ' → 1 < T' →
      ∀ ρ : Zeta23.zetaZeroConfig.carrier, 2 ≤ |(ρ : ℂ).im| →
        ‖Mfull W' ψ' T' ρ j k - (((lambdaGamma T' (ρ : ℂ).im : ℝ) : ℂ) * Gmat W' ψ' j k - Jwin W' ψ' T' j k ρ -
            star (Jwin W' ψ' T' k j ρ))‖ ≤
          (π * (W' j).bvNorm) * (π * (W' k).bvNorm) * errProf K ψ' T' (ρ : ℂ).im)
    (hdy : ∀ {T CQ : ℝ}, 3 ≤ T → 0 ≤ CQ → ∀ Q : Zeta23.zetaZeroConfig.carrier → ℝ,
      (∀ z, 0 ≤ Q z) →
      (∀ U ≥ T, ∀ s : Finset Zeta23.zetaZeroConfig.carrier, (∀ z ∈ s, U ≤ |(z : ℂ).im| ∧ |(z : ℂ).im| ≤ 2 * U) →
        ∑ z ∈ s, (Zeta23.zeroMult (z : ℂ) : ℝ) * Q z ≤ CQ * U * Real.log U) →
      ∀ s : Finset Zeta23.zetaZeroConfig.carrier, (∀ z ∈ s, 2 * π * T < |(z : ℂ).im|) →
        ∑ z ∈ s, TMA.cw w.h T z * (Q z * (Real.log (|(z : ℂ).im| / (2 * π)) / Real.log T - 1)) ≤ Kd * Ch * CQ * T)
    (Cm Tm : ι → ℝ) (hCm : ∀ i, 0 ≤ Cm i)
    (hTm : ∀ i, ∀ T' ≥ Tm i, ∀ U ≥ T', ∀ S : Finset Zeta23.zetaZeroConfig.carrier,
      (∀ z ∈ S, U ≤ |(z : ℂ).im| ∧ |(z : ℂ).im| ≤ 2 * U) →
        ∑ z ∈ S, (Zeta23.zeroMult (z : ℂ) : ℝ) * ‖lpEval L ψ T' (z : ℂ) (x i).p‖ ^ 2 ≤ Cm i * U * Real.log U)
    (hTm₀ : ∀ i, Tm i ≤ T)
    (hcwT : ∀ s : Finset Zeta23.zetaZeroConfig.carrier, ∑ z ∈ s, TMA.cw w.h T z ≤ Cw * T * Real.log T)
    (hNc : (2 * T + 5) * Real.log (T + 5) ≤ 6 * T * Real.log T)
    (hX0 : ∀ z : Zeta23.zetaZeroConfig.carrier, 0 ≤ ∑ i, ‖(x i).eval L ψ T z‖ ^ 2)
    (hXb : ∀ z : Zeta23.zetaZeroConfig.carrier, (∑ i, ‖(x i).eval L ψ T z‖ ^ 2) ≤ Cx * T ^ ψ)
    (hfb : ∀ z : Zeta23.zetaZeroConfig.carrier,
      |(χ (Zeta23.zeroMult z) * locForm W ψ T μ H (fun i => (x i).eval L ψ T z) z)| ≤
        Hs * (Mc * T ^ (ψ / 2)) * (Cx * T ^ ψ))
    (hcw0 : ∀ z : Zeta23.zetaZeroConfig.carrier, 0 ≤ TMA.cw w.h T z)
    (hCXdef : CX = ∑ i, Cm i) (hcGdef : cG = ∑ j, ∑ k, ‖Gmat W ψ j k‖) (hAdef : A = ∑ j, ∑ k, (π * (W j).bvNorm) * (π * (W k).bvNorm)) (htrHdef : trH = H.trace)
    (hevnorm : ∀ i T' (z : ℂ), ‖(x i).eval L ψ T' z‖ = ‖lpEval L ψ T' z (x i).p‖) :
    ∀ s : Finset Zeta23.zetaZeroConfig.carrier,
      -(c₀ + G1 + c₄ * T) ≤ ∑ z ∈ s, TMA.cw w.h T z *
        (χ (Zeta23.zeroMult z) * locForm W ψ T μ H (fun i => (x i).eval L ψ T z) z) := by
  set X : Zeta23.zetaZeroConfig.carrier → ℝ := fun z => ∑ i, ‖(x i).eval L ψ T z‖ ^ 2
  set Lg := Real.log T
  set f : Zeta23.zetaZeroConfig.carrier → ℝ := fun z => χ (Zeta23.zeroMult z) * locForm W ψ T μ H (fun i => (x i).eval L ψ T z) z
  have hlamγ : ∀ γ : ℝ, lambdaGamma T γ = Real.log (|γ| / (2 * π)) / Lg := fun γ => by
    rw [lambdaGamma, ← Real.log_abs, abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 * π)]
  intro s
  rw [← Finset.sum_filter_add_sum_filter_not s (fun z : Zeta23.zetaZeroConfig.carrier => |(z : ℂ).im| < 2)]
  set s₁ := s.filter (fun z : Zeta23.zetaZeroConfig.carrier => |(z : ℂ).im| < 2)
  set s₂ := s.filter (fun z : Zeta23.zetaZeroConfig.carrier => ¬ |(z : ℂ).im| < 2)
  have hfb' : ∀ z, |f z| ≤ Hs * (Mc * T ^ (ψ / 2)) * (Cx * T ^ ψ) := hfb
  have hlow : -c₀ ≤ ∑ z ∈ s₁, TMA.cw w.h T z * f z := loc_low_aux (L := L) (nL := nL) hRH w W hψ hψ1 μ χ x H Hs Mc Cx B A₀ N₂ c₀ hT0 hT1 hT5 (by linarith : ψ ≤ 1) hB0 hMc hCx hHs hA₀ hN₂ hcnt hN₂def hc₀def hcw0 hB hfb' s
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
    simp only [X]; rw [htrHdef, hcGdef, hAdef]; ring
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
        rw [hCXdef, Finset.sum_mul, Finset.sum_mul]
        refine Finset.sum_le_sum fun i _ => ?_
        have := hTm i T (hTm₀ i) U hU S hS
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
      have hXb' : ∀ z : Zeta23.zetaZeroConfig.carrier, (∑ i, ‖(x i).eval L ψ T z‖ ^ 2) ≤ Cx * T ^ ψ := hXb
      have hcntT : ∀ s : Finset Zeta23.zetaZeroConfig.carrier, (∀ z ∈ s, |(z : ℂ).im| ≤ T) →
          ∑ z ∈ s, (Zeta23.zeroMult (z : ℂ) : ℝ) ≤ (2 * T + 5) * A₀ * Real.log (T + 5) := fun s hs => hcnt T hT0.le s hs
      exact loc_hi_aux (L := L) (nL := nL) w W hψ hψ1 hT1 hT5 hK hδ B A₀ Cw c₁ c₂ c₃ Cx hB0 hA₀ hA₀1 hCw hδ1 hCx hc₁ hc₂ (by linarith [Real.log_nonneg hT1.le]) hT0 hcntT hcwT hNc hc₃def hc₁def hc₂def x hXb' hcw0 hB s₂ (fun z hz => not_lt.mp (Finset.mem_filter.mp hz).2)
    have a1 := mul_le_mul_of_nonneg_left hii (by positivity : 0 ≤ trH * cG)
    have a2 := mul_le_mul_of_nonneg_left hi (by positivity : 0 ≤ trH * A)
    have e : trH * A * (Cx * (c₁ * c₃ * T ^ (ψ - 1 / 2) * Lg + c₂ * c₃ * T ^ (ψ + δ) * Lg ^ 2)) = G1 := by
      show trH * A * (Cx * (c₁ * c₃ * T ^ (ψ - 1 / 2) * Real.log T + c₂ * c₃ * T ^ (ψ + δ) * Real.log T ^ 2)) = G1; rw [hG1def]; ring
    rw [e] at a2
    exact add_le_add a1 a2
  have := add_le_add hlow hhigh
  have e : c₄ * T = trH * cG * (Kd * Ch * CX * T) := by rw [hc₄def]; ring
  rw [e]
  linarith
end WPA
end Distinct67
end
end Src_Distinct67_WPA_LocSmooth
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
