/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import Submission.PublicKnausgard.Part47c1
section Src_Distinct67_WPA_LocSmooth
open MeasureTheory Filter Complex Matrix
open scoped BigOperators Real ComplexOrder
noncomputable section
namespace Distinct67
namespace WPA
variable {ν : ℕ}
theorem loc_hi_aux {ν : ℕ} (w : TMA.HeightWeight) (W : Fin ν → Window) {ψ T K δ : ℝ}
    (hψ : 0 < ψ) (hψ1 : ψ < 1) (hT1 : 1 < T) (hT5 : 5 ≤ T) (hK : 0 ≤ K) (hδ : 0 < δ)
    (B A₀ Cw c₁ c₂ c₃ Cx : ℝ) (hB0 : 0 ≤ B) (hA₀ : 0 ≤ A₀) (hA₀1 : 1 ≤ A₀) (hCw : 0 ≤ Cw) (hδ1 : δ ≤ 1) (hCx : 0 ≤ Cx) (hc₁ : 0 ≤ c₁) (hc₂ : 0 ≤ c₂)
    (hLg : 0 ≤ Real.log T) (hT0 : 0 < T)
    (hcntT : ∀ s : Finset Zeta23.zetaZeroConfig.carrier, (∀ z ∈ s, |(z : ℂ).im| ≤ T) →
      ∑ z ∈ s, (Zeta23.zeroMult (z : ℂ) : ℝ) ≤ (2 * T + 5) * A₀ * Real.log (T + 5))
    (hcwT : ∀ s : Finset Zeta23.zetaZeroConfig.carrier, ∑ z ∈ s, TMA.cw w.h T z ≤ Cw * T * Real.log T)
    (hNc : (2 * T + 5) * Real.log (T + 5) ≤ 6 * T * Real.log T)
    (hc₃def : c₃ = B * (6 * A₀) + Cw)
    (hc₁def : c₁ = 2 * (2 * π / ψ) ^ 2 + K * (2 * π / ψ))
    (hc₂def : c₂ = K * (2 * π / ψ) ^ 2 * (2 + 2 / δ))
    {ι : Type} [Fintype ι] {nL : ℕ} (L : Fin nL → Letter) (x : ι → Loc nL)
    (hXb : ∀ z : Zeta23.zetaZeroConfig.carrier, (∑ i, ‖(x i).eval L ψ T z‖ ^ 2) ≤ Cx * T ^ ψ)
    (hcw0 : ∀ z : Zeta23.zetaZeroConfig.carrier, 0 ≤ TMA.cw w.h T z)
    (hB : ∀ x_1, |x_1| ≤ 1 → w.h x_1 ≤ B * x_1 ^ 2)
    (s₂ : Finset Zeta23.zetaZeroConfig.carrier) (hs₂ : ∀ z ∈ s₂, 2 ≤ |(z : ℂ).im|) :
    ∑ z ∈ s₂, TMA.cw w.h T z * ((∑ i, ‖(x i).eval L ψ T z‖ ^ 2) * errProf K ψ T (z : ℂ).im) ≤
      Cx * (c₁ * c₃ * T ^ (ψ - 1 / 2) * Real.log T + c₂ * c₃ * T ^ (ψ + δ) * Real.log T ^ 2) := by
  set X : Zeta23.zetaZeroConfig.carrier → ℝ := fun z => ∑ i, ‖(x i).eval L ψ T z‖ ^ 2
  set Lg := Real.log T
  set E₁ := 2 * Real.exp (ψ * Lg / 2) * (2 * π / (ψ * Lg)) ^ 2 + K * (2 * π / (ψ * Lg))
  set E₂ := K * (2 * π / (ψ * Lg)) ^ 2 * (1 + 2 / δ + Real.log (1 + ψ * Lg / (2 * π)))
  obtain ⟨hE₁₀, hE₂₀⟩ := E_bounds (K := K) (δ := δ) hψ hψ1.le hT5 hK hδ
  have hE₁' : E₁ ≤ c₁ * T ^ (1 / 2 : ℝ) := by rw [hc₁def]; exact hE₁₀
  have hE₂' : E₂ ≤ c₂ * Lg := by rw [hc₂def]; exact hE₂₀
  have hE₁ : 0 ≤ E₁ := by positivity
  have hE₂ : 0 ≤ E₂ := by
    have := Real.log_nonneg (show (1 : ℝ) ≤ 1 + ψ * Lg / (2 * π) by
      have : 0 ≤ ψ * Lg / (2 * π) := by positivity
      linarith)
    positivity
  have hsplit : ∀ z ∈ s₂, TMA.cw w.h T z * (X z * errProf K ψ T (z : ℂ).im) ≤
      Cx * T ^ ψ * (TMA.cw w.h T z * (E₁ / ((z : ℂ).im) ^ 2 + E₂ * |(z : ℂ).im| ^ (δ - 1))) := by
    intro z hz
    have hγ : 2 ≤ |(z : ℂ).im| := hs₂ z hz
    have he := errProf_split hK hψ hT1 hγ hδ hδ1
    have he0 := errProf_nonneg hK hψ hT1 hγ
    calc TMA.cw w.h T z * (X z * errProf K ψ T (z : ℂ).im)
        ≤ TMA.cw w.h T z * (Cx * T ^ ψ * (E₁ / ((z : ℂ).im) ^ 2 + E₂ * |(z : ℂ).im| ^ (δ - 1))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul (hXb z) he he0 (by positivity)) (hcw0 z)
      _ = _ := by ring
  refine (Finset.sum_le_sum hsplit).trans ?_
  rw [← Finset.mul_sum]
  have hS := sum_errProf_le w hB0 hB (by linarith) hδ hδ1 hE₁ hE₂
    hcntT (fun s => hcwT s) s₂ hs₂
  refine (mul_le_mul_of_nonneg_left hS (by positivity)).trans ?_
  have hNc' : B * ((2 * T + 5) * A₀ * Real.log (T + 5)) + Cw * T * Lg ≤ c₃ * T * Lg := by
    have hle1 : B * A₀ * ((2 * T + 5) * Real.log (T + 5)) ≤ B * A₀ * (6 * T * Lg) :=
      mul_le_mul_of_nonneg_left hNc (by positivity)
    have e : c₃ * T * Lg = B * A₀ * (6 * T * Lg) + Cw * T * Lg := by rw [hc₃def]; ring
    have e2 : B * ((2 * T + 5) * A₀ * Real.log (T + 5)) = B * A₀ * ((2 * T + 5) * Real.log (T + 5)) := by ring
    rw [e, e2]
    linarith [hle1]
  have hN0 : 0 ≤ B * ((2 * T + 5) * A₀ * Real.log (T + 5)) + Cw * T * Lg := by
    have := Real.log_nonneg (by linarith : (1 : ℝ) ≤ T + 5)
    have := Real.log_nonneg hT1.le
    positivity
  exact err_alg hT0 hCx hE₁ hE₂ hN0 hc₁ hc₂ hLg hE₁' hE₂' hNc'
end WPA
end Distinct67
end
end Src_Distinct67_WPA_LocSmooth
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
