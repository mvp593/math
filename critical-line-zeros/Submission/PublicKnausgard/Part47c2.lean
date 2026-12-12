/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import Submission.PublicKnausgard.Part47c1
section Src_Distinct67_WPA_LocSmooth
open MeasureTheory Filter Complex Matrix
open scoped BigOperators Real ComplexOrder
noncomputable section
namespace Distinct67
namespace WPA
variable {ν : ℕ}
theorem loc_low_aux {ν : ℕ} (hRH : RiemannHypothesis) (w : TMA.HeightWeight) (W : Fin ν → Window)
    {ψ T : ℝ} (hψ : 0 < ψ) (hψ1 : ψ < 1) (μ : ℕ) (χ : ℕ → ℝ) {ι : Type} [Fintype ι]
    {nL : ℕ} (L : Fin nL → Letter) (x : ι → Loc nL) (H : Matrix (Fin ν × ι) (Fin ν × ι) ℝ)
    (Hs Mc Cx B A₀ N₂ c₀ : ℝ) (hT0 : 0 < T) (hT1 : 1 < T) (hT5 : 5 ≤ T) (hψ1' : ψ ≤ 1)
    (hB0 : 0 ≤ B) (hMc : 0 ≤ Mc) (hCx : 0 ≤ Cx) (hHs : 0 ≤ Hs) (hA₀ : 0 ≤ A₀) (hN₂ : 0 ≤ N₂)
    (hcnt : ∀ (Y : ℝ), 0 ≤ Y → ∀ s : Finset Zeta23.zetaZeroConfig.carrier,
      (∀ z ∈ s, |(z : ℂ).im| ≤ Y) →
        ∑ z ∈ s, (Zeta23.zeroMult (z : ℂ) : ℝ) ≤ (2 * Y + 5) * A₀ * Real.log (Y + 5))
    (hN₂def : N₂ = (2 * 2 + 5) * A₀ * Real.log (2 + 5))
    (hc₀def : c₀ = N₂ * (4 * B) * (Hs * Mc * Cx))
    (hcw0 : ∀ z : Zeta23.zetaZeroConfig.carrier, 0 ≤ TMA.cw w.h T z)
    (hB : ∀ x_1, |x_1| ≤ 1 → w.h x_1 ≤ B * x_1 ^ 2)
    (hfb : ∀ z : Zeta23.zetaZeroConfig.carrier,
      |(χ (Zeta23.zeroMult z) * locForm W ψ T μ H (fun i => (x i).eval L ψ T z) z)| ≤
        Hs * (Mc * T ^ (ψ / 2)) * (Cx * T ^ ψ))
    (s : Finset Zeta23.zetaZeroConfig.carrier) :
    -c₀ ≤ ∑ z ∈ s.filter (fun z : Zeta23.zetaZeroConfig.carrier => |(z : ℂ).im| < 2),
      TMA.cw w.h T z * (χ (Zeta23.zeroMult z) * locForm W ψ T μ H (fun i => (x i).eval L ψ T z) z) := by
  set s₁ := s.filter (fun z : Zeta23.zetaZeroConfig.carrier => |(z : ℂ).im| < 2)
  set f : Zeta23.zetaZeroConfig.carrier → ℝ := fun z => χ (Zeta23.zeroMult z) * locForm W ψ T μ H (fun i => (x i).eval L ψ T z) z
  have hfb' : ∀ z, |f z| ≤ Hs * (Mc * T ^ (ψ / 2)) * (Cx * T ^ ψ) := hfb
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
      have h2 := hfb' z
      have hB0' : 0 ≤ Bcr := by positivity
      calc -(Bcr * (4 * B / T ^ 2) * (Zeta23.zeroMult (z : ℂ) : ℝ)) ≤ -(TMA.cw w.h T z * Bcr) := by
            nlinarith [hcw0 z]
        _ ≤ TMA.cw w.h T z * f z := by nlinarith [hcw0 z]
    have hcnt2 : ∑ z ∈ s₁, (Zeta23.zeroMult (z : ℂ) : ℝ) ≤ N₂ := by rw [hN₂def]; exact hcnt 2 (by norm_num) s₁ fun z hz => (Finset.mem_filter.mp hz).2.le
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
          have hdiv : T ^ (ψ / 2) * T ^ ψ / T ^ 2 ≤ 1 := by rw [div_le_one (by positivity)]; exact hTψ
          have hnn : 0 ≤ N₂ * (4 * B) * (Hs * Mc * Cx) := by
            rw [hN₂def]
            have hl : 0 ≤ Real.log (2 + 5 : ℝ) := Real.log_nonneg (by norm_num)
            positivity
          exact mul_le_mul_of_nonneg_left hdiv hnn
      _ = c₀ := by rw [hc₀def]; ring
  exact hlow
end WPA
end Distinct67
end
end Src_Distinct67_WPA_LocSmooth
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
