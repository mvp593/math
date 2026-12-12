/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import Submission.PublicKnausgard.Part51b
section Src_Distinct67_WPD_Principal_Main
open Filter Complex
open scoped BigOperators ArithmeticFunction Real
noncomputable section
namespace Distinct67.WPD
open LowBand BHB BHB.Red
namespace NData
variable (D : NData)
example (w : BHB.Weight) (β : Betas) (hβ : SmoothSums w β) :
    ∃ C η T₀ : ℝ, 0 < η ∧ ∀ T ≥ T₀,
      ‖D.MainV w T - ((w.kap1 * (T / (2 * π)) * D.PhiSum β T : ℝ) : ℂ)‖ ≤ C * T ^ (1 - η) :=
  D.MainV_approx_Phi w β hβ
theorem main_ident (w : BHB.Weight) (β : Betas) (R : ℕ)
    (hR : ∀ᶠ T : ℝ in atTop, ∀ n ∈ D.S T, n.primeFactors.card ≤ R) :
    ∃ C : ℝ, ∀ᶠ T : ℝ in atTop,
      ‖((w.kap1 * (T / (2 * π)) * D.PhiSum β T : ℝ) : ℂ) - D.Gdiag w T + D.Forw w T
        - ((w.kap1 * (T / (2 * π)) *
            ∑ n ∈ D.S T, D.v T n / n * ∑ k ∈ Krange D.L.θ T, D.L.b T k * ckn T k n : ℝ) : ℂ)‖
        ≤ C * T * Real.log T := by
  obtain ⟨Cn, hCn⟩ := Ident.per_n D.L D.hPb β R
  obtain ⟨CG, TG, hG⟩ := LowBand.Gam_one w
  obtain ⟨Cs, Ts, hs⟩ := D.hsum
  set κ := w.kap1 with hκ
  refine ⟨|κ| / (2 * π) * |Cn| * |Cs| + |CG| * 2 ^ R * |Cs|, ?_⟩
  filter_upwards [hR, eventually_ge_atTop (max (max TG Ts) 3)] with T hRT hT
  have hTG : T ≥ TG := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hT
  have hTs : T ≥ Ts := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hT
  have hT3 : (3 : ℝ) ≤ T := le_trans (le_max_right _ _) hT
  have hT0 : (0 : ℝ) < T := by linarith
  have hL0 : 0 ≤ Real.log T := Real.log_nonneg (by linarith)
  have hπ : 0 < 2 * π := by positivity
  set L := Real.log T
  set c₀ := Real.log (2 * π)
  have hnT : ∀ n ∈ D.S T, 1 ≤ n ∧ (n : ℝ) ≤ T := by
    intro n hn
    have h := D.hS T (by linarith) hn
    refine ⟨BHB.Red.one_le_of_mem_Krange h, (BHB.Red.le_of_mem_Krange hT0.le h).trans ?_⟩
    exact (Real.rpow_le_rpow_of_exponent_le (by linarith) D.hh₁.le).trans_eq (Real.rpow_one T)
  set E : ℕ → ℝ := fun n => Phi D.L β T n - (L - c₀) * diagCoef D.L T n + forwCoef D.L T n
    - ∑ k ∈ Krange D.L.θ T, D.L.b T k * ckn T k n with hE
  set PS := ∑ n ∈ D.S T, D.v T n / n * Phi D.L β T n
  set DS := ∑ n ∈ D.S T, D.v T n / n * diagCoef D.L T n
  set FS := ∑ n ∈ D.S T, D.v T n / n * forwCoef D.L T n
  set MS := ∑ n ∈ D.S T, D.v T n / n * ∑ k ∈ Krange D.L.θ T, D.L.b T k * ckn T k n
  have hES : ∑ n ∈ D.S T, D.v T n / n * E n = PS - (L - c₀) * DS + FS - MS := by
    simp only [PS, DS, FS, MS]
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun n _ => ?_
    simp only [hE]
    ring
  have hk0 : w.k 0 = ((κ / (2 * π) : ℝ) : ℂ) := TMA.T12.k_zero w.toHeightWeight
  have hlog : Real.log (T / (2 * π)) = L - c₀ := Real.log_div hT0.ne' hπ.ne'
  set G₀ : ℂ := ((κ * T * Real.log (T / (2 * π)) / (2 * π) : ℝ) : ℂ)
  have hid : ((κ * (T / (2 * π)) * D.PhiSum β T : ℝ) : ℂ) - D.Gdiag w T + D.Forw w T
      - ((κ * (T / (2 * π)) * MS : ℝ) : ℂ) =
      ((κ * (T / (2 * π)) * ∑ n ∈ D.S T, D.v T n / n * E n : ℝ) : ℂ) - (Gam w T 1 - G₀) * (DS : ℂ) := by
    rw [hES, show D.PhiSum β T = PS from rfl, show D.Gdiag w T = Gam w T 1 * (DS : ℂ) from rfl,
      show D.Forw w T = ((T : ℂ) * w.k 0) * (FS : ℂ) from rfl, hk0]
    simp only [G₀, hlog]
    push_cast
    ring
  rw [hid]
  have hsum0 : 0 ≤ ∑ n ∈ D.S T, |D.v T n| / n := Finset.sum_nonneg fun n _ => by positivity
  have hsumC : ∑ n ∈ D.S T, |D.v T n| / n ≤ |Cs| := (hs T hTs).trans (le_abs_self _)
  have b1 : |∑ n ∈ D.S T, D.v T n / n * E n| ≤ |Cn| * L * |Cs| := by
    calc |∑ n ∈ D.S T, D.v T n / n * E n| ≤ ∑ n ∈ D.S T, |D.v T n / n * E n| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ n ∈ D.S T, |D.v T n| / n * (|Cn| * L) := by
          refine Finset.sum_le_sum fun n hn => ?_
          obtain ⟨h1, h2⟩ := hnT n hn
          rw [abs_mul, abs_div, Nat.abs_cast]
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          exact (hCn T hT3 n h1 h2 (hRT n hn)).1.trans (mul_le_mul_of_nonneg_right (le_abs_self _) hL0)
      _ = (∑ n ∈ D.S T, |D.v T n| / n) * (|Cn| * L) := by rw [Finset.sum_mul]
      _ ≤ |Cs| * (|Cn| * L) := mul_le_mul_of_nonneg_right hsumC (by positivity)
      _ = |Cn| * L * |Cs| := by ring
  have b2 : |DS| ≤ 2 ^ R * L * |Cs| := by
    calc |DS| ≤ ∑ n ∈ D.S T, |D.v T n / n * diagCoef D.L T n| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ n ∈ D.S T, |D.v T n| / n * (2 ^ R * L) := by
          refine Finset.sum_le_sum fun n hn => ?_
          obtain ⟨h1, h2⟩ := hnT n hn
          rw [abs_mul, abs_div, Nat.abs_cast]
          exact mul_le_mul_of_nonneg_left (hCn T hT3 n h1 h2 (hRT n hn)).2 (by positivity)
      _ = (∑ n ∈ D.S T, |D.v T n| / n) * (2 ^ R * L) := by rw [Finset.sum_mul]
      _ ≤ |Cs| * (2 ^ R * L) := mul_le_mul_of_nonneg_right hsumC (by positivity)
      _ = 2 ^ R * L * |Cs| := by ring
  have hG' : ‖Gam w T 1 - G₀‖ ≤ |CG| * T :=
    (hG T hTG).trans (mul_le_mul_of_nonneg_right (le_abs_self _) hT0.le)
  calc ‖((κ * (T / (2 * π)) * ∑ n ∈ D.S T, D.v T n / n * E n : ℝ) : ℂ) - (Gam w T 1 - G₀) * (DS : ℂ)‖
      ≤ ‖((κ * (T / (2 * π)) * ∑ n ∈ D.S T, D.v T n / n * E n : ℝ) : ℂ)‖ + ‖(Gam w T 1 - G₀) * (DS : ℂ)‖ :=
        norm_sub_le _ _
    _ = |κ| * (T / (2 * π)) * |∑ n ∈ D.S T, D.v T n / n * E n| + ‖Gam w T 1 - G₀‖ * |DS| := by
        rw [Complex.norm_real, Real.norm_eq_abs, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_mul,
          abs_mul, abs_of_pos (div_pos hT0 hπ)]
    _ ≤ |κ| * (T / (2 * π)) * (|Cn| * L * |Cs|) + |CG| * T * (2 ^ R * L * |Cs|) := by
        gcongr
    _ = (|κ| / (2 * π) * |Cn| * |Cs| + |CG| * 2 ^ R * |Cs|) * T * L := by ring
end NData
end Distinct67.WPD
end
end Src_Distinct67_WPD_Principal_Main
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
