/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
module

public import Submission.CatalanMeasure.GenD.Signed.RouteI.Measure270
public import Submission.CatalanMeasure.GenD.Signed.Count.ContentSharper

@[expose] public section

namespace CatalanMeasure.GenD.Signed.RouteI.MeasureImproved

open Filter CatalanMeasure.GenD CatalanMeasure.GenD.D58
  CatalanMeasure.GenD.Uniform.Bank540.Ledger
  CatalanMeasure.GenD.Signed.RouteI.TerminalC
  CatalanMeasure.GenD.Signed.RouteI.IntervalNodesData
  CatalanMeasure.GenD.Signed.RouteI.Measure270

noncomputable section

def exponent : ℚ := 26978133427 / 100000000

def decay : ℝ := 54688530585469 / 1000000000000

/-- Sharper upper bound on `log 2` (Mathlib's `log_two_lt_d9` mechanism at `N = 50`):
`|∑_{i<50} (1/2)^{i+1}/(i+1) − log 2| ≤ 2⁻⁵⁰`, and the sum plus tail is below `69314718056/10¹¹`. -/
theorem log_two_le_d11 : Real.log 2 ≤ 69314718056 / 10 ^ 11 := by
  have t : |(2⁻¹ : ℝ)| = 2⁻¹ := by rw [abs_of_pos]; norm_num
  have z := Real.abs_log_sub_add_sum_range_le (show |(2⁻¹ : ℝ)| < 1 by rw [t]; norm_num) 50
  rw [t] at z
  norm_num1 at z
  rw [one_div (2 : ℝ), Real.log_inv, ← sub_eq_add_neg, _root_.abs_sub_comm] at z
  have h2 := (abs_sub_le_iff.1 z).1
  norm_num at h2 ⊢
  linarith

theorem decay_lt_of_gain {gain : ℝ} (h : (22060765688 / 1000000000 : ℝ) ≤ gain) :
    decay < 58 ^ 2 * (T296 - Real.log 2 / 2) - gDg gain := by
  obtain ⟨hl, _⟩ := D58.log2_bounds
  have hh := log_two_le_d11
  unfold gDg decay T296 shift296
  norm_num [K590.target, D58.lo] at hl hh h ⊢
  linarith

/-- Relative error allowed in the eventual prime number theorem estimates. -/
def primeError : ℝ := 1 / 10 ^ 13

theorem payment : PayW' (3 / 5) (dc58.d0 : ℝ) rhoC decay
    ((exponent : ℝ) / rhoC) primeError (exponent : ℝ) := by
  apply Signed.Generic.payB' dc58 (3 / 5) rhoC decay primeError (exponent : ℝ)
  all_goals norm_num [rhoC_eq, decay, exponent, primeError, dc58_d0]

theorem catalan_irrationalityMeasure_improved :
    ∀ᶠ b : ℕ in atTop, ∀ a : ℤ,
      (b : ℝ) ^ (-(exponent : ℝ)) <
        |(∑' j : ℕ, (-1 : ℝ) ^ j / ((2 * j + 1 : ℕ) : ℝ) ^ 2) - a / b| := by
  obtain ⟨lbC, gain, hg, hc⟩ := Count.ContentSharper.content
  have small := Signed.Data.Assembly.Generic.delta_small_nodes dc58 (tauI ivlLo ivlHi) Gd
    tauI_injective_data tauI_mem_data tauI_ne_zero_data hsupport_d T296 costC psi296
    alpha296 (3 / 4) 1 (by norm_num) zero_le_one δc firstData.sheet (nearData.sheet _)
    largeData.sheet (hweights_d HCirc.hcirc_d HCirc.hseg_d)
  exact Signed.Generic.catalan_irrationalityMeasure_of_design' dc58
    { μ := exponent
      Z := Uniform.Arithmetic.canonicalNormalizer dc58.toParameters dc58.admissible _ 79 dc58_normalizer_cut
      w := 3 / 5
      ρ := rhoC
      η := decay
      κ := (exponent : ℝ) / rhoC
      δ := primeError
      pay := payment
      gD := gDg gain
      D_growth := hc
      tΔ := 58 ^ 2 * (T296 - Real.log 2 / 2)
      delta_small := by simpa only [dc58_n0, Nat.cast_ofNat, rhoC] using small
      eta_le := decay_lt_of_gain hg
      nonvanishing := nonvanishing_d58 C3.c3_d58 }

end
end CatalanMeasure.GenD.Signed.RouteI.MeasureImproved

#print axioms CatalanMeasure.GenD.Signed.RouteI.MeasureImproved.catalan_irrationalityMeasure_improved
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
