/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import Submission.CatalanStatement
import Submission.CatalanMeasure.GenD.Signed.RouteI.MeasureImproved
import Submission.Astra.Decay
import Submission.Astra.ChordComplete

namespace Astra.Rad
open Filter CatalanMeasure.GenD CatalanMeasure.GenD.D58 CatalanMeasure.GenD.Signed
  CatalanMeasure.GenD.Uniform.Bank540.Ledger
  CatalanMeasure.GenD.Signed.RouteI TerminalC IntervalNodesData Measure270
noncomputable section

def exponent : ℚ := 25883048080 / 100000000

def raisedDecay : ℝ := MeasureImproved.decay + 58^2 * (22964/100000000)

theorem payment : PayW' (3/5) (dc58.d0 : ℝ) rho raisedDecay
    ((exponent:ℝ)/rho) MeasureImproved.primeError (exponent:ℝ) := by
  apply Signed.Generic.payB' dc58 (3/5) rho raisedDecay MeasureImproved.primeError (exponent:ℝ)
  all_goals norm_num [rho, Tri.tunedCost, Tri.price, Tri.rate, raisedDecay, MeasureImproved.decay,
    MeasureImproved.primeError, exponent, dc58_d0]

theorem measure : ∀ᶠ b : ℕ in atTop, ∀ a : ℤ, (b:ℝ)^(-(exponent:ℝ)) <
      |(∑' j : ℕ, (-1:ℝ)^j / ((2*j+1:ℕ):ℝ)^2) - a/b| := by
  obtain ⟨lbC, gain, hg, hc⟩ := Count.ContentSharper.content
  have small := delta_small P dc58.admissible nodes Gd tauI_injective_data tauI_mem_data tauI_ne_zero_data
    hsupport_d (T296+22964/100000000) rho (point Column.verified)
  exact Signed.Generic.catalan_irrationalityMeasure_of_design' dc58
    { μ := exponent
      Z := Uniform.Arithmetic.canonicalNormalizer dc58.toParameters dc58.admissible _ 79 dc58_normalizer_cut
      w := 3/5
      ρ := rho
      η := raisedDecay
      κ := (exponent:ℝ)/rho
      δ := MeasureImproved.primeError
      pay := payment
      gD := gDg gain
      D_growth := hc
      tΔ := 58^2*(T296+22964/100000000-Real.log 2/2)
      delta_small := by simpa only [dc58_n0, Nat.cast_ofNat] using small
      eta_le := by unfold raisedDecay; linarith only [MeasureImproved.decay_lt_of_gain hg]
      nonvanishing := nonvanishing_d58 C3.c3_d58 }
end
end Astra.Rad
open BigOSpeedrun.Catalan

theorem Race.bound : BigOSpeedrun.Catalan.Bound ((323538101 : ℚ) / 1250000) := by
  refine ⟨by norm_num, ?_⟩
  have h : Endpoint BigOSpeedrun.Catalan.constant (25883048080 / 100000000 : ℝ) := by
    simpa [Endpoint, BigOSpeedrun.Catalan.constant,Astra.Rad.exponent] using Astra.Rad.measure
  have hr : ((323538101 : ℚ) / 1250000 : ℝ) = (25883048080 / 100000000 : ℝ) := by norm_num
  intro s hs
  filter_upwards [h, Filter.eventually_ge_atTop 1] with b hb hb1 a
  have h1 : (1 : ℝ) ≤ b := by exact_mod_cast hb1
  have hs' : (25883048080 / 100000000 : ℝ) ≤ s := by rw [← hr]; push_cast at hs; linarith
  exact lt_of_le_of_lt (Real.rpow_le_rpow_of_exponent_le h1 (by linarith)) (hb a)

#print axioms Astra.Rad.measure
#print axioms Race.bound
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
