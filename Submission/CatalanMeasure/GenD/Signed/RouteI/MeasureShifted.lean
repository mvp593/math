module

public import Submission.CatalanMeasure.GenD.Signed.RouteI.MeasureImproved
public import Submission.CatalanMeasure.GenD.Signed.RouteI.ShiftedWeights
public import Submission.CatalanMeasure.GenD.Analytic.ShiftedDecay

@[expose] public section

namespace CatalanMeasure.GenD.Signed.RouteI.MeasureShifted

open Filter CatalanMeasure.GenD CatalanMeasure.GenD.D58
  CatalanMeasure.GenD.Uniform.Bank540.Ledger TerminalC IntervalNodesData Measure270

noncomputable section

def exponent : ℚ := 26782628085 / 100000000

def rho : ℝ := 58 * costC + ShiftedWeights.psi

theorem payment : PayW' (3/5) (dc58.d0 : ℝ) rho MeasureImproved.decay
    ((exponent:ℝ)/rho) MeasureImproved.primeError (exponent:ℝ) := by
  apply Signed.Generic.payB' dc58 (3/5) rho MeasureImproved.decay MeasureImproved.primeError (exponent:ℝ)
  all_goals norm_num [rho, costC, sigmaC, ShiftedWeights.psi, MeasureImproved.decay,
    MeasureImproved.primeError, exponent, dc58_d0]

theorem catalan_irrationalityMeasure_shifted :
    ∀ᶠ b : ℕ in atTop, ∀ a : ℤ, (b:ℝ)^(-(exponent:ℝ)) <
      |(∑' j : ℕ, (-1:ℝ)^j / ((2*j+1:ℕ):ℝ)^2) - a/b| := by
  obtain ⟨lbC, gain, hg, hc⟩ := Count.ContentSharper.content
  have point := Analytic.shifted_point_of_sheets dc58.toParameters dc58.admissible 1 zero_le_one
    δc (tauI ivlLo ivlHi) Gd (_root_.CatalanMeasure.Signed.NodeSub (tauI ivlLo ivlHi))
    (fun _ _ _ a ha h => ⟨a,ha,h⟩) firstData.sheet (nearData.sheet _) largeData.sheet
    le_rfl le_rfl le_rfl ShiftedWeights.weights
  have small := Analytic.shifted_delta_small dc58.toParameters dc58.admissible (5*1)
    (by norm_num) (tauI ivlLo ivlHi) Gd tauI_injective_data tauI_mem_data tauI_ne_zero_data
    hsupport_d T296 rho point
  exact Signed.Generic.catalan_irrationalityMeasure_of_design' dc58
    { μ := exponent
      Z := Uniform.Arithmetic.canonicalNormalizer dc58.toParameters dc58.admissible _ 79 dc58_normalizer_cut
      w := 3/5
      ρ := rho
      η := MeasureImproved.decay
      κ := (exponent:ℝ)/rho
      δ := MeasureImproved.primeError
      pay := payment
      gD := gDg gain
      D_growth := hc
      tΔ := 58^2*(T296-Real.log 2/2)
      delta_small := by simpa only [dc58_n0, Nat.cast_ofNat] using small
      eta_le := MeasureImproved.decay_lt_of_gain hg
      nonvanishing := nonvanishing_d58 C3.c3_d58 }

end
end CatalanMeasure.GenD.Signed.RouteI.MeasureShifted

#print axioms CatalanMeasure.GenD.Signed.RouteI.MeasureShifted.catalan_irrationalityMeasure_shifted
