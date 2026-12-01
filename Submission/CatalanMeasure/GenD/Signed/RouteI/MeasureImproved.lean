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

def exponent : ℚ := 5395632751 / 20000000

def decay : ℝ := 54688530101 / 1000000000

theorem decay_lt_of_gain {gain : ℝ} (h : (22060765688 / 1000000000 : ℝ) ≤ gain) :
    decay < 58 ^ 2 * (T296 - Real.log 2 / 2) - gDg gain := by
  obtain ⟨hl, hh⟩ := D58.log2_bounds
  unfold gDg decay T296 shift296
  norm_num [K590.target, D58.lo, D58.hi] at hl hh h ⊢
  linarith

theorem payment : PayW' (3 / 5) (dc58.d0 : ℝ) rhoC decay
    ((exponent : ℝ) / rhoC) delta296 (exponent : ℝ) := by
  apply Signed.Generic.payB' dc58 (3 / 5) rhoC decay delta296 (exponent : ℝ)
  all_goals norm_num [rhoC_eq, decay, exponent, delta296, dc58_d0]

theorem catalan_irrationalityMeasure_improved :
    ∀ᶠ b : ℕ in atTop, ∀ a : ℤ,
      (b : ℝ) ^ (-(exponent : ℝ)) <
        |(∑' j : ℕ, (-1 : ℝ) ^ j / ((2 * j + 1 : ℕ) : ℝ) ^ 2) - a / b| := by
  obtain ⟨lbC, gain, hg, hc⟩ := Count.ContentSharper.content
  exact catalan_irrationalityMeasure_of_nodes_C (tauI ivlLo ivlHi) Gd tauI_injective_data tauI_mem_data
    tauI_ne_zero_data hsupport_d _ exponent decay _ alpha296 (3 / 4) 1 δc (by norm_num) zero_le_one payment
    hc (decay_lt_of_gain hg) firstData.sheet (nearData.sheet _) largeData.sheet
    (hweights_d HCirc.hcirc_d HCirc.hseg_d)

end
end CatalanMeasure.GenD.Signed.RouteI.MeasureImproved

#print axioms CatalanMeasure.GenD.Signed.RouteI.MeasureImproved.catalan_irrationalityMeasure_improved
