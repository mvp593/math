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

def exponent : ℚ := 26978126371055721 / 100000000000000

def decay : ℝ := 54688530585630113756 / 1000000000000000000

private def logUpper (q u : ℚ) : Bool :=
  match LogEval.logQ 30 q with
  | some (v, e) => decide (v + e ≤ u)
  | none => false

private theorem log_le_of_upper {q u : ℚ} (h : logUpper q u = true) :
    Real.log (q : ℝ) ≤ (u : ℝ) := by
  unfold logUpper at h
  split at h
  · rename_i v e he
    exact (LogEval.logQ_spec he).2.le_upper.trans (Rat.cast_le.mpr (of_decide_eq_true h))
  · contradiction

theorem decay_lt_of_gain {gain : ℝ}
    (h : (22060765688049850705615 / 1000000000000000000000 : ℝ) ≤ gain) :
    decay < 58 ^ 2 * (T296 - Real.log 2 / 2) - gDg gain := by
  have hl := log_le_of_upper (q := 2) (u := 69314718055994530941724 / 10^23) (by decide +kernel)
  unfold gDg decay T296 shift296
  norm_num [K590.target] at hl ⊢
  linarith

def weightCost : ℝ := 50111269242731153518 / 1000000000000000000

def radiusCost : ℝ := 58 * costC + weightCost

private theorem weightCost_gt :
    8263 / 250 + (HCirc.circleCap : ℝ) - ((58 : ℝ) - 2 * 5) * Real.log (3 / 4) < weightCost := by
  have hl := log_le_of_upper (q := 4/3) (u := 28768207245178092743923 / 10^23) (by decide +kernel)
  rw [show Real.log (3 / 4) = -Real.log (4 / 3) by rw [← Real.log_inv]; norm_num]
  norm_num [weightCost, HCirc.circleCap] at hl ⊢
  linarith

/-- Relative error allowed in the prime number theorem window. -/
def primeTolerance : ℝ := 1 / 10 ^ 22

theorem payment : PayW' (3 / 5) (dc58.d0 : ℝ) radiusCost decay
    ((exponent : ℝ) / radiusCost) primeTolerance (exponent : ℝ) := by
  apply Signed.Generic.payB' dc58 (3 / 5) radiusCost decay primeTolerance (exponent : ℝ)
  all_goals norm_num [radiusCost, costC, sigmaC, weightCost, decay, exponent, primeTolerance, dc58_d0]

theorem catalan_irrationalityMeasure_improved :
    ∀ᶠ b : ℕ in atTop, ∀ a : ℤ,
      (b : ℝ) ^ (-(exponent : ℝ)) <
        |(∑' j : ℕ, (-1 : ℝ) ^ j / ((2 * j + 1 : ℕ) : ℝ) ^ 2) - a / b| := by
  obtain ⟨lbC, gain, hg, hc⟩ := Count.ContentSharper.content
  have hw := hweights_tauI dc58.toParameters dc58.admissible
    (by norm_num : (0 : ℝ) < 3 / 4) (by norm_num) ivlLo ivlHi ivlLo_lt ivl_disj ivl_lo_ge
    ivl_hi_le _ _ weightCost δc HCirc.hcirc_sharp HCirc.hseg_sharp
    (fun N a => hC0_d N a) (by simpa using weightCost_gt) 1 one_pos
  have hs := Data.Assembly.Generic.delta_small_nodes dc58 (tauI ivlLo ivlHi) Gd
    tauI_injective_data tauI_mem_data tauI_ne_zero_data hsupport_d
    T296 costC weightCost alpha296 (3 / 4) 1 (by norm_num) zero_le_one δc
    firstData.sheet (nearData.sheet _) largeData.sheet hw
  exact Signed.Generic.catalan_irrationalityMeasure_of_design' dc58
    { μ := exponent
      Z := Uniform.Arithmetic.canonicalNormalizer dc58.toParameters dc58.admissible _ 79
        dc58_normalizer_cut
      w := 3 / 5
      ρ := radiusCost
      η := decay
      κ := (exponent : ℝ) / radiusCost
      δ := primeTolerance
      pay := payment
      gD := gDg gain
      D_growth := hc
      tΔ := 58 ^ 2 * (T296 - Real.log 2 / 2)
      delta_small := by simpa only [dc58_n0, Nat.cast_ofNat, radiusCost] using hs
      eta_le := decay_lt_of_gain hg
      nonvanishing := nonvanishing_d58 C3.c3_d58 }

end
end CatalanMeasure.GenD.Signed.RouteI.MeasureImproved

#print axioms CatalanMeasure.GenD.Signed.RouteI.MeasureImproved.catalan_irrationalityMeasure_improved
