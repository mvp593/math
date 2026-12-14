/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import Submission.Marked.TP
import Submission.Marked.Lead
set_option maxHeartbeats 4000000
section Src_MarkedSecond

open MeasureTheory Filter
open scoped BigOperators Real
noncomputable section
namespace Distinct67.MarkedGram
def markedTapDetector (g : MarkedTap) (θ T : ℝ) (s : ℂ) : ℂ :=
  deriv riemannZeta s * MK.BHB.Bmol g θ T s / (Real.log T : ℂ)
theorem Bmol_avgMarkedTap (g₁ g₂ : MarkedTap) (θ T : ℝ) (s : ℂ) :
    MK.BHB.Bmol (avgMarkedTap g₁ g₂) θ T s
      = (MK.BHB.Bmol g₁ θ T s + MK.BHB.Bmol g₂ θ T s) / 2 := by
  unfold MK.BHB.Bmol MK.BHB.bcoef
  rw [← Finset.sum_add_distrib, Finset.sum_div]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [bMarked_avgMarkedTap]
  push_cast
  ring
theorem markedTapDetector_avg (g₁ g₂ : MarkedTap) (θ T : ℝ) (s : ℂ) :
    markedTapDetector (avgMarkedTap g₁ g₂) θ T s
      = (markedTapDetector g₁ θ T s + markedTapDetector g₂ θ T s) / 2 := by
  unfold markedTapDetector
  rw [Bmol_avgMarkedTap]
  ring
theorem marked_second_moment (g : MarkedTap) (hRH : RiemannHypothesis) (w : BHB.Weight)
    {θ : ℝ} (hθ : 0 < θ) (hθ' : θ < 1 / 2) :
    Distinct67.MomentLimit w.toHeightWeight
      (fun T z => (markedTapDetector g θ T z * star (markedTapDetector g θ T z)).re)
      (c2Marked g θ) := by
  intro ε hε
  set δ := ε / (8 * π) with hδdef
  have hδ : 0 < δ := by positivity
  filter_upwards [eventually_ge_atTop (2 : ℝ),
    eventually_atTop.mpr (MK.BHB.S2_reduction g hRH w hθ hθ' δ hδ),
    eventually_atTop.mpr (MK.BHB.PrimeLin_sub_MainP g w hθ hθ' δ hδ),
    eventually_atTop.mpr (MK.BHB.M2inf_asymp g hRH w hθ hθ' δ hδ),
    eventually_atTop.mpr (MK.BHB.MainP_asymp g hRH w hθ hθ' δ hδ)]
    with T hT h₁ h₂ h₃ h₄
  have hL : 0 < Real.log T := Real.log_pos (by linarith)
  have hL2 : 0 < Real.log T ^ 2 := by positivity
  have hπ := Real.pi_pos
  have hsum := (MK.BHB.Red.summable_S2 g hRH w hθ hT).hasSum.div_const (Real.log T ^ 2)
  refine ⟨MK.BHB.S2 g w.h θ T / Real.log T ^ 2, hsum.congr_fun ?_, ?_⟩
  · intro z
    unfold markedTapDetector
    set a : ℂ := deriv riemannZeta (z : ℂ) * MK.BHB.Bmol g θ T (z : ℂ)
    have hstar : star (a / (Real.log T : ℂ)) = (starRingEnd ℂ) (a / (Real.log T : ℂ)) := rfl
    rw [hstar, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq, norm_div,
      Complex.norm_real, Real.norm_eq_abs, abs_of_pos hL, div_pow]
    unfold TMA.cw
    ring
  · have hc : MK.BHB.cM g θ + MK.BHB.cP g θ = c2Marked g θ := MK.BHB.cM_add_cP g hθ.ne'
    have hr : ∀ z y : ℂ, |z.re - y.re| ≤ ‖z - y‖ := fun z y => by
      rw [← Complex.sub_re]
      exact Complex.abs_re_le_norm _
    have b2 := (hr _ _).trans h₂
    have key : |MK.BHB.S2 g w.h θ T
        - c2Marked g θ * w.kap1 * T * Real.log T ^ 3 / (2 * π)|
        ≤ 4 * δ * T * Real.log T ^ 3 := by
      rw [← hc]
      have e : MK.BHB.S2 g w.h θ T
          - (MK.BHB.cM g θ + MK.BHB.cP g θ) * w.kap1 * T * Real.log T ^ 3 / (2 * π)
          = (MK.BHB.S2 g w.h θ T - (MK.BHB.M2inf g w.h θ T + (MK.BHB.PrimeLin g w.h θ T).re))
            + ((MK.BHB.PrimeLin g w.h θ T).re - (MK.BHB.MainP g w.h θ T).re)
            + (MK.BHB.M2inf g w.h θ T
              - MK.BHB.cM g θ * w.kap1 * T * Real.log T ^ 3 / (2 * π))
            + ((MK.BHB.MainP g w.h θ T).re
              - MK.BHB.cP g θ * w.kap1 * T * Real.log T ^ 3 / (2 * π)) := by ring
      rw [e]
      refine (abs_add_le _ _).trans ?_
      refine (add_le_add (abs_add_le _ _) le_rfl).trans ?_
      refine (add_le_add (add_le_add (abs_add_le _ _) le_rfl) le_rfl).trans ?_
      linarith
    have e : MK.BHB.S2 g w.h θ T / Real.log T ^ 2 - w.kap1 * c2Marked g θ * TMA.Dsc T
        = (MK.BHB.S2 g w.h θ T
          - c2Marked g θ * w.kap1 * T * Real.log T ^ 3 / (2 * π)) / Real.log T ^ 2 := by
      unfold TMA.Dsc
      field_simp
    rw [e, abs_div, abs_of_pos hL2, div_le_iff₀ hL2]
    refine key.trans (le_of_eq ?_)
    rw [hδdef]
    unfold TMA.Dsc
    field_simp
    ring
end Distinct67.MarkedGram
end
end Src_MarkedSecond
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
