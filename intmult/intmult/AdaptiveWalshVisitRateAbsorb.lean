/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveWalshVisitRootClamped
import AdaptiveSharperLedger

namespace AdaptiveTape.SharedExecution.VisitSplice.Root

open Asymptotics Filter

/-- The Walsh-visit excess `x ^ (4 / 5 : ℝ) * Real.log (2 + x) ^ (1 / 2 : ℝ)`
is eventually absorbed by the sharp target penalty
`x ^ (5 / 6 : ℝ) * Real.log (2 + x) ^ (1 / 3 : ℝ)`.

Factor the excess as `x ^ (4 / 5) = x ^ (5 / 6) * x ^ (-1 / 30)` and reduce
the comparison, after dividing by the positive penalty, to
`Real.log (2 + x) ^ (1 / 6 : ℝ) / x ^ (1 / 30 : ℝ) → 0`.  That limit is the
composition of `isLittleO_log_rpow_rpow_atTop (1 / 6 : ℝ) (by norm_num)`
(with `s = 1 / 30`) along `fun x => 2 + x`, which tends to `+∞`; the
little-o bound at `ε = 1` then gives the eventual inequality. -/
theorem walshVisitExcess_eventually_le_adaptiveSharpTargetPenalty :
    ∀ᶠ x : ℝ in atTop,
      x ^ (4 / 5 : ℝ) * Real.log (2 + x) ^ (1 / 2 : ℝ) ≤
        AdaptiveTape.adaptiveSharpTargetPenalty x := by
  have htendsto : Tendsto (fun x : ℝ => 2 + x) atTop atTop :=
    tendsto_atTop_add_const_left atTop 2 tendsto_id
  have hlog : (fun y : ℝ => Real.log y ^ (1 / 6 : ℝ)) =o[atTop]
      (fun y : ℝ => y ^ (1 / 30 : ℝ)) :=
    isLittleO_log_rpow_rpow_atTop (1 / 6 : ℝ) (by norm_num : 0 < (1 / 30 : ℝ))
  have hcomp := hlog.comp_tendsto htendsto
  have hc : (0 : ℝ) < (2 ^ (1 / 30 : ℝ))⁻¹ := by positivity
  have hsmall := (isLittleO_iff.mp hcomp) hc
  filter_upwards [hsmall, eventually_ge_atTop (2 : ℝ)] with x hx hx1
  have hx0 : 0 ≤ x := by linarith
  have h2x : 0 < 2 + x := by linarith
  have hlognn : 0 ≤ Real.log (2 + x) := Real.log_nonneg (by linarith)
  have hpen : 0 ≤ AdaptiveTape.adaptiveSharpTargetPenalty x := by
    unfold AdaptiveTape.adaptiveSharpTargetPenalty
    exact mul_nonneg (Real.rpow_nonneg hx0 _) (Real.rpow_nonneg hlognn _)
  have hbound : Real.log (2 + x) ^ (1 / 6 : ℝ) ≤
      (2 ^ (1 / 30 : ℝ))⁻¹ * (2 + x) ^ (1 / 30 : ℝ) := by
    have h := hx
    have hrw : (2 ^ (1 / 30 : ℝ))⁻¹ * |(2 + x) ^ (1 / 30 : ℝ)| =
        (2 ^ (1 / 30 : ℝ))⁻¹ * (2 + x) ^ (1 / 30 : ℝ) := by
      rw [abs_of_nonneg (Real.rpow_nonneg h2x.le _)]
    simpa only [Function.comp_apply, Real.norm_eq_abs,
      abs_of_nonneg (Real.rpow_nonneg hlognn _), hrw] using h
  have hpenpos : 0 < AdaptiveTape.adaptiveSharpTargetPenalty x := by
    unfold AdaptiveTape.adaptiveSharpTargetPenalty
    have hlogpos : 0 < Real.log (2 + x) ^ (1 / 3 : ℝ) :=
      Real.rpow_pos_of_pos (Real.log_pos (by linarith : (1 : ℝ) < 2 + x)) _
    exact mul_pos (Real.rpow_pos_of_pos (by linarith : (0 : ℝ) < x) _) hlogpos
  have hsplit : x ^ (4 / 5 : ℝ) * Real.log (2 + x) ^ (1 / 2 : ℝ) =
      (x ^ (5 / 6 : ℝ) * Real.log (2 + x) ^ (1 / 3 : ℝ)) *
        (Real.log (2 + x) ^ (1 / 6 : ℝ) / x ^ (1 / 30 : ℝ)) := by
    have hxpos : 0 < x := by linarith
    have hpow : x ^ (4 / 5 : ℝ) =
        x ^ (5 / 6 : ℝ) / x ^ (1 / 30 : ℝ) := by
      rw [← Real.rpow_sub hxpos, show (5 / 6 : ℝ) - 1 / 30 = 4 / 5 by norm_num]
    rw [hpow]
    have hlogsplit : Real.log (2 + x) ^ (1 / 2 : ℝ) =
        Real.log (2 + x) ^ (1 / 3 : ℝ) * Real.log (2 + x) ^ (1 / 6 : ℝ) := by
      have hlogpos : 0 < Real.log (2 + x) := Real.log_pos (by linarith)
      rw [← Real.rpow_add hlogpos, show (1 / 3 : ℝ) + 1 / 6 = 1 / 2 by norm_num]
    rw [hlogsplit]
    field_simp
  have hratio : Real.log (2 + x) ^ (1 / 6 : ℝ) / x ^ (1 / 30 : ℝ) ≤ 1 := by
    have hxpos : 0 < x := by linarith
    have hle : (2 + x) ^ (1 / 30 : ℝ) ≤ 2 ^ (1 / 30 : ℝ) * x ^ (1 / 30 : ℝ) := by
      calc (2 + x) ^ (1 / 30 : ℝ) ≤ (2 * x) ^ (1 / 30 : ℝ) := by
            apply Real.rpow_le_rpow h2x.le _ (by norm_num)
            linarith
        _ = 2 ^ (1 / 30 : ℝ) * x ^ (1 / 30 : ℝ) :=
            Real.mul_rpow (by norm_num) hx0
    have hxpowpos : 0 < x ^ (1 / 30 : ℝ) := Real.rpow_pos_of_pos hxpos _
    have hcancel : (2 ^ (1 / 30 : ℝ))⁻¹ * (2 ^ (1 / 30 : ℝ) * x ^ (1 / 30 : ℝ)) =
        x ^ (1 / 30 : ℝ) := by
      field_simp
    have hle2 : Real.log (2 + x) ^ (1 / 6 : ℝ) ≤ x ^ (1 / 30 : ℝ) :=
      hbound.trans (by
        calc (2 ^ (1 / 30 : ℝ))⁻¹ * (2 + x) ^ (1 / 30 : ℝ) ≤
              (2 ^ (1 / 30 : ℝ))⁻¹ * (2 ^ (1 / 30 : ℝ) * x ^ (1 / 30 : ℝ)) :=
                mul_le_mul_of_nonneg_left hle hc.le
          _ = x ^ (1 / 30 : ℝ) := hcancel)
    exact (div_le_one hxpowpos).mpr hle2
  rw [hsplit]
  have hfactor : (x ^ (5 / 6 : ℝ) * Real.log (2 + x) ^ (1 / 3 : ℝ)) *
        (Real.log (2 + x) ^ (1 / 6 : ℝ) / x ^ (1 / 30 : ℝ)) ≤
      AdaptiveTape.adaptiveSharpTargetPenalty x := by
    unfold AdaptiveTape.adaptiveSharpTargetPenalty
    exact mul_le_of_le_one_right
      (mul_nonneg (Real.rpow_nonneg hx0 _) (Real.rpow_nonneg hlognn _)) hratio
  exact hfactor

#print axioms walshVisitExcess_eventually_le_adaptiveSharpTargetPenalty

end AdaptiveTape.SharedExecution.VisitSplice.Root
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
