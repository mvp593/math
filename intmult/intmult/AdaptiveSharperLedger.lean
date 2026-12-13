/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import SharpRate
import AdaptiveWidth
import AdaptiveSpace
import RecursionCost

/-! # The normalized adaptive interchange ledger

The raw Section 3 invoice is measured in parent-field bits. Section 6
serializes these words for a child field, so the child-volume invoice has an
additional word-length factor. This file keeps that factor explicit and
proves the square-root cancellation used when normalizing by
`V * sqrt (2 + width)`. The analytic recurrence itself remains the one in
`SharpRate`; this is the conversion from the volume ledger to its normalized
child hypothesis.
-/

namespace AdaptiveTape

open scoped BigOperators
open OAI.Computability.NearSquareRoot
open Asymptotics Filter

/-- The normalized one-frame log-excess profile in the adaptive recurrence. -/
noncomputable def adaptiveSharpOneFrameProfile (y : ℝ) : ℝ :=
  y ^ (1 / 3 : ℝ) * Real.log y ^ (1 / 3 : ℝ)

/-- A bound proved at a common lower logarithmic width also holds at every
parent width above it. -/
theorem adaptiveSharpOneFrameProfile_mono {y z : ℝ} (hy : 1 ≤ y) (hyz : y ≤ z) :
    adaptiveSharpOneFrameProfile y ≤ adaptiveSharpOneFrameProfile z := by
  have hy₀ : 0 ≤ y := zero_le_one.trans hy
  unfold adaptiveSharpOneFrameProfile
  exact mul_le_mul
    (Real.rpow_le_rpow hy₀ hyz (by norm_num))
    (Real.rpow_le_rpow (Real.log_nonneg hy) (Real.log_le_log (by linarith) hyz) (by norm_num))
    (Real.rpow_nonneg (Real.log_nonneg hy) _) (Real.rpow_nonneg (hy₀.trans hyz) _)

/-- The requested Section 6 envelope uses `log (2+x)`; it dominates the
slightly sharper potential whose exact drop is proved in SharpRate. -/
noncomputable def adaptiveSharpTargetPenalty (x : ℝ) : ℝ :=
  x ^ (5 / 6 : ℝ) * Real.log (2 + x) ^ (1 / 3 : ℝ)

theorem sharpPenalty_le_adaptiveSharpTargetPenalty {x : ℝ} (hx : 1 ≤ x) :
    sharpPenalty x ≤ adaptiveSharpTargetPenalty x := by
  have hlog : Real.log x ≤ Real.log (2 + x) :=
    Real.log_le_log (by linarith) (by linarith)
  have hlognonneg : 0 ≤ Real.log x := Real.log_nonneg hx
  have hpow := Real.rpow_le_rpow hlognonneg hlog
    (by norm_num : 0 ≤ (1 / 3 : ℝ))
  have hxpow : 0 ≤ x ^ (5 / 6 : ℝ) := Real.rpow_nonneg (by linarith) _
  unfold sharpPenalty adaptiveSharpTargetPenalty
  exact mul_le_mul_of_nonneg_left hpow hxpow

/-- The one-frame profile is subpolynomial in log-width. It is bounded by the
larger potential already used by SharpRate, whose little-o estimate is proved
there. -/
theorem adaptiveSharpOneFrameProfile_isLittleO :
    adaptiveSharpOneFrameProfile =o[atTop] (fun y : ℝ => y) := by
  have hbound : adaptiveSharpOneFrameProfile =O[atTop] sharpPenalty := by
    apply IsBigO.of_bound'
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with y hy
    have hpow : y ^ (1 / 3 : ℝ) ≤ y ^ (5 / 6 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le hy (by norm_num)
    have hlog : 0 ≤ Real.log y ^ (1 / 3 : ℝ) :=
      Real.rpow_nonneg (Real.log_nonneg hy) _
    unfold adaptiveSharpOneFrameProfile sharpPenalty
    simpa only [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg
      (Real.rpow_nonneg (by linarith : 0 ≤ y) _) hlog),
      abs_of_nonneg (mul_nonneg (Real.rpow_nonneg (by linarith : 0 ≤ y) _)
        (Real.rpow_nonneg (Real.log_nonneg hy) _))] using
      (mul_le_mul_of_nonneg_right hpow hlog)
  exact hbound.trans_isLittleO sharpPenalty_isLittleO

/-- Any fixed constant multiple of the sharp selector profile remains
sublinear, so the quantitative one-frame budget used below is subpolynomial. -/
theorem adaptiveSharpOneFrameExcess_isLittleO (D : ℝ) :
    (fun y : ℝ => D * adaptiveSharpOneFrameProfile y) =o[atTop]
      (fun y : ℝ => y) :=
  adaptiveSharpOneFrameProfile_isLittleO.const_mul_left D

/-- Once the actual selector proves a nonnegative excess bounded by the sharp
profile, the complete one-frame log excess is subpolynomial. -/
theorem adaptive_quantified_frame_excess_isLittleO {excess : ℝ → ℝ} {D : ℝ}
    (hD : 0 ≤ D)
    (hBound : ∀ᶠ y : ℝ in atTop,
      0 ≤ excess y ∧ excess y ≤ D * adaptiveSharpOneFrameProfile y) :
    excess =o[atTop] (fun y : ℝ => y) := by
  have hBigO : excess =O[atTop] (fun y => D * adaptiveSharpOneFrameProfile y) := by
    apply IsBigO.of_bound'
    filter_upwards [hBound, eventually_ge_atTop (1 : ℝ)] with y ⟨hpos, hup⟩ hy
    have hprof : 0 ≤ adaptiveSharpOneFrameProfile y := by
      unfold adaptiveSharpOneFrameProfile
      exact mul_nonneg (Real.rpow_nonneg (by linarith) _)
        (Real.rpow_nonneg (Real.log_nonneg hy) _)
    have hmajor : 0 ≤ D * adaptiveSharpOneFrameProfile y := mul_nonneg hD hprof
    simpa only [Real.norm_eq_abs, abs_of_nonneg hpos, abs_of_nonneg hmajor] using hup
  exact hBigO.trans_isLittleO (adaptiveSharpOneFrameExcess_isLittleO D)

/-- A child occupying at most `w/m` active positions has normalized width at
most `3/m` times the parent's `2+w`, provided the parent width is at least
its arity. This is the exact offset used by the Section 6 normalization. -/
theorem adaptive_child_width_ratio {m : ℕ} {w : ℝ} (hm : 0 < m)
    (hwm : (m : ℝ) ≤ w) :
    2 + w / m ≤ (3 / (m : ℝ)) * (2 + w) := by
  have hmpos : 0 < (m : ℝ) := by exact_mod_cast hm
  rw [show (3 / (m : ℝ)) * (2 + w) = 3 * (2 + w) / (m : ℝ) by ring]
  apply (le_div_iff₀ hmpos).2
  field_simp
  nlinarith

/-- The same delimiter-safe width ratio follows directly from the child's
actual arity-contraction inequality, which is the numeric certificate emitted
by the pinned frame ledger. -/
theorem adaptive_child_width_ratio_of_product {m : ℕ} {w child : ℝ}
    (hm : 0 < m) (hwm : (m : ℝ) ≤ w) (hchild : child * m ≤ w) :
    2 + child ≤ (3 / (m : ℝ)) * (2 + w) := by
  have hmpos : 0 < (m : ℝ) := by exact_mod_cast hm
  rw [show (3 / (m : ℝ)) * (2 + w) = 3 * (2 + w) / (m : ℝ) by ring]
  apply (le_div_iff₀ hmpos).2
  field_simp
  nlinarith

/-- Translate a Section 3 aggregate child bit-volume invoice to the
width-normalized recurrence weight. `wordInflation` is the explicit
field-word serialization factor (Section 6's `O(L(t))`). -/
theorem adaptive_normalized_child_invoice {q : ℕ}
    (volume width : Fin q → ℝ) (V w : ℝ) (m : ℕ)
    (rawCharge wordInflation : ℝ)
    (hvolume : ∀ i, 0 ≤ volume i)
    (hraw : ∑ i, volume i ≤ rawCharge * V)
    (hwidth : ∀ i, 2 + width i ≤ (3 / (m : ℝ)) * (2 + w))
    (hm : 0 < m) (_hmw : (m : ℝ) ≤ w)
    (hword : 0 ≤ wordInflation) :
    ∑ i, (volume i * wordInflation) * Real.sqrt (2 + width i) ≤
      (Real.sqrt 3 * (rawCharge * Real.sqrt (1 / (m : ℝ))) * wordInflation) *
        (V * Real.sqrt (2 + w)) := by
  have htotal : ∑ i, volume i * wordInflation ≤
      (rawCharge * wordInflation) * V := by
    calc
      _ = (∑ i, volume i) * wordInflation := by rw [Finset.sum_mul]
      _ ≤ (rawCharge * V) * wordInflation :=
        mul_le_mul_of_nonneg_right hraw hword
      _ = _ := by ring
  have hwidth' : ∀ i, 1 + (width i + 1) ≤
      (3 / (m : ℝ)) * (1 + (w + 1)) := by
    intro i
    convert hwidth i using 1 <;> ring
  have base := childWeight_le (fun i => volume i * wordInflation)
    (fun i => width i + 1) (fun i => mul_nonneg (hvolume i) hword)
    htotal hwidth' (by positivity)
  have hwidthArg : ∀ i, 1 + (width i + 1) = 2 + width i := by
    intro i
    ring
  have hparentArg : 1 + (w + 1) = 2 + w := by ring
  simp only [hwidthArg, hparentArg] at base
  have hmpos : 0 < (m : ℝ) := by exact_mod_cast hm
  have hratio' : Real.sqrt (3 / (m : ℝ)) =
      Real.sqrt 3 * Real.sqrt (1 / (m : ℝ)) := by
    rw [show 3 / (m : ℝ) = 3 * (1 / (m : ℝ)) by field_simp]
    rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 3)]
  rw [hratio'] at base
  calc
    _ ≤ (rawCharge * wordInflation *
        (Real.sqrt 3 * Real.sqrt (1 / (m : ℝ)))) *
        (V * Real.sqrt (2 + w)) := by
      simpa [mul_assoc, mul_left_comm, mul_comm] using base
    _ = _ := by ring

/-- What the same normalization does to a generic fixed-power volume bound.
It leaves the factor `m^α / sqrt(m)`, so only the critical exponent `α=1/2`
cancels. For `α>1/2` and `log m` of order `sqrt(y)`, this incurs a
`sqrt(y)` one-frame log charge, larger than the sharp `y^(1/3)log(y)^(1/3)`
budget. -/
theorem adaptive_fixed_power_child_invoice {q : ℕ}
    (volume width : Fin q → ℝ) (V w m α : ℝ)
    (hvolume : ∀ i, 0 ≤ volume i)
    (hraw : ∑ i, volume i ≤ m ^ α * V)
    (hwidth : ∀ i, 2 + width i ≤ (3 / m) * (2 + w))
    (hm : 0 < m) :
    ∑ i, volume i * Real.sqrt (2 + width i) ≤
      (Real.sqrt 3 * (m ^ α * Real.sqrt (1 / m))) *
        (V * Real.sqrt (2 + w)) := by
  have htotal : ∑ i, volume i ≤ m ^ α * V := hraw
  have hwidth' : ∀ i, 1 + (width i + 1) ≤ (3 / m) * (1 + (w + 1)) := by
    intro i
    convert hwidth i using 1 <;> ring
  have b := childWeight_le volume (fun i => width i + 1) hvolume htotal hwidth' (by positivity)
  have hwidthArg : ∀ i, 1 + (width i + 1) = 2 + width i := by
    intro i
    ring
  have hparentArg : 1 + (w + 1) = 2 + w := by ring
  simp only [hwidthArg, hparentArg] at b
  have hroot : Real.sqrt (3 / m) = Real.sqrt 3 * Real.sqrt (1 / m) := by
    rw [show 3 / m = 3 * (1 / m) by field_simp]
    rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 3)]
  rw [hroot] at b
  simpa [mul_assoc, mul_left_comm, mul_comm] using b

/-- If the Section 3 child-volume sum is `V sqrt(m) exp(E)`, then converting
parent-field words into child-field bit strings contributes the explicit
`L(t)` factor, while normalization cancels `sqrt(m)` exactly. -/
theorem adaptive_normalized_sqrt_cancellation {q : ℕ}
    (volume width : Fin q → ℝ) (V w : ℝ) (m : ℕ)
    (E L : ℝ) (hvolume : ∀ i, 0 ≤ volume i)
    (hraw : ∑ i, volume i ≤ V * Real.sqrt (m : ℝ) * Real.exp E)
    (hwidth : ∀ i, 2 + width i ≤ (3 / (m : ℝ)) * (2 + w))
    (hm : 0 < m) (hmw : (m : ℝ) ≤ w) (hV : 0 ≤ V) (hL : 1 ≤ L) :
    ∑ i, (volume i * L) * Real.sqrt (2 + width i) ≤
      (3 * Real.exp E * L) * (V * Real.sqrt (2 + w)) := by
  have hmpos : 0 < (m : ℝ) := by exact_mod_cast hm
  have b := adaptive_normalized_child_invoice volume width V w m
    (Real.sqrt (m : ℝ) * Real.exp E) L hvolume
    (by simpa [mul_assoc, mul_left_comm, mul_comm] using hraw)
    hwidth hm hmw (by linarith)
  have hcancel : Real.sqrt (m : ℝ) * Real.sqrt (1 / (m : ℝ)) = 1 := by
    have hsqrt : Real.sqrt (m : ℝ) ^ 2 = (m : ℝ) := Real.sq_sqrt hmpos.le
    have hrecip : Real.sqrt (1 / (m : ℝ)) = (Real.sqrt (m : ℝ))⁻¹ := by
      rw [Real.sqrt_div (by norm_num : 0 ≤ (1 : ℝ)), Real.sqrt_one]
      field_simp
    rw [hrecip]
    exact mul_inv_cancel₀ (Real.sqrt_ne_zero'.2 hmpos)
  calc
    _ ≤ (Real.sqrt 3 *
        (Real.sqrt (m : ℝ) * Real.exp E * Real.sqrt (1 / (m : ℝ))) * L) *
        (V * Real.sqrt (2 + w)) := b
    _ ≤ (3 * Real.exp E * L) * (V * Real.sqrt (2 + w)) := by
      have hroot : Real.sqrt 3 ≤ 3 := by norm_num
      have hcoef : Real.sqrt 3 *
          (Real.sqrt (m : ℝ) * Real.exp E * Real.sqrt (1 / (m : ℝ))) * L ≤
          3 * Real.exp E * L := by
        have hprod : Real.sqrt (m : ℝ) * Real.exp E * Real.sqrt (1 / (m : ℝ)) =
            Real.exp E := by calc
          _ = (Real.sqrt (m : ℝ) * Real.sqrt (1 / (m : ℝ))) * Real.exp E := by ring
          _ = Real.exp E := by rw [hcancel]; ring
        rw [hprod]
        have hp : 0 ≤ (3 - Real.sqrt 3) * (Real.exp E * L) :=
          mul_nonneg (sub_nonneg.mpr hroot)
            (mul_nonneg (Real.exp_pos E).le (by linarith))
        nlinarith [hp]
      exact mul_le_mul_of_nonneg_right hcoef (mul_nonneg hV (Real.sqrt_nonneg _))

/-- A complete spectator range is a common multiplicative factor in the
parent and every emitted child operand. Factoring it through the Section 3
invoice leaves the normalized charge unchanged; child-field word inflation
`L` remains explicit. This matches the schedule where the whole spectator
tensor is retained in each operand. -/
theorem adaptive_spectator_normalized_invoice {q : ℕ}
    (payload width : Fin q → ℝ) (V spectator w : ℝ) (m : ℕ)
    (E L : ℝ) (hpayload : ∀ i, 0 ≤ payload i)
    (hraw : ∑ i, payload i ≤ V * Real.sqrt (m : ℝ) * Real.exp E)
    (hwidth : ∀ i, 2 + width i ≤ (3 / (m : ℝ)) * (2 + w))
    (hm : 0 < m) (hmw : (m : ℝ) ≤ w)
    (hV : 0 ≤ V) (hspectator : 0 ≤ spectator) (hL : 1 ≤ L) :
    ∑ i, ((payload i * spectator) * L) * Real.sqrt (2 + width i) ≤
      (3 * Real.exp E * L) * ((V * spectator) * Real.sqrt (2 + w)) := by
  have hphys : ∑ i, payload i * spectator ≤
      (V * spectator) * Real.sqrt (m : ℝ) * Real.exp E := by
    calc
      _ = (∑ i, payload i) * spectator := by rw [Finset.sum_mul]
      _ ≤ (V * Real.sqrt (m : ℝ) * Real.exp E) * spectator :=
        mul_le_mul_of_nonneg_right hraw hspectator
      _ = _ := by ring
  have hVphys : 0 ≤ V * spectator := mul_nonneg hV hspectator
  have h := adaptive_normalized_sqrt_cancellation
    (fun i => payload i * spectator) width (V * spectator) w m E L
    (fun i => mul_nonneg (hpayload i) hspectator) hphys hwidth hm hmw hVphys hL
  simpa [mul_assoc] using h

/-- The one-frame excess from the actual Section 3/6 ledger: its logarithm is
the analytic interpolation term plus the logarithm of the field-word
inflation. -/
theorem adaptive_frame_excess_log {E L : ℝ} (hL : 0 < L) :
    Real.log (3 * Real.exp E * L) = Real.log 3 + E + Real.log L := by
  rw [show 3 * Real.exp E * L = (3 * Real.exp E) * L by ring,
    Real.log_mul (by positivity : 3 * Real.exp E ≠ 0) hL.ne',
    Real.log_mul (by norm_num : (3 : ℝ) ≠ 0) (by positivity : Real.exp E ≠ 0),
    Real.log_exp]

/-- Quantitative effect of choosing `t ≤ a sqrt(y)` on the interpolation
part of the Section 3 one-frame excess. For `a ≤ 1`, the logarithm in that
term is bounded by `2 log y`; this isolates the remaining word-length term
`log L` as a separate selector obligation. -/
theorem adaptive_selector_interpolation_excess {t a y : ℝ}
    (ht : 0 ≤ t) (ha : 0 ≤ a) (ha1 : a ≤ 1) (hy : 2 ≤ y)
    (htsel : t ≤ a * Real.sqrt y) :
    t ^ (2 / 3 : ℝ) * Real.log (2 + t) ^ (1 / 3 : ℝ) ≤
      (a * Real.sqrt y) ^ (2 / 3 : ℝ) * (2 * Real.log y) ^ (1 / 3 : ℝ) := by
  have hy0 : 0 ≤ y := by linarith
  have hsqrt : 0 ≤ Real.sqrt y := Real.sqrt_nonneg _
  have hsqrtSq : Real.sqrt y ^ 2 = y := Real.sq_sqrt hy0
  have hsqrtLe : Real.sqrt y ≤ y := by nlinarith
  have hty : t ≤ y := by
    calc
      t ≤ a * Real.sqrt y := htsel
      _ ≤ Real.sqrt y := by nlinarith
      _ ≤ y := hsqrtLe
  have hlogMono : Real.log (2 + t) ≤ Real.log (2 + y) :=
    Real.log_le_log (by linarith) (by linarith)
  have hy2 : 2 + y ≤ y ^ 2 := by nlinarith
  have hlogTwo : Real.log (2 + y) ≤ 2 * Real.log y := by
    have := Real.log_le_log (by linarith) hy2
    rw [Real.log_pow] at this
    exact this
  have hlogMono' : Real.log (2 + t) ≤ 2 * Real.log y := hlogMono.trans hlogTwo
  have hlogtNonneg : 0 ≤ Real.log (2 + t) := Real.log_nonneg (by linarith)
  have hlogyNonneg : 0 ≤ 2 * Real.log y :=
    mul_nonneg (by norm_num) (Real.log_nonneg (by linarith))
  have hpowt : t ^ (2 / 3 : ℝ) ≤ (a * Real.sqrt y) ^ (2 / 3 : ℝ) :=
    Real.rpow_le_rpow ht htsel (by norm_num)
  have hpowlog : Real.log (2 + t) ^ (1 / 3 : ℝ) ≤
      (2 * Real.log y) ^ (1 / 3 : ℝ) :=
    Real.rpow_le_rpow hlogtNonneg hlogMono' (by norm_num)
  exact mul_le_mul hpowt hpowlog
    (Real.rpow_nonneg hlogtNonneg _)
    (Real.rpow_nonneg (mul_nonneg ha hsqrt) _)

/-- Combine the selected-arity interpolation term with the separate
serialization and constant overhead budgets. The selector only needs to
provide `t ≤ a sqrt(y)` and an explicit budget for the word length `log L`;
this theorem then gives exactly the logarithmic excess hypothesis consumed by
the normalized child ledger. -/
theorem adaptive_frame_excess_budget_of_selector {t a y E L A K B : ℝ}
    (ht : 0 ≤ t) (ha : 0 ≤ a) (ha1 : a ≤ 1) (hy : 2 ≤ y)
    (htsel : t ≤ a * Real.sqrt y) (hL : 0 < L)
    (hE : E ≤ t ^ (2 / 3 : ℝ) * Real.log (2 + t) ^ (1 / 3 : ℝ))
    (hconst : Real.log 3 ≤ A * adaptiveSharpOneFrameProfile y)
    (hinterp : (a * Real.sqrt y) ^ (2 / 3 : ℝ) *
      (2 * Real.log y) ^ (1 / 3 : ℝ) ≤ K * adaptiveSharpOneFrameProfile y)
    (hword : Real.log L ≤ B * adaptiveSharpOneFrameProfile y) :
    Real.log (3 * Real.exp E * L) ≤
      (A + K + B) * adaptiveSharpOneFrameProfile y := by
  have hselector := adaptive_selector_interpolation_excess ht ha ha1 hy htsel
  rw [adaptive_frame_excess_log hL]
  have hE' : E ≤ K * adaptiveSharpOneFrameProfile y := hE.trans (hselector.trans hinterp)
  calc
    Real.log 3 + E + Real.log L ≤
        A * adaptiveSharpOneFrameProfile y +
          K * adaptiveSharpOneFrameProfile y +
          B * adaptiveSharpOneFrameProfile y := by
      nlinarith [hconst, hE', hword]
    _ = (A + K + B) * adaptiveSharpOneFrameProfile y := by ring

/-- A quantitative selector bound turns the physical one-frame ledger into
the exact sharp-potential child hypothesis. The selector proof must establish
`hExcess` for its chosen arity; this theorem performs the analytic handoff. -/
theorem adaptive_normalized_sharp_charge {q : ℕ}
    (volume width : Fin q → ℝ) (V w : ℝ) (m : ℕ)
    (E L D y : ℝ) (hvolume : ∀ i, 0 ≤ volume i)
    (hraw : ∑ i, volume i ≤ V * Real.sqrt (m : ℝ) * Real.exp E)
    (hwidth : ∀ i, 2 + width i ≤ (3 / (m : ℝ)) * (2 + w))
    (hm : 0 < m) (hmw : (m : ℝ) ≤ w) (hV : 0 ≤ V)
    (hL : 1 ≤ L)
    (hExcess : Real.log (3 * Real.exp E * L) ≤
      D * (y ^ (1 / 3 : ℝ) * Real.log y ^ (1 / 3 : ℝ))) :
    ∑ i, (volume i * L) * Real.sqrt (2 + width i) ≤
      Real.exp (D * (y ^ (1 / 3 : ℝ) * Real.log y ^ (1 / 3 : ℝ))) *
        (V * Real.sqrt (2 + w)) := by
  have hbase := adaptive_normalized_sqrt_cancellation volume width V w m E L
    hvolume hraw hwidth hm hmw hV hL
  have hfactor : 3 * Real.exp E * L ≤
      Real.exp (D * (y ^ (1 / 3 : ℝ) * Real.log y ^ (1 / 3 : ℝ))) := by
    calc
      _ = Real.exp (Real.log (3 * Real.exp E * L)) := by
        rw [Real.exp_log (by positivity)]
      _ ≤ _ := Real.exp_le_exp.mpr hExcess
  exact hbase.trans (mul_le_mul_of_nonneg_right hfactor
    (mul_nonneg hV (Real.sqrt_nonneg _)))

/-- The Section 6 coefficient is chosen from the actual one-frame bound `D`.
This is the sharp `(5/6)c` budget expected by `adaptiveInterchange_cost`;
the dependence `C = 6D/(5c)` is explicit. -/
theorem adaptive_sharp_budget_coefficient {D c : ℝ} (hc : 0 < c) :
    (6 * D / (5 * c)) * ((5 / 6 : ℝ) * c) = D := by
  field_simp

/-- One theorem for the actual emitted child occurrences: an aggregate
parent-field payload invoice, per-occurrence width contraction, and a common
word serialization factor produce exactly the sharp normalized child sum.
`Fin (calls a)` indexes emitted calls with their true multiplicity. -/
theorem adaptive_actual_child_scale_charge {Operand : Type}
    (calls : Operand → ℕ)
    (child : (a : Operand) → Fin (calls a) → Operand)
    (volume width : Operand → ℝ)
    (payload : (a : Operand) → Fin (calls a) → ℝ)
    (arity : Operand → ℕ)
    (rawExcess wordInflation : Operand → ℝ) (D : ℝ)
    (hvolume : ∀ a, 0 ≤ volume a)
    (hword : ∀ a, 1 ≤ wordInflation a)
    (hserialized : ∀ a i, volume (child a i) =
      payload a i * wordInflation a)
    (hpayload : ∀ a i, 0 ≤ payload a i)
    (harity : ∀ a, 0 < arity a)
    (harityLe : ∀ a, (arity a : ℝ) ≤ width a)
    (hcontract : ∀ a i, width (child a i) * arity a ≤ width a)
    (hraw : ∀ a, (∑ i, payload a i) ≤
      volume a * Real.sqrt (arity a : ℝ) * Real.exp (rawExcess a))
    (hExcess : ∀ a, Real.log (3 * Real.exp (rawExcess a) * wordInflation a) ≤
      D * adaptiveSharpOneFrameProfile (Real.log (2 + width a)))
    (a : Operand) :
    ∑ i, volume (child a i) *
        Real.sqrt (2 + width (child a i)) ≤
      Real.exp (D * adaptiveSharpOneFrameProfile (Real.log (2 + width a))) *
        (volume a * Real.sqrt (2 + width a)) := by
  have hpayloadCharge :
      ∑ i, (payload a i * wordInflation a) *
          Real.sqrt (2 + width (child a i)) ≤
        Real.exp (D * adaptiveSharpOneFrameProfile (Real.log (2 + width a))) *
          (volume a * Real.sqrt (2 + width a)) := by
    apply adaptive_normalized_sharp_charge (payload a)
      (fun i => width (child a i)) (volume a) (width a) (arity a)
      (rawExcess a) (wordInflation a) D (Real.log (2 + width a))
      (hpayload a) (hraw a)
    · exact fun i => adaptive_child_width_ratio_of_product
        (harity a) (harityLe a) (hcontract a i)
    · exact harity a
    · exact harityLe a
    · exact hvolume a
    · exact hword a
    · exact hExcess a
  have hphysical : ∑ i, volume (child a i) *
      Real.sqrt (2 + width (child a i)) =
      ∑ i, (payload a i * wordInflation a) *
        Real.sqrt (2 + width (child a i)) := by
    apply Finset.sum_congr rfl
    intro i hi
    rw [hserialized a i]
  rw [hphysical]
  exact hpayloadCharge

/-- Exact local frame addition and the independent retained-stack estimate
can be composed with the analytic recurrence. `ordinary` is the per-volume
frame work; `childCharge` is the normalized invoice derived above. -/
theorem adaptive_exact_time_from_normalized_ledger {Operand : Type}
    (depth calls : Operand → ℕ)
    (child : (a : Operand) → Fin (calls a) → Operand)
    (logWidth scale cost : Operand → ℝ) {c C ordinary : ℝ}
    (hc : 0 < c) (hC : 0 ≤ C) (hOrd : 0 ≤ ordinary)
    (hWidth : ∀ a, 1 ≤ logWidth a) (hScale : ∀ a, 0 ≤ scale a)
    (hDepth : ∀ a i, depth (child a i) < depth a)
    (hStep : ∀ a i, c * Real.sqrt (logWidth a) ≤
      logWidth a - logWidth (child a i))
    (hRank : ∀ a, 0 < depth a → ∃ i, depth (child a i) + 1 = depth a)
    (hChildren : ∀ a, ∑ i, scale (child a i) ≤ Real.exp
      (C * ((5 / 6 : ℝ) * c * (logWidth a ^ (1 / 3 : ℝ) *
        Real.log (logWidth a) ^ (1 / 3 : ℝ)))) * scale a)
    (hCost : ∀ a, cost a ≤ ordinary * scale a + ∑ i, cost (child a i))
    (a : Operand) :
    cost a ≤ ordinary * ((2 / c) * Real.sqrt (logWidth a) + 1) *
      Real.exp (C * sharpPenalty (logWidth a)) * scale a :=
  adaptiveInterchange_cost_of_rank depth calls child logWidth scale cost
    hc hC hOrd hWidth hScale hDepth
    (fun x i => by simpa only [Real.sqrt_eq_rpow] using hStep x i)
    hRank hChildren hCost a

/-- Convert the exact SharpRate potential bound to the requested
`x^(5/6) log(2+x)^(1/3)` presentation. -/
theorem adaptive_time_target_envelope {width : ℝ} {ordinary C scale cost : ℝ}
    (hwidth : 1 ≤ width) (hordinary : 0 ≤ ordinary) (hC : 0 ≤ C)
    (hscale : 0 ≤ scale)
    (hbound : cost ≤ ordinary * scale *
      Real.exp (C * sharpPenalty width)) :
    cost ≤ ordinary * scale * Real.exp (C * adaptiveSharpTargetPenalty width) := by
  have hpen := sharpPenalty_le_adaptiveSharpTargetPenalty hwidth
  have hexp : Real.exp (C * sharpPenalty width) ≤
      Real.exp (C * adaptiveSharpTargetPenalty width) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hpen hC)
  exact hbound.trans (mul_le_mul_of_nonneg_left hexp (mul_nonneg hordinary hscale))

/-- Independent depth-first stack bound for a concrete reuse path. It charges
only the simultaneous frames and their per-edge encoded-volume growth; it is
independent of the additive time recurrence above. -/
theorem adaptive_independent_stack_bound {I : Type}
    (y volume frame : I → ℝ) {c A B : ℝ} {i : I} {n : ℕ} {total : ℝ}
    (hB : 0 ≤ B)
    (path : AdaptiveFramePath y volume frame c A B i n total) :
    total ≤ ((n : ℝ) + 1) * volume i * Real.exp (A + n * B) :=
  path.total_le hB

/-- Replace the stack path length by the square-root width bound. This is the
stack estimate needed by a recursive executor whose children reuse sibling
workspace and retain only the current ancestor frames. -/
theorem adaptive_independent_stack_sqrt_bound {I : Type}
    (y volume frame : I → ℝ) {c A B : ℝ} {i : I} {n : ℕ} {total : ℝ}
    (hc : 0 < c) (hB : 0 ≤ B)
    (path : AdaptiveFramePath y volume frame c A B i n total) :
    total ≤ (((2 / c) * Real.sqrt (y i) + 1) * volume i) *
      Real.exp (A + ((2 / c) * Real.sqrt (y i)) * B) := by
  have h := path.total_le_adaptive hc hB
  simpa only [mul_assoc] using h

end AdaptiveTape

#print axioms AdaptiveTape.adaptive_normalized_sqrt_cancellation
#print axioms AdaptiveTape.adaptive_spectator_normalized_invoice
#print axioms AdaptiveTape.adaptiveSharpOneFrameProfile_isLittleO
#print axioms AdaptiveTape.adaptiveSharpOneFrameExcess_isLittleO
#print axioms AdaptiveTape.adaptive_quantified_frame_excess_isLittleO
#print axioms AdaptiveTape.adaptive_fixed_power_child_invoice
#print axioms AdaptiveTape.adaptive_child_width_ratio_of_product
#print axioms AdaptiveTape.adaptive_actual_child_scale_charge
#print axioms AdaptiveTape.adaptive_normalized_sharp_charge
#print axioms AdaptiveTape.adaptive_frame_excess_log
#print axioms AdaptiveTape.adaptive_selector_interpolation_excess
#print axioms AdaptiveTape.adaptive_frame_excess_budget_of_selector
#print axioms AdaptiveTape.adaptive_sharp_budget_coefficient
#print axioms AdaptiveTape.adaptive_exact_time_from_normalized_ledger
#print axioms AdaptiveTape.adaptive_time_target_envelope
#print axioms AdaptiveTape.adaptive_independent_stack_sqrt_bound
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
