/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptivePermutationRates
import AdaptiveWalshWidthBudget
import AdaptiveWalshRectangleSchedule
import AdaptiveWalshTapeRepairPredictors
import AdaptiveWalshVariableGrouped

/-! # Sharp time and `k^(1/6)` space rates for the grouped Walsh layer

Provides reusable asymptotic rate bounds for the concrete resource components
of the grouped Walsh layer:
- `InterchangeProgram` routing time and space at `k = addressBits n`,
- width-dependent batch width `walshBatchWidth k` and charged+free rectangle
  schedule length `(walshRectangleSchedule k).length`,
- packed multiply-add scan time and space across the rectangle schedule,
- spectral check and repair solver polynomial cost,
- padding/agenda polynomial cost, recursion-stack multipliers, and terminal
  odd-width parity pass (`Odd.time` / `Odd.volume`).

All main theorems target the exact `sharpTime C n` and
`S * n * (sampleLogWidth n : ℝ) ^ (1/6 : ℝ)` contracts required by
`emittedWalshGrouped`. -/

namespace AdaptiveTape.MultiplierWorkDraft

open Filter Asymptotics
open OAI.Computability.NearSquareRoot
open FixedCandidate DigitPacking PhysicalWalsh PhysicalWalsh.GatherProgram

open private walshBatchExponent_le from AdaptiveWalshWidthBudget
open private walshRectangleCoefficientWidth_le_batch from AdaptiveWalshRectanglePieceUpdate

/-! ## Section 1. Core scale and subpower bounds at `addressBits n` -/

theorem walshOddVolume_le_linear {n : ℕ} (hn : 2 ≤ n) :
    Odd.volume (addressBits n) ≤ 9696 * n := by
  have scale (k : ℕ) : Odd.volume k ≤ nativeVolume k := by
    unfold Odd.volume nativeVolume
    apply Nat.mul_le_mul_left
    unfold FixedPoint.componentBits
    omega
  exact (scale _).trans (CRTBudget.volume_le_linear hn)

theorem walshTwoPow_le_linear {n : ℕ} (hn : 2 ≤ n) :
    2 ^ addressBits n ≤ 9696 * n := by
  have h : 2 ^ addressBits n ≤ Odd.volume (addressBits n) := by
    unfold Odd.volume
    exact Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
  exact h.trans (walshOddVolume_le_linear hn)

private theorem addressScale_le_log {n : ℕ} (hn : 2 ≤ n) :
    (2 : ℝ) + addressBits n ≤ (5 + (Real.log 2)⁻¹) * (1 + Real.log n) := by
  have h := (addressBits_log_bounds hn).2
  rw [div_eq_mul_inv] at h
  have hln := Real.log_nonneg (show (1 : ℝ) ≤ n by exact_mod_cast (show 1 ≤ n by omega))
  have hi := inv_nonneg.mpr (Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 2))
  nlinarith only [h, hi, hln]

private theorem addressBits_le_six_sampleLogWidth {n : ℕ} (hn : 2 ≤ n) :
    2 + addressBits n ≤ 6 * sampleLogWidth n := by
  have hX : 1 ≤ sampleLogWidth n := by
    change 1 ≤ Nat.log 2 (2 + n)
    exact Nat.le_log_of_pow_le (by decide : 1 < 2) (by omega)
  have hl : DigitPacking.width n ≤ sampleLogWidth n + 1 := by
    apply Nat.clog_le_of_le_pow
    exact (Nat.le_add_left n 2).trans
      (Nat.lt_pow_succ_log_self (by decide : 1 < 2) (2 + n)).le
  have h := addressBits_le hn
  omega

/-- The ceiling-logarithm depth factor `Nat.clog 2 (addressBits n + 1) + 1` is
absorbed by a single copy of `Real.exp (sharpPenalty (sharpLogWidth n))`. -/
theorem walshClogBits_eventually_exp_penalty :
    ∀ᶠ n : ℕ in atTop,
      ((Nat.clog 2 (addressBits n + 1) + 1 : ℕ) : ℝ) ≤
        Real.exp (sharpPenalty (sharpLogWidth n)) := by
  let b : ℝ := 5 + (Real.log 2)⁻¹
  let B : ℝ := 1 + (Real.log 2)⁻¹
  have hb : 0 < b := by dsimp [b]; positivity
  have hB : 0 < B := by dsimp [B]; positivity
  have hhalf := (tendsto_rpow_atTop (show (0 : ℝ) < 1 / 2 by norm_num)).comp sharpLogWidth_tendsto
  have hthird := (tendsto_rpow_atTop (show (0 : ℝ) < 1 / 3 by norm_num)).comp sharpLogWidth_tendsto
  have hsmall := (isLittleO_iff.mp ((isLittleO_log_rpow_atTop
    (show (0 : ℝ) < 1 / 2 by norm_num)).const_mul_left 1)) (show (0 : ℝ) < 1 by norm_num)
  filter_upwards [eventually_ge_atTop (2 : ℕ),
    sharpLogWidth_tendsto.eventually_ge_atTop (max 4 (Real.log b)),
    (Real.tendsto_log_atTop.comp sharpLogWidth_tendsto).eventually_ge_atTop 1,
    sharpLogWidth_tendsto.eventually hsmall,
    hhalf.eventually_ge_atTop (Real.log (1 + 3 * B)),
    hthird.eventually_ge_atTop 2] with n hn hx hlogx hsmallx hbig htwo
  let x := sharpLogWidth n
  let k := addressBits n
  have hx4 : 4 ≤ x := (le_max_left ..).trans hx
  have hxlog : Real.log b ≤ x := (le_max_right ..).trans hx
  have hxpos : 0 < x := by linarith
  have hzx : Real.log (2 + (k : ℝ)) ≤ 2 * x := by
    have h := Real.log_le_log (by positivity : 0 < (2 : ℝ) + k) (addressScale_le_log hn)
    have hn' : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
    rw [Real.log_mul hb.ne' (by linarith [Real.log_nonneg hn'] : 0 < 1 + Real.log n).ne'] at h
    change Real.log (2 + (k : ℝ)) ≤ Real.log b + x at h
    linarith
  have hclog : (Nat.clog 2 (k + 1) : ℝ) ≤ B * (1 + Real.log (2 + (k : ℝ))) := by
    have h1 : (Nat.clog 2 (k + 1) : ℝ) ≤ ↑(max 1 (Nat.clog 2 (2 + k))) := by
      exact_mod_cast (Nat.clog_mono_right 2 (show k + 1 ≤ 2 + k by omega)).trans (le_max_right 1 _)
    have hc := clog_le_logScale (show 0 < 2 + k by omega)
    exact h1.trans (by simpa [logScale, B] using hc)
  have hlin : ((Nat.clog 2 (k + 1) + 1 : ℕ) : ℝ) ≤ (1 + 3 * B) * x := by
    push_cast
    nlinarith only [hclog, hzx, hx4, hB]
  have hlog_le : Real.log x ≤ x ^ (1 / 2 : ℝ) := by
    apply (le_abs_self _).trans
    simpa [x, Real.norm_eq_abs, one_mul, abs_of_nonneg (Real.rpow_nonneg hxpos.le _)] using hsmallx
  have h56 : x ^ (1 / 3 : ℝ) * x ^ (1 / 2 : ℝ) = x ^ (5 / 6 : ℝ) := by
    rw [← Real.rpow_add hxpos, show (1 / 3 : ℝ) + 1 / 2 = 5 / 6 by norm_num]
  have hlpow : 1 ≤ Real.log x ^ (1 / 3 : ℝ) := Real.one_le_rpow hlogx (by norm_num)
  have hpen : Real.log ((1 + 3 * B) * x) ≤ sharpPenalty x := by
    rw [Real.log_mul (by positivity) hxpos.ne']
    have hsum : Real.log (1 + 3 * B) + Real.log x ≤ 2 * x ^ (1 / 2 : ℝ) := by
      linarith [show Real.log (1 + 3 * B) ≤ x ^ (1 / 2 : ℝ) from hbig, hlog_le]
    have hprod : 2 * x ^ (1 / 2 : ℝ) ≤ x ^ (5 / 6 : ℝ) := by
      rw [← h56]
      exact mul_le_mul_of_nonneg_right htwo (Real.rpow_nonneg hxpos.le _)
    exact hsum.trans (hprod.trans (by
      unfold sharpPenalty
      exact le_mul_of_one_le_right (Real.rpow_nonneg hxpos.le _) hlpow))
  refine hlin.trans ?_
  simpa only [Real.exp_log (by positivity : 0 < (1 + 3 * B) * x)] using Real.exp_le_exp.mpr hpen

theorem walshLogBits_eventually_exp_penalty :
    ∀ᶠ n : ℕ in atTop,
      ((Nat.log 2 (addressBits n) + 1 : ℕ) : ℝ) ≤
        Real.exp (sharpPenalty (sharpLogWidth n)) := by
  filter_upwards [walshClogBits_eventually_exp_penalty] with n hn
  have hle : Nat.log 2 (addressBits n) + 1 ≤ Nat.clog 2 (addressBits n + 1) + 1 :=
    Nat.add_le_add_right ((Nat.log_le_clog 2 _).trans (Nat.clog_mono_right 2 (Nat.le_succ _))) 1
  exact (by exact_mod_cast hle : ((Nat.log 2 (addressBits n) + 1 : ℕ) : ℝ) ≤
    ((Nat.clog 2 (addressBits n + 1) + 1 : ℕ) : ℝ)).trans hn

/-- Every fixed power of `walshBatchWidth (addressBits n)` is absorbed by a
single copy of `Real.exp (sharpPenalty (sharpLogWidth n))`.
This uses `4/5 + 1/30 = 5/6`, matching the `2/5` query exponent against the
`5/6` sharp-penalty exponent. -/
theorem walshBatchWidth_eventually_exp_penalty (d : ℕ) :
    ∀ᶠ n : ℕ in atTop,
      ((walshBatchWidth (addressBits n) ^ d : ℕ) : ℝ) ≤
        Real.exp (sharpPenalty (sharpLogWidth n)) := by
  let b₀ : ℝ := 5 + (Real.log 2)⁻¹
  let B : ℝ := 1 + (Real.log 2)⁻¹
  let C : ℝ := 224 * (3 * B) * d * Real.log 2
  have hb₀ : 0 < b₀ := by dsimp [b₀]; positivity
  have hB : 0 < B := by dsimp [B]; positivity
  have hl₂ : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have h3B : 1 ≤ 3 * B := by dsimp [B]; linarith [inv_nonneg.mpr hl₂.le]
  have hlarge := (tendsto_rpow_atTop (show (0 : ℝ) < 1 / 30 by norm_num)).comp sharpLogWidth_tendsto
  filter_upwards [eventually_ge_atTop (2 : ℕ),
    sharpLogWidth_tendsto.eventually_ge_atTop (max 4 (Real.log b₀)),
    (Real.tendsto_log_atTop.comp sharpLogWidth_tendsto).eventually_ge_atTop 1,
    hlarge.eventually_ge_atTop C] with n hn hx hlogx hroot
  let x := sharpLogWidth n
  let k := addressBits n
  have hx4 : 4 ≤ x := (le_max_left ..).trans hx
  have hxlog : Real.log b₀ ≤ x := (le_max_right ..).trans hx
  have hxpos : 0 < x := by linarith
  obtain ⟨e, eq, hbound⟩ := walshBatchExponent_le k
  have hzx : Real.log (2 + (k : ℝ)) ≤ 2 * x := by
    have h := Real.log_le_log (by positivity : 0 < (2 : ℝ) + k) (addressScale_le_log hn)
    have hn' : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
    rw [Real.log_mul hb₀.ne' (by linarith [Real.log_nonneg hn'] : 0 < 1 + Real.log n).ne'] at h
    change Real.log (2 + (k : ℝ)) ≤ Real.log b₀ + x at h
    linarith
  have hclog : (Nat.clog 2 (2 + k) : ℝ) ≤ 3 * B * x := by
    have h1 : (Nat.clog 2 (2 + k) : ℝ) ≤ ↑(max 1 (Nat.clog 2 (2 + k))) := by
      exact_mod_cast le_max_right 1 (Nat.clog 2 (2 + k))
    have hc := clog_le_logScale (show 0 < 2 + k by omega)
    refine h1.trans (hc.trans ?_)
    unfold logScale
    push_cast
    dsimp only [B]
    nlinarith only [hzx, hx4, hB]
  have he : (e : ℝ) ≤ (224 * (3 * B)) * x ^ (4 / 5 : ℝ) := by
    refine hbound.trans ?_
    calc
      224 * (Nat.clog 2 (2 + k) : ℝ) ^ (4 / 5 : ℝ)
        ≤ 224 * ((3 * B) * x) ^ (4 / 5 : ℝ) :=
          mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) hclog (by norm_num)) (by norm_num)
      _ = 224 * ((3 * B) ^ (4 / 5 : ℝ) * x ^ (4 / 5 : ℝ)) := by
          rw [Real.mul_rpow (by positivity) hxpos.le]
      _ ≤ 224 * ((3 * B) * x ^ (4 / 5 : ℝ)) := by
          have h := Real.rpow_le_rpow_of_exponent_le h3B (by norm_num : (4 / 5 : ℝ) ≤ 1)
          rw [Real.rpow_one] at h
          gcongr
      _ = _ := by ring
  have hpower : x ^ (1 / 30 : ℝ) * x ^ (4 / 5 : ℝ) = x ^ (5 / 6 : ℝ) := by
    rw [← Real.rpow_add hxpos, show (1 / 30 : ℝ) + 4 / 5 = 5 / 6 by norm_num]
  have hlpow : 1 ≤ Real.log x ^ (1 / 3 : ℝ) := Real.one_le_rpow hlogx (by norm_num)
  have hexp : (e : ℝ) * d * Real.log 2 ≤ sharpPenalty x := by
    have h1 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right he (Nat.cast_nonneg d)) hl₂.le
    have h2 := mul_le_mul_of_nonneg_right (show C ≤ x ^ (1 / 30 : ℝ) from hroot)
      (Real.rpow_nonneg hxpos.le (4 / 5))
    calc
      (e : ℝ) * d * Real.log 2
        ≤ (224 * (3 * B) * x ^ (4 / 5 : ℝ)) * d * Real.log 2 := h1
      _ = C * x ^ (4 / 5 : ℝ) := by unfold C; ring
      _ ≤ x ^ (1 / 30 : ℝ) * x ^ (4 / 5 : ℝ) := h2
      _ = x ^ (5 / 6 : ℝ) := hpower
      _ ≤ sharpPenalty x := by
          unfold sharpPenalty
          exact le_mul_of_one_le_right (Real.rpow_nonneg hxpos.le _) hlpow
  rw [eq, ← pow_mul]
  push_cast
  rw [← Real.rpow_natCast, Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
  apply Real.exp_le_exp.mpr
  push_cast
  simpa only [mul_comm (Real.log 2)] using hexp

theorem walshRectangleSchedule_eventually_exp_penalty (d : ℕ) :
    ∀ᶠ n : ℕ in atTop,
      (((walshRectangleSchedule (addressBits n)).length ^ d : ℕ) : ℝ) ≤
        Real.exp (sharpPenalty (sharpLogWidth n)) := by
  filter_upwards [walshBatchWidth_eventually_exp_penalty (2 * d)] with n hn
  have hpow : (walshRectangleSchedule (addressBits n)).length ^ d ≤
      walshBatchWidth (addressBits n) ^ (2 * d) := by
    calc
      _ ≤ (walshBatchWidth (addressBits n) ^ 2) ^ d :=
        Nat.pow_le_pow_left (walshRectangleSchedule_length_le_batch_sq _) _
      _ = _ := by rw [pow_mul]
  exact (by exact_mod_cast hpow : (((walshRectangleSchedule (addressBits n)).length ^ d : ℕ) : ℝ) ≤
    ((walshBatchWidth (addressBits n) ^ (2 * d) : ℕ) : ℝ)).trans hn

theorem walshBatchWidth_at_addressBits_subpower (d : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop,
      ((walshBatchWidth (addressBits n) ^ d : ℕ) : ℝ) ≤
        (sampleLogWidth n : ℝ) ^ ε := by
  filter_upwards [eventually_ge_atTop (2 : ℕ),
    sampleLogWidth_tendsto.eventually_ge_atTop 6,
    addressBits_tendsto_atTop.eventually
      (walshBatchWidth_pow_subpower d (show 0 < ε / 2 by positivity))] with n hn hX hw
  let X : ℝ := sampleLogWidth n
  have hX6 : (6 : ℝ) ≤ X := by dsimp only [X]; exact_mod_cast hX
  have hkX : (addressBits n : ℝ) ≤ X ^ 2 := by
    have h1 : addressBits n ≤ 6 * sampleLogWidth n := by
      have := addressBits_le_six_sampleLogWidth hn; omega
    have h2 : (addressBits n : ℝ) ≤ 6 * X := by dsimp only [X]; exact_mod_cast h1
    nlinarith only [h2, hX6]
  have hpow : (addressBits n : ℝ) ^ (ε / 2) ≤ X ^ ε := by
    calc
      (addressBits n : ℝ) ^ (ε / 2)
        ≤ (X ^ 2) ^ (ε / 2) := Real.rpow_le_rpow (Nat.cast_nonneg _) hkX (by positivity)
      _ = X ^ ε := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity : 0 ≤ X)]
          congr 1
          ring
  exact hw.trans hpow

theorem walshRectangleSchedule_at_addressBits_subpower (d : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop,
      (((walshRectangleSchedule (addressBits n)).length ^ d : ℕ) : ℝ) ≤
        (sampleLogWidth n : ℝ) ^ ε := by
  filter_upwards [walshBatchWidth_at_addressBits_subpower (2 * d) hε] with n hn
  have hpow : (walshRectangleSchedule (addressBits n)).length ^ d ≤
      walshBatchWidth (addressBits n) ^ (2 * d) := by
    calc
      _ ≤ (walshBatchWidth (addressBits n) ^ 2) ^ d :=
        Nat.pow_le_pow_left (walshRectangleSchedule_length_le_batch_sq _) _
      _ = _ := by rw [pow_mul]
  exact (by exact_mod_cast hpow : (((walshRectangleSchedule (addressBits n)).length ^ d : ℕ) : ℝ) ≤
    ((walshBatchWidth (addressBits n) ^ (2 * d) : ℕ) : ℝ)).trans hn

theorem walshClogBits_subpower {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop,
      ((Nat.clog 2 (addressBits n + 1) + 1 : ℕ) : ℝ) ≤
        (sampleLogWidth n : ℝ) ^ ε := by
  let B : ℝ := 1 + (Real.log 2)⁻¹
  let M : ℝ := 1 + B * (1 + Real.log 6) + B
  have hB : 0 < B := by dsimp [B]; positivity
  have hM : 0 < M := by
    dsimp [M]
    have : 0 ≤ Real.log 6 := Real.log_nonneg (by norm_num)
    positivity
  have hXtop : Tendsto (fun n : ℕ => (sampleLogWidth n : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp sampleLogWidth_tendsto
  have hsmall := (isLittleO_iff.mp ((isLittleO_log_rpow_atTop hε).const_mul_left M))
    (show (0 : ℝ) < 1 by norm_num)
  filter_upwards [eventually_ge_atTop (2 : ℕ),
    (Real.tendsto_log_atTop.comp hXtop).eventually_ge_atTop 1,
    hXtop.eventually hsmall] with n hn hlogX hs
  let X : ℝ := sampleLogWidth n
  have hXpos : 0 < X := by
    by_contra h
    have hX0 : X ≤ 0 := le_of_not_gt h
    have : Real.log X ≤ 0 := by
      rcases eq_or_lt_of_le hX0 with h0 | hlt
      · simp [h0]
      · exact absurd hlt (not_lt_of_ge (Nat.cast_nonneg _))
    linarith [show (1 : ℝ) ≤ Real.log X from hlogX]
  have h6 : (addressBits n + 1 : ℝ) ≤ 6 * X := by
    have := addressBits_le_six_sampleLogWidth hn
    dsimp only [X]
    exact_mod_cast (show addressBits n + 1 ≤ 6 * sampleLogWidth n by omega)
  have hclog : (Nat.clog 2 (addressBits n + 1) : ℝ) ≤ B * (1 + Real.log (6 * X)) := by
    have h1 : (Nat.clog 2 (addressBits n + 1) : ℝ) ≤ ↑(max 1 (Nat.clog 2 (addressBits n + 1))) := by
      exact_mod_cast le_max_right 1 _
    have hc := clog_le_logScale (show 0 < addressBits n + 1 by omega)
    refine h1.trans (hc.trans ?_)
    apply mul_le_mul_of_nonneg_left _ hB.le
    unfold logScale
    push_cast
    exact add_le_add_right (Real.log_le_log (by positivity) h6) 1
  have hlogX' : 1 ≤ Real.log X := hlogX
  have hlog6 : 0 ≤ Real.log 6 := Real.log_nonneg (by norm_num)
  have hlin : ((Nat.clog 2 (addressBits n + 1) + 1 : ℕ) : ℝ) ≤ M * Real.log X := by
    push_cast
    rw [Real.log_mul (by norm_num) hXpos.ne'] at hclog
    have h1 : B * (1 + Real.log 6) ≤ B * (1 + Real.log 6) * Real.log X :=
      le_mul_of_one_le_right (by positivity) hlogX'
    dsimp only [M]
    linarith only [hclog, hlogX', h1]
  have hs' : M * Real.log X ≤ X ^ ε := by
    apply (le_abs_self _).trans
    simpa only [X, Real.norm_eq_abs, one_mul, abs_of_nonneg (Real.rpow_nonneg hXpos.le ε)] using hs
  exact hlin.trans hs'

theorem walshLogBits_subpower {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop,
      ((Nat.log 2 (addressBits n) + 1 : ℕ) : ℝ) ≤
        (sampleLogWidth n : ℝ) ^ ε := by
  filter_upwards [walshClogBits_subpower hε] with n hn
  have hle : Nat.log 2 (addressBits n) + 1 ≤ Nat.clog 2 (addressBits n + 1) + 1 :=
    Nat.add_le_add_right ((Nat.log_le_clog 2 _).trans (Nat.clog_mono_right 2 (Nat.le_succ _))) 1
  exact (by exact_mod_cast hle : ((Nat.log 2 (addressBits n) + 1 : ℕ) : ℝ) ≤
    ((Nat.clog 2 (addressBits n + 1) + 1 : ℕ) : ℝ)).trans hn

/-- Any fixed polynomial in `walshBatchWidth k + k + 1` is eventually bounded
by `2 ^ k` (hence `O(n)` at `k = addressBits n`). This absorbs the padding,
agenda, and spectral-repair polynomials simultaneously. -/
theorem walshPoly_eventually_le_twoPow (C d : ℕ) :
    ∀ᶠ k : ℕ in atTop, C * (walshBatchWidth k + k + 1) ^ d ≤ 2 ^ k := by
  let M : ℝ := (C : ℝ) * 3 ^ d + 1
  have hM : 0 < M := by dsimp [M]; positivity
  have hsmall := (isLittleO_rpow_exp_pos_mul_atTop (d : ℝ)
    (Real.log_pos (by norm_num : (1 : ℝ) < 2))).bound (show (0 : ℝ) < 1 / M by positivity)
  filter_upwards [eventually_ge_atTop (1 : ℕ),
    walshBatchWidth_pow_subpower 1 (show (0 : ℝ) < 1 by norm_num),
    tendsto_natCast_atTop_atTop.eventually hsmall] with k hk hw hs
  have hw' : walshBatchWidth k ≤ k := by
    have : (walshBatchWidth k : ℝ) ≤ (k : ℝ) := by
      simpa only [pow_one, Real.rpow_one] using hw
    exact_mod_cast this
  have hbase : walshBatchWidth k + k + 1 ≤ 3 * k := by omega
  have hpow : (k : ℝ) ^ d ≤ (1 / M) * (2 : ℝ) ^ k := by
    change ‖(k : ℝ) ^ (d : ℝ)‖ ≤ _ at hs
    simp only [Real.rpow_natCast, Real.exp_mul, Real.exp_log (by norm_num : (0 : ℝ) < 2)] at hs
    change ‖(k : ℝ) ^ d‖ ≤ (1 / M) * ‖(2 : ℝ) ^ k‖ at hs
    rwa [Real.norm_of_nonneg (by positivity : 0 ≤ (k : ℝ) ^ d),
      Real.norm_of_nonneg (by positivity : 0 ≤ (2 : ℝ) ^ k)] at hs
  have hreal : ((C * (walshBatchWidth k + k + 1) ^ d : ℕ) : ℝ) ≤ (2 : ℝ) ^ k := by
    have h1 : ((C * (walshBatchWidth k + k + 1) ^ d : ℕ) : ℝ) ≤ (C : ℝ) * (3 * (k : ℝ)) ^ d := by
      exact_mod_cast Nat.mul_le_mul_left C (Nat.pow_le_pow_left hbase d)
    refine h1.trans ?_
    rw [mul_pow, ← mul_assoc]
    have hCM : (C : ℝ) * 3 ^ d ≤ M := by dsimp [M]; linarith
    calc
      (C : ℝ) * 3 ^ d * (k : ℝ) ^ d
        ≤ M * ((1 / M) * (2 : ℝ) ^ k) :=
          mul_le_mul hCM hpow (by positivity) hM.le
      _ = (2 : ℝ) ^ k := by field_simp
  exact_mod_cast hreal

theorem walshPoly_eventually_linear (C d : ℕ) :
    ∀ᶠ n : ℕ in atTop,
      ((C * (walshBatchWidth (addressBits n) + addressBits n + 1) ^ d : ℕ) : ℝ) ≤
        9696 * (n : ℝ) := by
  filter_upwards [eventually_ge_atTop (2 : ℕ),
    addressBits_tendsto_atTop.eventually (walshPoly_eventually_le_twoPow C d)] with n hn hp
  exact_mod_cast hp.trans (walshTwoPow_le_linear hn)

/-! ## Section 2. Concrete component costs and their asymptotic rates -/

/-- The terminal odd-width parity pass `Odd.time (addressBits n)` fits within
the sharp time envelope. -/
theorem walshOddTime_sharp :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in atTop,
      (Odd.time (addressBits n) : ℝ) ≤ sharpTime C n := by
  refine ⟨9696, by norm_num, ?_⟩
  filter_upwards [eventually_ge_atTop (2 : ℕ),
    walshClogBits_eventually_exp_penalty,
    sharpLogWidth_tendsto.eventually_ge_atTop 1] with n hn hclog hx
  let k := addressBits n
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  have hlog : 1 ≤ (1 + Real.log n) ^ (1 / 2 : ℝ) :=
    Real.one_le_rpow (by linarith [Real.log_nonneg hn']) (by norm_num)
  have hP : 0 ≤ sharpPenalty (sharpLogWidth n) :=
    mul_nonneg (Real.rpow_nonneg (zero_le_one.trans hx) _) (Real.rpow_nonneg (Real.log_nonneg hx) _)
  have hexp : Real.exp (sharpPenalty (sharpLogWidth n)) ≤
      Real.exp (9696 * sharpPenalty (sharpLogWidth n)) :=
    Real.exp_le_exp.mpr (by nlinarith)
  have hvol : (Odd.volume k : ℝ) ≤ 9696 * n := by exact_mod_cast walshOddVolume_le_linear hn
  have htime : Odd.time k = Odd.volume k * (Nat.clog 2 (k + 1) + 1) := by
    unfold Odd.time Odd.volume GridTask.recordCost
    ring
  rw [htime, Nat.cast_mul]
  calc
    (Odd.volume k : ℝ) * ((Nat.clog 2 (k + 1) + 1 : ℕ) : ℝ)
      ≤ (9696 * n) * Real.exp (sharpPenalty (sharpLogWidth n)) :=
        mul_le_mul hvol hclog (Nat.cast_nonneg _) (by positivity)
    _ ≤ (9696 * n * (1 + Real.log n) ^ (1 / 2 : ℝ)) *
          Real.exp (9696 * sharpPenalty (sharpLogWidth n)) :=
        mul_le_mul (le_mul_of_one_le_right (by positivity) hlog) hexp (Real.exp_nonneg _) (by positivity)
    _ = sharpTime 9696 n := by unfold sharpTime; ring

theorem walshShiftCount_le_batch (k : ℕ) : walshShiftCount k ≤ walshBatchWidth k := by
  unfold walshBatchWidth
  exact Nat.le_mul_of_pos_right _ (by positivity)

theorem walshQueryCount_le_batch (k : ℕ) : walshQueryCount k ≤ walshBatchWidth k := by
  have hq : walshQueryCount k ≤ walshQueryCount k ^ 6 := by
    have hpos : 1 ≤ walshQueryCount k := Nat.le_add_right 1 _
    simpa only [pow_one] using Nat.pow_le_pow_right hpos (show 1 ≤ 6 by decide)
  have hshift : 2 ^ walshShiftMoment k ≤ walshShiftCount k := by
    have hdeg : 1 ≤ walshShiftDegree k := by
      unfold walshShiftDegree
      rw [walshQueryCount_clog]
      omega
    unfold walshShiftCount
    exact Nat.pow_le_pow_left (by simpa only [pow_one] using Nat.pow_le_pow_right (by decide : 0 < 2) hdeg) _
  exact hq.trans ((walshQueryCount_pow_six_le k).trans (hshift.trans (walshShiftCount_le_batch k)))

theorem walshRepairBankScale_le_twiceBatch (k : ℕ) :
    walshRepairBankScale k ≤ 2 * walshBatchWidth k := by
  unfold walshRepairBankScale
  have h1 := walshQueryCount_le_batch k
  have h2 := walshShiftCount_le_batch k
  omega

theorem walshRepairChecks_le_batch (k : ℕ) :
    walshRepairChecks k ≤ walshBatchWidth k := by
  unfold walshRepairChecks
  exact (Nat.div_le_self ..).trans (walshShiftCount_le_batch k)

theorem walshCoeffWidth_le_batch (k : ℕ) :
    2 * walshRectangleWordWidth (walshHalfLabels k) + 1 ≤ walshBatchWidth k :=
  walshRectangleCoefficientWidth_le_batch k

/-- Bit-width of one packed multiply-add record at address width `k`. -/
def walshPackedScanWidth (k : ℕ) : ℕ :=
  768 * k + 2 * (2 * walshRectangleWordWidth (walshHalfLabels k) + 1) + 52

/-- Encoded record-stream volume for up to `2 * 2^k` padded records of width `k`. -/
def walshPackedScanVolume (k : ℕ) : ℕ :=
  2 * 2 ^ k * (384 * k + 24) + 1

/-- Reusable workspace for one packed multiply-add scan across up to `2 * 2^k`
records (covering both `walshArrayMulAddStage_bounded` and
`walshChargedRoutePieceDeliveries_bounded`). -/
def walshPackedScanSpace (k : ℕ) : ℕ :=
  11 * walshPackedScanVolume k +
    2 * 2 ^ k * (2 * (2 * walshRectangleWordWidth (walshHalfLabels k) + 1) + 10) +
    16384 * walshPackedScanWidth k

/-- Time for one packed multiply-add scan across up to `2 * 2^k` records. -/
def walshPackedScanTime (k : ℕ) : ℕ :=
  walshPackedScanSpace k +
    2 * 2 ^ k * (16384 * (walshPackedScanWidth k * (2 * walshRectangleWordWidth (walshHalfLabels k) + 1)))

/-- Total scan time across all charged + free rectangles in `walshRectangleSchedule k`. -/
def walshScheduleScanTime (k : ℕ) : ℕ :=
  (walshRectangleSchedule k).length * walshPackedScanTime k

/-- Reusable workspace across the full rectangle schedule, including the stored
rational descriptor film `walshRectangleDescriptorCoefficientBits k`. -/
def walshScheduleScanSpace (k : ℕ) : ℕ :=
  walshPackedScanSpace k + walshRectangleDescriptorCoefficientBits k

/-- Polynomial cost of the spectral check and repair solver at width `k`
(covering `generatedWalshCorrectionFromChecks_bounded` and quadratic-phase scans). -/
def walshSpectralRepairCost (C e k : ℕ) : ℕ :=
  C * (walshRepairBankScale k + walshBatchWidth k * (k + 1) + k + 1) ^ e

theorem walshPackedScanSpace_linear :
    ∃ S : ℝ, 0 ≤ S ∧ ∀ᶠ n : ℕ in atTop,
      (walshPackedScanSpace (addressBits n) : ℝ) ≤ S * (n : ℝ) := by
  refine ⟨140000000000, by positivity, ?_⟩
  filter_upwards [eventually_ge_atTop (2 : ℕ),
    addressBits_tendsto_atTop.eventually walshRectangleCoefficientWidth_fits] with n hn hfit
  let k := addressBits n
  let b := 2 * walshRectangleWordWidth (walshHalfLabels k) + 1
  have hbFit : b ≤ k + 1 := hfit
  have hvol : Odd.volume k ≤ 9696 * n := walshOddVolume_le_linear hn
  have h1 : 1 ≤ Odd.volume k := by
    unfold Odd.volume
    exact Nat.mul_pos (Nat.two_pow_pos k) (Nat.succ_pos k)
  have hkp : k + 1 ≤ Odd.volume k := by
    unfold Odd.volume
    exact Nat.le_mul_of_pos_left _ (Nat.two_pow_pos k)
  have hwidth : walshPackedScanWidth k ≤ 824 * (k + 1) := by
    unfold walshPackedScanWidth
    change 768 * k + 2 * b + 52 ≤ 824 * (k + 1)
    omega
  have hscanVol : walshPackedScanVolume k ≤ 769 * Odd.volume k := by
    have hmul : 2 * 2 ^ k * (384 * k + 24) ≤ 768 * Odd.volume k := by
      unfold Odd.volume
      have : 2 * (384 * k + 24) ≤ 768 * (k + 1) := by omega
      calc
        2 * 2 ^ k * (384 * k + 24) = 2 ^ k * (2 * (384 * k + 24)) := by ring
        _ ≤ 2 ^ k * (768 * (k + 1)) := Nat.mul_le_mul_left _ this
        _ = 768 * (2 ^ k * (k + 1)) := by ring
    unfold walshPackedScanVolume
    omega
  have hpack : 2 * 2 ^ k * (2 * b + 10) ≤ 24 * Odd.volume k := by
    unfold Odd.volume
    have : 2 * (2 * b + 10) ≤ 24 * (k + 1) := by omega
    calc
      2 * 2 ^ k * (2 * b + 10) = 2 ^ k * (2 * (2 * b + 10)) := by ring
      _ ≤ 2 ^ k * (24 * (k + 1)) := Nat.mul_le_mul_left _ this
      _ = 24 * (2 ^ k * (k + 1)) := by ring
  have hspace : walshPackedScanSpace k ≤ 13510000 * Odd.volume k := by
    unfold walshPackedScanSpace
    change 11 * walshPackedScanVolume k + 2 * 2 ^ k * (2 * b + 10) +
      16384 * walshPackedScanWidth k ≤ _
    have h3 : 16384 * walshPackedScanWidth k ≤ 16384 * 824 * Odd.volume k := by
      calc
        16384 * walshPackedScanWidth k ≤ 16384 * (824 * (k + 1)) := Nat.mul_le_mul_left _ hwidth
        _ = 16384 * 824 * (k + 1) := by ring
        _ ≤ 16384 * 824 * Odd.volume k := Nat.mul_le_mul_left _ hkp
    omega
  have htot : walshPackedScanSpace k ≤ 140000000000 * n := by
    have := hspace.trans (Nat.mul_le_mul_left _ hvol)
    omega
  exact_mod_cast htot

theorem walshScheduleScanSpace_linear :
    ∃ S : ℝ, 0 ≤ S ∧ ∀ᶠ n : ℕ in atTop,
      (walshScheduleScanSpace (addressBits n) : ℝ) ≤ S * (n : ℝ) := by
  obtain ⟨S₀, hS₀, hscan⟩ := walshPackedScanSpace_linear
  refine ⟨S₀ + 9696, by positivity, ?_⟩
  filter_upwards [hscan, walshPoly_eventually_linear 2 2] with n hs hpoly
  let k := addressBits n
  have hdesc : walshRectangleDescriptorCoefficientBits k ≤
      2 * (walshBatchWidth k + k + 1) ^ 2 := by
    rw [walshRectangleDescriptorCoefficientBits_eq]
    have h1 := walshRectangleSchedule_length_le_twiceBatch k
    have h2 := walshCoeffWidth_le_batch k
    have h3 : walshBatchWidth k ≤ walshBatchWidth k + k + 1 := by omega
    calc
      (walshRectangleSchedule k).length * (2 * walshRectangleWordWidth (walshHalfLabels k) + 1)
        ≤ (2 * walshBatchWidth k) * walshBatchWidth k := Nat.mul_le_mul h1 h2
      _ = 2 * walshBatchWidth k ^ 2 := by ring
      _ ≤ 2 * (walshBatchWidth k + k + 1) ^ 2 := Nat.mul_le_mul_left 2 (Nat.pow_le_pow_left h3 2)
  have hdescR : (walshRectangleDescriptorCoefficientBits k : ℝ) ≤ 9696 * n :=
    (by exact_mod_cast hdesc : (walshRectangleDescriptorCoefficientBits k : ℝ) ≤
      ((2 * (walshBatchWidth k + k + 1) ^ 2 : ℕ) : ℝ)).trans hpoly
  unfold walshScheduleScanSpace
  push_cast
  linarith only [hs, hdescR]

theorem walshScheduleScanTime_sharp :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in atTop,
      (walshScheduleScanTime (addressBits n) : ℝ) ≤ sharpTime C n := by
  obtain ⟨S₀, hS₀, hscan⟩ := walshPackedScanSpace_linear
  let M : ℝ := 2 * (S₀ + 270000000 * 9696)
  let C : ℝ := max M 1
  have hM : 0 ≤ M := by dsimp [M]; positivity
  have hC : 0 < C := by dsimp [C]; positivity
  refine ⟨C, hC, ?_⟩
  filter_upwards [eventually_ge_atTop (2 : ℕ), hscan,
    addressBits_tendsto_atTop.eventually walshRectangleCoefficientWidth_fits,
    walshBatchWidth_eventually_exp_penalty 2,
    sharpLogWidth_tendsto.eventually_ge_atTop 1] with n hn hs hfit hbatch hx
  let k := addressBits n
  let b := 2 * walshRectangleWordWidth (walshHalfLabels k) + 1
  have hbFit : b ≤ k + 1 := hfit
  have hvol : Odd.volume k ≤ 9696 * n := walshOddVolume_le_linear hn
  have hwidth : walshPackedScanWidth k ≤ 824 * (k + 1) := by
    unfold walshPackedScanWidth
    change 768 * k + 2 * b + 52 ≤ 824 * (k + 1)
    omega
  have hmul : 2 * 2 ^ k * (16384 * walshPackedScanWidth k) ≤ 270000000 * Odd.volume k := by
    unfold Odd.volume
    calc
      2 * 2 ^ k * (16384 * walshPackedScanWidth k)
        ≤ 2 * 2 ^ k * (16384 * (824 * (k + 1))) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hwidth)
      _ = 27000832 * (2 ^ k * (k + 1)) := by ring
      _ ≤ 270000000 * (2 ^ k * (k + 1)) := Nat.mul_le_mul_right _ (by decide)
  have hBpos : (1 : ℝ) ≤ walshBatchWidth k := by
    exact_mod_cast walshBatchWidth_pos k
  have hbB : (b : ℝ) ≤ walshBatchWidth k := by exact_mod_cast walshCoeffWidth_le_batch k
  have hscanTime : (walshPackedScanTime k : ℝ) ≤ (S₀ + 270000000 * 9696) * n * walshBatchWidth k := by
    unfold walshPackedScanTime
    change ((walshPackedScanSpace k + 2 * 2 ^ k * (16384 * (walshPackedScanWidth k * b)) : ℕ) : ℝ) ≤ _
    have hterm : ((2 * 2 ^ k * (16384 * (walshPackedScanWidth k * b)) : ℕ) : ℝ) ≤
        (270000000 * 9696) * n * walshBatchWidth k := by
      rw [show (2 * 2 ^ k * (16384 * (walshPackedScanWidth k * b)) : ℕ) =
          (2 * 2 ^ k * (16384 * walshPackedScanWidth k)) * b by ring, Nat.cast_mul]
      have h2nat : 2 * 2 ^ k * (16384 * walshPackedScanWidth k) ≤ 270000000 * 9696 * n := by
        have := hmul.trans (Nat.mul_le_mul_left _ hvol)
        linarith
      have h2 : ((2 * 2 ^ k * (16384 * walshPackedScanWidth k) : ℕ) : ℝ) ≤ 270000000 * 9696 * n := by
        exact_mod_cast h2nat
      exact mul_le_mul h2 hbB (Nat.cast_nonneg _) (by positivity)
    rw [Nat.cast_add]
    have hsB : (walshPackedScanSpace k : ℝ) ≤ S₀ * n * walshBatchWidth k :=
      hs.trans (le_mul_of_one_le_right (by positivity) hBpos)
    linarith only [hsB, hterm]
  have hlen : ((walshRectangleSchedule k).length : ℝ) ≤ 2 * walshBatchWidth k := by
    exact_mod_cast walshRectangleSchedule_length_le_twiceBatch k
  have hP : 0 ≤ sharpPenalty (sharpLogWidth n) :=
    mul_nonneg (Real.rpow_nonneg (zero_le_one.trans hx) _) (Real.rpow_nonneg (Real.log_nonneg hx) _)
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  have hlog : 1 ≤ (1 + Real.log n) ^ (1 / 2 : ℝ) :=
    Real.one_le_rpow (by linarith [Real.log_nonneg hn']) (by norm_num)
  have hexp : Real.exp (sharpPenalty (sharpLogWidth n)) ≤
      Real.exp (C * sharpPenalty (sharpLogWidth n)) :=
    Real.exp_le_exp.mpr (le_mul_of_one_le_left hP (le_max_right M 1))
  unfold walshScheduleScanTime
  rw [Nat.cast_mul]
  calc
    ((walshRectangleSchedule k).length : ℝ) * (walshPackedScanTime k : ℝ)
      ≤ (2 * walshBatchWidth k) * ((S₀ + 270000000 * 9696) * n * walshBatchWidth k) :=
        mul_le_mul hlen hscanTime (Nat.cast_nonneg _) (by positivity)
    _ = M * n * ((walshBatchWidth k ^ 2 : ℕ) : ℝ) := by
        dsimp only [M]; push_cast; ring
    _ ≤ C * n * Real.exp (sharpPenalty (sharpLogWidth n)) :=
        mul_le_mul (mul_le_mul_of_nonneg_right (le_max_left M 1) (Nat.cast_nonneg _))
          hbatch (by positivity) (by positivity)
    _ ≤ (C * n * (1 + Real.log n) ^ (1 / 2 : ℝ)) *
          Real.exp (C * sharpPenalty (sharpLogWidth n)) :=
        mul_le_mul (le_mul_of_one_le_right (by positivity) hlog) hexp (Real.exp_nonneg _) (by positivity)
    _ = sharpTime C n := by unfold sharpTime; ring

theorem walshSpectralRepairCost_linear (C e : ℕ) :
    ∃ S : ℝ, 0 ≤ S ∧ ∀ᶠ n : ℕ in atTop,
      (walshSpectralRepairCost C e (addressBits n) : ℝ) ≤ S * (n : ℝ) := by
  refine ⟨9696, by positivity, ?_⟩
  filter_upwards [walshPoly_eventually_linear (C * 3 ^ e) (2 * e)] with n hpoly
  let k := addressBits n
  have hbase : walshRepairBankScale k + walshBatchWidth k * (k + 1) + k + 1 ≤
      3 * (walshBatchWidth k + k + 1) ^ 2 := by
    have h1 := walshRepairBankScale_le_twiceBatch k
    have h2 : walshBatchWidth k ≤ (walshBatchWidth k + k + 1) ^ 2 := by
      have : 1 ≤ walshBatchWidth k + k + 1 := by omega
      calc
        walshBatchWidth k ≤ walshBatchWidth k + k + 1 := by omega
        _ ≤ (walshBatchWidth k + k + 1) ^ 2 := by
          simpa only [pow_one] using Nat.pow_le_pow_right this (show 1 ≤ 2 by decide)
    have h3 : walshBatchWidth k * (k + 1) ≤ (walshBatchWidth k + k + 1) ^ 2 := by
      rw [pow_two]
      exact Nat.mul_le_mul (by omega) (by omega)
    have h4 : k + 1 ≤ (walshBatchWidth k + k + 1) ^ 2 := by
      have : 1 ≤ walshBatchWidth k + k + 1 := by omega
      calc
        k + 1 ≤ walshBatchWidth k + k + 1 := by omega
        _ ≤ (walshBatchWidth k + k + 1) ^ 2 := by
          simpa only [pow_one] using Nat.pow_le_pow_right this (show 1 ≤ 2 by decide)
    nlinarith only [h1, h2, h3, h4]
  have hpow : walshSpectralRepairCost C e k ≤
      (C * 3 ^ e) * (walshBatchWidth k + k + 1) ^ (2 * e) := by
    unfold walshSpectralRepairCost
    calc
      C * (walshRepairBankScale k + walshBatchWidth k * (k + 1) + k + 1) ^ e
        ≤ C * (3 * (walshBatchWidth k + k + 1) ^ 2) ^ e :=
          Nat.mul_le_mul_left C (Nat.pow_le_pow_left hbase e)
      _ = (C * 3 ^ e) * (walshBatchWidth k + k + 1) ^ (2 * e) := by
          rw [mul_pow, ← pow_mul, mul_assoc]
  exact (by exact_mod_cast hpow : (walshSpectralRepairCost C e k : ℝ) ≤
    (((C * 3 ^ e) * (walshBatchWidth k + k + 1) ^ (2 * e) : ℕ) : ℝ)).trans hpoly

/-! ## Section 3. General sharp-time and `k^(1/6)`-space combinators -/

/-- Multiply any `sharpTime`-bounded clock by fixed powers of
`Nat.log 2 (addressBits n) + 1`, `walshBatchWidth (addressBits n)`, and
`(walshRectangleSchedule (addressBits n)).length` without leaving the
`sharpTime` envelope. -/
theorem walshSharpTime_of_multiplier (f : ℕ → ℕ) {M C : ℝ} (hM : 0 ≤ M) (hC : 0 < C)
    (r d s : ℕ)
    (hf : ∀ᶠ n : ℕ in atTop,
      (f n : ℝ) ≤ M * ((Nat.log 2 (addressBits n) + 1 : ℕ) : ℝ) ^ r *
        ((walshBatchWidth (addressBits n) : ℕ) : ℝ) ^ d *
        ((walshRectangleSchedule (addressBits n)).length : ℝ) ^ s *
        sharpTime C n) :
    ∃ D : ℝ, 0 < D ∧ ∀ᶠ n : ℕ in atTop, (f n : ℝ) ≤ sharpTime D n := by
  let D : ℝ := max (M * C) (C + r + 2) + 1
  have hD : 0 < D := by
    have : 0 ≤ max (M * C) (C + r + 2) := (by positivity : 0 ≤ M * C).trans (le_max_left ..)
    dsimp [D]
    linarith
  refine ⟨D, hD, ?_⟩
  filter_upwards [hf, walshLogBits_eventually_exp_penalty,
    walshBatchWidth_eventually_exp_penalty d,
    walshRectangleSchedule_eventually_exp_penalty s,
    sharpLogWidth_tendsto.eventually_ge_atTop 1,
    eventually_ge_atTop (1 : ℕ)] with n hfn hlog hbatch hsched hx hn
  let P := sharpPenalty (sharpLogWidth n)
  have hP : 0 ≤ P :=
    mul_nonneg (Real.rpow_nonneg (zero_le_one.trans hx) _) (Real.rpow_nonneg (Real.log_nonneg hx) _)
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hln : 0 ≤ 1 + Real.log n := by linarith [Real.log_nonneg hn']
  have hlogr : ((Nat.log 2 (addressBits n) + 1 : ℕ) : ℝ) ^ r ≤ Real.exp (r * P) := by
    rw [Real.exp_nat_mul]
    exact pow_le_pow_left₀ (Nat.cast_nonneg _) hlog r
  have hbatch' : ((walshBatchWidth (addressBits n) : ℕ) : ℝ) ^ d ≤ Real.exp P := by
    simpa only [Nat.cast_pow] using hbatch
  have hsched' : ((walshRectangleSchedule (addressBits n)).length : ℝ) ^ s ≤ Real.exp P := by
    simpa only [Nat.cast_pow] using hsched
  have hMC : M * C ≤ D := by
    have : M * C ≤ max (M * C) (C + r + 2) := le_max_left ..
    dsimp [D]; linarith
  have hCD : C + r + 2 ≤ D := by
    have : C + r + 2 ≤ max (M * C) (C + r + 2) := le_max_right ..
    dsimp [D]; linarith
  have hexp : Real.exp (r * P) * Real.exp P * Real.exp P * Real.exp (C * P) ≤ Real.exp (D * P) := by
    rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
    apply Real.exp_le_exp.mpr
    have hcoeff : (r : ℝ) + 1 + 1 + C ≤ D := by linarith
    nlinarith only [hcoeff, hP]
  refine hfn.trans ?_
  calc
    M * ((Nat.log 2 (addressBits n) + 1 : ℕ) : ℝ) ^ r *
      ((walshBatchWidth (addressBits n) : ℕ) : ℝ) ^ d *
      ((walshRectangleSchedule (addressBits n)).length : ℝ) ^ s * sharpTime C n
      ≤ M * Real.exp (r * P) * Real.exp P * Real.exp P * sharpTime C n := by
        have h1 := mul_le_mul_of_nonneg_left hlogr hM
        have h2 := mul_le_mul h1 hbatch' (by positivity) (by positivity)
        have h3 := mul_le_mul h2 hsched' (by positivity) (by positivity)
        exact mul_le_mul_of_nonneg_right h3 (by unfold sharpTime; positivity)
    _ = (M * C) * n * (1 + Real.log n) ^ (1 / 2 : ℝ) *
          (Real.exp (r * P) * Real.exp P * Real.exp P * Real.exp (C * P)) := by
        unfold sharpTime P; ring
    _ ≤ D * n * (1 + Real.log n) ^ (1 / 2 : ℝ) * Real.exp (D * P) := by
        apply mul_le_mul _ hexp (by positivity) (by positivity)
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hMC (Nat.cast_nonneg _))
          (Real.rpow_nonneg hln _)
    _ = sharpTime D n := rfl

/-- Multiply any `n * (2 + addressBits n)^(1/12)` workspace bound by fixed
powers of `Nat.log 2 (addressBits n) + 1`, `walshBatchWidth (addressBits n)`,
and `(walshRectangleSchedule (addressBits n)).length`, fitting cleanly inside
`S * n * (sampleLogWidth n)^(1/6 : ℝ)`. -/
theorem walshSpace_of_multiplier (room : ℕ → ℕ) {M : ℝ} (hM : 0 ≤ M)
    (r d s : ℕ)
    (hr : ∀ᶠ n : ℕ in atTop,
      (room n : ℝ) ≤ M * ((Nat.log 2 (addressBits n) + 1 : ℕ) : ℝ) ^ r *
        ((walshBatchWidth (addressBits n) : ℕ) : ℝ) ^ d *
        ((walshRectangleSchedule (addressBits n)).length : ℝ) ^ s *
        (n : ℝ) * (2 + (addressBits n : ℝ)) ^ (1 / 12 : ℝ)) :
    ∃ S : ℝ, 0 ≤ S ∧ ∀ᶠ n : ℕ in atTop,
      (room n : ℝ) ≤ S * (n : ℝ) * (sampleLogWidth n : ℝ) ^ (1 / 6 : ℝ) := by
  refine ⟨6 * M, by positivity, ?_⟩
  let ε : ℝ := 1 / (36 * (r + 1 : ℝ))
  have hε : 0 < ε := by dsimp [ε]; positivity
  filter_upwards [hr, eventually_ge_atTop (2 : ℕ),
    sampleLogWidth_tendsto.eventually_ge_atTop 1,
    walshLogBits_subpower hε,
    walshBatchWidth_at_addressBits_subpower d (show (0 : ℝ) < 1 / 36 by norm_num),
    walshRectangleSchedule_at_addressBits_subpower s (show (0 : ℝ) < 1 / 36 by norm_num)]
    with n hroom hn hX hlog hbatch hsched
  let X : ℝ := sampleLogWidth n
  have hX1 : (1 : ℝ) ≤ X := by dsimp only [X]; exact_mod_cast hX
  have hXpos : 0 < X := zero_lt_one.trans_le hX1
  have hlogr : ((Nat.log 2 (addressBits n) + 1 : ℕ) : ℝ) ^ r ≤ X ^ (1 / 36 : ℝ) := by
    calc
      ((Nat.log 2 (addressBits n) + 1 : ℕ) : ℝ) ^ r
        ≤ (X ^ ε) ^ r := pow_le_pow_left₀ (Nat.cast_nonneg _) hlog r
      _ = X ^ (ε * (r : ℝ)) := by rw [← Real.rpow_natCast, ← Real.rpow_mul hXpos.le]
      _ ≤ X ^ (1 / 36 : ℝ) := by
          apply Real.rpow_le_rpow_of_exponent_le hX1
          dsimp [ε]
          have hr1 : (0 : ℝ) < (r : ℝ) + 1 := by positivity
          rw [div_mul_eq_mul_div, one_mul, div_le_div_iff₀ (by positivity) (by norm_num)]
          nlinarith
  have hbatch' : ((walshBatchWidth (addressBits n) : ℕ) : ℝ) ^ d ≤ X ^ (1 / 36 : ℝ) := by
    simpa only [Nat.cast_pow] using hbatch
  have hsched' : ((walshRectangleSchedule (addressBits n)).length : ℝ) ^ s ≤ X ^ (1 / 36 : ℝ) := by
    simpa only [Nat.cast_pow] using hsched
  have h12 : (2 + (addressBits n : ℝ)) ^ (1 / 12 : ℝ) ≤ 6 * X ^ (1 / 12 : ℝ) := by
    have hk : (2 + (addressBits n : ℝ)) ≤ 6 * X := by
      dsimp only [X]
      exact_mod_cast addressBits_le_six_sampleLogWidth hn
    calc
      (2 + (addressBits n : ℝ)) ^ (1 / 12 : ℝ)
        ≤ (6 * X) ^ (1 / 12 : ℝ) := Real.rpow_le_rpow (by positivity) hk (by norm_num)
      _ = (6 : ℝ) ^ (1 / 12 : ℝ) * X ^ (1 / 12 : ℝ) := Real.mul_rpow (by norm_num) hXpos.le
      _ ≤ 6 * X ^ (1 / 12 : ℝ) := by
          apply mul_le_mul_of_nonneg_right _ (by positivity)
          simpa only [Real.rpow_one] using
            Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 6) (by norm_num : (1 / 12 : ℝ) ≤ 1)
  have hexp : X ^ (1 / 36 : ℝ) * X ^ (1 / 36 : ℝ) * X ^ (1 / 36 : ℝ) * X ^ (1 / 12 : ℝ) =
      X ^ (1 / 6 : ℝ) := by
    rw [← Real.rpow_add hXpos, ← Real.rpow_add hXpos, ← Real.rpow_add hXpos]
    congr 1
    norm_num
  refine hroom.trans ?_
  calc
    M * ((Nat.log 2 (addressBits n) + 1 : ℕ) : ℝ) ^ r *
      ((walshBatchWidth (addressBits n) : ℕ) : ℝ) ^ d *
      ((walshRectangleSchedule (addressBits n)).length : ℝ) ^ s *
      (n : ℝ) * (2 + (addressBits n : ℝ)) ^ (1 / 12 : ℝ)
      ≤ M * X ^ (1 / 36 : ℝ) * X ^ (1 / 36 : ℝ) * X ^ (1 / 36 : ℝ) *
          (n : ℝ) * (6 * X ^ (1 / 12 : ℝ)) := by
        have h1 := mul_le_mul_of_nonneg_left hlogr hM
        have h2 := mul_le_mul h1 hbatch' (by positivity) (by positivity)
        have h3 := mul_le_mul h2 hsched' (by positivity) (by positivity)
        have h4 := mul_le_mul_of_nonneg_right h3 (Nat.cast_nonneg n)
        exact mul_le_mul h4 h12 (by positivity) (by positivity)
    _ = 6 * M * (n : ℝ) *
          (X ^ (1 / 36 : ℝ) * X ^ (1 / 36 : ℝ) * X ^ (1 / 36 : ℝ) * X ^ (1 / 12 : ℝ)) := by ring
    _ = 6 * M * (n : ℝ) * X ^ (1 / 6 : ℝ) := by rw [hexp]

/-! ## Section 4. Concrete grouped Walsh clock, arena, and main rate theorem -/

/-- Concrete workspace budget for the grouped Walsh layer at input width `n`:
combines the `InterchangeProgram` routing arena, the full rectangle-schedule
packed scan workspace, spectral check/repair workspace, padding/agenda
polynomials, and odd-width parity volume, scaled by a recursion-stack factor
of `(Nat.log 2 k + 1) * walshBatchWidth k ^ stackPow`. -/
noncomputable def walshGroupedRoom (p : InterchangeProgram)
    (padC padDeg repairC repairDeg stackPow : ℕ) (n : ℕ) : ℕ :=
  let k := addressBits n
  let stack := (Nat.log 2 k + 1) * walshBatchWidth k ^ stackPow
  let base :=
    permutationArena p n +
      walshScheduleScanSpace k +
      walshSpectralRepairCost repairC repairDeg k +
      padC * (walshBatchWidth k + k + 1) ^ padDeg +
      Odd.volume k
  stack * base

/-- Concrete time budget for the grouped Walsh layer at input width `n`:
combines the `InterchangeProgram` routing time, the full charged+free rectangle
schedule packed scan time, spectral check/repair cost, padding/agenda
polynomials, and terminal odd-width parity pass, scaled by a recursion-sweep
factor of `(Nat.log 2 k + 1) * walshBatchWidth k ^ stackPow`. -/
noncomputable def walshGroupedTick (p : InterchangeProgram)
    (padC padDeg repairC repairDeg stackPow : ℕ) (n : ℕ) : ℕ :=
  let k := addressBits n
  let sweep := (Nat.log 2 k + 1) * walshBatchWidth k ^ stackPow
  let base :=
    p.time k +
      fourierRowClock (fourierBatchClock p) (permutationArena p) n +
      walshScheduleScanTime k +
      walshSpectralRepairCost repairC repairDeg k +
      padC * (walshBatchWidth k + k + 1) ^ padDeg +
      Odd.time k
  sweep * base

/-- Both asymptotic rate contracts required by `emittedWalshGrouped` hold for
`walshGroupedTick` and `walshGroupedRoom` at arbitrary polynomial degrees and
stack depth exponent. -/
theorem walshGroupedRates (p : InterchangeProgram)
    (padC padDeg repairC repairDeg stackPow : ℕ) :
    (∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in atTop,
      (walshGroupedTick p padC padDeg repairC repairDeg stackPow n : ℝ) ≤ sharpTime C n) ∧
    (∃ S : ℝ, 0 ≤ S ∧ ∀ᶠ n : ℕ in atTop,
      (walshGroupedRoom p padC padDeg repairC repairDeg stackPow n : ℝ) ≤
        S * (n : ℝ) * (sampleLogWidth n : ℝ) ^ (1 / 6 : ℝ)) := by
  constructor
  · obtain ⟨C₁, hC₁, hperm⟩ := permutationClocks_sharp p
    obtain ⟨C₂, hC₂, hscan⟩ := walshScheduleScanTime_sharp
    obtain ⟨S₃, hS₃, hrep⟩ := walshSpectralRepairCost_linear repairC repairDeg
    obtain ⟨C₄, hC₄, hodd⟩ := walshOddTime_sharp
    let C₀ : ℝ := max (max C₁ C₂) (max C₄ 1)
    have hC₀ : 0 < C₀ := by
      have : (1 : ℝ) ≤ C₀ := (le_max_right C₄ 1).trans (le_max_right ..)
      linarith
    have hC₁le : C₁ ≤ C₀ := (le_max_left ..).trans (le_max_left ..)
    have hC₂le : C₂ ≤ C₀ := (le_max_right ..).trans (le_max_left ..)
    have hC₄le : C₄ ≤ C₀ := (le_max_left ..).trans (le_max_right ..)
    have h1le : (1 : ℝ) ≤ C₀ := (le_max_right ..).trans (le_max_right ..)
    let M : ℝ := 4 + S₃ + 9696
    have hM : 0 ≤ M := by dsimp [M]; positivity
    apply walshSharpTime_of_multiplier
      (walshGroupedTick p padC padDeg repairC repairDeg stackPow) hM hC₀ 1 stackPow 0
    filter_upwards [hperm, hscan, hrep, hodd,
      walshPoly_eventually_linear padC padDeg,
      eventually_ge_atTop (1 : ℕ),
      sharpLogWidth_tendsto.eventually_ge_atTop 1] with n hp hs hr ho hpad hn hx
    have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
    have hP : 0 ≤ sharpPenalty (sharpLogWidth n) :=
      mul_nonneg (Real.rpow_nonneg (zero_le_one.trans hx) _) (Real.rpow_nonneg (Real.log_nonneg hx) _)
    have hnSharp : (n : ℝ) ≤ sharpTime C₀ n := by
      have h1 : 1 ≤ (1 + Real.log n) ^ (1 / 2 : ℝ) :=
        Real.one_le_rpow (by linarith [Real.log_nonneg hn']) (by norm_num)
      have h2 : 1 ≤ Real.exp (C₀ * sharpPenalty (sharpLogWidth n)) :=
        Real.one_le_exp (mul_nonneg hC₀.le hP)
      unfold sharpTime
      calc
        (n : ℝ) = 1 * n * 1 * 1 := by ring
        _ ≤ C₀ * n * (1 + Real.log n) ^ (1 / 2 : ℝ) *
            Real.exp (C₀ * sharpPenalty (sharpLogWidth n)) := by gcongr
    have hT1 : (p.time (addressBits n) : ℝ) ≤ sharpTime C₀ n :=
      hp.2.2.2.2.trans (sharpTime_le_of_const_le hC₁.le hC₁le hn hx)
    have hT2 : (fourierRowClock (fourierBatchClock p) (permutationArena p) n : ℝ) ≤ sharpTime C₀ n :=
      hp.2.1.trans (sharpTime_le_of_const_le hC₁.le hC₁le hn hx)
    have hT3 : (walshScheduleScanTime (addressBits n) : ℝ) ≤ sharpTime C₀ n :=
      hs.trans (sharpTime_le_of_const_le hC₂.le hC₂le hn hx)
    have hT4 : (walshSpectralRepairCost repairC repairDeg (addressBits n) : ℝ) ≤ S₃ * sharpTime C₀ n :=
      hr.trans (mul_le_mul_of_nonneg_left hnSharp hS₃)
    have hT5 : ((padC * (walshBatchWidth (addressBits n) + addressBits n + 1) ^ padDeg : ℕ) : ℝ) ≤
        9696 * sharpTime C₀ n :=
      hpad.trans (mul_le_mul_of_nonneg_left hnSharp (by norm_num))
    have hT6 : (Odd.time (addressBits n) : ℝ) ≤ sharpTime C₀ n :=
      ho.trans (sharpTime_le_of_const_le hC₄.le hC₄le hn hx)
    have hbase : ((p.time (addressBits n) +
        fourierRowClock (fourierBatchClock p) (permutationArena p) n +
        walshScheduleScanTime (addressBits n) +
        walshSpectralRepairCost repairC repairDeg (addressBits n) +
        padC * (walshBatchWidth (addressBits n) + addressBits n + 1) ^ padDeg +
        Odd.time (addressBits n) : ℕ) : ℝ) ≤ M * sharpTime C₀ n := by
      push_cast only [Nat.cast_add]
      dsimp only [M]
      linarith only [hT1, hT2, hT3, hT4, hT5, hT6]
    unfold walshGroupedTick
    simp only [pow_one, pow_zero, mul_one]
    rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_pow]
    calc
      ((Nat.log 2 (addressBits n) + 1 : ℕ) : ℝ) *
        ((walshBatchWidth (addressBits n) : ℕ) : ℝ) ^ stackPow * _
        ≤ ((Nat.log 2 (addressBits n) + 1 : ℕ) : ℝ) *
            ((walshBatchWidth (addressBits n) : ℕ) : ℝ) ^ stackPow *
            (M * sharpTime C₀ n) :=
          mul_le_mul_of_nonneg_left hbase (by positivity)
      _ = M * ((Nat.log 2 (addressBits n) + 1 : ℕ) : ℝ) *
            ((walshBatchWidth (addressBits n) : ℕ) : ℝ) ^ stackPow * sharpTime C₀ n := by ring
  · obtain ⟨S₁, hS₁, harena⟩ := permutationArena_rate p
    obtain ⟨S₂, hS₂, hscan⟩ := walshScheduleScanSpace_linear
    obtain ⟨S₃, hS₃, hrep⟩ := walshSpectralRepairCost_linear repairC repairDeg
    let M : ℝ := S₁ + S₂ + S₃ + 9696 + 9696
    have hM : 0 ≤ M := by dsimp [M]; positivity
    apply walshSpace_of_multiplier
      (walshGroupedRoom p padC padDeg repairC repairDeg stackPow) hM 1 stackPow 0
    filter_upwards [harena, hscan, hrep, walshPoly_eventually_linear padC padDeg,
      eventually_ge_atTop (2 : ℕ)] with n ha hs hr hpad hn
    let A : ℝ := (2 + (addressBits n : ℝ)) ^ (1 / 12 : ℝ)
    have hA : 1 ≤ A := Real.one_le_rpow (by linarith [Nat.cast_nonneg (α := ℝ) (addressBits n)]) (by norm_num)
    have hnA : (n : ℝ) ≤ (n : ℝ) * A := le_mul_of_one_le_right (Nat.cast_nonneg n) hA
    have hR1 : (permutationArena p n : ℝ) ≤ S₁ * n * A := ha
    have hR2 : (walshScheduleScanSpace (addressBits n) : ℝ) ≤ S₂ * n * A :=
      hs.trans (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hnA hS₂)
    have hR3 : (walshSpectralRepairCost repairC repairDeg (addressBits n) : ℝ) ≤ S₃ * n * A :=
      hr.trans (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hnA hS₃)
    have hR4 : ((padC * (walshBatchWidth (addressBits n) + addressBits n + 1) ^ padDeg : ℕ) : ℝ) ≤
        9696 * n * A :=
      hpad.trans (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hnA (by norm_num))
    have hR5 : (Odd.volume (addressBits n) : ℝ) ≤ 9696 * n * A :=
      (by exact_mod_cast walshOddVolume_le_linear hn : (Odd.volume (addressBits n) : ℝ) ≤ 9696 * n).trans
        (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hnA (by norm_num))
    have hbase : ((permutationArena p n +
        walshScheduleScanSpace (addressBits n) +
        walshSpectralRepairCost repairC repairDeg (addressBits n) +
        padC * (walshBatchWidth (addressBits n) + addressBits n + 1) ^ padDeg +
        Odd.volume (addressBits n) : ℕ) : ℝ) ≤ M * n * A := by
      push_cast only [Nat.cast_add]
      dsimp only [M]
      linarith only [hR1, hR2, hR3, hR4, hR5]
    unfold walshGroupedRoom
    simp only [pow_one, pow_zero, mul_one]
    rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_pow]
    calc
      ((Nat.log 2 (addressBits n) + 1 : ℕ) : ℝ) *
        ((walshBatchWidth (addressBits n) : ℕ) : ℝ) ^ stackPow * _
        ≤ ((Nat.log 2 (addressBits n) + 1 : ℕ) : ℝ) *
            ((walshBatchWidth (addressBits n) : ℕ) : ℝ) ^ stackPow *
            (M * (n : ℝ) * A) :=
          mul_le_mul_of_nonneg_left hbase (by positivity)
      _ = M * ((Nat.log 2 (addressBits n) + 1 : ℕ) : ℝ) *
            ((walshBatchWidth (addressBits n) : ℕ) : ℝ) ^ stackPow * (n : ℝ) * A := by ring

/-- Pointwise comparison adapter: any concrete `tick`/`room` eventually bounded
by constant multiples of `walshGroupedTick`/`walshGroupedRoom` immediately
satisfies the exact `emittedWalshGrouped` rate goals. -/
theorem walshGroupedRates_of_le (p : InterchangeProgram)
    (padC padDeg repairC repairDeg stackPow : ℕ)
    (tick room : ℕ → ℕ) (Kₜ Kₛ : ℕ)
    (ht : ∀ᶠ n : ℕ in atTop,
      tick n ≤ Kₜ * walshGroupedTick p padC padDeg repairC repairDeg stackPow n)
    (hs : ∀ᶠ n : ℕ in atTop,
      room n ≤ Kₛ * walshGroupedRoom p padC padDeg repairC repairDeg stackPow n) :
    (∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in atTop, (tick n : ℝ) ≤ sharpTime C n) ∧
    (∃ S : ℝ, 0 ≤ S ∧ ∀ᶠ n : ℕ in atTop,
      (room n : ℝ) ≤ S * (n : ℝ) * (sampleLogWidth n : ℝ) ^ (1 / 6 : ℝ)) := by
  obtain ⟨⟨C, hC, htime⟩, ⟨S, hS, hspace⟩⟩ :=
    walshGroupedRates p padC padDeg repairC repairDeg stackPow
  constructor
  · apply walshSharpTime_of_multiplier tick (Nat.cast_nonneg Kₜ) hC 0 0 0
    filter_upwards [ht, htime] with n hle hb
    simp only [pow_zero, mul_one]
    have hle' : (tick n : ℝ) ≤ (Kₜ : ℝ) * (walshGroupedTick p padC padDeg repairC repairDeg stackPow n : ℝ) := by
      exact_mod_cast hle
    exact hle'.trans (mul_le_mul_of_nonneg_left hb (Nat.cast_nonneg Kₜ))
  · refine ⟨(Kₛ : ℝ) * S, by positivity, ?_⟩
    filter_upwards [hs, hspace] with n hle hb
    have hle' : (room n : ℝ) ≤ (Kₛ : ℝ) * (walshGroupedRoom p padC padDeg repairC repairDeg stackPow n : ℝ) := by
      exact_mod_cast hle
    exact hle'.trans (by
      calc
        (Kₛ : ℝ) * (walshGroupedRoom p padC padDeg repairC repairDeg stackPow n : ℝ)
          ≤ (Kₛ : ℝ) * (S * (n : ℝ) * (sampleLogWidth n : ℝ) ^ (1 / 6 : ℝ)) :=
            mul_le_mul_of_nonneg_left hb (Nat.cast_nonneg Kₛ)
        _ = (Kₛ : ℝ) * S * (n : ℝ) * (sampleLogWidth n : ℝ) ^ (1 / 6 : ℝ) := by ring)

#print axioms walshBatchWidth_eventually_exp_penalty
#print axioms walshRectangleSchedule_eventually_exp_penalty
#print axioms walshBatchWidth_at_addressBits_subpower
#print axioms walshRectangleSchedule_at_addressBits_subpower
#print axioms walshScheduleScanTime_sharp
#print axioms walshScheduleScanSpace_linear
#print axioms walshSpectralRepairCost_linear
#print axioms walshSharpTime_of_multiplier
#print axioms walshSpace_of_multiplier
#print axioms walshGroupedRates
#print axioms walshGroupedRates_of_le

end AdaptiveTape.MultiplierWorkDraft
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
