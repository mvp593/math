/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveWalshVisitRootClamped
import AdaptiveSharperLedger

/-! # Walsh batch width absorbed by the sharp visit penalty

Direct `k`-parameter version of the argument in
`AdaptiveTape.MultiplierWorkDraft.walshBatchWidth_eventually_exp_penalty`
(`AdaptiveWalshEmittedRates`), with the dyadic exponent bound from
`AdaptiveWalshWidthBudget`, and the target
`AdaptiveTape.adaptiveSharpTargetPenalty` from `AdaptiveSharperLedger`.

Let `y = Real.log (2 + k)`, so the penalty is
`y ^ (5/6) * Real.log (2 + y) ^ (1/3)`.  The dyadic exponent `b` of
`walshBatchWidth k` satisfies `b ≤ 224 * (Nat.clog 2 (2 + k)) ^ (4/5)`
and `Nat.clog 2 (2 + k) ≤ 3 * B * y` with `B = 1 + (log 2)⁻¹`.
Hence every fixed power `b * d * log 2` is eventually at most a fixed
multiple (`C`) of the penalty, since `4/5 < 5/6`: taking
`C = 224 * (3 * B) * d * log 2 + 1`, eventually
`224 * (3 * B) * d * log 2 ≤ y ^ (1/30)`, so
`y ^ (1/30) * y ^ (4/5) = y ^ (5/6) ≤ C * y ^ (5/6) * log(2+y)^(1/3)`
once `log (2 + y) ≥ 1`. -/

namespace AdaptiveTape.SharedExecution.VisitSplice.Root

open Filter
open OAI.Computability.NearSquareRoot

theorem walshBatchWidth_pow_eventually_exp_adaptiveSharpTargetPenalty (d : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ k : ℕ in atTop,
      ((walshBatchWidth k : ℝ)) ^ d ≤
        Real.exp (C * AdaptiveTape.adaptiveSharpTargetPenalty (Real.log (2 + (k : ℝ)))) := by
  let B : ℝ := 1 + (Real.log 2)⁻¹
  let C₀ : ℝ := 224 * (3 * B) * d * Real.log 2
  refine ⟨C₀ + 1, by positivity, ?_⟩
  have hl₂ : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hB : 0 < B := by dsimp [B]; positivity
  have hC₀ : 0 ≤ C₀ := by dsimp [C₀]; positivity
  have h3B : 1 ≤ 3 * B := by dsimp [B]; linarith [inv_nonneg.mpr hl₂.le]
  have hy : Filter.Tendsto (fun k : ℕ => Real.log (2 + (k : ℝ))) Filter.atTop Filter.atTop :=
    Real.tendsto_log_atTop.comp
      (tendsto_atTop_add_const_left _ 2 tendsto_natCast_atTop_atTop)
  have hlarge := (tendsto_rpow_atTop (show (0 : ℝ) < 1 / 30 by norm_num)).comp hy
  filter_upwards [eventually_ge_atTop (2 : ℕ), hy.eventually_ge_atTop 1,
    (Real.tendsto_log_atTop.comp hy).eventually_ge_atTop 0,
    hlarge.eventually_ge_atTop C₀] with k hk hy1 hly hroot
  let y := Real.log (2 + (k : ℝ))
  have hy0 : 0 < y := zero_lt_one.trans_le hy1
  have hk' : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have hlog2y : (1 : ℝ) ≤ y := hy1
  have hloglog : Real.log (2 + y) ≥ 1 := by
    have h1 : Real.exp 1 ≤ 2 + y :=
      (Real.exp_one_lt_three.le).trans (by linarith)
    have := Real.log_le_log (Real.exp_pos 1) h1
    rwa [Real.log_exp] at this
  -- Local copy of the private `walshBatchExponent_le` from
  -- `AdaptiveWalshWidthBudget`, proved from its public inputs:
  -- `AdaptiveTape.walshBatchWidth_dyadic`,
  -- `AdaptiveTape.walshQueryExponent_fifthPower`,
  -- `AdaptiveTape.walshQueryCount_clog`.
  obtain ⟨b, eq, hbound⟩ : ∃ b : ℕ, AdaptiveTape.walshBatchWidth k = 2 ^ b ∧
      (b : ℝ) ≤ 224 * (Nat.clog 2 (2 + k) : ℝ) ^ (4 / 5 : ℝ) := by
    obtain ⟨b, eq, hb⟩ := AdaptiveTape.walshBatchWidth_dyadic k
    let e : ℝ := AdaptiveTape.walshQueryExponent k
    let x : ℝ := Nat.clog 2 (2 + k)
    have he : 1 ≤ e := by
      dsimp only [e]
      exact_mod_cast (show 1 ≤ AdaptiveTape.walshQueryExponent k from Nat.two_pow_pos _)
    have expFit : e ^ 5 ≤ 4 * x ^ 2 := by
      dsimp only [e, x]
      exact_mod_cast (AdaptiveTape.walshQueryExponent_fifthPower k).2
    have hsquare : e ^ 2 ≤ 4 * x ^ (4 / 5 : ℝ) := by
      have h := Real.rpow_le_rpow (by positivity : 0 ≤ e ^ 5) expFit
        (by norm_num : 0 ≤ (2 / 5 : ℝ))
      rw [Real.mul_rpow (by norm_num : 0 ≤ (4 : ℝ)) (by positivity : 0 ≤ x ^ 2)] at h
      have h₁ : (e ^ 5) ^ (2 / 5 : ℝ) = e ^ 2 := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity : 0 ≤ e)]
        norm_num
      have h₂ : (x ^ 2) ^ (2 / 5 : ℝ) = x ^ (4 / 5 : ℝ) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity : 0 ≤ x)]
        congr 1
        norm_num
      rw [h₁, h₂] at h
      have hfour : (4 : ℝ) ^ (2 / 5 : ℝ) ≤ 4 := by
        simpa only [Real.rpow_one] using
          Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 4)
            (by norm_num : (2 / 5 : ℝ) ≤ 1)
      exact h.trans (mul_le_mul_of_nonneg_right hfour (by positivity))
    have bBound : (b : ℝ) ≤ 14 * (e + 1) ^ 2 := by
      have h : b ≤ 14 * (AdaptiveTape.walshQueryExponent k + 1) ^ 2 := by
        simpa only [AdaptiveTape.walshShiftDegree, AdaptiveTape.walshQueryCount_clog] using hb
      dsimp only [e]
      exact_mod_cast h
    refine ⟨b, eq, ?_⟩
    calc
      (b : ℝ) ≤ 14 * (e + 1) ^ 2 := bBound
      _ ≤ 14 * (2 * e) ^ 2 :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (by linarith) _) (by norm_num)
      _ = 56 * e ^ 2 := by ring
      _ ≤ _ := by linarith only [hsquare]
  have hclog : (Nat.clog 2 (2 + k) : ℝ) ≤ 3 * B * y := by
    have h1 : (Nat.clog 2 (2 + k) : ℝ) ≤ ↑(max 1 (Nat.clog 2 (2 + k))) := by
      exact_mod_cast le_max_right 1 (Nat.clog 2 (2 + k))
    have hc := clog_le_logScale (show 0 < 2 + k by omega)
    refine h1.trans (hc.trans ?_)
    have hlogscale : (1 : ℝ) + Real.log (2 + (k : ℝ)) ≤ 3 * y := by
      have h1y : (1 : ℝ) ≤ y := hy1
      linarith
    unfold logScale
    push_cast
    calc
      (1 + (Real.log 2)⁻¹) * (1 + Real.log (2 + (k : ℝ)))
        = B * (1 + Real.log (2 + (k : ℝ))) := rfl
      _ ≤ B * (3 * y) := mul_le_mul_of_nonneg_left hlogscale hB.le
      _ = 3 * B * y := by ring
  have he : (b : ℝ) ≤ (224 * (3 * B)) * y ^ (4 / 5 : ℝ) := by
    refine hbound.trans ?_
    calc
      224 * (Nat.clog 2 (2 + k) : ℝ) ^ (4 / 5 : ℝ)
        ≤ 224 * ((3 * B) * y) ^ (4 / 5 : ℝ) :=
          mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) hclog (by norm_num)) (by norm_num)
      _ = 224 * ((3 * B) ^ (4 / 5 : ℝ) * y ^ (4 / 5 : ℝ)) := by
          rw [Real.mul_rpow (by positivity) hy0.le]
      _ ≤ 224 * ((3 * B) * y ^ (4 / 5 : ℝ)) := by
          have h := Real.rpow_le_rpow_of_exponent_le h3B (by norm_num : (4 / 5 : ℝ) ≤ 1)
          rw [Real.rpow_one] at h
          gcongr
      _ = _ := by ring
  have hpower : y ^ (1 / 30 : ℝ) * y ^ (4 / 5 : ℝ) = y ^ (5 / 6 : ℝ) := by
    rw [← Real.rpow_add hy0, show (1 / 30 : ℝ) + 4 / 5 = 5 / 6 by norm_num]
  have hlpow : (1 : ℝ) ≤ Real.log (2 + y) ^ (1 / 3 : ℝ) :=
    Real.one_le_rpow hloglog (by norm_num)
  have hexp : (b : ℝ) * d * Real.log 2 ≤
      (C₀ + 1) * AdaptiveTape.adaptiveSharpTargetPenalty y := by
    have h1 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right he (Nat.cast_nonneg d)) hl₂.le
    have h2 := mul_le_mul_of_nonneg_right (show C₀ ≤ y ^ (1 / 30 : ℝ) from hroot)
      (Real.rpow_nonneg hy0.le (4 / 5))
    have hy56 : (0 : ℝ) ≤ y ^ (5 / 6 : ℝ) := Real.rpow_nonneg hy0.le _
    have hpen : y ^ (5 / 6 : ℝ) ≤ AdaptiveTape.adaptiveSharpTargetPenalty y := by
      unfold AdaptiveTape.adaptiveSharpTargetPenalty
      exact le_mul_of_one_le_right hy56 hlpow
    have hC : (C₀ + 1) * AdaptiveTape.adaptiveSharpTargetPenalty y ≥
        y ^ (5 / 6 : ℝ) := by
      calc
        y ^ (5 / 6 : ℝ) ≤ AdaptiveTape.adaptiveSharpTargetPenalty y := hpen
        _ ≤ (C₀ + 1) * AdaptiveTape.adaptiveSharpTargetPenalty y := by
            have hpen_nonneg : 0 ≤ AdaptiveTape.adaptiveSharpTargetPenalty y :=
              hy56.trans hpen
            have hc1 : 1 ≤ C₀ + 1 := by linarith only [hC₀]
            calc
              AdaptiveTape.adaptiveSharpTargetPenalty y
                = 1 * AdaptiveTape.adaptiveSharpTargetPenalty y := by ring
              _ ≤ (C₀ + 1) * AdaptiveTape.adaptiveSharpTargetPenalty y :=
                  mul_le_mul_of_nonneg_right hc1 hpen_nonneg
    calc
      (b : ℝ) * d * Real.log 2
        ≤ (224 * (3 * B) * y ^ (4 / 5 : ℝ)) * d * Real.log 2 := h1
      _ = C₀ * y ^ (4 / 5 : ℝ) := by unfold C₀; ring
      _ ≤ y ^ (1 / 30 : ℝ) * y ^ (4 / 5 : ℝ) := h2
      _ = y ^ (5 / 6 : ℝ) := hpower
      _ ≤ (C₀ + 1) * AdaptiveTape.adaptiveSharpTargetPenalty y := hC
  rw [eq]
  push_cast only [Nat.cast_pow, Nat.cast_ofNat]
  rw [← pow_mul]
  push_cast only [Nat.cast_pow, Nat.cast_ofNat]
  rw [← Real.rpow_natCast, Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
  apply Real.exp_le_exp.mpr
  push_cast
  simpa only [mul_comm (Real.log 2)] using hexp

#print axioms walshBatchWidth_pow_eventually_exp_adaptiveSharpTargetPenalty

end AdaptiveTape.SharedExecution.VisitSplice.Root
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
