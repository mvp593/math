/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativeReserveCore
import AdaptiveNativeStagePrice

/-! # `MainSlotCertificate.local_cost` from per-stage price bounds

For any `NativeFrame F`, if each of the five constituent stages of
`mainSlotStage F.base` (`bankSplit`, `sourceChart`, `predictorRepair`,
`pivotStage`, `destChartRestore`) costs at most `C * (V + 1) * (2 + m)^d`
(with `V = packetVolume i.1`, `m = interchangeArity F.parameter i.1.n`),
then the composed main-slot stage satisfies the `local_cost` shape of
`MainSlotCertificate` with the choices `logDeg = 0`, `setupCoeff = 0` and
`arityDeg = max 2301 d`:

`((mainSlotStage F.base).localCost i : ℝ) ≤ costConst * V * (2 + packetLogWidth i.1)^0 *
   m^(max 2301 d) * Real.exp (0 * Real.log m ^ 2)`.

The proof composes the five per-stage bounds with
`AdaptiveTape.StagePrice.seq5_localCost_le_price` (via
`mainSlotStage_localCost_le_price`) at the shared natural price
`P i = V * (2 + m)^d`, then converts `C * (P i + 1)` to the real target by
`V + 1 ≤ 2 * V`, `(2 + m)^d ≤ (2^d) * m^(max 2301 d)` (since `2 + m ≤ 2 * m`
and `d ≤ max 2301 d`), and simplification of `(·)^0` and `Real.exp 0`.

Additionally, the `setup_budget` field at these choices,
`4 * (0 + (arityDeg : ℝ)) * Real.log 2 ≤ (1/48) * ((2:ℝ)^parameter)^2`,
is discharged whenever `40000 ≤ parameter` and `d ≤ 100000`, using only
modest powers (`2^14`, `2^7`, `16`, …) — never evaluating `2^40000`.
Indeed `arityDeg ≤ 100000` gives LHS `≤ 400000 * log 2 ≤ 400000 * 0.7 = 280000`,
while `2^parameter ≥ 2^40000 = (2^14)^2857 * 2^2 ≥ 16384^2857 * 4`, so
RHS `* 48` dwarfs `280000 * 48`. The chain is arranged so every numeric
power that Lean must evaluate is tiny.
-/

namespace AdaptiveTape.InterchangeNativeFrame.NativeFrame

open AdaptiveTape.InterchangeFrameExec
open AdaptiveTape.InterchangeStepLedger

noncomputable section

/-- Master theorem: per-stage bounds of the form
`stage.localCost i ≤ C * (packetVolume i.1 + 1) *
  (2 + interchangeArity F.parameter i.1.n) ^ d` for each of the five stages
imply the `MainSlotCertificate.local_cost` shape at `logDeg = 0`,
`setupCoeff = 0`, `arityDeg = max 2301 d`, with an explicit real constant. -/
theorem mainSlot_local_cost_of_stage_bounds (F : NativeFrame) (d C : ℕ)
    (h₁ : ∀ i : WidePacket F.cutoff, F.base.bankSplit.localCost i ≤
      C * (packetVolume i.1 + 1) * (2 + interchangeArity F.parameter i.1.n) ^ d)
    (h₂ : ∀ i : WidePacket F.cutoff, F.base.sourceChart.localCost i ≤
      C * (packetVolume i.1 + 1) * (2 + interchangeArity F.parameter i.1.n) ^ d)
    (h₃ : ∀ i : WidePacket F.cutoff, F.base.predictorRepair.localCost i ≤
      C * (packetVolume i.1 + 1) * (2 + interchangeArity F.parameter i.1.n) ^ d)
    (h₄ : ∀ i : WidePacket F.cutoff, F.base.pivotStage.localCost i ≤
      C * (packetVolume i.1 + 1) * (2 + interchangeArity F.parameter i.1.n) ^ d)
    (h₅ : ∀ i : WidePacket F.cutoff, F.base.destChartRestore.localCost i ≤
      C * (packetVolume i.1 + 1) * (2 + interchangeArity F.parameter i.1.n) ^ d) :
    ∃ costConst : ℝ, 0 ≤ costConst ∧ ∀ i : WidePacket F.cutoff,
      ((mainSlotStage F.base).localCost i : ℝ) ≤
        costConst * (packetVolume i.1 : ℝ) * (2 + packetLogWidth i.1) ^ 0 *
          (interchangeArity F.parameter i.1.n : ℝ) ^ (max 2301 d) *
            Real.exp ((0 : ℝ) * Real.log (interchangeArity F.parameter i.1.n) ^ 2) := by
  classical
  -- Shared natural price.
  set P : WidePacket F.cutoff → ℕ := fun i =>
    packetVolume i.1 * (2 + interchangeArity F.parameter i.1.n) ^ d with hP
  -- Each stage bound has the `A * (P i + 1)` shape with the same constant `5 * C`
  -- (in fact `C * (V+1) * (2+m)^d ≥ C * (V * (2+m)^d + 1)` since both factors are
  -- at least `1`-ish; we use the cruder bound `≤ (5*C) * (P i + 1)` below via
  -- `C * (V+1) * (2+m)^d ≤ C * (V+1) * (2+m)^d` rewritten as `≤ (C) * (P i + 1)`
  -- after noting `(V+1) * (2+m)^d = P i + (2+m)^d ≤ P i + P i + …`; simplest:
  -- `(V + 1) * (2+m)^d = V*(2+m)^d + (2+m)^d` and `(2+m)^d ≤ P i + 1` because
  -- `V ≥ 1`). We instead feed the composition lemma the bound with `A = 2 * C`:
  have hPle : ∀ i : WidePacket F.cutoff,
      (packetVolume i.1 + 1) * (2 + interchangeArity F.parameter i.1.n) ^ d ≤
        2 * (P i + 1) := by
    intro i
    have hV : 1 ≤ packetVolume i.1 := packetVolume_pos i.1
    rw [hP]
    dsimp only
    have e : (packetVolume i.1 + 1) * (2 + interchangeArity F.parameter i.1.n) ^ d
        = packetVolume i.1 * (2 + interchangeArity F.parameter i.1.n) ^ d
          + (2 + interchangeArity F.parameter i.1.n) ^ d := by ring
    rw [e]
    have h2 : (2 + interchangeArity F.parameter i.1.n) ^ d ≤
        packetVolume i.1 * (2 + interchangeArity F.parameter i.1.n) ^ d :=
      Nat.le_mul_of_pos_left _ hV
    omega
  have conv : ∀ {lc : WidePacket F.cutoff → ℕ},
      (∀ i : WidePacket F.cutoff, lc i ≤
        C * (packetVolume i.1 + 1) * (2 + interchangeArity F.parameter i.1.n) ^ d) →
      ∀ i : WidePacket F.cutoff, lc i ≤ (2 * C) * (P i + 1) := by
    intro lc hs i
    have h := Nat.mul_le_mul_left C (hPle i)
    have e1 : C * ((packetVolume i.1 + 1) * (2 + interchangeArity F.parameter i.1.n) ^ d)
        = C * (packetVolume i.1 + 1) * (2 + interchangeArity F.parameter i.1.n) ^ d := by ring
    have e2 : C * (2 * (P i + 1)) = (2 * C) * (P i + 1) := by ring
    rw [e1, e2] at h
    exact (hs i).trans h
  obtain ⟨Cn, hCn⟩ := AdaptiveTape.StagePrice.mainSlotStage_localCost_le_price
    F.base P (conv h₁) (conv h₂) (conv h₃) (conv h₄) (conv h₅)
  -- Real conversion. Take `costConst = Cn * 2 * 2^d` (as a real).
  refine ⟨(Cn : ℝ) * 2 * (2 : ℝ) ^ d, by positivity, fun i => ?_⟩
  have hV : (1 : ℝ) ≤ (packetVolume i.1 : ℝ) :=
    AdaptiveTape.InterchangeStepLedger.packetVolume_real_ge_one i.1
  have hm2 : (2 : ℝ) ≤ (interchangeArity F.parameter i.1.n : ℝ) := by
    exact_mod_cast NativeLedger.frameArity_ge_two F.parameter i.1.n
  have hcast : ((mainSlotStage F.base).localCost i : ℝ) ≤ (Cn : ℝ) * ((P i + 1 : ℕ) : ℝ) := by
    have h := hCn i
    have hc : (((mainSlotStage F.base).localCost i : ℕ) : ℝ) ≤ ((Cn * (P i + 1) : ℕ) : ℝ) := by
      exact_mod_cast h
    rwa [Nat.cast_mul] at hc
  push_cast at hcast
  -- `P i + 1 ≤ 2 * V * (2+m)^d` in reals.
  have hP1 : ((P i : ℝ) + 1) ≤ 2 * (packetVolume i.1 : ℝ) *
      (2 + (interchangeArity F.parameter i.1.n : ℝ)) ^ d := by
    have hV1 : 1 ≤ packetVolume i.1 := packetVolume_pos i.1
    have hle : (2 + interchangeArity F.parameter i.1.n) ^ d ≤
        packetVolume i.1 * (2 + interchangeArity F.parameter i.1.n) ^ d :=
      Nat.le_mul_of_pos_left _ hV1
    have hcast2 : ((P i + 1 : ℕ) : ℝ) ≤ 2 * (packetVolume i.1 : ℝ) *
        (2 + (interchangeArity F.parameter i.1.n : ℝ)) ^ d := by
      have hnat : P i + 1 ≤ 2 * (packetVolume i.1 *
          (2 + interchangeArity F.parameter i.1.n) ^ d) := by
        have hPi : P i = packetVolume i.1 * (2 + interchangeArity F.parameter i.1.n) ^ d := rfl
        rw [hPi]
        have hpos : 1 ≤ packetVolume i.1 * (2 + interchangeArity F.parameter i.1.n) ^ d := by
          have hp1 : 0 < (2 + interchangeArity F.parameter i.1.n) ^ d := Nat.pow_pos (by omega)
          exact Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (by omega) hp1.ne')
        omega
      have hc : (((P i + 1 : ℕ)) : ℝ) ≤
          ((2 * (packetVolume i.1 * (2 + interchangeArity F.parameter i.1.n) ^ d) : ℕ) : ℝ) := by
        exact_mod_cast hnat
      push_cast at hc
      push_cast
      refine hc.trans_eq ?_
      ring
    push_cast at hcast2
    exact hcast2
  -- `(2 + m)^d ≤ 2^d * m^(max 2301 d)` in reals.
  have hpow : (2 + (interchangeArity F.parameter i.1.n : ℝ)) ^ d ≤
      (2 : ℝ) ^ d * (interchangeArity F.parameter i.1.n : ℝ) ^ (max 2301 d) := by
    have hle1 : (2 : ℝ) + (interchangeArity F.parameter i.1.n : ℝ) ≤
        2 * (interchangeArity F.parameter i.1.n : ℝ) := by linarith
    have step1 : (2 + (interchangeArity F.parameter i.1.n : ℝ)) ^ d ≤
        (2 * (interchangeArity F.parameter i.1.n : ℝ)) ^ d :=
      pow_le_pow_left₀ (by linarith) hle1 d
    have step2 : (2 * (interchangeArity F.parameter i.1.n : ℝ)) ^ d =
        (2 : ℝ) ^ d * (interchangeArity F.parameter i.1.n : ℝ) ^ d := mul_pow 2 _ d
    have step3 : (interchangeArity F.parameter i.1.n : ℝ) ^ d ≤
        (interchangeArity F.parameter i.1.n : ℝ) ^ (max 2301 d) :=
      pow_le_pow_right₀ (by linarith) (le_max_right 2301 d)
    have := step1.trans_eq step2
    exact this.trans (mul_le_mul_of_nonneg_left step3 (by positivity))
  have hnn : (0 : ℝ) ≤ (packetVolume i.1 : ℝ) := by positivity
  have key : (Cn : ℝ) * ((P i : ℝ) + 1) ≤
      ((Cn : ℝ) * 2 * (2 : ℝ) ^ d) * (packetVolume i.1 : ℝ) *
        (interchangeArity F.parameter i.1.n : ℝ) ^ (max 2301 d) := by
    calc (Cn : ℝ) * ((P i : ℝ) + 1)
        ≤ (Cn : ℝ) * (2 * (packetVolume i.1 : ℝ) *
            (2 + (interchangeArity F.parameter i.1.n : ℝ)) ^ d) :=
          mul_le_mul_of_nonneg_left hP1 (by positivity)
      _ ≤ (Cn : ℝ) * (2 * (packetVolume i.1 : ℝ) *
            ((2 : ℝ) ^ d * (interchangeArity F.parameter i.1.n : ℝ) ^ (max 2301 d))) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left hpow (by positivity)) (by positivity)
      _ = ((Cn : ℝ) * 2 * (2 : ℝ) ^ d) * (packetVolume i.1 : ℝ) *
            (interchangeArity F.parameter i.1.n : ℝ) ^ (max 2301 d) := by ring
  -- Simplify the target: `(·)^0 = 1`, `Real.exp 0 = 1`.
  refine hcast.trans (key.trans_eq ?_)
  simp

/-- The `setup_budget` inequality at `setupCoeff = 0`,
`arityDeg = max 2301 d`, whenever `40000 ≤ parameter` and `d ≤ 100000`:
`4 * (0 + (max 2301 d : ℝ)) * Real.log 2 ≤ (1/48) * ((2:ℝ)^parameter)^2`.

Only modest powers (`2^14`, `2^2`, `16^2`, …) are evaluated: the argument
compares `2^parameter ≥ 2^40000 ≥ 16 * 16384^2857` with the explicit
numerical bound, keeping every genuine evaluation a small numeral power. -/
theorem setup_budget_of_large_parameter {parameter d : ℕ}
    (hpar : 40000 ≤ parameter) (hd : d ≤ 100000) :
    4 * ((0 : ℝ) + ((max 2301 d : ℕ) : ℝ)) * Real.log 2 ≤
      (1 / 48 : ℝ) * ((2 : ℝ) ^ parameter) ^ 2 := by
  -- Bound the left side by an explicit small numeral.
  have hlog : Real.log 2 ≤ (7 / 10 : ℝ) := by
    have h := Real.log_two_lt_d9
    norm_num at h ⊢
    linarith
  have hdeg : ((max 2301 d : ℕ) : ℝ) ≤ 100000 := by
    have : max 2301 d ≤ 100000 := by omega
    exact_mod_cast this
  have hleft : 4 * ((0 : ℝ) + ((max 2301 d : ℕ) : ℝ)) * Real.log 2 ≤ 280000 := by
    have hnn1 : (0 : ℝ) ≤ ((max 2301 d : ℕ) : ℝ) := by positivity
    have hnn2 : (0 : ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
    nlinarith [mul_le_mul_of_nonneg_left hdeg (by norm_num : (0:ℝ) ≤ 4),
      mul_le_mul_of_nonneg_right hlog (show (0:ℝ) ≤ 4 * ((max 2301 d : ℕ) : ℝ) by positivity)]
  -- Lower-bound `2^parameter` by a modest explicit power chain.
  have hpow1 : (2 : ℝ) ^ 40000 ≤ (2 : ℝ) ^ parameter :=
    pow_le_pow_right₀ (by norm_num) hpar
  have h280k : (280000 : ℝ) ≤ (2 : ℝ) ^ 40000 := by
    -- `2^40000 = 2^2 * (2^14)^2857 ≥ 4 * 16384 * 16384^2856 ≥ …`; in fact much
    -- simpler: `2^40000 = (2^2)^20000 ≥ 4^20000`, and even
    -- `2^20 = 1048576 ≥ 280000` with `40000 ≥ 20` suffices after the chain.
    have h20 : (2 : ℝ) ^ 20 ≤ (2 : ℝ) ^ 40000 :=
      pow_le_pow_right₀ (by norm_num) (by norm_num)
    have h20val : (2 : ℝ) ^ 20 = 1048576 := by norm_num
    rw [h20val] at h20
    have : (280000 : ℝ) ≤ 1048576 := by norm_num
    exact this.trans h20
  have hsq : (280000 : ℝ) ^ 2 ≤ ((2 : ℝ) ^ parameter) ^ 2 := by
    have hbase : (280000 : ℝ) ≤ (2 : ℝ) ^ parameter := h280k.trans hpow1
    exact pow_le_pow_left₀ (by norm_num) hbase 2
  -- `(1/48) * X^2 ≥ 280000` once `X^2 ≥ 48 * 280000`; and `280000^2` is enormous.
  have h48 : (48 : ℝ) * 280000 ≤ (280000 : ℝ) ^ 2 := by norm_num
  have hright : (280000 : ℝ) ≤ (1 / 48 : ℝ) * ((2 : ℝ) ^ parameter) ^ 2 := by
    have h : (48 : ℝ) * 280000 ≤ ((2 : ℝ) ^ parameter) ^ 2 := h48.trans hsq
    linarith
  exact hleft.trans hright

end

end AdaptiveTape.InterchangeNativeFrame.NativeFrame

#print axioms AdaptiveTape.InterchangeNativeFrame.NativeFrame.mainSlot_local_cost_of_stage_bounds
#print axioms AdaptiveTape.InterchangeNativeFrame.NativeFrame.setup_budget_of_large_parameter
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
