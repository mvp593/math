/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativeLocalCert

/-! # `mainSlot_local_cost_of_stage_bounds` with an arbitrary width multiplier `U`

Generalization of
`AdaptiveTape.InterchangeNativeFrame.NativeFrame.mainSlot_local_cost_of_stage_bounds`
in `AdaptiveNativeLocalCert`: each of the five per-stage cost hypotheses has
an extra factor `U i` on its right-hand side, where
`U : WidePacket F.cutoff → ℕ` satisfies `1 ≤ U i` for all `i`, and the final
bound replaces the factor `Real.exp (0 * log m ^ 2) = 1` by
`Real.exp (B * log m ^ 2)`, using `(U i : ℝ) ≤ Real.exp (B * log m ^ 2)`.
The degree `d` remains an arbitrary natural (no fixed value).  The proof is
the exact proof of the original theorem, with the shared price taken to be
`P i = packetVolume i.1 * (2 + interchangeArity F.parameter i.1.n) ^ d * U i`.
-/

namespace AdaptiveTape.NativeLarge

open AdaptiveTape.InterchangeFrameExec
open AdaptiveTape.InterchangeStepLedger

noncomputable section

/-- Generalized master theorem: per-stage bounds of the form
`stage.localCost i ≤ C * (packetVolume i.1 + 1) *
  (2 + interchangeArity F.parameter i.1.n) ^ d * U i` for each of the five
stages imply the `MainSlotCertificate.local_cost` shape at `logDeg = 0`,
`setupCoeff = B`, `arityDeg = max 2301 d`, with an explicit real constant. -/
theorem mainSlot_local_cost_of_stage_bounds_largeU
    (F : AdaptiveTape.InterchangeNativeFrame.NativeFrame) (B : ℝ)
    (U : WidePacket F.cutoff → ℕ) (hU : ∀ i, 1 ≤ U i)
    (hreal : ∀ i, (U i : ℝ) ≤
      Real.exp (B * Real.log (interchangeArity F.parameter i.1.n) ^ 2))
    (d C : ℕ)
    (h₁ : ∀ i : WidePacket F.cutoff, F.base.bankSplit.localCost i ≤
      C * (packetVolume i.1 + 1) * (2 + interchangeArity F.parameter i.1.n) ^ d * U i)
    (h₂ : ∀ i : WidePacket F.cutoff, F.base.sourceChart.localCost i ≤
      C * (packetVolume i.1 + 1) * (2 + interchangeArity F.parameter i.1.n) ^ d * U i)
    (h₃ : ∀ i : WidePacket F.cutoff, F.base.predictorRepair.localCost i ≤
      C * (packetVolume i.1 + 1) * (2 + interchangeArity F.parameter i.1.n) ^ d * U i)
    (h₄ : ∀ i : WidePacket F.cutoff, F.base.pivotStage.localCost i ≤
      C * (packetVolume i.1 + 1) * (2 + interchangeArity F.parameter i.1.n) ^ d * U i)
    (h₅ : ∀ i : WidePacket F.cutoff, F.base.destChartRestore.localCost i ≤
      C * (packetVolume i.1 + 1) * (2 + interchangeArity F.parameter i.1.n) ^ d * U i) :
    ∃ costConst : ℝ, 0 ≤ costConst ∧ ∀ i : WidePacket F.cutoff,
      ((mainSlotStage F.base).localCost i : ℝ) ≤
        costConst * (packetVolume i.1 : ℝ) * (2 + packetLogWidth i.1) ^ 0 *
          (interchangeArity F.parameter i.1.n : ℝ) ^ (max 2301 d) *
            Real.exp (B * Real.log (interchangeArity F.parameter i.1.n) ^ 2) := by
  classical
  -- Shared natural price, now including the multiplier `U`.
  set P : WidePacket F.cutoff → ℕ := fun i =>
    packetVolume i.1 * (2 + interchangeArity F.parameter i.1.n) ^ d * U i with hP
  -- `(V + 1) * (2 + m)^d * U i ≤ 2 * (P i + 1)`, since `(2 + m)^d ≤ V * (2 + m)^d`
  -- (as `V ≥ 1`), hence `(2 + m)^d * U i ≤ P i` and
  -- `(V + 1) * (2 + m)^d * U i = P i + (2 + m)^d * U i ≤ 2 * P i`.
  have hPle : ∀ i : WidePacket F.cutoff,
      (packetVolume i.1 + 1) * (2 + interchangeArity F.parameter i.1.n) ^ d * U i ≤
        2 * (P i + 1) := by
    intro i
    have hV : 1 ≤ packetVolume i.1 := packetVolume_pos i.1
    have hk_le : (2 + interchangeArity F.parameter i.1.n) ^ d ≤
        packetVolume i.1 * (2 + interchangeArity F.parameter i.1.n) ^ d :=
      Nat.le_mul_of_pos_left _ hV
    have hku : (2 + interchangeArity F.parameter i.1.n) ^ d * U i ≤
        packetVolume i.1 * (2 + interchangeArity F.parameter i.1.n) ^ d * U i :=
      Nat.mul_le_mul_right (U i) hk_le
    have e : (packetVolume i.1 + 1) * (2 + interchangeArity F.parameter i.1.n) ^ d * U i
        = packetVolume i.1 * (2 + interchangeArity F.parameter i.1.n) ^ d * U i
          + (2 + interchangeArity F.parameter i.1.n) ^ d * U i := by ring
    have hPi : P i = packetVolume i.1 *
        (2 + interchangeArity F.parameter i.1.n) ^ d * U i := rfl
    rw [e, hPi]
    omega
  have conv : ∀ {lc : WidePacket F.cutoff → ℕ},
      (∀ i : WidePacket F.cutoff, lc i ≤
        C * (packetVolume i.1 + 1) * (2 + interchangeArity F.parameter i.1.n) ^ d * U i) →
      ∀ i : WidePacket F.cutoff, lc i ≤ (2 * C) * (P i + 1) := by
    intro lc hs i
    have h := Nat.mul_le_mul_left C (hPle i)
    have e1 : C * ((packetVolume i.1 + 1) *
        (2 + interchangeArity F.parameter i.1.n) ^ d * U i)
        = C * (packetVolume i.1 + 1) * (2 + interchangeArity F.parameter i.1.n) ^ d * U i := by
      ring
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
  -- `P i + 1 ≤ 2 * V * (2 + m)^d * U i` in reals (since `P i ≥ 1`).
  have hP1 : ((P i : ℝ) + 1) ≤ 2 * (packetVolume i.1 : ℝ) *
      (2 + (interchangeArity F.parameter i.1.n : ℝ)) ^ d * (U i : ℝ) := by
    have hV1 : 1 ≤ packetVolume i.1 := packetVolume_pos i.1
    have hU1 : 1 ≤ U i := hU i
    have hPi : P i = packetVolume i.1 *
        (2 + interchangeArity F.parameter i.1.n) ^ d * U i := rfl
    have hpos : 1 ≤ P i := by
      rw [hPi]
      have hp1 : 0 < (2 + interchangeArity F.parameter i.1.n) ^ d := Nat.pow_pos (by omega)
      exact Nat.one_le_iff_ne_zero.mpr
        (Nat.mul_ne_zero (Nat.mul_ne_zero (by omega) hp1.ne') (by omega))
    have hnat : P i + 1 ≤ 2 * P i := by omega
    have hc : (((P i + 1 : ℕ)) : ℝ) ≤ ((2 * P i : ℕ) : ℝ) := by
      exact_mod_cast hnat
    push_cast at hc
    have hcastP : (P i : ℝ) = (packetVolume i.1 : ℝ) *
        (2 + (interchangeArity F.parameter i.1.n : ℝ)) ^ d * (U i : ℝ) := by
      rw [hPi]
      push_cast
      ring
    rw [hcastP] at hc ⊢
    linarith [hc]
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
  have key0 : (Cn : ℝ) * ((P i : ℝ) + 1) ≤
      (((Cn : ℝ) * 2 * (2 : ℝ) ^ d) * (packetVolume i.1 : ℝ) *
        (interchangeArity F.parameter i.1.n : ℝ) ^ (max 2301 d)) * (U i : ℝ) := by
    calc (Cn : ℝ) * ((P i : ℝ) + 1)
        ≤ (Cn : ℝ) * (2 * (packetVolume i.1 : ℝ) *
            (2 + (interchangeArity F.parameter i.1.n : ℝ)) ^ d * (U i : ℝ)) :=
          mul_le_mul_of_nonneg_left hP1 (by positivity)
      _ ≤ (Cn : ℝ) * (2 * (packetVolume i.1 : ℝ) *
            ((2 : ℝ) ^ d * (interchangeArity F.parameter i.1.n : ℝ) ^ (max 2301 d)) *
            (U i : ℝ)) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          apply mul_le_mul_of_nonneg_right _ (by positivity)
          exact mul_le_mul_of_nonneg_left hpow (by positivity)
      _ = (((Cn : ℝ) * 2 * (2 : ℝ) ^ d) * (packetVolume i.1 : ℝ) *
            (interchangeArity F.parameter i.1.n : ℝ) ^ (max 2301 d)) * (U i : ℝ) := by ring
  -- Absorb `U i` into the exponential factor via `hreal`.
  have key : (Cn : ℝ) * ((P i : ℝ) + 1) ≤
      ((Cn : ℝ) * 2 * (2 : ℝ) ^ d) * (packetVolume i.1 : ℝ) *
        (interchangeArity F.parameter i.1.n : ℝ) ^ (max 2301 d) *
          Real.exp (B * Real.log (interchangeArity F.parameter i.1.n) ^ 2) :=
    key0.trans (mul_le_mul_of_nonneg_left (hreal i) (by positivity))
  -- Simplify the target: `(·)^0 = 1`.
  refine hcast.trans (key.trans_eq ?_)
  rw [pow_zero, mul_one]

end

end AdaptiveTape.NativeLarge

#print axioms AdaptiveTape.NativeLarge.mainSlot_local_cost_of_stage_bounds_largeU
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
