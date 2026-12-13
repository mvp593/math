/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativeAstraFourierSync
import AdaptiveNativeLedgerGeometry

/-! The production predictor uses a wider window than the one in the
ledger. Its stage count still fits the ledger's pencil-order factor;
no power of the packet arity has to be absorbed by a polylogarithm. -/
namespace AdaptiveTape.NativeSite.AstraMint
open OAI.Computability.NearSquareRoot InterchangeROMRepair.Sizes
open NativeFourier NativeLarge NativeLedger
noncomputable section
set_option maxHeartbeats 400000

private theorem square_up (t : ℕ) : t ≤ sqrtUp t * sqrtUp t := by
  unfold sqrtUp
  split
  · omega
  · have := Nat.lt_succ_sqrt (t-1)
    rw [Nat.succ_eq_add_one] at this
    omega

theorem largeG_le_order (m : ℕ) : largeG m ≤ 8 * pencilOrder m := by
  let r := windowRadius m
  have ht : 2*m*Nat.clog 2 m ≤ r*r :=
    (Nat.mul_le_mul_left _ (Nat.clog_mono_right 2 (show m ≤ 2*m by omega))).trans
      (square_up _)
  have h : Nat.sqrt (m * (6 * Nat.clog 2 m)) < 2*r+1 := by
    rw [Nat.sqrt_lt]; nlinarith
  have ho : max 2 (2*r+m%2) ≤ pencilOrder m := Nat.le_pow_clog (by decide : 1 < 2) _
  unfold largeG largeD
  omega

theorem stages_le_order (B : Batch) : B.stages ≤ 8 * pencilOrder B.m := by
  have h := large_predictor_bounds B.arity (fun _ => 0) 0
  rw [Batch.stages, NativePrice.stageLen_eq_grade_of_valid _ h.1]
  exact h.2.1.trans (largeG_le_order _)

open OAI.Computability.NearSquareRoot.AdaptiveTape

theorem stages_reserve_le_call (B : Batch) (p : ℕ) :
    B.stages * ((2*p-1) * (2^adaptiveLabelRadixExponent p B.m)^(2*p-1)) ≤
      adaptiveNativeCallFactor p B.m := by
  have hl := (stages_le_order B).trans
    (Nat.mul_le_mul_right (pencilOrder B.m) (show 8 ≤ 864 by decide))
  rw [← Nat.mul_assoc,adaptiveNativeCallFactor]
  refine le_trans ?_ (Nat.le_succ _)
  refine le_trans ?_ (Nat.le_mul_of_pos_right _ (by omega))
  exact Nat.mul_le_mul_right _ (Nat.mul_le_mul hl (Nat.le_add_left _ _))

theorem stages_reserve_le_theta (B : Batch) (parameter n : ℕ)
    (hm : B.m = frameArity parameter n) :
    (B.stages : ℝ) * (2 * (stageReserve parameter n : ℝ)) ≤ frameTheta parameter n := by
  have h := stages_reserve_le_call B (framePrime parameter n)
  rw [hm] at h
  have h' : (B.stages : ℝ) * (stageReserve parameter n : ℝ) ≤
      (adaptiveNativeCallFactor (framePrime parameter n) (frameArity parameter n) : ℝ) := by
    exact_mod_cast h
  rw [frameTheta_eq,mul_left_comm]
  exact (mul_le_mul_of_nonneg_left h' (by norm_num : (0:ℝ) ≤ 2)).trans
    (le_add_of_nonneg_right (by positivity))

#print axioms largeG_le_order
#print axioms stages_le_order
#print axioms stages_reserve_le_call
#print axioms stages_reserve_le_theta
end
end AdaptiveTape.NativeSite.AstraMint
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
