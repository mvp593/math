/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import TightCorner.RecordSeed

/-! Exact joint probabilities for the disjoint C and T threshold blocks in each record-local
seed. These are coordinate-law lemmas only; they do not transfer the old algorithm's reward
bound or prove the full policy guarantee. -/

namespace TightCorner

/-- Reorder the local block so that its C and T 18-bit coordinates are explicit factors. -/
def recordLocalCTTranspose : RecordLocalSeed ≃
    (Fin 18 → Bool) × ((Fin 18 → Bool) ×
      (Bool × ((Fin 8 → Bool) × (Fin 8 → Bool)))) := by
  exact recordLocalCTranspose.trans
    (Equiv.prodCongr (Equiv.refl _) {
      toFun := fun c : RecordLocalCTComplement =>
        (c.2.2.2, (c.1, (c.2.1, c.2.2.1)))
      invFun := fun x : (Fin 18 → Bool) × (Bool × ((Fin 8 → Bool) × (Fin 8 → Bool))) =>
        (x.2.1, (x.2.2.1, (x.2.2.2, x.1)))
      left_inv := by intro c; cases c; rfl
      right_inv := by intro x; cases x; rfl })

/-- The C and T threshold events are independent within one local record seed. -/
theorem recordFairSeed_each_local_CT_joint_probability (n : ℕ) (e : Fin (n + 1)) :
    (∫ r, if recordBitCode (recordCBits (recordSeedEquiv (n + 1) r) e) < 46 ∧
      recordBitCode (recordTBits (recordSeedEquiv (n + 1) r) e) < 46
      then (1 : ℝ) else 0 ∂recordFairSeedMeasure (n + 1)) =
        ((46 : ℝ) / 262144) * ((46 : ℝ) / 262144) := by
  have hcard : (Fintype.card {x : RecordLocalSeed //
      recordBitCode (recordLocalCTTranspose x).1 < 46 ∧
      recordBitCode (recordLocalCTTranspose x).2.1 < 46} : ℝ) /
      (Fintype.card RecordLocalSeed : ℝ) =
        ((46 : ℝ) / 262144) * ((46 : ℝ) / 262144) := by
    rw [recordLocal_two_transposed_threshold_probability
      recordLocalCTTranspose 23 23 (by norm_num) (by norm_num)]
    norm_num
  exact recordFairSeed_each_local_event_probability n e
    (fun x : RecordLocalSeed =>
      recordBitCode (recordLocalCTTranspose x).1 < 46 ∧
      recordBitCode (recordLocalCTTranspose x).2.1 < 46)
    (((46 : ℝ) / 262144) * ((46 : ℝ) / 262144)) hcard

/-- Across all labels, the simultaneous C/T threshold event has the exact product rate. -/
theorem recordFairSeed_all_local_CT_joint_probability (n : ℕ) :
    (∫ r, if (∀ e, recordBitCode (recordCBits (recordSeedEquiv n r) e) < 46 ∧
        recordBitCode (recordTBits (recordSeedEquiv n r) e) < 46)
      then (1 : ℝ) else 0 ∂recordFairSeedMeasure n) =
        (((46 : ℝ) / 262144) * ((46 : ℝ) / 262144)) ^ n := by
  have hcard : (Fintype.card {x : RecordLocalSeed //
      recordBitCode (recordLocalCTTranspose x).1 < 46 ∧
      recordBitCode (recordLocalCTTranspose x).2.1 < 46} : ℝ) /
      (Fintype.card RecordLocalSeed : ℝ) =
        ((46 : ℝ) / 262144) * ((46 : ℝ) / 262144) := by
    rw [recordLocal_two_transposed_threshold_probability
      recordLocalCTTranspose 23 23 (by norm_num) (by norm_num)]
    norm_num
  exact recordFairSeed_all_local_predicate_probability n
    (fun x : RecordLocalSeed =>
      recordBitCode (recordLocalCTTranspose x).1 < 46 ∧
      recordBitCode (recordLocalCTTranspose x).2.1 < 46)
    (((46 : ℝ) / 262144) * ((46 : ℝ) / 262144)) hcard


end TightCorner
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
