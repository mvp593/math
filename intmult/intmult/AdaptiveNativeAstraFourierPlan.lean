/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativeAstraFourierPhysical
import AdaptiveNativeFourierPlan

/-! No pointwise spectral, permutation or setup hypotheses remain for any
wide packet of the actual Ready clock. -/
namespace AdaptiveTape.NativeFourier
open NativeAstraChart.Layout NativeGood NativeLarge NativeLiveFrame NativeLiveFrame.Radices
open InterchangeFrameExec
noncomputable section
set_option maxHeartbeats 800000
variable {cutoff parameter : ℕ} (H : Ready cutoff parameter) (i : WidePacket cutoff)

theorem physicalArity : 2 ≤ m (H.clock.radices.job i) :=
  le_trans (by decide : 2 ≤ 14) (clock_arity_ge_fourteen H.clock i)

theorem physicalStride : J (H.clock.radices.job i) =
    rows (m (H.clock.radices.job i)) * capacity (m (H.clock.radices.job i)) := by
  have hr : H.clock.radices.R i = rows (m (H.clock.radices.job i)) := H.clock.count i
  exact congrArg₂ Nat.mul hr (H.clock_C i)

def physicalPlan : Plan H.clock i where
  B := Wire.batch _ (physicalArity H i)
  length := Wire.preserved (H.clock.radices.job i)
  size := Wire.size _ (physicalArity H i) (physicalStride H i)
  dest := by
    let _ : Fact (Batch.modulus parameter i).Prime := ⟨(modulus_spec parameter i).1⟩
    exact Wire.dest _ (physicalArity H i) (physicalStride H i) (Batch.modulus parameter i) _

theorem physical_projected : Values.ProjectedReads (physicalPlan H i).values :=
  (physicalPlan H i).projected

def physicalRun : RunData H.clock.radices := Plan.run (physicalPlan H)

#print axioms physicalPlan
#print axioms physical_projected
#print axioms physicalRun
end
end AdaptiveTape.NativeFourier
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
