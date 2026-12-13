/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativeLiveFrame

namespace AdaptiveTape.NativeLiveFrame.Entry
open OAI.Computability.IntegerMultiplication.Code
open OAI.Computability.NearSquareRoot Space
open InterchangeNativeFrame InterchangePivotHeader InterchangeFrameExec
open private nativePayload_le from AdaptiveNativeReserveCore
noncomputable section
variable {cutoff parameter : ℕ} {G : NativeGeometry cutoff parameter}
variable (E : Entry G) (r : E.Repair)

theorem rows_size (G : NativeGeometry cutoff parameter) (i : WidePacket cutoff) :
    size (restoredRowsT G i) ≤ 4 * (AdaptivePacketDirect.volume i.1 + 1) :=
  nativePayload_le (mainRestored parameter i.1 (G.fragment i) (G.reserve i) (G.fits i))

theorem pivot_price : ∃ K : ℕ, ∀ i : WidePacket cutoff,
    (E.frame r).base.pivotStage.localCost i ≤ K * (AdaptivePacketDirect.volume i.1 + 1) := by
  obtain ⟨A,C,h⟩ := buildPivotStage_localCost (pivotSpecT G)
  refine ⟨A+14+C*13,fun i => (h i).trans ?_⟩
  let v := AdaptivePacketDirect.volume i.1
  let z := size ((destSpecT G).fibers i,(destSpecT G).zeroQuery i)
  have hs : z ≤ 6*(v+1) := by
    unfold z
    rw [size_prod]
    change 1 + size (restoredRowsT G i) + 1 ≤ _
    have hx : size (restoredRowsT G i) ≤ 4*(v+1) := rows_size G i
    omega
  change A*v + z + z + C*(z+z+1) + 2 ≤ (A+14+C*13)*(v+1)
  have hz := Nat.mul_le_mul_left C (show z+z+1 ≤ 13*(v+1) by omega)
  rw [Nat.add_mul (A+14), Nat.add_mul A, Nat.mul_assoc C, Nat.mul_succ A]
  omega

theorem dest_price : ∃ K : ℕ, ∀ i : WidePacket cutoff,
    (E.frame r).base.destChartRestore.localCost i ≤ K * (AdaptivePacketDirect.volume i.1 + 1) := by
  let d := Classical.choose (destChartRestore_task (destSpecT G))
  let a := 1 ^ d * (d.factorial * 2 ^ d) + 5
  obtain ⟨C,h⟩ := FrameStage.ofBoundedTask_localCost
    (Classical.choose_spec (destChartRestore_task (destSpecT G)))
  refine ⟨C*(2*a+13),fun i => (h i).trans ?_⟩
  rw [Nat.mul_assoc C]
  apply Nat.mul_le_mul_left
  let v := AdaptivePacketDirect.volume i.1
  let z := size (restoredRowsT G i)
  change a*1+z+2 + (a*1+z+2) + 1 ≤ (2*a+13)*(v+1)
  have hz : z ≤ 4*(v+1) := rows_size G i
  rw [Nat.add_mul (2*a), Nat.mul_succ (2*a)]
  omega

#print axioms pivot_price
#print axioms dest_price
end
end AdaptiveTape.NativeLiveFrame.Entry
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
