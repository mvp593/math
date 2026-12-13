/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativeStrokeIssue
namespace AdaptiveTape.StrokeMinor.AdaptiveNativeStrokeSlotPlan
open NativeSite.AstraMint
open OAI.Computability.IntegerMultiplication Code Bits
open OAI.Computability.NearSquareRoot Space InterchangeROMBinary
open NativeLiveFrame NativeLiveFrame.Radices InterchangeFrameExec NativeFourier
open NativeAstraChart NativeAstraChart.Slab Walk Wing.Group Slice Wing
open NativeStrideGather AstraPivot.Physical ReadyMint StrokeMicro
noncomputable section
set_option maxHeartbeats 620000
set_option synthInstance.maxSize 512
variable {cutoff parameter : ℕ} (H : Ready cutoff parameter) {X : Type} [Codec X]
  (key : ∀ i, Micro H i → X) (i : WidePacket cutoff)

/-- Closed paid tally pair for one slot letter, in terms of the axis
tally `axisIndex p k b`, the query digit `j.val`, and the stage widths
`a (Jb H i)`, `m (Jb H i)` only. -/
def paidPair (w : Letter H i) : Tally × Tally :=
  match w with
  | .inl b => (tally (AstraPivot.axisIndex (Mod (parameter := parameter) i)
        (AstraPivot.Physical.k parameter i) b).val,
      tally (Layout.a (Jb H i) + Layout.m (Jb H i) +
        (AstraPivot.axisIndex (Mod (parameter := parameter) i)
          (AstraPivot.Physical.k parameter i) b).val))
  | .inr j => (tally (Layout.a (Jb H i) + j.val),
      tally (Layout.a (Jb H i) + j.val))
/-- Uniform form: for every atom `g`, `slotPlan H i g` is `g.calls`
mapped through the closed paid pair.  This is the conjunction of the
eight constructor equations above. -/
theorem slotPlan_eq_calls_map_paidPair (g : Atom H i) :
    Slice.slotPlan H i g = g.calls.map (paidPair H i) := by
  cases g <;> rfl

#print axioms slotPlan_eq_calls_map_paidPair
end
end AdaptiveTape.StrokeMinor.AdaptiveNativeStrokeSlotPlan
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
