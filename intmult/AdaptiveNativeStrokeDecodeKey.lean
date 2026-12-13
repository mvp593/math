/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativeStrokeDecodeShape
import AdaptiveNativeStrokeMachine

namespace AdaptiveTape.NativeSite.AstraMint.StrokeLocalKeys
open OAI.Computability.IntegerMultiplication Code Bits Strip Staff
open NativeLiveFrame NativeLiveFrame.Radices NativeStrideGather NativeFourier
open InterchangeFrameExec NativeAstraChart NativeAstraChart.Layout AstraPivot.Physical AstraTri
open NativeAstraChart.Slab NativeAstraChart.Slab.Wing NativeAstraChart.Slab.Wing.Group
open NativeAstraChart.Slab.Wing.Group.Slice ReadyMint StrokeMicro
noncomputable section
set_option maxHeartbeats 720000
set_option synthInstance.maxSize 512
variable {cutoff parameter : ℕ} (H : Ready cutoff parameter) (i : WidePacket cutoff)
open AdaptiveTape.StrokeMinor

/-- The physical machine pulls back through each inverse scalar gate. -/
def inverseField {p k f m : ℕ} : Scan p k f m → Scan p k f m
  | .sign b a => .sign b a
  | .feed t a c => .feed t a (-c)
  | .pull b j a c => .pull b j a (-c)
  | .post b j a c => .post b j a (-c)

theorem decode_key (s : Field H i) :
    Shape.decode ((tally (P (Jb H i)),tally (T (Jb H i)),tally (2^f (Jb H i))),
      Shape.tall (Shape.expand (f (Jb H i)) (G (Jb H i)) (S (Jb H i)) (Shape.encode (inverseField s)))) = key H i s := by
  rw [Shape.expand_encode]
  cases s with
  | sign b a => rfl
  | feed t a c => rfl
  | pull b j a c => cases b <;> rfl
  | post b j a c => cases b <;> rfl

#print axioms decode_key
end
end AdaptiveTape.NativeSite.AstraMint.StrokeLocalKeys
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
