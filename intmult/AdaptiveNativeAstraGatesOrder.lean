/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativeAstraGatesLot
/-! Instantiation at the five-layer lot with the actual live shape. Only
the proof of the radix exponent equality is transported; no list is
reordered (or deduplicated) when passing to the chart alphabet. -/
namespace AdaptiveTape.NativeAstraChart.Slab.Wing.Group.Slice
open OAI.Computability.NearSquareRoot.Interchange
open NativeLiveFrame NativeLiveFrame.Radices NativeStrideGather NativeFourier
open InterchangeFrameExec Layout Walk AstraPivot.Physical
noncomputable section
set_option maxHeartbeats 90000
set_option synthInstance.maxSize 512
variable {cutoff parameter : ℕ} (H : Ready cutoff parameter) (i : WidePacket cutoff)
open OAI.Computability.NearSquareRoot.AdaptiveTape
attribute [local instance] prime
variable (bias : Fiber H i →+ Fiber H i) (moves : Fin (m (Jb H i)) → Fiber H i →+ Fiber H i)
private theorem transfer {p k k' m d : ℕ} [Fact p.Prime] (hp : 2 < p) (f : ℕ) (h : k = k')
    (a : AstraPivot.Vec p d →+ AstraPivot.Vec p d)
    (b : Fin m → AstraPivot.Vec p d →+ AstraPivot.Vec p d) :
    AstraPivot.Pin.schedule hp f (AstraPivot.plan p k a b) =
      cast (congrArg (fun e => List (AstraPivot.Slot p e m)) h.symm)
        (AstraPivot.Pin.schedule hp f (AstraPivot.plan p k' a b)) := by
  subst k'; rfl

theorem lot_order (X : Lab parameter i → Fin (T (Jb H i)) → Fiber H i) (src : ℕ → Cell H i) :
    (requests H i (listing (stage H i bias moves)) src).flatMap EntryRow.ops =
      cast (congrArg (fun e => List (AstraPivot.Slot (Mod (parameter := parameter) i) e (m (Jb H i))))
        (radix H i).symm) (lot H i bias moves X).slots :=
  (stage_letters H i (stage H i bias moves) src).trans
    (transfer (modulus_spec parameter i).2 (f (Jb H i)) (radix H i) bias moves)

#print axioms lot_order
end
end AdaptiveTape.NativeAstraChart.Slab.Wing.Group.Slice
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
