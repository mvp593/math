/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativeAstraGatesDeck
import AdaptiveNativeAstraPivotLot

/-! Instantiation at the five-layer lot with the actual live shape. Only
the proof of the radix exponent equality is transported; no list is
reordered (or deduplicated) when passing to the chart alphabet. -/
namespace AdaptiveTape.NativeAstraChart.Slab.Wing.Group.Slice
open OAI.Computability.NearSquareRoot.Interchange
open NativeLiveFrame NativeLiveFrame.Radices NativeStrideGather NativeFourier
open InterchangeFrameExec Layout Walk AstraPivot.Physical
noncomputable section
set_option maxHeartbeats 80000
set_option synthInstance.maxSize 512
variable {cutoff parameter : ℕ} (H : Ready cutoff parameter) (i : WidePacket cutoff)
open OAI.Computability.NearSquareRoot.AdaptiveTape
attribute [local instance] prime

theorem radix : AstraPivot.Physical.k parameter i =
    adaptiveLabelRadixExponent (Mod (parameter := parameter) i) (m (Jb H i)) :=
  congrArg (fun p => adaptiveLabelRadixExponent p (m (Jb H i))) (modulus_eq parameter i).symm

variable (bias : Fiber H i →+ Fiber H i) (moves : Fin (m (Jb H i)) → Fiber H i →+ Fiber H i)

def lot (X : Lab parameter i → Fin (T (Jb H i)) → Fiber H i) : AstraPivot.Recipe.Lot where
  p := Mod (parameter := parameter) i
  hp := prime parameter i
  odd := (modulus_spec parameter i).2
  m := m (Jb H i)
  hm := physicalArity H i
  d := (B H i).C
  f := f (Jb H i)
  G := G (Jb H i)
  S := S (Jb H i)
  n := T (Jb H i)
  shape := (congrArg (fun k => AstraPivot.Capacity (Mod (parameter := parameter) i) k (f (Jb H i))
    (m (Jb H i)) (G (Jb H i)) (S (Jb H i))) (radix H i).symm).trans (shape (reserve_eq H i))
  bias := bias
  moves := moves
  X v := X (cast (congrArg (AstraPivot.Lbl (Mod (parameter := parameter) i)) (radix H i).symm) v)

abbrev stage := AstraPivot.plan (Mod (parameter := parameter) i) (AstraPivot.Physical.k parameter i) bias moves

#print axioms lot
#print axioms radix
end
end AdaptiveTape.NativeAstraChart.Slab.Wing.Group.Slice
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
