/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativeStrokeGridRead

namespace AdaptiveTape.NativeAstraChart.Slab.Wing.Group.Slice
open OAI.Computability.IntegerMultiplication Code Bits
open NativeLiveFrame NativeLiveFrame.Radices NativeStrideGather NativeFourier
open InterchangeFrameExec Layout Walk NativeSite.AstraMint ReadyMint
noncomputable section
set_option maxHeartbeats 540000
set_option synthInstance.maxSize 512
attribute [local instance] Slice.prime
variable {c t : ℕ} (H : Ready c t) (i : WidePacket c)
variable {A D : Type} [Fintype A] [Fintype D]

def gridValue (X : Fin (B H i).R → A → Cell H i) (a : A) :=
  readGrid H i (fun u r => deck H i u r (X r) a)

theorem gridMatrix (X : Fin (B H i).R → A → Cell H i)
    (op : (A → Fiber H i) → D → Fiber H i)
    (coeff : D → A → ZMod (Mod (parameter := t) i))
    (linear : ∀ x d k, op x d k = ∑ a, coeff d a * x a k) (d : D) :
    residueBuffer (∑ a, coeff d a • gridValue H i X a) =
      (diagonal H i (fun r => tableHandler H i op (X r)) d).code := by
  rw [StrokeMinor.GridRead33.diagonal_tableHandler_code H i (fun _ => op) X d]
  apply congrArg residueBuffer
  funext z
  rw [Finset.sum_apply,linear]
  rfl

#print axioms gridMatrix
end
end AdaptiveTape.NativeAstraChart.Slab.Wing.Group.Slice
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
