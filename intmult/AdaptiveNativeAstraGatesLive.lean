/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativeAstraGatesRecord
import AdaptiveNativeAstraGatesOrder
import AdaptiveNativeAstraChartPull

/-! Literal input and ordered route trace of the live Lot. The table
handler is arbitrary; only the route behavior and ordering are asserted. -/
namespace AdaptiveTape.NativeAstraChart.Slab.Wing.Group.Slice
open OAI.Computability.NearSquareRoot.Interchange
open NativeLiveFrame NativeLiveFrame.Radices NativeStrideGather NativeFourier
open InterchangeFrameExec Layout Walk AstraPivot.Physical
noncomputable section
set_option maxHeartbeats 90000
set_option synthInstance.maxSize 512
variable {cutoff parameter : ℕ} (H : Ready cutoff parameter) (i : WidePacket cutoff)
attribute [local instance] Slice.prime

variable (b : BatchIx H i) (u : Fin (pre (Jb H i))) (v : Lab parameter i)
  (r : Fin (B H i).R) (c : Fin (B H i).C) (g : Fin (G (Jb H i))) (s : Fin (S (Jb H i)))

def live : Lab parameter i → Cell H i := fun a => label (Jb H i) (col H i b a)

theorem live_input (z : LandAt H i) :
    deck H i u r (live H i b) v (AstraPivot.loc (shape (reserve_eq H i)) g s z) c =
      Group.pull i b u v r c g s z := Group.source i b u v r c g s z

theorem live_route (op : Instr H i) (z : LandAt H i) :
    (walk H i (live H i b v) (emit H i op)).atF (Mod (parameter := parameter) i)
      (place H i u r c g s z) = Group.pull i b u v r c g s
        ((AstraPivot.Pin.route (modulus_spec parameter i).2 _ _ (f (Jb H i)) op).symm z) :=
  (route_read H i b u v r c g s (live H i b v) op z (Mod (parameter := parameter) i)).trans
    (Group.source i b u v r c g s _)

variable (bias : Fiber H i →+ Fiber H i) (moves : Fin (m (Jb H i)) → Fiber H i →+ Fiber H i)

include v in
theorem record_lot (h : Handler H i (Fiber H i)) (Y : Lab parameter i → Cell H i) :
    (record H i h (stage H i bias moves) Y).2.flatMap EntryRow.ops =
      cast (congrArg (fun e => List (AstraPivot.Slot (Mod (parameter := parameter) i) e (m (Jb H i))))
        (radix H i).symm) (lot H i bias moves (deck H i u r Y)).slots := by
  let src := fun _ : ℕ => Y v
  exact (record_order H i h (stage H i bias moves) Y).trans
    ((stage_letters H i (stage H i bias moves) src).symm.trans
      (lot_order H i bias moves (deck H i u r Y) src))

#print axioms live_input
#print axioms live_route
#print axioms record_lot
end
end AdaptiveTape.NativeAstraChart.Slab.Wing.Group.Slice
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
