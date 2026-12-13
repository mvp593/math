/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativeStrokeExact

namespace AdaptiveTape.NativeAstraChart.Slab.Wing.Group.Slice
open OAI.Computability.IntegerMultiplication Code Bits Carry
open NativeLiveFrame NativeLiveFrame.Radices NativeStrideGather NativeFourier
open InterchangeFrameExec Layout Walk AstraPivot.Physical NativeSite.AstraMint ReadyMint
noncomputable section
set_option maxHeartbeats 520000
set_option synthInstance.maxSize 512
variable {cutoff parameter : ℕ} (H : Ready cutoff parameter) (t : Here H)
attribute [local instance] Slice.prime
variable (b : BatchIx H t.i) (v : Lab parameter t.i)

/-- Canonical re-encoding from the grid is literally the same live row,
not just a congruence modulo the packet prime. -/
theorem register_live (x : t.Data) :
    register H t.i (fun u r => deck H t.i u r (liveCell H t b x) v) = liveCell H t b x v := by
  have eq : (register H t.i (fun u r => deck H t.i u r (liveCell H t b x) v)).x =
      (liveCell H t b x v).x := by
    funext z
    obtain ⟨⟨⟨u,r,c⟩,s⟩,rfl⟩ := (grid H t.i).surjective z
    change born (readGrid H t.i _ (grid H t.i ((u,r,c),s))).val = _
    rw [readGrid,Equiv.symm_apply_apply]
    have val := wordValZ_born_val (x (liveAddress H t b v (site (sub H t.i u r c) s)))
    exact congrArg (fun a => born (ZMod.val a)) val
  have ext (a b : Cell H t.i) (h : a.x = b.x) : a = b := by
    cases a; cases b; congr 1
  exact ext _ _ eq

/-- The diagonal projection of the shift-indexed reference calculation
is the canonical score output on this entire batch, byte for byte. -/
theorem replay_bytes :
    register H t.i (fun u r => deck H t.i u r (pencilReplay H t b r).1 v) =
      liveCell H t b t.result v := by
  refine Eq.trans ?_ (register_live H t b v t.result)
  exact congrArg (register H t.i) (funext fun u => funext fun r =>
    congrFun (pencilReplay_read H t b r u) v)

#print axioms register_live
#print axioms replay_bytes
end
end AdaptiveTape.NativeAstraChart.Slab.Wing.Group.Slice
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
