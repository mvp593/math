/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativeStrokeSecondPass
import AdaptiveNativeStrokePartialChain

namespace AdaptiveTape.NativeSite.AstraMint.BankJob.RectOrder
open OAI.Computability.IntegerMultiplication Code Bits Filter
open NativeLiveFrame NativeLiveFrame.Radices NativeStrideGather NativeFourier InterchangeFrameExec
open NativeAstraChart.Slab.Wing.Group NativeAstraChart.Slab.Wing.Group.Slice ReadyMint
noncomputable section
set_option maxHeartbeats 660000
set_option synthInstance.maxSize 512

def alignedGrid (u : BankJob) (x : u.signal u.Dest) := u.routed (alignFrom u) (alignOp u) x

def partialGrid (u : BankJob) (x : u.signal u.Dest) : u.signal u.PartialDest :=
  fun r => tableHandler u.H u.i (partialOp u) (alignedGrid u x r)

def alignCount (u : BankJob) := u.routeCount (alignFrom u) (alignOp u)

/-- The alignment drive and the first table run on the preceding live bank,
with the same key order throughout. Only the route adds recursive calls. -/
theorem secondDrive (o : RectOrder) :
    ∃ e, ∀ᶠ t in atTop, ∀ᶠ c in atTop, ∀ H : Ready c t, ∀ {J C V : Type} [Codec C] [Codec V]
    (i : J → WidePacket c) (_b : ∀ j, BatchIx H (i j)) (_v : ∀ j, Lab t (i j))
    (X : ∀ j, (atPacket H (i j)).signal (atPacket H (i j)).Dest)
    (input : J → V) (carry : J → C) {n : J → ℕ} {g : ℕ},
    Series H i g input (fun j => let u := atPacket H (i j)
      (readRows u (o.prepRows u) (X j),H.clock.radices.context (i j),carry j)) n →
    Series H i (g+e) input (fun j => let u := atPacket H (i j)
      (readRows u (o.partialRows u) (partialGrid u (X j)),H.clock.radices.context (i j),carry j))
      (fun j => n j + alignCount (atPacket H (i j))) := by
  obtain ⟨a,h⟩ := orderDrive o.prepRows o.prepPerm o.aligned o.alignedPerm o.alignedDom
    alignFrom alignOp o.secondPass
  obtain ⟨b,k⟩ := o.partialChain
  refine ⟨a+b,?_⟩
  filter_upwards [h,k] with t ht kt
  filter_upwards [ht,kt] with c hc kc
  intro H J C V _ _ i batch v X input carry n g prev
  rw [← Nat.add_assoc]
  have driven := hc H i batch v X input carry prev
  exact kc H i (fun j => alignedGrid (atPacket H (i j)) (X j)) input carry driven

#print axioms secondDrive
end
end AdaptiveTape.NativeSite.AstraMint.BankJob.RectOrder
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
