/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativeStrokeThirdPass
import AdaptiveNativeStrokeSecondDrive

namespace AdaptiveTape.NativeSite.AstraMint.BankJob.RectOrder
open OAI.Computability.IntegerMultiplication Code Bits Filter
open NativeLiveFrame NativeLiveFrame.Radices NativeStrideGather NativeFourier InterchangeFrameExec
open NativeAstraChart.Slab.Wing.Group NativeAstraChart.Slab.Wing.Group.Slice ReadyMint
noncomputable section
set_option maxHeartbeats 660000
set_option synthInstance.maxSize 512

def gatherGrid (u : BankJob) (x : u.signal u.Dest) :=
  u.routed (gatherFrom u) (gatherOp u) (partialGrid u x)

def gatherCount (u : BankJob) := u.routeCount (gatherFrom u) (gatherOp u)

/-- Drive all selected rows into the common layout from an actual prepared trace. -/
theorem thirdDrive (o : RectOrder) :
    ∃ e, ∀ᶠ t in atTop, ∀ᶠ c in atTop, ∀ H : Ready c t, ∀ {J C V : Type} [Codec C] [Codec V]
    (i : J → WidePacket c) (_b : ∀ j, BatchIx H (i j)) (_v : ∀ j, Lab t (i j))
    (X : ∀ j, (atPacket H (i j)).signal (atPacket H (i j)).Dest)
    (input : J → V) (carry : J → C) {n : J → ℕ} {g : ℕ},
    Series H i g input (fun j => let u := atPacket H (i j)
      (readRows u (o.prepRows u) (X j),H.clock.radices.context (i j),carry j)) n →
    Series H i (g+e) input (fun j => let u := atPacket H (i j)
      (readRows u (o.terms true u) (gatherGrid u (X j)),H.clock.radices.context (i j),carry j))
      (fun j => let u := atPacket H (i j); n j + alignCount u + gatherCount u) := by
  obtain ⟨a,h⟩ := o.secondDrive
  obtain ⟨b,k⟩ := orderDrive o.partialRows o.partialPerm (o.terms true) (o.termsPerm true)
    (o.termsDom true) gatherFrom gatherOp o.thirdPass
  refine ⟨a+b,?_⟩
  filter_upwards [h,k] with t ht kt
  filter_upwards [ht,kt] with c hc kc
  intro H J C V _ _ i batch v X input carry n g prev
  rw [← Nat.add_assoc]
  exact kc H i batch v (fun j => partialGrid (atPacket H (i j)) (X j)) input carry
    (hc H i batch v X input carry prev)

#print axioms thirdDrive
end
end AdaptiveTape.NativeSite.AstraMint.BankJob.RectOrder
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
