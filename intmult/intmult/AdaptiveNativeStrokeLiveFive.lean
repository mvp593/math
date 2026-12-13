/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativeStrokeLiveFour
import AdaptiveNativeStrokeFifthDrive

namespace AdaptiveTape.NativeAstraChart.Slab.Wing.Group.Slice
open OAI.Computability.IntegerMultiplication Code Bits Filter
open NativeLiveFrame NativeLiveFrame.Radices NativeStrideGather NativeFourier InterchangeFrameExec
open NativeSite.AstraMint ReadyMint BankJob.RectOrder
noncomputable section
set_option maxHeartbeats 740000
set_option synthInstance.maxSize 512
variable {c t : ℕ} (H : Ready c t) (s : Here H)

def unaligned (b : BatchIx H s.i) := undoGrid (packetOf H s) (distributed H s b)

def countFive := countFour H s + undoCount (packetOf H s)

theorem liveFive : ∃ d q e a z r, ∀ᶠ t in atTop, ∀ᶠ c in atTop, ∀ H : Ready c t,
    ∀ {C V : Type} [Codec C] [Codec V] (b : ∀ s : Here H, BatchIx H s.i)
      (_v : ∀ s : Here H, Lab t s.i) (carry : Here H → C) (input : Here H → V) {g : ℕ},
    NativeAstraChart.Pass (fun s : Here H => budget t g s.i) input
      (fun s => (H.clock.radices.context s.i,batchRows H s s.x (b s),carry s)) →
    Series H (fun s : Here H => s.i) (d+(q+g)+e+a+z+r) input
      (fun s => (BankJob.readRows (packetOf H s) (BankJob.readyOrder.undoneRows (packetOf H s))
        (unaligned H s (b s)),H.clock.radices.context s.i,carry s)) (countFive H) := by
  obtain ⟨d,q,e,a,z,h⟩ := liveFour
  obtain ⟨r,k⟩ := BankJob.readyOrder.fifthDrive
  refine ⟨d,q,e,a,z,r,?_⟩
  filter_upwards [h,k] with t ht kt
  filter_upwards [ht,kt] with c hc kc
  intro H C V _ _ b v carry input g pre
  exact kc H (fun s : Here H => s.i) b v (fun s => distributed H s (b s)) input carry
    (g := d+(q+g)+e+a+z) (n := countFour H) (hc H b v carry input pre)

#print axioms liveFive
end
end AdaptiveTape.NativeAstraChart.Slab.Wing.Group.Slice
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
