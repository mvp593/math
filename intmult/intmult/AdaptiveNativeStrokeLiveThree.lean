/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativeStrokeReadyOrder
import AdaptiveNativeStrokeFirstDrive
import AdaptiveNativeStrokeThirdDrive

namespace AdaptiveTape.NativeAstraChart.Slab.Wing.Group.Slice
open OAI.Computability.IntegerMultiplication Code Bits Filter
open NativeLiveFrame NativeLiveFrame.Radices NativeStrideGather NativeFourier InterchangeFrameExec
open NativeSite.AstraMint ReadyMint BankJob.RectOrder
noncomputable section
set_option maxHeartbeats 720000
set_option synthInstance.maxSize 512
variable {c t : ℕ} (H : Ready c t) (s : Here H)

def gathered (b : BatchIx H s.i) := gatherGrid (packetOf H s) (preparedGrid H s b)

def countThree := prepareCount H s + alignCount (packetOf H s) + gatherCount (packetOf H s)

/-- Starting only from the original clock, batch rows and carry, run prepare,
align, the local partial table, and gather in sequence. -/
theorem liveThree : ∃ d q e a, ∀ᶠ t in atTop, ∀ᶠ c in atTop, ∀ H : Ready c t,
    ∀ {C V : Type} [Codec C] [Codec V] (b : ∀ s : Here H, BatchIx H s.i)
      (v : ∀ s : Here H, Lab t s.i) (carry : Here H → C) (input : Here H → V) {g : ℕ},
    NativeAstraChart.Pass (fun s : Here H => budget t g s.i) input
      (fun s => (H.clock.radices.context s.i,batchRows H s s.x (b s),carry s)) →
    Series H (fun s : Here H => s.i) (d+(q+g)+e+a) input
      (fun s => (BankJob.readRows (packetOf H s) (BankJob.readyOrder.terms true (packetOf H s))
        (gathered H s (b s)),H.clock.radices.context s.i,carry s)) (countThree H) := by
  obtain ⟨d,q,e,h⟩ := firstDrive
  obtain ⟨a,k⟩ := BankJob.readyOrder.thirdDrive
  refine ⟨d,q,e,a,?_⟩
  filter_upwards [h,k] with t ht kt
  filter_upwards [ht,kt] with c hc kc
  intro H C V _ _ b v carry input g pre
  let more := fun s : Here H => (H.clock.radices.context s.i,carry s)
  refine kc H (fun s : Here H => s.i) b v (fun s => preparedGrid H s (b s)) input carry
    (g := d+(q+g)+e) (n := prepareCount H) ?_
  exact hc H b v more input (g := g) (pre.post (fun z => (z.1,z.2.1,z.1,z.2.2)) (by fun_prop))

#print axioms liveThree
end
end AdaptiveTape.NativeAstraChart.Slab.Wing.Group.Slice
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
