/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativeStrokeLiveFive
import AdaptiveNativeStrokeCollectChain
import AdaptiveNativeStrokeSixthDrive

namespace AdaptiveTape.NativeAstraChart.Slab.Wing.Group.Slice
open OAI.Computability.IntegerMultiplication Code Bits Filter
open NativeLiveFrame NativeLiveFrame.Radices NativeStrideGather NativeFourier InterchangeFrameExec
open NativeSite.AstraMint ReadyMint BankJob.RectOrder
noncomputable section
set_option maxHeartbeats 810000
set_option synthInstance.maxSize 512
variable {c t : ℕ} (H : Ready c t) (s : Here H)

def accumulated (b : BatchIx H s.i) := (drawing H s (unaligned H s b)).combined

def finishedGrid (b : BatchIx H s.i) := finishGrid (packetOf H s) (accumulated H s b)

def countSix := countFive H s + restoreCount (packetOf H s)

/-- All six actual routes, including the ticket-driven sum between unalignment
and restoration. No intermediate bank, schedule or control table is provided. -/
theorem liveSix : ∃ d q e a z r w l, ∀ᶠ t in atTop, ∀ᶠ c in atTop, ∀ H : Ready c t,
    ∀ {C V : Type} [Codec C] [Codec V] (b : ∀ s : Here H, BatchIx H s.i)
      (_v : ∀ s : Here H, Lab t s.i) (carry : Here H → C) (input : Here H → V) {g : ℕ},
    NativeAstraChart.Pass (fun s : Here H => budget t g s.i) input
      (fun s => (H.clock.radices.context s.i,batchRows H s s.x (b s),s.tickets,carry s)) →
    Series H (fun s : Here H => s.i) (d+(q+g)+e+a+z+r+w+l) input
      (fun s => (BankJob.readRows (packetOf H s) (finalRows (packetOf H s))
        (finishedGrid H s (b s)),H.clock.radices.context s.i,carry s)) (countSix H) := by
  obtain ⟨d,q,e,a,z,r,h⟩ := liveFive
  obtain ⟨w,k⟩ := BankJob.readyOrder.collectChain
  obtain ⟨l,p⟩ := BankJob.readyOrder.sixthDrive
  refine ⟨d,q,e,a,z,r,w,l,?_⟩
  filter_upwards [h,k,p] with t ht kt pt
  filter_upwards [ht,kt,pt] with c hc kc pc
  intro H C V _ _ b v carry input g pre
  have first := hc H b v (fun s => (s.tickets,carry s)) input pre
  have mid := kc H (fun s => unaligned H s (b s)) input carry (n := countFive H)
    (g := d+(q+g)+e+a+z+r) first
  exact pc H (fun s : Here H => s.i) b v (fun s => accumulated H s (b s)) input carry
    (g := d+(q+g)+e+a+z+r+w) (n := countFive H) mid

#print axioms liveSix
end
end AdaptiveTape.NativeAstraChart.Slab.Wing.Group.Slice
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
