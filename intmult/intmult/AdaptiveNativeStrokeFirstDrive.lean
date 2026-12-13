/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativeStrokeFirstPass
import AdaptiveNativeStrokeClockDrive
import AdaptiveNativeStrokeBatchRows

namespace AdaptiveTape.NativeAstraChart.Slab.Wing.Group.Slice
open OAI.Computability.IntegerMultiplication Code Bits Filter
open OAI.Computability.NearSquareRoot Space InterchangeROMBinary Interchange
open NativeLiveFrame NativeLiveFrame.Radices NativeStrideGather NativeFourier
open InterchangeFrameExec Layout Walk AstraPivot.Physical NativeSite.AstraMint ReadyMint StrokeSchedule
noncomputable section
set_option maxHeartbeats 790000
set_option synthInstance.maxSize 512
attribute [local instance] Slice.prime
variable {c t : ℕ} (H : Ready c t) (s : Here H)

abbrev packetOf := BankJob.atPacket H s.i

def preparedGrid (b : BatchIx H s.i) (_ : Fin (B H s.i).R) (d : (packetOf H s).Dest) :=
  walk H s.i (liveCell H s b s.x ((packetOf H s).src d))
    (explicit H s.i ((packetOf H s).action d))

def preparedRows (b : BatchIx H s.i) := (packetOf H s).firstRows.map fun d =>
  (diagonal H s.i (preparedGrid H s b) d).code

def prepareCount := (scheduleBy (explicit H s.i)
  (instrRoute H s.i (packetOf H s).src (packetOf H s).action)).length

/-- Run the prepare route on a live batch. No explicit gates, headings,
key lists or selected source registers occur among the inputs. -/
theorem firstDrive : ∃ d q e, ∀ᶠ t in atTop, ∀ᶠ c in atTop, ∀ H : Ready c t,
    ∀ {C V : Type} [Codec C] [Codec V] (b : ∀ s : Here H, BatchIx H s.i)
      (v : ∀ s : Here H, Lab t s.i) (carry : Here H → C) (input : Here H → V) {g : ℕ},
    NativeAstraChart.Pass (fun s : Here H => budget t g s.i) input
      (fun s => (H.clock.radices.context s.i,batchRows H s s.x (b s),carry s)) →
    Series H (fun s : Here H => s.i) (d+(q+g)+e) input
      (fun s => (preparedRows H s (b s),carry s)) (prepareCount H) := by
  obtain ⟨q,hq⟩ := BankJob.firstPass
  obtain ⟨d,K,hK⟩ := BankJob.rowsDom
  obtain ⟨e,he⟩ := clockDrive
  refine ⟨d,q,e,?_⟩
  filter_upwards [hq] with t ht
  filter_upwards [ht] with c hc
  intro H C V _ _ b v carry input g prep
  refine he H (fun s : Here H => s.i) (A := fun s => Lab t s.i)
    (D := fun s => (packetOf H s).Dest) b v (fun s => (packetOf H s).firstRows)
    (fun s => (packetOf H s).rowsPerm) (fun s _ => liveCell H s (b s) s.x)
    (fun s => (packetOf H s).src) (fun s => (packetOf H s).action) carry input
    (K := K) (n := fun s => Fintype.card (Lab t s.i)) (fun s => (packetOf H s).labelRank)
    (fun s => hK (packetOf H s)) ?_ ?_
  · exact BoundedTask.on (hc H) (fun s : Here H => s.i)
  · exact prep.eq (fun s => congrArg (fun rows => (H.clock.radices.context s.i,rows,carry s))
      (diagonal_live H s s.x (b s)).symm)

#print axioms firstDrive
end
end AdaptiveTape.NativeAstraChart.Slab.Wing.Group.Slice
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
