/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativeStrokeMixed
import AdaptiveNativeStrokeTimeline
import AdaptiveNativeStrokeLoopPrice

namespace AdaptiveTape.NativeAstraChart.Slab.Wing.Group.Slice
open OAI.Computability.IntegerMultiplication Code Bits
open OAI.Computability.NearSquareRoot Space InterchangeROMBinary
open NativeLiveFrame NativeLiveFrame.Radices NativeStrideGather NativeFourier
open InterchangeFrameExec Layout Walk AstraPivot.Physical NativeSite.AstraMint ReadyMint
noncomputable section
set_option maxHeartbeats 650000
set_option synthInstance.maxSize 512
variable {cutoff parameter : ℕ} (H : Ready cutoff parameter) {X : Type} [Codec X]
  (tag : ∀ i, Atom H i → X) (e : ℕ)

/-- A local command may mint only the current row's slot and perform its
triangular update. The following exchange is issued by the interpreter. -/
def Prepares := NativeAstraChart.Pass (fun u : Occ H => budget parameter e u.1)
  (fun u => (tag u.1 u.2.2,arrival H u))
  (fun u => ((score H).context u.1,[Program.addresses u.1 (mixedRow H u.1 u.2.1 u.2.2)]))

theorem atomicRibbon (h : Prepares H tag e) :
    Ribbon (fun u : Occ H => budget parameter e u.1)
      (fun u => (tag u.1 u.2.2,arrival H u)) (departure H) (toll H) :=
  (mixedRibbon H (fun u : Occ H => u.1) (fun u => u.2.1) (fun u => u.2.2) e).load h

/-- Run on the actual row after each prefix. Neither intermediate values
nor a paid log occur in the input. The log is the one used by `replay`. -/
theorem runTimeline (h : Prepares H tag e) {I : Type} (w : I → WidePacket cutoff)
    (x : ∀ j, Cell H (w j)) (gs : ∀ j, List (Atom H (w j))) {C d : ℕ}
    (hn : ∀ j, (gs j).length ≤ C * (W parameter (w j)+1)^d) :
    Ribbon (fun j => budget parameter (d+e) (w j))
      (fun j => ((gs j).map (tag (w j)),(x j).code))
      (fun j => (walk H (w j) (x j) (gs j)).code)
      (fun j => paidCalls (w j) (singles H (w j) (entries H (w j) (x j) (gs j)))) := by
  let p := fun j => journey H (w j) (x j) (gs j)
  have len : NativeAstraChart.Fits (fun j => budget parameter (d+e) (w j))
      (fun j => (p j).schedule.length * (budget parameter e (w j)+1)) := by
    apply loopPrice w (C := C) e
    intro j
    change (timeline H _ _ _).length ≤ _
    rw [timeline_length]; exact hn j
  have pay := cellPrice H w (d+e) (fun j => walk H (w j) (x j) (gs j))
  have r := (atomicRibbon H tag e h).roll (D := fun j => budget parameter e (w j)) p
    (fun j u hu => (congrArg (budget parameter e) (timeline_packet H (w j) (x j) (gs j) hu)).le)
    len pay
  simp only [p,journey,timeline_input,timeline_paid] at r
  exact r

#print axioms atomicRibbon
#print axioms runTimeline
end
end AdaptiveTape.NativeAstraChart.Slab.Wing.Group.Slice
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
