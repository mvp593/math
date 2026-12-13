/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativeStrokeLiveStart
import AdaptiveNativeStrokeEdges

namespace AdaptiveTape.NativeAstraChart.Slab.Wing.Group.Slice
open OAI.Computability.IntegerMultiplication Code Bits
open OAI.Computability.NearSquareRoot.Space
open NativeLiveFrame NativeLiveFrame.Radices NativeStrideGather NativeFourier InterchangeFrameExec
open NativeSite.AstraMint ReadyMint StrokeMinor.Control
noncomputable section
set_option maxHeartbeats 650000
set_option synthInstance.maxSize 512

theorem liveEdges : ∃ g, ∀ {c t : ℕ} (H : Ready c t),
    NativeAstraChart.Pass (fun s : Here H => budget t g s.i) (fun s => (s.tickets,s.initial))
      (fun s => (H.clock.radices.context s.i,s.tickets,batchRows H s s.x (firstIx H s),
        batchRows H s s.x (lastIx H s),totalMark H s)) := by
  obtain ⟨e,h⟩ := liveStart
  refine ⟨e+1,?_⟩
  intro c t H
  let w := fun s : Here H => s.i
  have start := NativeAstraChart.Pass.promote (w := w) (h H) (Nat.le_succ e)
  have plan := NativeAstraChart.Pass.promote (w := id) (makePlan H) (Nat.le_add_left 1 e)
  have width : NativeAstraChart.Pass (budget t (e+1)) H.clock.radices.context
      (fun i => tally (Fintype.card (Lab t i))) := by
    refine (plan.post (fun q => q.2.2.2.2.2.2) (by fun_prop)).eq ?_
    intro i
    exact congrArg (fun q : Tally × Tally × Core => q.2.2.2.2.2.2) (BankJob.atPacket H i).planEq
  have a := (start.post (fun q => q.2.2) (by fun_prop)).trans (BoundedTask.on width w)
  have p := (a.pair (start.post (fun q => q.2.1) (by fun_prop))).post edges edges_easy
  refine ((start.pair p).post (fun q => (q.1.2.2,q.1.1,q.2)) (by fun_prop)).eq ?_
  intro s
  exact congrArg (fun z => (H.clock.radices.context s.i,s.tickets,z)) (splitStock H s)

#print axioms liveEdges
end
end AdaptiveTape.NativeAstraChart.Slab.Wing.Group.Slice
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
