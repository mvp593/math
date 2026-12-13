/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativeStrokeLivePair
import AdaptiveNativeStrokeLiveExact

namespace AdaptiveTape.NativeAstraChart.Slab.Wing.Group.Slice
open OAI.Computability.IntegerMultiplication Code Bits Filter
open NativeLiveFrame NativeLiveFrame.Radices NativeStrideGather NativeFourier InterchangeFrameExec
open NativeSite.AstraMint ReadyMint
noncomputable section
set_option maxHeartbeats 760000
set_option synthInstance.maxSize 512

theorem liveBoth : ∃ e, ∀ᶠ t in atTop, ∀ᶠ c in atTop, ∀ H : Ready c t,
    Series H (fun s : Here H => s.i) e (fun s => (s.tickets,s.initial)) Score.Stroke.final
      (fun s => countSix H s + countSix H s) := by
  obtain ⟨d,q,e,a,z,r,w,l,h⟩ := liveSix
  obtain ⟨g,p⟩ := liveEdges
  refine ⟨d+(q+g)+e+a+z+r+w+l,?_⟩
  filter_upwards [h] with t ht
  filter_upwards [ht] with c hc H
  let v : ∀ s : Here H, Lab t s.i := fun _ _ _ => 0
  have side (b : ∀ s : Here H, BatchIx H s.i)
      (pre : NativeAstraChart.Pass (fun s : Here H => budget t g s.i) (fun s => (s.tickets,s.initial))
        (fun s => (H.clock.radices.context s.i,batchRows H s s.x (b s),s.tickets,totalMark H s))) :
      Series H (fun s : Here H => s.i) (d+(q+g)+e+a+z+r+w+l) (fun s => (s.tickets,s.initial))
        (fun s => (batchRows H s s.result (b s),H.clock.radices.context s.i,totalMark H s)) (countSix H) := by
    refine (hc H b v (totalMark H) _ (g := g) pre).output ?_
    intro s
    exact congrArg (fun rows => (rows,H.clock.radices.context s.i,totalMark H s)) (finishedBatch H s (b s))
  have left := side (firstIx H) ((p H).post (fun u => (u.1,u.2.2.1,u.2.1,u.2.2.2.2)) (by fun_prop))
  have right := side (lastIx H) ((p H).post (fun u => (u.1,u.2.2.2.1,u.2.1,u.2.2.2.2)) (by fun_prop))
  refine (left.stitchPair right).output ?_
  intro s
  rw [joinStock,flatten_stock]
  rfl

#print axioms liveBoth
end
end AdaptiveTape.NativeAstraChart.Slab.Wing.Group.Slice
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
