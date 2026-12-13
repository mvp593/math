/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativeStrokeCombineRun
import AdaptiveNativeStrokeTaggedCall
import AdaptiveNativeStrokeBankPlan
import AdaptiveNativeStrokeChunks

namespace AdaptiveTape.NativeAstraChart.Slab.Wing.Group.Slice
open OAI.Computability.IntegerMultiplication Code Bits Filter
open NativeLiveFrame NativeLiveFrame.Radices NativeStrideGather NativeFourier InterchangeFrameExec
open NativeSite.AstraMint ReadyMint
noncomputable section
set_option maxHeartbeats 620000
set_option synthInstance.maxSize 512

private theorem openingFits {I : Type} {J : I → Type} (A : ∀ i, Score (J i))
    (s : ∀ i, Score.Stroke (A i)) {N : I → ℕ} (bound : ∀ i, (A i).n (s i).i ≤ N i)
    (hc : NativeSite.AstraMint.Fits (fun i => (s i).B.R) N (fun i => (A i).context (s i).i)) :
    NativeSite.AstraMint.Fits (fun i => (s i).B.R) N (fun i => ((s i).tickets,(s i).initial)) := by
  have z := (Score.combineRun A s (fun i => (s i).x) (fun i _ => (s i).x) bound).start.easy Easy.snd
  exact (z.easy Easy.fst).pair (hc.pair (z.easy Easy.snd))

abbrev Launch := Σ c : ℕ, Σ t : ℕ, Σ h : PLift (Ready c t), Here h.down
namespace Launch
variable (u : Launch)
abbrev ready := u.2.2.1.down
abbrev stroke := u.2.2.2
abbrev packet := BankJob.atPacket u.ready u.stroke.i
abbrev rate := u.packet.R
abbrev vol := u.packet.V

theorem room {c t : ℕ} (h : Ready c t) (i : WidePacket c) :
    (score h).n i ≤ workingVolume h i := by simp only [score,workingVolume,Nat.le_add_right]

theorem launchFits : NativeSite.AstraMint.Fits rate vol (fun a => (a.stroke.tickets,a.stroke.initial)) := by
  have bound (a : Launch) : (score a.ready).n a.stroke.i ≤ a.vol := room a.ready a.stroke.i
  exact openingFits (fun a : Launch => score a.ready) stroke bound (BankJob.contextFits.pull packet)
end Launch

theorem liveStart : ∃ e, ∀ {c t : ℕ} (H : Ready c t),
    NativeAstraChart.Pass (fun s : Here H => budget t e s.i) (fun s => (s.tickets,s.initial))
      (fun s => (s.tickets,stock H s s.x,H.clock.radices.context s.i)) := by
  obtain ⟨e,h⟩ := workingRequest (Fast.easy Launch.launchFits (Easy.fst.pair (Easy.snd.compose unpackStock_easy)))
  refine ⟨e,?_⟩
  intro c t H
  have p := h H (fun s : Here H => s.i) (fun s => ⟨c,t,⟨H⟩,s⟩) (fun _ => le_rfl) (fun _ => le_rfl)
  exact p.eq fun s => congrArg (fun z => (s.tickets,z)) (unpack_stock H s s.x)

#print axioms liveStart
end
end AdaptiveTape.NativeAstraChart.Slab.Wing.Group.Slice
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
