/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativeStrokeBankPlan
import AdaptiveNativeStrokeTwo
import AdaptiveNativeStrokeRegister
import AdaptiveNativeStrokeBlocks
import AdaptiveNativeStrokeWordSum

namespace AdaptiveTape.NativeSite.AstraMint.BankJob
open OAI.Computability.IntegerMultiplication Code Bits
open NativeLiveFrame NativeLiveFrame.Radices NativeFourier InterchangeFrameExec ReadyMint
open NativeAstraChart.Layout NativeAstraChart.Slab.Wing NativeAstraChart.Slab.Wing.Group NativeAstraChart.Slab.Wing.Group.Slice
noncomputable section
set_option maxHeartbeats 680000
set_option synthInstance.maxSize 512

theorem colsDom : Dom R (fun u => cols u.j) := by
  refine ((Dom.const R 2).mul labelsDom).mono fun u => ?_
  have h := Fintype.card_congr (StrokeTwo.colEquiv u.H u.i)
  rw [Fintype.card_prod,Fintype.card_fin,Fintype.card_fin] at h
  exact h.ge.trans (Nat.mul_le_mul_right _ (StrokeTwo.batches_le_two u.H u.i))

theorem columnFits {I : Type} (w : I → BankJob) (X : ∀ i, Column (w i).H (w i).i) :
    Fits (fun i => (w i).R) (fun i => (w i).V) (fun i => (register (w i).H (w i).i (X i)).code) := by
  have hp (i : I) : (w i).prime.Prime := (score (w i).H).prime (w i).i
  have ho (i : I) : (w i).prime % 2 = 1 := (score (w i).H).odd (w i).i
  have hs (i : I) : (w i).prime ≤ m (w i).j + 2 := by rw [Nat.add_comm]; exact (score (w i).H).small (w i).i
  let data := fun i => readGrid (w i).H (w i).i (X i)
  exact (StrokeWordSum.addBank (len := fun i => M (w i).j) (N := fun i => (w i).V)
    hp ho hs (arityDom.map w) (fun i => (spanPT (w i).j).symm.le.trans (w i).pt) data data).start.easy Easy.snd.sndCompose

#print axioms colsDom
#print axioms columnFits
end
end AdaptiveTape.NativeSite.AstraMint.BankJob
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
