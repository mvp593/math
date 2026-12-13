/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativeStrokeLocalKeys
import AdaptiveNativeStrokeTake

namespace AdaptiveTape.NativeSite.AstraMint.StrokeLocalKeys
open OAI.Computability.IntegerMultiplication Code Bits Strip Staff
open NativeLiveFrame NativeLiveFrame.Radices NativeStrideGather NativeFourier
open InterchangeFrameExec NativeAstraChart NativeAstraChart.Layout AstraPivot.Physical AstraTri
open NativeAstraChart.Slab NativeAstraChart.Slab.Wing NativeAstraChart.Slab.Wing.Group
open NativeAstraChart.Slab.Wing.Group.Slice ReadyMint StrokeTake StrokeFirst StrokeSecond
noncomputable section
set_option maxHeartbeats 650000
set_option synthInstance.maxSize 512
variable {cutoff parameter : ℕ} (H : Ready cutoff parameter) (i : WidePacket cutoff)

def pullKey (b : Bool) (j : Fin (m (Jb H i))) (a : Ax parameter i) (c : Value H i) : Scalar :=
  let u : StrokeFeed.Injection := ⟨cutoff,parameter,⟨H⟩,i,emptyCell H i,.inr j,a,c⟩
  (tally (P (Jb H i)),tally (T (Jb H i)),StrokePullScan.fields (dosePull u j b) j b)

theorem pullPass :
    ∃ d, ∀ {cutoff parameter : ℕ} (H : Ready cutoff parameter) {J : Type}
      (w : J → WidePacket cutoff) (x : ∀ j, Cell H (w j)) (b : J → Bool)
      (s : ∀ j, Fin (m (Jb H (w j)))) (a : ∀ j, Ax parameter (w j)) (c : ∀ j, Value H (w j)),
      Pass (fun j => budget parameter d (w j))
        (fun j => (pullKey H (w j) (b j) (s j) (a j) (c j),(x j).code))
        (fun j => (Slice.free H (w j)
          (if b j then gateGatherSecond (s j) (a j) (c j) else gatePull (s j) (a j) (c j)) (x j)).code) := by
  obtain ⟨d,hd⟩ := pullRequest
  refine ⟨d,?_⟩
  intro cutoff parameter H J w x b s a c
  have run := hd H w x s b a c
  unfold pullInput at run
  refine run.header.eq ?_
  intro j; cases h : b j <;> rfl

#print axioms pullPass
end
end AdaptiveTape.NativeSite.AstraMint.StrokeLocalKeys
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
