/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativeThinPairPass
import AdaptiveNativeThinFinishRows
import AdaptiveNativeAstraFourierSeeds

namespace AdaptiveTape.NativeFourier.ThinRun
open NativeSite.AstraMint
open OAI.Computability.IntegerMultiplication Code Bits Strip Staff
open NativeLiveFrame NativeLiveFrame.Radices InterchangeFrameExec
noncomputable section
set_option maxHeartbeats 1400000
set_option synthInstance.maxSize 512

section
variable {I V W X Y Z : Type} [Codec V] [Codec W] [Codec X] [Codec Y] [Codec Z]
  {R N : I → ℕ} {x : I → X} {y : I → Y} {z : I → Z} {v : I → V} {w : I → W}

private theorem launch {T : Type} [Codec T] {t : I → T}
    (pass : Fast R N x y) (head : Fast R N x z) (params : Fast R N z v)
    (form : Fast R N (fun i => (v i,y i)) w) (tickets : Fast R N z t) :
    Fast R N x (fun i => (t i,z i,w i)) :=
  (head.thenDo tickets).pair (head.pair (((head.thenDo params).pair pass).thenDo form))

private theorem strip (params : Fast R N x y) (finishRows : Fast R N (fun i => (y i,z i)) w) :
    Fast R N (fun i => (x i,z i)) (fun i => (x i,w i)) := by
  have hi := params.start.pair (finishRows.start.easy Easy.snd)
  have h := Fast.easy hi Easy.fst
  exact h.pair (((h.thenDo params).pair (Fast.easy hi Easy.snd)).thenDo finishRows)
end

private theorem up {X Y : Type} [Codec X] [Codec Y] {x : Case → X} {y : Case → Y}
    (h : Fast Case.R Case.count x y) : Fast Case.R Case.N x y := by
  obtain ⟨e,t⟩ := h
  have le (i : Case) : bill Case.R Case.count e i ≤ bill Case.R Case.N e i :=
    Nat.mul_le_mul_right _ (Nat.succ_le_succ (Mask.count_le i))
  exact ⟨e,t.mono le le⟩

theorem form_fast (hr : Spatial.Axes) : Fast Case.R Case.N Case.source (fun v => v.beginLoop false) := by
  have h := Spatial.input hr
  have e : Fast Case.R Case.N Case.source Mask.ctx := by
    refine (Fast.easy h.start Easy.fst).eq ?_
    intro v
    rfl
  exact launch h e Mask.mp (up formed_fast) (Mask.selector false)

def exposed (v : Case) := records v.batch
  (v.batch.deposit v.p (after v.H v.i true (indices v.H v.i true)))

theorem expose_fast : Fast Case.R Case.N (fun v => v.endLoop true) (fun v => (Mask.ctx v,exposed v)) :=
  strip Mask.mp (up FinishRows.finishRows)

#print axioms form_fast
#print axioms expose_fast
end
end AdaptiveTape.NativeFourier.ThinRun
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
