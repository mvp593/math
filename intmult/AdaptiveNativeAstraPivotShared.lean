/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativeAstraPivotMerged
import AdaptiveNativeAstraPivotDriver

/-! A single prepared-register arithmetic stage of the true predictor,
with dense private-clock coefficient actions before one shared restore. -/
namespace AdaptiveTape.AstraPivot.Recipe
open NativeSite NativeFourier
noncomputable section
set_option maxHeartbeats 1200000
set_option synthInstance.maxSize 512
variable (a : Slice) {k : ℕ} {D : Swaps a.m a.S} (W : Placement a.p k D) (hp : 2 < a.p)

def shared (s : ℕ) (u : Lbl a.p k → Fin a.layout.pre) (x : Pencil.Data a) :=
  merged W.count hp (Clock.bias a s) (Clock.moved a s) (fun v t => Clock.row a (u v) t x)

theorem shared_eq (s : ℕ) (hs : s < a.tree.stageLen)
    (u : Lbl a.p k → Fin a.layout.pre) (x : Pencil.Data a) (v : Lbl a.p k) (z : Fin a.S) :
    shared a W hp s u x v z = Clock.row a (u v) z (Pencil.stage a D 0 s x) := by
  unfold shared
  rw [merged_eq,Clock.stage_eq a D s hs]
  simp only [W.query]
end
#print axioms shared_eq
end AdaptiveTape.AstraPivot.Recipe
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
