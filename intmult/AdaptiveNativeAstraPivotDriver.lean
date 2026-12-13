/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativeAstraPivotPlacement
import AdaptiveNativeAstraPivotClock

/-! # The compressed script implements the actual path interpreter stage

The label selects a prefix; neither the shift nor clock is an address
coordinate.  The selected power-of-two query moves exactly the suffix
main pair.  The same literal script covers every prefix and all padded
clock rows, even when the predictor shift is exceptional. -/

namespace AdaptiveTape.AstraPivot
open OAI.Computability.NearSquareRoot.Interchange StageScript
open NativeSite NativeFourier
noncomputable section
set_option maxHeartbeats 1400000
set_option synthInstance.maxSize 512

variable (a : Slice) {k : ℕ} {D : Swaps a.m a.S} (W : Placement a.p k D) (hp : 2 < a.p)

def program (a : Slice) (k s : ℕ) := plan a.p k (Clock.bias a s) (Clock.moved a s)

def execute (W : Placement a.p k D) (hp : 2 < a.p) (s : ℕ)
    (u : Lbl a.p k → Fin a.layout.pre) (x : Pencil.Data a) (v : Lbl a.p k) (z : Fin a.S) :=
  let y := (layout W.count).symm z
  let X := fun w t => Clock.row a (u w) (loc W.count y.1 y.2.1 t) x
  eval (perm hp k a.m W.width) (program a k s) X v y.2.2

theorem execute_eq (s : ℕ) (hs : s < a.tree.stageLen)
    (u : Lbl a.p k → Fin a.layout.pre) (x : Pencil.Data a) (v : Lbl a.p k) (z : Fin a.S) :
    execute a W hp s u x v z = Clock.row a (u v) z (Pencil.stage a D 0 s x) := by
  obtain ⟨⟨g,l,t⟩,rfl⟩ := (layout W.count).surjective z
  simp only [execute,Equiv.symm_apply_apply,program]
  let X := fun w d => Clock.row a (u w) d x
  refine (plan_physical W.count hp g l (Clock.bias a s) (Clock.moved a s) X v t).trans ?_
  rw [Clock.stage_eq a D s hs]
  simp only [W.query]; rfl

theorem program_conversions (s : ℕ) :
    let k := OAI.Computability.NearSquareRoot.AdaptiveTape.adaptiveLabelRadixExponent a.p a.m
    cost quote (program a k s) ≤ 4 * (1 + incidence a.p k) * Fintype.card (Lbl a.p k) :=
  conversions_adaptive (Clock.bias a s) (Clock.moved a s) a.p a.arity
end
#print axioms execute_eq
#print axioms program_conversions
end AdaptiveTape.AstraPivot
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
