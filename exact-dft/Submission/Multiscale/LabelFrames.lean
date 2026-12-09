/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import Submission.Multiscale.Ambient
import Submission.Multiscale.FrameKernel

set_option autoImplicit false

/-! # The multiscale label frames as a generic frame family

The aux slots of a shape are numbered by any equivalence with `Fin a`; then
the primal and dual frames of every label are dot-dual linear maps from one
active column into the indicator space, as required by `FrameKernel`. -/

namespace Multiscale.Shape
open OAI.PowerSaving.Binary Finset
variable (S : Shape)

/-- Slot numbering of one active column. -/
def actEquiv {a : ℕ} (e : S.Aux ≃ Fin a) : (Unit ⊕ Fin a) ≃ S.Act :=
  Equiv.sumCongr (Equiv.refl Unit) e.symm

/-- A frame as a linear map on numbered columns. -/
def frameMap {a : ℕ} (e : S.Aux ≃ Fin a) (slots : S.Label → S.Act → Space S.Sym) (v : S.Label) :
    Space (Unit ⊕ Fin a) →ₗ[F] Space S.Sym where
  toFun x := ∑ b, x ((S.actEquiv e).symm b) • slots v b
  map_add' x y := by simp [add_smul, sum_add_distrib]
  map_smul' c x := by simp [smul_sum, mul_smul]

theorem frameMap_apply {a : ℕ} (e : S.Aux ≃ Fin a) (slots : S.Label → S.Act → Space S.Sym)
    (v : S.Label) (x : Space (Unit ⊕ Fin a)) :
    S.frameMap e slots v x = ∑ b, x ((S.actEquiv e).symm b) • slots v b := rfl

/-- The multiscale frames form a generic dual frame family. -/
def frames (hL : Odd S.L) {a : ℕ} (e : S.Aux ≃ Fin a) : FrameKernel.Frames S.Sym S.Label a where
  primal := S.frameMap e S.primalSlot
  dual := S.frameMap e S.dualSlot
  pairing v x y := by
    rw [S.frameMap_apply, S.frameMap_apply]
    let x' : Space S.Act := fun b => x ((S.actEquiv e).symm b)
    let y' : Space S.Act := fun b => y ((S.actEquiv e).symm b)
    have h := S.frame_dual hL v x' y'
    unfold primal dual at h
    change dot (∑ b, x' b • S.primalSlot v b) (∑ b, y' b • S.dualSlot v b) = _
    rw [h]
    unfold dot
    exact Fintype.sum_equiv (S.actEquiv e).symm _ _ (fun _ => rfl)

end Multiscale.Shape
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
