/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativeAstraMintHalf

/-! On a positive ticket the minus-half branch is precisely the moved
map of the existing compressed plan. This only transports AstraPivot.Clock.coeff_eq
through the two canonical tape outputs. -/
namespace AdaptiveTape.NativeSite.AstraMint.ShiftCall
open OAI.Computability.IntegerMultiplication Code Bits
open NativeFourier NativeLabelWire NativeLiveFrame.Radices AstraPivot
noncomputable section
set_option maxHeartbeats 640000
set_option synthInstance.maxSize 512
variable (c : ShiftCall)

theorem half_row (i : Fin c.R) : c.a.B.pull c.a.length (c.half true).x i =
    -(2 : ZMod c.a.p)⁻¹ • c.a.B.pull c.a.length c.a.x i := by
  funext j
  change ((0 : ZMod c.a.p) - c.a.x _) / 2 = _
  rw [zero_sub,div_eq_mul_inv,Pi.smul_apply,smul_eq_mul,neg_mul,neg_mul,mul_comm]
  rfl

theorem moved (j : Fin c.a.B.m) (hj : c.a.q.val = j.val+1)
    (i : Fin c.R) (u : Fin (c.a.B.pencil c.a.p i).layout.pre) (v : Fin c.a.B.S) :
    AstraPivot.Clock.row (c.a.B.pencil c.a.p i) u v (c.a.B.pull c.a.length (c.half true).result i) =
    AstraPivot.Clock.moved (c.a.B.pencil c.a.p i) c.a.s.val j
      (AstraPivot.Clock.row (c.a.B.pencil c.a.p i) u v (c.a.B.pull c.a.length c.a.x i)) := by
  have h : AstraPivot.Clock.row (c.a.B.pencil c.a.p i) u v (c.a.B.pull c.a.length (c.half true).result i) =
      AstraPivot.Clock.coeff (c.a.B.pencil c.a.p i) c.a.s.val c.a.q.val
        (AstraPivot.Clock.row (c.a.B.pencil c.a.p i) u v (c.a.B.pull c.a.length (c.half true).x i)) :=
    (c.half true).on_clock i u v
  rw [h]
  erw [half_row,hj]
  erw [map_smul (AstraPivot.Clock.row (c.a.B.pencil c.a.p i) u v)
    (-(2 : ZMod (c.a.B.pencil c.a.p i).p)⁻¹),map_smul]
  simp only [AstraPivot.Clock.moved,neg_smul,LinearMap.toAddMonoidHom_coe,
    LinearMap.neg_apply,LinearMap.smul_apply]
  rfl

#print axioms moved
end
end AdaptiveTape.NativeSite.AstraMint.ShiftCall
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
