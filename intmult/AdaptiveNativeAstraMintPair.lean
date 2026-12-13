/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativeAstraMintMoved

/-! Local control block for a compressed query. Bias terms use the
unexchanged tensor; moved terms may consume arbitrary prepared tensors.
Neither endpoint assumes a precomputed affine response. -/
namespace AdaptiveTape.NativeSite.AstraMint
open OAI.Computability.IntegerMultiplication Code Bits Strip Staff
open NativeFourier NativeLabelWire NativeLiveFrame.Radices
noncomputable section
set_option maxHeartbeats 640000
set_option synthInstance.maxSize 512
namespace ShiftCall
variable (c : ShiftCall)

def diagonal : c.Data := if c.a.q.val = 0 then c.a.result else (c.half false).result

theorem first : Fast R N operand (fun c => decide (c.a.q.val = 0)) := by
  have t := Fast.easy pay Easy.fst.sndCompose.sndCompose
  refine (t.thenDo (Fast.easy t.finish ((Easy.identity.pair (Easy.const ([] : Tally))).compose Iter.linked))).eq ?_
  intro c; change decide ((tally c.a.q.val).length = ([] : Tally).length) = _; simp

theorem diagonal_task : Fast R N operand (fun c => residueBuffer c.diagonal) := by
  have g : Fast R N operand (fun c => residueBuffer c.a.result) := BankCall.action.on a
  have h := first.pair ((half_task false).pair g)
  refine (h.thenDo (Fast.easy h.finish (Easy.ifst Easy.fst Easy.snd))).eq ?_
  intro c
  by_cases h : c.a.q.val = 0 <;> simp [diagonal,h]; rfl

theorem plus_row (i : Fin c.R) : c.a.B.pull c.a.length (c.half false).x i =
    (2 : ZMod c.a.p)⁻¹ • c.a.B.pull c.a.length c.a.x i := by
  funext j
  change (c.a.x _ - (0 : ZMod c.a.p)) / 2 = _
  rw [sub_zero,div_eq_mul_inv,Pi.smul_apply,smul_eq_mul,mul_comm]
  rfl

theorem plus_component (i : Fin c.R) (u : Fin (c.a.B.pencil c.a.p i).layout.pre) (v : Fin c.a.B.S) :
    AstraPivot.Clock.row (c.a.B.pencil c.a.p i) u v (c.a.B.pull c.a.length (c.half false).result i) =
    (2 : ZMod (c.a.B.pencil c.a.p i).p)⁻¹ •
      AstraPivot.Clock.coeff (c.a.B.pencil c.a.p i) c.a.s.val c.a.q.val
        (AstraPivot.Clock.row (c.a.B.pencil c.a.p i) u v (c.a.B.pull c.a.length c.a.x i)) := by
  have h : AstraPivot.Clock.row (c.a.B.pencil c.a.p i) u v (c.a.B.pull c.a.length (c.half false).result i) =
      AstraPivot.Clock.coeff (c.a.B.pencil c.a.p i) c.a.s.val c.a.q.val
        (AstraPivot.Clock.row (c.a.B.pencil c.a.p i) u v (c.a.B.pull c.a.length (c.half false).x i)) :=
    (c.half false).on_clock i u v
  rw [h]
  erw [plus_row,map_smul (AstraPivot.Clock.row (c.a.B.pencil c.a.p i) u v)
    ((2 : ZMod (c.a.B.pencil c.a.p i).p)⁻¹),map_smul]
  rfl

#print axioms diagonal_task
#print axioms plus_component
end ShiftCall
end
end AdaptiveTape.NativeSite.AstraMint
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
