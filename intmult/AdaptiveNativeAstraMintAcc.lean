/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativeAstraMintPair

/-! In-place local collect command for a single pivot summand. `x` can
be an original or a prepared tensor; it is kept for later visits. -/
namespace AdaptiveTape.NativeSite.AstraMint.Step
open OAI.Computability.IntegerMultiplication Code Bits
open NativeFourier NativeLabelWire NativeLiveFrame.Radices
noncomputable section
set_option maxHeartbeats 630000
set_option synthInstance.maxSize 512
variable (u : Step)

def work := (u.a.header,u.here)

def collect (f : (c : ShiftCall) → c.Data) := (residueBuffer u.a.x,residueBuffer (u.z + f u.c))

theorem credit : Fits R N work := by
  exact (charged.easy Easy.fst).pair (charged.easy Easy.snd.fstCompose)

theorem accumulate {f : (c : ShiftCall) → c.Data}
    (h : Fast ShiftCall.R ShiftCall.N ShiftCall.operand (fun c => residueBuffer (f c))) :
    Fast R N work (fun u => u.collect f) := by
  have g : Fast R N work (fun u => u.c.operand) := Fast.easy credit (Easy.fst.pair Easy.snd.fstCompose)
  have t := g.thenDo (h.on c)
  have p := Fast.easy credit Easy.fst.fstCompose.sndCompose.fstCompose
  have k := (p.pair ((Fast.easy credit Easy.snd.sndCompose).pair t)).thenDo
    (Duo.plus_task.on (fun u : Step => u.c.duo u.z (f u.c)))
  exact (Fast.easy credit Easy.snd.fstCompose).pair k

theorem add_bias : Fast R N work (fun u => u.collect ShiftCall.diagonal) :=
  accumulate ShiftCall.diagonal_task

theorem add_moved : Fast R N work (fun u => u.collect (fun c => (c.half true).result)) :=
  accumulate (f := fun c => (c.half true).result) (ShiftCall.half_task true)

#print axioms add_bias
#print axioms add_moved
end
end AdaptiveTape.NativeSite.AstraMint.Step
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
