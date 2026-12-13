/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativeAstraMintPivot
import AdaptiveNativeAstraMintStep

/-! Direct control of the compressed positive branch. The input may be
a routed or linearly combined bank. Apply the clock command to its
minus-half or plus-half, reusing the shared prime from the ticket. -/
namespace AdaptiveTape.NativeSite.AstraMint.ShiftCall
open OAI.Computability.IntegerMultiplication Code Bits
open NativeFourier NativeLabelWire NativeLiveFrame.Radices
noncomputable section
set_option maxHeartbeats 670000
set_option synthInstance.maxSize 512
variable (c : ShiftCall)

def operand := (c.a.header,residueBuffer c.a.x)

def side (neg : Bool) := c.duo (bif neg then 0 else c.a.x) (bif neg then c.a.x else 0)

def half (neg : Bool) : BankCall :=
  { c.a with x := fun i => ((c.side neg).x i - (c.side neg).y i) / (2 : ZMod (c.side neg).p) }

theorem pay : Fits R N operand := (BankCall.action.on a).start

theorem turns (neg : Bool) : Fast R N operand (fun c => (c.side neg).input) := by
  have p := Fast.easy pay Easy.fst.fstCompose.sndCompose.fstCompose
  have x := Fast.easy pay Easy.snd
  have z : Fast R N operand (fun c => residueBuffer (0 : c.Data)) := by
    refine ((x.thenDo (Fast.easy x.finish Step.reset_easy)).thenDo (Fast.easy
      (x.thenDo (Fast.easy x.finish Step.reset_easy)).finish Easy.snd)).eq ?_
    intro c; exact congrArg Prod.snd (Step.reset_eq c.a.x)
  cases neg
  · exact p.pair (x.pair z)
  · exact p.pair (z.pair x)

theorem half_task (neg : Bool) : Fast R N operand (fun c => residueBuffer (c.half neg).result) := by
  have g := (turns neg).thenDo (Duo.query_task.on (fun c : ShiftCall => c.side neg))
  have h := (Fast.easy pay Easy.fst).pair g
  exact h.thenDo (BankCall.action.on (fun c : ShiftCall => c.half neg))

#print axioms half_task
end
end AdaptiveTape.NativeSite.AstraMint.ShiftCall
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
