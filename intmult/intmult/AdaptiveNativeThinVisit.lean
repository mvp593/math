/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativeThinReply

namespace AdaptiveTape.NativeFourier.ThinRun.Event
open OAI.Computability.IntegerMultiplication Code Bits Strip Staff Carry
open NativeSite.AstraMint OAI.Computability.NearSquareRoot Space
noncomputable section
set_option maxHeartbeats 1100000
set_option synthInstance.maxSize 512
variable {b : Bool}

private def cap (x : Tally) := tally (2*(530*(Nat.clog 2 x.length + 2)^3))

private theorem cap_poly : Poly cap := by
  let r : Regime Tally := ⟨Code.size,send,Dom.base _⟩
  have m : Realizes r List.length := by
    change Poly (fun x : Tally => tally x.length)
    simp only [recover_tally]
    exact Easy.identity.poly
  have l := (Figure.of_spoken m).short_log.plus (.fix 2)
  have h := (Realizes.fix 2).times ((Realizes.fix 530).times ((l.times l).times l))
  unfold cap
  simp only [pow_succ,pow_zero,one_mul]
  exact h

private theorem width_task (hp : Fast R N (input (b := b)) params) :
    Fast R N (input (b := b)) (fun e => tally (2*e.width)) := by
  have m := hp.thenDo (Fast.easy hp.finish Easy.fst)
  let x (e : Event b) := tally e.c.batch.m
  have hx : Dom (R (b := b)) (fun e => size (x e)) := by
    refine (((Dom.const _ 2).mul (Dom.base _)).add (Dom.const _ 1)).mono ?_
    intro e
    rw [show x e = tally e.c.batch.m from rfl,size_tally,tally_length]
    exact Nat.add_le_add_right (Nat.mul_le_mul_left 2 (AstraSolve.arity_rows e.c.batch.arity)) 1
  obtain ⟨t,hd,cmd⟩ := cap_poly
  obtain ⟨d,C,hd⟩ := hd
  have ht : Dom (R (b := b)) (fun e => t (x e)) :=
    ((Dom.const _ C).mul ((hx.add (Dom.const _ 1)).pow d)).mono (fun e => hd (x e))
  have task : Fast R N x (fun e => cap (x e)) := Fast.bounded (Cost.small _ ht)
    (Cost.small _ (hx.add ht)) (BoundedTask.of_time (cmd.on x))
  exact (m.thenDo task).eq (fun e => by simp only [cap,x,tally_length,width])

/-- The header and rulers are constructed on the original input, with no
access to a callback or to a prepacked payload. -/
structure Controls (b : Bool) : Prop where
  paramsMade : Fast R N (input (b := b)) params
  ticket : Fast R N (input (b := b)) (fun e => e.sheet.cut.ticket)
  header : Fast R N (input (b := b)) (fun e => e.sheet.cut.parentHeader)
  rows : Fast R N (input (b := b)) (fun e => e.sheet.raw.2.1)
  marks : Fast R N (input (b := b)) (fun e => e.sheet.raw.2.2.1)
  directions : Fast R N (input (b := b)) flags

theorem run (h : Controls b) : Nonempty (Script b) := by
  have hp := h.paramsMade
  have thin := hp.thenDo (Fast.easy hp.finish (Easy.snd.compose Easy.snd))
  have cells := Fast.easy hp.start (Easy.snd.compose Easy.snd)
  have payload := (thin.pair cells).thenDo (transfer_tasks b).1
  have rest := h.rows.pair (h.marks.pair ((width_task hp).pair payload))
  exact script ((h.ticket.pair h.header).pair rest) (post hp h.directions) (packetCost_cost b)

#print axioms run
end
end AdaptiveTape.NativeFourier.ThinRun.Event
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
