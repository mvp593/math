/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativeThinVisit
import AdaptiveNativeThinControl
import AdaptiveNativeAstraFourierMeasure
import AdaptiveNativeThinCutHeader

namespace AdaptiveTape.NativeFourier.ThinRun
open NativeSite.AstraMint
open OAI.Computability.IntegerMultiplication Code Bits Strip Staff
noncomputable section
set_option maxHeartbeats 1000000
set_option synthInstance.maxSize 512

theorem readMP (hc : Fits Case.R Case.N Mask.ctx) :
    Fast Case.R Case.N Mask.ctx (fun v => (tally v.batch.m,tally v.p)) :=
  (Mask.arity hc).pair ((Fast.easy hc Batch.tallyP_easy).eq (fun v => Batch.meta_tallyP v.H v.i))

namespace Event
variable {b : Bool}

theorem input_fits (hc : Fits Case.R Case.N Mask.ctx) : Fits R N (input (b := b)) := by
  have hm : Cost R N (fun e : Event b => e.nextSlot.val) :=
    Cost.small _ ((Mask.queries_dom.map c).mono (fun e => e.nextSlot.isLt.le))
  have hh : Fits R N (fun e : Event b => e.edge.input.1) := ((Mask.arity hc).on c).start
  have hr : Fits R N (fun e : Event b => e.edge.input.2) := by
    refine ⟨50,2,fun e => ?_⟩
    refine (Batch.records_after_size_le e.H e.edge.packet b e.past).trans ?_
    change (e.c.count + 1) * 50 * (e.R + 1)^2 ≤ 50 * ((e.N + 1) * (e.R + 1)^2)
    rw [Nat.mul_comm _ 50,Nat.mul_assoc]
    exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (Nat.succ_le_succ (Mask.count_le e.c)))
  exact hm.unary.pair (hh.pair hr)

theorem readParams (hc : Fits Case.R Case.N Mask.ctx)
    (ht : Fast Case.R Case.N Mask.ctx (fun v => tally v.batch.thin)) :
    Fast R N (input (b := b)) params := by
  have h := Fast.easy (input_fits (b := b) hc) (Easy.snd.compose Easy.fst)
  have hm := (Mask.arity hc).on (c (b := b))
  have hp := ((readMP hc).on (c (b := b)))
  exact h.thenDo (hm.pair ((hp.thenDo (Fast.easy hp.finish Easy.snd)).pair (ht.on c)))

#print axioms readMP
#print axioms input_fits
#print axioms readParams
end Event
end
end AdaptiveTape.NativeFourier.ThinRun
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
