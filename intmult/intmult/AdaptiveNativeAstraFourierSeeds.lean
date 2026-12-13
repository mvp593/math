/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativeAstraFourierStamp
import AdaptiveNativeThinControl

/-! The same small rulers as those for position masks also suffice for the
loop headers. No shift table materialization or unary polynomial in N. -/
namespace AdaptiveTape.NativeFourier.ThinRun.Mask
open NativeSite.AstraMint Triangle NativeLiveFrame NativeLiveFrame.Radices
open OAI.Computability.IntegerMultiplication Code Bits Strip Staff
open OAI.Computability.NearSquareRoot Space
noncomputable section
set_option maxHeartbeats 640000
set_option synthInstance.maxSize 512

theorem thin : mk (fun v => v.batch.thin) := by
  have m := arity ctx_fits
  have mm := Makes.mul m m (Cost.small _ (queries_dom.mul queries_dom))
  have mmm := Makes.mul mm m (Cost.small _ ((queries_dom.mul queries_dom).mul queries_dom))
  refine (Makes.div (shifts ctx_fits) mmm).eq ?_
  intro v
  change tally (v.R/(queries v * queries v * queries v)) = tally (v.R/(queries v)^3)
  rw [pow_succ, sq]

theorem mod : mk Case.p :=
  (Fast.easy ctx_fits Batch.tallyP_easy).eq (fun v => Batch.meta_tallyP v.H v.i)

theorem mp : Fast Case.R Case.N ctx (fun v => (tally v.batch.m,tally v.p)) := (arity ctx_fits).pair mod

theorem selector (b : Bool) : Fast Case.R Case.N ctx
    (fun v => (indices v.H v.i b).map (fun j => tally j.val)) := by
  have m := arity ctx_fits
  have c := Cost.small Case.N ((queries_dom.add (Dom.const _ 1)).pow 2)
  have k : Cost Case.R Case.N (fun v => ((tally (queries v)).length+1)^2) := by simpa only [tally_length] using c
  have h := m.thenDo (Fast.task m.finish k (SpectralRuns.enumerate_ranks.on _))
  cases b with
  | true =>
    refine h.eq ?_
    intro v; simp only [Iter.lined,List.ofFn_eq_map,indices,Bool.cond_true]
  | false =>
    refine (h.thenDo (Fast.easy h.finish Easy.reverse)).eq ?_
    intro v; simp only [Iter.lined,List.ofFn_eq_map,indices,Bool.cond_false,List.map_reverse]

#print axioms thin
#print axioms mp
#print axioms selector
end
end AdaptiveTape.NativeFourier.ThinRun.Mask
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
