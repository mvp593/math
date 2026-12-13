/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativeStrokeCollectRows
import AdaptiveNativeStrokeFifthPass

namespace AdaptiveTape.NativeSite.AstraMint.BankJob.RectOrder
open OAI.Computability.IntegerMultiplication Code Bits
open NativeAstraChart.Layout StrokeMinor StrokeMinor.Control StrokeMinor.FunctionOrder
noncomputable section
set_option synthInstance.maxSize 512
set_option maxHeartbeats 620000
attribute [local instance] partialPrime
variable (o : RectOrder) (u : BankJob)

abbrev Collected := QueryDest u.prime u.exponent

def collectedRows : List (Collected u) := queryRows (o.keys u)

theorem collectedPerm : (o.collectedRows u).Perm Finset.univ.toList := queryPerm (o.perm u)

theorem collectedDom : Dom R (fun v => (o.collectedRows v).length) := by
  refine (labelsDom.add o.rightCard).mono fun v => ?_
  rw [(o.collectedPerm v).length_eq,Finset.length_toList,Finset.card_univ]
  unfold Collected QueryDest
  rw [Fintype.card_sum]

def position (a : Undone u) := tally ((posEquiv (o.undonePerm u)).symm a).val

def selector (d : Collected u) := pickAt (m := m u.j) (o.position u) d

theorem selectors (pad : Tally) : picks (tally (m u.j),pad,u.coreOf) =
    (o.collectedRows u).map (o.selector u) :=
  picks_eq u.exp_pos (o.perm u) (o.code u) pad

theorem selectorDom : Dom R (fun v => size ((o.collectedRows v).map (o.selector v))) := by
  let q : BankJob → MarkInput := fun v => (tally (m v.j),[],v.coreOf)
  have h : Dom R (fun v => size (q v)) := by
    refine ((arityDom.add arityDom).add (coreDom.add (Dom.const _ 10))).mono fun v => ?_
    simp only [q,size_prod,size_tally,tally_length,size_nil]
    omega
  refine ((picks_poly.on (q := q) h).length h).mono fun v => ?_
  unfold q
  rw [o.selectors v]
  exact le_rfl

theorem selectorHeader : picks (planHeader u.params) = (o.collectedRows u).map (o.selector u) :=
  (congrArg picks u.planEq).trans (o.selectors u _)

#print axioms selectorDom
#print axioms selectorHeader
end
end AdaptiveTape.NativeSite.AstraMint.BankJob.RectOrder
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
