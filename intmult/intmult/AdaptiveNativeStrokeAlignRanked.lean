/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativeStrokeOrderPrice
import AdaptiveNativeStrokeAlignControl

namespace AdaptiveTape.NativeSite.AstraMint.BankJob.RectOrder
open OAI.Computability.IntegerMultiplication.Code OAI.Computability.NearSquareRoot Interchange
open NativeAstraChart.Layout StrokeMinor StrokeMinor.Control PrepareOrder35 RankLinkSlim37 FunctionOrder
noncomputable section
open scoped Classical
set_option synthInstance.maxSize 512
set_option maxHeartbeats 650000
attribute [local instance] partialPrime
variable (o : RectOrder) (u : BankJob)

def prepRows : List u.Dest := prepList (o.keys u)
theorem prepPerm : (o.prepRows u).Perm Finset.univ.toList := prepList_perm (o.perm u)
theorem prepDom : Dom R (fun v => (o.prepRows v).length) := by
  refine destDom.mono fun v => ?_
  rw [(o.prepPerm v).length_eq,Finset.length_toList,Finset.card_univ]

abbrev alignFrom (d : Aligned u) : u.Dest := alignSrc hammingRectangle d
abbrev alignOp (d : Aligned u) : u.op := secondMove d

theorem alignRanked : alignControl (tally (m u.j),tally (2^f u.j),u.coreOf) =
    (o.aligned u).map fun d => (tally ((posEquiv (o.prepPerm u)).symm (alignFrom u d)).val,
      (u.script (alignOp u d)).map fun g =>
        (g.calls.map (BasicWire.ordinal u.width),ScanRaw.rawScans g)) := by
  refine (alignControl_eq (m := m u.j) (f := f u.j) u.odd u.exp_pos (o.perm u) (o.code u)).trans ?_
  apply List.map_congr_left
  intro d _
  exact Prod.ext (congrArg tally (rank_eq_posEquiv_symm_val (o.prepPerm u) (alignFrom u d))) rfl

#print axioms prepDom
#print axioms alignRanked
end
end AdaptiveTape.NativeSite.AstraMint.BankJob.RectOrder
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
