/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativeStrokeScatterRows
import AdaptiveNativeStrokeUnalignControl
import AdaptiveNativeStrokeRawOrder

namespace AdaptiveTape.NativeSite.AstraMint.BankJob.RectOrder
open OAI.Computability.IntegerMultiplication Code Bits
open OAI.Computability.NearSquareRoot Interchange
open NativeAstraChart.Layout StrokeMinor StrokeMinor.Control FunctionOrder AstraPivot
noncomputable section
set_option synthInstance.maxSize 512
set_option maxHeartbeats 690000
attribute [local instance] partialPrime
variable (o : RectOrder) (u : BankJob)

abbrev RightEnd := Endpt u.exponent (Fact.out : u.prime.Prime).pos true
abbrev Undone := UndoDest u.prime u.exponent (m u.j)

def undoneRows : List (Undone u) := undoRows (m u.j) (o.keys u)
theorem undonePerm : (o.undoneRows u).Perm Finset.univ.toList := undoPerm (o.perm u)

private theorem endSize (l : List (PinWire.LabelCode × Incidence.Key)) : l.length ≤ size l := by
  induction l with
  | nil => simp
  | cons a l ih => rw [size_cons,List.length_cons]; have := size_pos a; omega

include o in
theorem rightCard : Dom R (fun v => Fintype.card (RightEnd v)) := by
  have h : Dom R (fun v => size (endpointFeed (true,v.coreOf))) :=
    ((show Poly (fun c : Core => (true,c)) by fun_prop).compose endpointFeed_poly |>.on (q := coreOf) coreDom).length coreDom
  refine h.mono fun v => ?_
  apply le_trans _ (endSize _)
  unfold coreOf
  rw [rightFeed_eq v.exp_pos (o.code v),List.length_map,
    (rightPerm (o.perm v)).length_eq,Finset.length_toList,Finset.card_univ]

theorem undoneDom : Dom R (fun v => (o.undoneRows v).length) := by
  refine ((labelsDom.add (arityDom.mul labelsDom)).add (arityDom.mul o.rightCard)).mono fun v => ?_
  rw [(o.undonePerm v).length_eq,Finset.length_toList,Finset.card_univ]
  unfold Undone UndoDest
  simp only [Fintype.card_sum,Fintype.card_prod,Fintype.card_fin]
  exact le_rfl

abbrev undoFrom (d : Undone u) : Spread u := undoSource d
abbrev undoOp (d : Undone u) : u.op := undoMove d

theorem undoRanked : undoControl (tally (m u.j),tally (2^f u.j),u.coreOf) =
    (o.undoneRows u).map fun d => (tally ((posEquiv (o.spreadPerm u)).symm (undoFrom u d)).val,
      (u.script (undoOp u d)).map fun g =>
        (g.calls.map (BasicWire.ordinal u.width),ScanRaw.rawScans g)) :=
  undoControl_eq (m := m u.j) (f := f u.j) u.odd u.exp_pos (o.perm u) (o.code u)

theorem fifthPass : canOrder o.undoneRows
    (fun v d => tally ((posEquiv (o.spreadPerm v)).symm (undoFrom v d)).val) undoOp :=
  rawOrder o.spreadRows o.spreadPerm o.spreadDom o.undoneRows o.undoneDom undoFrom undoOp
    undoControl_poly o.undoRanked

#print axioms fifthPass
end
end AdaptiveTape.NativeSite.AstraMint.BankJob.RectOrder
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
