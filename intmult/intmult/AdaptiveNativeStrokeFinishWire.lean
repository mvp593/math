/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativeStrokeCollectRows
import AdaptiveNativeStrokeFinishMatrix

namespace AdaptiveTape.StrokeMinor.Control
open OAI.Computability.IntegerMultiplication.Code OAI.Computability.NearSquareRoot Interchange
open StageLedger AstraPivot LabelOrder LabelOrderEqSlim39 FindLabel39 PinWire EntryWire
open PrepareOrder35 LinearRows FindKey39
noncomputable section
open scoped Classical
set_option maxHeartbeats 630000
set_option synthInstance.maxSize 512

def finishMark (q : List LabelCode × LabelCode) := flagLabel (findLabel (q.2,q.1))

def finishLabels (q : Core) := (Iter.lineup q.2.2.2.2).map flagLabel

def finishFeed (q : MarkInput) :=
  let c := q.2.2
  let a := finishLabels c
  let e := polyPush finishMark ((bookFor c).1.2,(endpointFeed (true,c)).map Prod.fst)
  markerMatrix ((c.1,a ++ e),a)

theorem finishFeed_poly : Poly finishFeed := by
  have f : Poly flagLabel := by unfold flagLabel; fun_prop
  have swap : Poly (fun q : List LabelCode × LabelCode => (q.2,q.1)) := by fun_prop
  have b : Poly finishMark := (swap.compose findLabel_poly).compose f
  have c : Poly (fun q : MarkInput => q.2.2) := by fun_prop
  have t : Poly (fun q : MarkInput => q.2.2.2.2.2.2) := by fun_prop
  have a := (t.compose Iter.poly_line).compose (Poly.maps _ f)
  have l := ((c.compose bookFor_poly).compose Easy.fst.poly).compose Easy.snd.poly
  have z : Poly (fun q : MarkInput => (true,q.2.2)) := by fun_prop
  have e := (l.pair ((z.compose endpointFeed_poly).compose (Poly.maps _ Easy.fst.poly))).compose
    (Poly.push default default b)
  exact (((c.compose Easy.fst.poly).pair ((a.pair e).compose Easy.append.poly)).pair a).compose markerMatrix_poly

variable {p k m : ℕ} [Fact p.Prime] {rs : List (Key k (Fact.out : p.Prime).pos)}

def finishLabel (v : Lbl p k) := flagLabel (tally (labelIndex p k v).val)

theorem finishLabel_inj : Function.Injective (finishLabel (p := p) (k := k)) :=
  fun _ _ h => (labelIndex p k).injective (Fin.ext (tally_inj (congrArg (·.2.1) h)))

theorem finishMark_eq (v : Lbl p k) : finishMark ((labelFeed p k).2,encLabel v) = finishLabel v := by
  have hv := (LabelOrderEqSlim39.labelOrder_perm_univ p k).mem_iff.mpr
    (show v ∈ Finset.univ.toList by simp)
  rw [finishMark,labelFeed_snd_eq_map_encLabel_labelOrder,(findLabel_tally hv).1,rank_labelOrder_eq_labelIndex]
  rfl

theorem finishFeed_eq (hk : 1 ≤ k) (he : packetKeys (core p k) = rs.map Incidence.key) (pad : Tally) :
    finishFeed (tally m,pad,core p k) = (labelOrder p k).map fun d =>
      (queryRows rs).map fun a => (tally p,tally (indicator p d (finishTag hammingRectangle a)).val) := by
  have h : finishLabels (core p k) = (labelOrder p k).map finishLabel := by
    simp [finishLabels,core,labelOrder,finishLabel,Iter.lineup,List.map_ofFn,Function.comp_def]
    rfl
  refine Eq.trans ?_ (markerMatrix_eq (p := p) (queryRows rs) (labelOrder p k)
    (finishTag hammingRectangle) finishLabel_inj)
  simp only [finishFeed,h,bookFor_eq rs he,rightFeed_eq hk he,queryRows,sumBank,polyPush,
    List.map_append,List.map_map,Function.comp_def]
  apply congrArg (fun l => markerMatrix ((tally p,l),(labelOrder p k).map finishLabel))
  apply congrArg₂ List.append
  · rfl
  · exact List.map_congr_left fun e _ => finishMark_eq e.1

#print axioms finishFeed_poly
#print axioms finishFeed_eq
end
end AdaptiveTape.StrokeMinor.Control
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
