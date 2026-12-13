/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativeStrokeScatterCell
import AdaptiveNativeStrokeTermOrders

namespace AdaptiveTape.StrokeMinor.Control
open OAI.Computability.IntegerMultiplication Code Carry
open OAI.Computability.NearSquareRoot Interchange StageLedger StageRoute
open AstraPivot FindKey39 FindLabel39 PinWire EntryWire LabelOrder LabelOrderEqSlim39 PrepareOrder35 LinearRows
noncomputable section
set_option maxHeartbeats 650000
set_option synthInstance.maxSize 512

abbrev SourceArg := (List LabelCode × Tally) × PrepTicket

def sourceSpot (q : SourceArg) : SignedTag :=
  (false,bif q.2.2.2.isEmpty then soloTag (q.1.2,findLabel (q.2.2.1,q.1.1))
    else plainTag (flagKey (q.1.2,q.2.2.2.headD default)))

theorem sourceSpot_poly : Poly sourceSpot := by
  have c : Poly (fun q : SourceArg => q.2.2.2.isEmpty) :=
    (show Easy (fun q : SourceArg => q.2.2.2) by fun_prop).poly.compose (vacant Incidence.Key).poly
  have l : Poly (fun q : SourceArg => (q.2.2.1,q.1.1)) := by fun_prop
  have j : Poly (fun q : SourceArg => q.1.2) := by fun_prop
  have r : Poly (fun q : SourceArg => (q.1.2,q.2.2.2.headD default)) :=
    (show Easy (fun q : SourceArg => (q.1.2,q.2.2.2.headD default)) by fun_prop).poly
  have a := (j.pair (l.compose findLabel_poly)).compose (show Poly soloTag by unfold soloTag flagLabel; fun_prop)
  have b := r.compose (show Poly (fun z => plainTag (flagKey z)) by unfold plainTag flagKey; fun_prop)
  exact (show Poly (fun _ : SourceArg => false) by fun_prop).pair (c.choose a b)

def sourceBlock (q : (List LabelCode × List PrepTicket) × Tally) := polyPush sourceSpot ((q.1.1,q.2),q.1.2)
def signedKeep (x : Marker) : SignedTag := (x.1,plainTag x)
def scatterSources (q : MarkInput) := (partialMarks q).map signedKeep ++
  queryBlocks sourceBlock (((bookFor q.2.2).1.2,termFeed false q.2.2),q.1)

variable {p k m : ℕ} [Fact p.Prime] {rs : List (Key k (Fact.out : p.Prime).pos)}

abbrev ScatterDest (p k m : ℕ) [Fact p.Prime] := Scattered (Lbl p k) (Fin m) (Key k (Fact.out : p.Prime).pos)

def scatterTag : ScatterDest p k m → ScatterTag
  | .inl (.inl v) => plainTag (flagLabel (tally (labelIndex p k v).val))
  | .inl (.inr (j,v)) => soloTag (tally j.val,tally (labelIndex p k v).val)
  | .inr (j,b) => plainTag (flagKey (tally j.val,Incidence.key b))

def sourceTag (x : TermDest p k m false) : SignedTag :=
  let z := scatterPoint (nodeRectangles p k) (selectedAt p k false) x
  (z.1,scatterTag z.2)

theorem sourceSpot_eq (j : Fin m) (t : Term p k false) :
    sourceSpot (((labelFeed p k).2,tally j.val),ticketOf (selectedAt p k false) t) =
      sourceTag (.inr (j,t)) := by
  rcases t with ⟨i,_|b⟩
  · let v := selectedAt p k false i
    change (false,soloTag (tally j.val,findLabel (encLabel v,(labelFeed p k).2))) =
      (false,soloTag (tally j.val,tally (labelIndex p k v).val))
    have hv := (LabelOrderEqSlim39.labelOrder_perm_univ p k).mem_iff.mpr
      (show v ∈ Finset.univ.toList by simp)
    rw [labelFeed_snd_eq_map_encLabel_labelOrder,(findLabel_tally hv).1,rank_labelOrder_eq_labelIndex]
  · rfl

theorem scatterSources_poly : Poly scatterSources := by
  have k : Poly signedKeep := by unfold signedKeep plainTag; fun_prop
  have z : Poly (fun q : (List LabelCode × List PrepTicket) × Tally => ((q.1.1,q.2),q.1.2)) := by fun_prop
  have b : Poly sourceBlock := z.compose (Poly.push default default sourceSpot_poly)
  have c : Poly (fun q : MarkInput => q.2.2) := by fun_prop
  have l := ((c.compose bookFor_poly).compose Easy.fst.poly).compose Easy.snd.poly
  have f := (l.pair (c.compose (termFeed_poly false))).pair Easy.fst.poly
  exact ((partialMarks_poly.compose (Poly.maps _ k)).pair (f.compose (queryBlocks_poly b))).compose Easy.append.poly

theorem scatterSources_eq (hk : 1 ≤ k) (pad : Tally) (he : packetKeys (core p k) = rs.map Incidence.key) :
    scatterSources (tally m,pad,core p k) = (termRows m false rs).map sourceTag := by
  simp only [scatterSources,partialMarks_eq pad he,bookFor_eq rs he,orderedTerms_eq false hk he,
    termRows,sumBank,List.map_append,List.map_map,Function.comp_def]
  apply congrArg₂ List.append
  · apply List.map_congr_left
    rintro (v | ⟨j,b⟩) _ <;> rfl
  · apply queryBlocks_eq
    intro j
    simp only [sourceBlock,polyPush,List.map_map,Function.comp_def]
    exact List.map_congr_left fun t _ => sourceSpot_eq j t

#print axioms scatterSources_poly
#print axioms scatterSources_eq
#print axioms sourceSpot_poly
#print axioms sourceSpot_eq
end
end AdaptiveTape.StrokeMinor.Control
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
