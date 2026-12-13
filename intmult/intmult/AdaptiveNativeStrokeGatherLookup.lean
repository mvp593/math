/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativeStrokeMarkerRank
import AdaptiveNativeStrokeFindLabel
import AdaptiveNativeStrokePrepareSeed
import AdaptiveNativeStrokeLabelOrderEq

namespace AdaptiveTape.StrokeMinor.Control
open OAI.Computability.IntegerMultiplication Code Carry
open OAI.Computability.NearSquareRoot Interchange StageLedger StageRoute
open AstraPivot FindKey39 FindLabel39 PinWire EntryWire LabelOrder LabelOrderEqSlim39 FunctionOrder
noncomputable section
set_option maxHeartbeats 660000
set_option synthInstance.maxSize 512

abbrev LookupArgs := (List LabelCode × List Marker) × Tally

def targetMark (q : LookupArgs × PrepTicket) : Marker :=
  bif q.2.2.2.isEmpty then flagLabel (findLabel (q.2.2.1,q.1.1.1))
  else flagKey (q.1.2,q.2.2.2.headD default)

def gatherLookup (q : LookupArgs × PrepTicket) := seek (targetMark q,q.1.1.2)

theorem gatherLookup_poly : Poly gatherLookup := by
  have c : Poly (fun q : LookupArgs × PrepTicket => q.2.2.2.isEmpty) :=
    (show Easy (fun q : LookupArgs × PrepTicket => q.2.2.2) by fun_prop).poly.compose (vacant Incidence.Key).poly
  have l : Poly (fun q : LookupArgs × PrepTicket => (q.2.2.1,q.1.1.1)) := by fun_prop
  have r : Poly (fun q : LookupArgs × PrepTicket => (q.1.2,q.2.2.2.headD default)) :=
    (show Easy (fun q : LookupArgs × PrepTicket => (q.1.2,q.2.2.2.headD default)) by fun_prop).poly
  have z : Poly targetMark := c.choose
    ((l.compose findLabel_poly).compose (show Poly flagLabel by unfold flagLabel; fun_prop))
    (r.compose (show Poly flagKey by unfold flagKey; fun_prop))
  exact (z.pair (show Poly (fun q : LookupArgs × PrepTicket => q.1.1.2) by fun_prop)).compose seek_poly

variable {p k m : ℕ} [Fact p.Prime] {s : Bool}

def ticketOf (I : H p k → Lbl p k) (t : RankTerm (nodeRectangles p k) s I) : PrepTicket :=
  (tally t.1.val,encLabel (I t.1),t.2.toList.map fun b => Incidence.key b.val)

theorem targetMark_eq (I : H p k → Lbl p k) (t : RankTerm (nodeRectangles p k) true I)
    (j : Fin m) (marks : List Marker) :
    targetMark (((((labelFeed p k).2),marks),tally j.val),ticketOf I t) =
      marker Incidence.key (gatherFrom (nodeRectangles p k) I j t) := by
  rcases t with ⟨i,_|b⟩
  · change flagLabel (findLabel (encLabel (I i),(labelFeed p k).2)) =
      flagLabel (tally (labelIndex p k (I i)).val)
    have hv := (LabelOrderEqSlim39.labelOrder_perm_univ p k).mem_iff.mpr
      (show I i ∈ Finset.univ.toList by simp)
    rw [labelFeed_snd_eq_map_encLabel_labelOrder,(findLabel_tally hv).1,rank_labelOrder_eq_labelIndex]
  · rfl

theorem gatherLookup_eq (I : H p k → Lbl p k) (t : RankTerm (nodeRectangles p k) true I)
    (j : Fin m) {xs : List (Lbl p k ⊕ Fin m × Key k (Fact.out : p.Prime).pos)}
    (hx : xs.Perm Finset.univ.toList) :
    gatherLookup ((((labelFeed p k).2,xs.map (marker Incidence.key)),tally j.val),ticketOf I t) =
      tally ((posEquiv hx).symm (gatherFrom (nodeRectangles p k) I j t)).val := by
  unfold gatherLookup
  rw [targetMark_eq]
  exact seek_eq hx (marker_inj (fun _ _ h => key_inj h)) _

#print axioms gatherLookup_poly
#print axioms gatherLookup_eq
end
end AdaptiveTape.StrokeMinor.Control
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
