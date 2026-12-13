/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativeStrokePinnedAlign
import AdaptiveNativeStrokeScatterDest
import AdaptiveNativeStrokeOrdinalBlocks

namespace AdaptiveTape.StrokeMinor.Control
open OAI.Computability.IntegerMultiplication.Code OAI.Computability.NearSquareRoot Interchange
open AstraPivot NativeSite.AstraMint EntryWire PinWire LabelOrder FunctionOrder StrokePinnedAlign45
noncomputable section
set_option maxHeartbeats 720000
set_option synthInstance.maxSize 512

abbrev UndoHead := ((Tally × Tally) × List Marker) × (Geometry × Tally × Tally) × RefBook
abbrev UndoArg := UndoHead × LabelCode × Incidence.Key

def keyMarker (b : Incidence.Key) := flagKey ([],b)

def undoEntry (q : UndoArg) :=
  (blockRank (q.1.1.1,q.1.2.1.2.2,seek (keyMarker q.2.2,q.1.1.2)),
   pinnedUnalign (q.1.2.1.1,q.1.2.1.2.1,q.1.2.1.2.2,
     (bindTicket ((q.1.2.2,true),[],q.2.1,[q.2.2])).2.2.headD default))

theorem keyMarker_poly : Poly keyMarker := by unfold keyMarker flagKey; fun_prop

theorem undoEntry_poly : Poly undoEntry := by
  have a : Poly (fun q : UndoArg => q.1.1.1) := by fun_prop
  have b : Poly (fun q : UndoArg => q.1.2.1.2.2) := by fun_prop
  have c : Poly (fun q : UndoArg => q.2.2) := by fun_prop
  have d : Poly (fun q : UndoArg => q.1.1.2) := by fun_prop
  have e := ((c.compose keyMarker_poly).pair d).compose seek_poly
  have i : Poly (fun q : UndoArg => ((q.1.2.2,true),([] : Tally),q.2.1,[q.2.2])) := by fun_prop
  have h : Easy (fun z : BoundRecord => z.2.2.headD default) := by fun_prop
  have g : Poly (fun q : UndoArg => q.1.2.1.1) := by fun_prop
  have t : Poly (fun q : UndoArg => q.1.2.1.2.1) := by fun_prop
  exact ((a.pair (b.pair e)).compose blockRank_poly).pair
    ((g.pair (t.pair (b.pair ((i.compose bindTicket_poly).compose h.poly)))).compose pinnedUnalign_poly)

variable {p k m f : ℕ} [Fact p.Prime] {rs : List (Key k (Fact.out : p.Prime).pos)}

theorem undoEntry_eq (hp : 2 < p) (hr : rs.Perm Finset.univ.toList) (j : Fin m)
    (e : Endpt k (Fact.out : p.Prime).pos true) :
    undoEntry ((((tally (soloRows p k m).length,tally rs.length),(rs.map Incidence.key).map keyMarker),
      (geometry p k,tally (2^f),tally j.val),refBook rs),encLabel e.1,Incidence.key e.2.1) =
      (tally ((posEquiv (scatterPerm hr)).symm (.inr (j,e.2.1))).val,
        (StrokeScript.compile hp f (.unalign j e)).code.map fun g =>
          (g.calls.map (BasicWire.ordinal (hammingReserve p k)),ScanRaw.rawScans g)) := by
  unfold undoEntry
  refine Prod.ext ?_ ?_
  · have inj : Function.Injective (fun x : Key k (Fact.out : p.Prime).pos => keyMarker (Incidence.key x)) :=
      fun _ _ h => FindKey39.key_inj (congrArg (·.2.2) h)
    simp only [List.map_map,Function.comp_def,seek_eq hr inj]
    exact blockRank_eq (soloPerm p k m) hr j e.2.1
  · simp only [bindTicket_eq rs hr true e, List.headD_cons]
    exact (pinnedUnalign_main (f := f) hp (hammingReserve p k) j e).2.2.2

#print axioms undoEntry_poly
#print axioms undoEntry_eq
end
end AdaptiveTape.StrokeMinor.Control
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
