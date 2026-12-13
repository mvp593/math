/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativeStrokeGatherLookup
import AdaptiveNativeStrokeTermRaw
import AdaptiveNativeStrokeKeepPartial

namespace AdaptiveTape.StrokeMinor.Control
open OAI.Computability.IntegerMultiplication.Code OAI.Computability.NearSquareRoot.Interchange
open StageLedger StageRoute NativeSite.AstraMint AstraPivot FunctionOrder BasicWire EntryWire
noncomputable section
set_option maxHeartbeats 710000
set_option synthInstance.maxSize 512

abbrev GatherArgs := CommonArgs × RefBook × List Marker

def gatherEntry (q : GatherArgs × PrepTicket) :=
  (gatherLookup (((q.1.2.1.1.2,q.1.2.2),q.1.1.2.2.2),q.2),
    termRaw true (q.1.1,bindTicket ((q.1.2.1,true),q.2)))

theorem gatherEntry_poly : Poly gatherEntry := by
  have a : Poly (fun q : GatherArgs × PrepTicket => (((q.1.2.1.1.2,q.1.2.2),q.1.1.2.2.2),q.2)) := by fun_prop
  have b : Poly (fun q : GatherArgs × PrepTicket => ((q.1.2.1,true),q.2)) := by fun_prop
  have c : Poly (fun q : GatherArgs × PrepTicket => q.1.1) := by fun_prop
  exact (a.compose gatherLookup_poly).pair ((c.pair (b.compose bindTicket_poly)).compose (termRaw_poly true))

variable {p k m f : ℕ} [Fact p.Prime] {rs : List (Key k (Fact.out : p.Prime).pos)}

theorem bindTerm_eq (hr : rs.Perm Finset.univ.toList) (s : Bool) (t : Term p k s) :
    bindTicket ((refBook rs,s),ticketOf (selectedAt p k s) t) = termRecord s t := by
  rcases t with ⟨i,_|b⟩
  · rfl
  · exact bindTicket_eq rs hr s ⟨selectedAt p k s i,b⟩ (tally i.val)

theorem gatherEntry_eq (hp : 2 < p) (hr : rs.Perm Finset.univ.toList)
    (width : ℕ) (j : Fin m) (t : Term p k true) :
    gatherEntry ((commonArgs width f j p k,refBook rs,(afterPartial m rs).map (marker Incidence.key)),
      ticketOf (selectedAt p k true) t) =
      (tally ((posEquiv (afterPartial_perm hr)).symm
        (gatherFrom (nodeRectangles p k) (selectedAt p k true) j t)).val,
      (StrokeScript.compile hp f (.gather j t)).code.map fun g =>
        (g.calls.map (ordinal width),ScanRaw.rawScans g)) := by
  unfold gatherEntry
  refine Prod.ext ?_ ?_
  · exact gatherLookup_eq (selectedAt p k true) t j (afterPartial_perm hr)
  · simp only [bindTerm_eq hr]
    exact gatherRaw_eq hp width j t

#print axioms gatherEntry_poly
#print axioms gatherEntry_eq
end
end AdaptiveTape.StrokeMinor.Control
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
