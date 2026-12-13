/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativeStrokeIncidentFilter

namespace AdaptiveTape.StrokeMinor.Control
open OAI.Computability.IntegerMultiplication.Code OAI.Computability.NearSquareRoot Interchange
open IncidentFilterSlim39 EndpointOrder EntryWire PinWire AstraPivot
noncomputable section
set_option maxHeartbeats 670000
set_option synthInstance.maxSize 512

abbrev ScanRequest := (Tally × Bool × List Incidence.Key) × LabelCode

def atLabel (q : ScanRequest) := incidentFilter ((q.1.1,q.1.2.1,q.2),q.1.2.2)

theorem atLabel_poly : Poly atLabel := by
  have a : Poly (fun q : ScanRequest => ((q.1.1,q.1.2.1,q.2),q.1.2.2)) := by fun_prop
  exact a.compose incidentFilter_poly

theorem atLabel_eq {p k : ℕ} {hp : 0 < p} (s : Bool) (v : Lbl p k)
    (l : List (HammingRectangleKey p k hp)) :
    atLabel ((tally k,s,l.map Incidence.key),encLabel v) =
      (incidentKeys hammingRectangle s v l).map (fun b => Incidence.key b.1) :=
  incidentFilter_eq s v l

#print axioms atLabel_eq
end
end AdaptiveTape.StrokeMinor.Control
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
