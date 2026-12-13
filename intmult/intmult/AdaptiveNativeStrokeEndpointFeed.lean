/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativeStrokeAtLabel
import AdaptiveNativeStrokeEndpointCodes
import AdaptiveNativeStrokePacketKeys
import AdaptiveNativeStrokeCompact

namespace AdaptiveTape.StrokeMinor.Control
open OAI.Computability.IntegerMultiplication.Code OAI.Computability.NearSquareRoot Interchange
open IncidentFilterSlim39 EndpointCodesSlim39 EndpointOrder EntryWire PinWire AstraPivot LabelPack30
noncomputable section
set_option maxHeartbeats 670000
set_option synthInstance.maxSize 512

def endpointFeed (q : Bool × Core) :=
  endpointCodes atLabel ((q.2.2.1,q.1,packetKeys q.2),(feed wordsT (dimensions q.2)).2)

theorem endpointFeed_poly : Poly endpointFeed := by
  have h : Poly (fun q : Bool × Core => q.2) := by fun_prop
  have a : Poly (fun q : Bool × Core => q.2.2.1) := by fun_prop
  have b := h.compose packetKeys_poly
  have c := ((h.compose dimensions_poly).compose (feed_poly wordsT_poly)).compose Easy.snd.poly
  exact ((a.pair (Easy.fst.poly.pair b)).pair c).compose (endpointCodes_poly atLabel_poly)

/-- Both sides of the stage use the same rectangle list and physical label order. -/
theorem endpointFeed_exact {p k : ℕ} (hp : 0 < p) (hk : 1 ≤ k) :
    ∃ l : List (HammingRectangleKey p k hp), l.Perm Finset.univ.toList ∧
      packetKeys (core p k) = l.map Incidence.key ∧ ∀ s,
      endpointFeed (s,core p k) =
        (endpointList hammingRectangle s (List.ofFn (labelIndex p k).symm) l).map
          (fun e => (encLabel e.1,Incidence.key e.2.1)) := by
  obtain ⟨l,hl,he⟩ := packetKeys_exact hp hk
  refine ⟨l,hl,he,fun s => ?_⟩
  dsimp only [endpointFeed]
  rw [he,dimensions_eq hp,feed_eq wordsT_tally]
  have eq := endpointCodes_exact (f := atLabel) atLabel_eq s (List.ofFn (labelIndex p k).symm) l
  rw [List.map_ofFn] at eq
  exact eq

#print axioms endpointFeed_poly
#print axioms endpointFeed_exact
end
end AdaptiveTape.StrokeMinor.Control
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
