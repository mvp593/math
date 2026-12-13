/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativeStrokePacketKeys
import AdaptiveNativeStrokeAtlasFeed

namespace AdaptiveTape.StrokeMinor.Control
open OAI.Computability.IntegerMultiplication.Code OAI.Computability.NearSquareRoot Interchange
open Incidence PinWire NativeSite.AstraMint.StrokeAnchor
noncomputable section
set_option maxHeartbeats 660000
set_option synthInstance.maxSize 512

def packetAtlas (q : Core) := atlasFeed ((q.2.1,dimensions q),packetKeys q)

theorem packetAtlas_poly : Poly packetAtlas := by
  have k : Poly (fun q : Core => q.2.1) := by fun_prop
  exact ((k.pair dimensions_poly).pair packetKeys_poly).compose atlasFeed_poly

/-- The numerical header alone determines the chosen minor and the
complete ordered list of rectangles, incident points and pin records. -/
theorem packetAtlas_exact {p k : ℕ} (hp : 0 < p) (hk : 1 ≤ k) :
    ∃ l : List (HammingRectangleKey p k hp), l.Perm Finset.univ.toList ∧
      packetAtlas (core p k) = (labelFeed p k,compact (geometry p k),
        l.map fun r => (Incidence.key r,points r,(pick r).toList.map (record r))) := by
  obtain ⟨l,hl,he⟩ := packetKeys_exact hp hk
  refine ⟨l,hl,?_⟩
  unfold packetAtlas
  rw [dimensions_eq hp,he]
  exact atlasFeed_eq l

#print axioms packetAtlas_poly
#print axioms packetAtlas_exact
end
end AdaptiveTape.StrokeMinor.Control
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
