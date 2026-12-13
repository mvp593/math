/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativeStrokeMarkerFeed
import AdaptiveNativeStrokeEndpointFeed

namespace AdaptiveTape.StrokeMinor.Control
open OAI.Computability.IntegerMultiplication.Code OAI.Computability.NearSquareRoot Interchange
open StageLedger LabelOrder PrepareOrder35 AstraPivot FindKey39 EndpointOrder LinearRows
noncomputable section
open scoped Classical
set_option maxHeartbeats 750000
set_option synthInstance.maxSize 512

abbrev MarkInput := Tally × Tally × Core

def marked (q : MarkInput × List Incidence.Key) :=
  markBank (q.1.2.2.2.2.2.2,q.1.1,q.2)

def partialFeed (q : MarkInput) := markerMatrix
  ((q.2.2.1,marked (q,(endpointFeed (false,q.2.2)).map Prod.snd)),marked (q,packetKeys q.2.2))

theorem partialFeed_poly : Poly partialFeed := by
  have m : Poly (fun q : MarkInput × List Incidence.Key => (q.1.2.2.2.2.2.2,q.1.1,q.2)) := by fun_prop
  have hm : Poly marked := m.compose markBank_poly
  have a : Poly (fun q : MarkInput => q.2.2.1) := by fun_prop
  have b : Poly (fun q : MarkInput => (false,q.2.2)) := by fun_prop
  have c : Poly (fun q : MarkInput => q.2.2) := by fun_prop
  have x := (b.compose endpointFeed_poly).compose (Poly.maps _ Easy.snd.poly)
  have i : Poly (fun q : MarkInput => q) := by fun_prop
  exact ((a.pair ((i.pair x).compose hm)).pair ((i.pair (c.compose packetKeys_poly)).compose hm)).compose
    markerMatrix_poly

variable {p k m : ℕ} [Fact p.Prime]

abbrev leftEnds (rs : List (Key k (Fact.out : p.Prime).pos)) :=
  endpointList hammingRectangle false (labelOrder p k) rs

def afterPartial (m : ℕ) (rs : List (Key k (Fact.out : p.Prime).pos)) :=
  sumBank (labelOrder p k) (prodBank (queries m) rs)

theorem partialFeed_eq (hk : 1 ≤ k) (pad : Tally) {rs : List (Key k (Fact.out : p.Prime).pos)}
    (he : packetKeys (core p k) = rs.map Incidence.key) :
    partialFeed (tally m,pad,core p k) = (afterPartial m rs).map fun d =>
      (sumBank (labelOrder p k) (prodBank (queries m) (leftEnds rs))).map fun a =>
        (tally p,tally (indicator p d (partialTag hammingRectangle a)).val) := by
  have inj : Function.Injective (fun r : Key k (Fact.out : p.Prime).pos => Incidence.key r) :=
    fun _ _ h => key_inj h
  obtain ⟨xs,_,e,h⟩ := endpointFeed_exact (Fact.out : p.Prime).pos hk
  have same : xs = rs := List.map_injective_iff.mpr inj (e.symm.trans he)
  subst xs
  have ep : (endpointFeed (false,core p k)).map Prod.snd = (leftEnds rs).map
      (fun a => Incidence.key a.2.1) := by rw [h false,List.map_map]; rfl
  simp only [partialFeed,marked,ep,he]
  change markerMatrix ((tally p,markBank (tally (Fintype.card (Lbl p k)),tally m,_)),
    markBank (tally (Fintype.card (Lbl p k)),tally m,_)) = _
  rw [markBank_eq,markBank_eq]
  refine Eq.trans ?_ (markerMatrix_eq (p := p)
    (sumBank (labelOrder p k) (prodBank (queries m) (leftEnds rs)))
    (afterPartial m rs) (partialTag hammingRectangle) (marker_inj inj))
  apply congrArg (fun l => markerMatrix ((tally p,l),(afterPartial m rs).map (marker Incidence.key)))
  apply List.map_congr_left
  rintro (v | ⟨j,e⟩) _ <;> rfl

#print axioms partialFeed_poly
#print axioms partialFeed_eq
end
end AdaptiveTape.StrokeMinor.Control
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
