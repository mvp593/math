/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativeStrokeCheckKey
import AdaptiveNativeStrokeCompact

namespace AdaptiveTape.StrokeMinor.Control
open OAI.Computability.IntegerMultiplication.Code OAI.Computability.NearSquareRoot Interchange
open LabelPack30 Incidence PinWire EntryWire NativeSite.AstraMint.StrokeAnchor
noncomputable section
set_option maxHeartbeats 700000

/-- A single visit carries its physical rectangle, all incident points
and its pivot (the empty list if the rectangle is empty). -/
def visit (q : (Tally × LabelFeed) × Incidence.Key) :=
  let pts := pointsWire ((q.1.1,q.2),q.1.2.2)
  (q.2,pts,PinWire.choose (q.1.2.1,pts))

theorem visit_poly : Poly visit := by
  have input : Poly (fun q : (Tally × LabelFeed) × Incidence.Key => ((q.1.1,q.2),q.1.2.2)) := by fun_prop
  have p : Poly (fun q : (Tally × LabelFeed) × Incidence.Key => q.1.2.1) := by fun_prop
  have pts := input.compose pointsWire_poly
  exact Easy.snd.poly.pair (pts.pair ((p.pair pts).compose choose_poly))

abbrev AtlasData := (Tally × Geometry) × List Incidence.Key

def atlasFeed (q : AtlasData) :=
  let labels := feed wordsT q.1.2
  (labels,selected labels,polyPush visit ((q.1.1,labels),q.2))

theorem atlasFeed_poly : Poly atlasFeed := by
  have g : Poly (fun q : AtlasData => q.1.2) := by fun_prop
  have l := g.compose (feed_poly wordsT_poly)
  have k : Poly (fun q : AtlasData => q.1.1) := by fun_prop
  have h := ((k.pair l).pair Easy.snd.poly).compose (Poly.push default default visit_poly)
  exact l.pair ((l.compose selected_poly).pair h)

variable {p k : ℕ} {hp : 0 < p}

theorem visit_eq (r : HammingRectangleKey p k hp) :
    visit ((tally k,labelFeed p k),key r) = (key r,points r,(pick r).toList.map (record r)) := by
  have he : pointsWire ((tally k,key r),(labelFeed p k).2) = points r := pointsWire_eq r
  simp only [visit,he]
  exact congrArg (fun z => (key r,points r,z)) (choose_eq r)

theorem atlasFeed_eq (l : List (HammingRectangleKey p k hp)) :
    atlasFeed ((tally k,geometry p k),l.map key) =
      (labelFeed p k,compact (geometry p k),l.map fun r => (key r,points r,(pick r).toList.map (record r))) := by
  simp only [atlasFeed,compact,feed_eq wordsT_tally,polyPush,List.map_map,Function.comp_def,visit_eq]

#print axioms atlasFeed_poly
#print axioms atlasFeed_eq
end
end AdaptiveTape.StrokeMinor.Control
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
