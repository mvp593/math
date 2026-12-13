/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativeStrokeScatterDest

namespace AdaptiveTape.StrokeMinor.Control
open OAI.Computability.IntegerMultiplication.Code OAI.Computability.NearSquareRoot Interchange
open AstraPivot LinearRows
noncomputable section
open scoped Classical
set_option maxHeartbeats 640000
set_option synthInstance.maxSize 512
set_option cleanup.letToHave false

abbrev ScatterHeader := Tally × List SignedTag

def scatterLine (q : ScatterHeader × ScatterTag) := polyPush scatterCell ((q.1.1,q.2),q.1.2)

def scatterFeed (q : MarkInput) := polyPush scatterLine ((q.2.2.1,scatterSources q),scatterTargets q)

theorem scatterFeed_poly : Poly scatterFeed := by
  have pre : Poly (fun q : ScatterHeader × ScatterTag => ((q.1.1,q.2),q.1.2)) := by fun_prop
  have h : Poly scatterLine := pre.compose (Poly.push default default scatterCell_poly)
  have a : Poly (fun q : MarkInput => q.2.2.1) := by fun_prop
  exact ((a.pair scatterSources_poly).pair scatterTargets_poly).compose (Poly.push default default h)

variable {p k m : ℕ} [Fact p.Prime] {rs : List (Key k (Fact.out : p.Prime).pos)}

def scatterFactor (d : ScatterDest p k m) (a : TermDest p k m false) :=
  signed p d (scatterPoint (nodeRectangles p k) (selectedAt p k false) a)

theorem scatterFeed_eq (hk : 1 ≤ k) (pad : Tally) (he : packetKeys (core p k) = rs.map Incidence.key) :
    scatterFeed (tally m,pad,core p k) = (scatterRows m rs).map fun d =>
      (termRows m false rs).map fun a => (tally p,tally (scatterFactor d a).val) := by
  simp only [scatterFeed,scatterSources_eq hk pad he,scatterTargets_eq pad he,
    polyPush,scatterLine,List.map_map,Function.comp_def]
  exact List.map_congr_left fun d _ => List.map_congr_left fun a _ =>
    scatterCell_eq (p := p) scatterInj d (scatterPoint (nodeRectangles p k) (selectedAt p k false) a)

#print axioms scatterFeed_poly
#print axioms scatterFeed_eq
end
end AdaptiveTape.StrokeMinor.Control
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
