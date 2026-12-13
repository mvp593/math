/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativeStrokeMixFactor

namespace AdaptiveTape.StrokeMinor.Control
open OAI.Computability.IntegerMultiplication.Code OAI.Computability.NearSquareRoot Interchange
open AstraPivot RankWire30
noncomputable section
set_option maxHeartbeats 640000
set_option synthInstance.maxSize 512

abbrev MixHeader := (Tally × Enc) × List MixTag

def mixLine (q : MixHeader × MixTag) := polyPush mixCell ((q.1.1,q.2),q.1.2)

def mixFeed (q : MarkInput) := polyPush mixLine
  (((q.2.2.1,compact (dimensions q.2.2)),inputTags q),outputTags q)

theorem mixFeed_poly : Poly mixFeed := by
  have pre : Poly (fun q : MixHeader × MixTag => ((q.1.1,q.2),q.1.2)) := by fun_prop
  have h : Poly mixLine := pre.compose (Poly.push default default mixCell_poly)
  have a : Poly (fun q : MarkInput => q.2.2.1) := by fun_prop
  have b : Poly (fun q : MarkInput => q.2.2) := by fun_prop
  have c := a.pair ((b.compose dimensions_poly).compose compact_poly)
  exact ((c.pair inputTags_poly).pair outputTags_poly).compose (Poly.push default default h)

variable {p k m : ℕ} [Fact p.Prime] {rs : List (Key k (Fact.out : p.Prime).pos)}

theorem mixFeed_eq (hk : 1 ≤ k) (pad : Tally) (he : packetKeys (core p k) = rs.map Incidence.key) :
    mixFeed (tally m,pad,core p k) = (mixRows m rs).map fun d =>
      (termRows m true rs).map fun a => (tally p,tally (middleFactor d a).val) := by
  simp only [mixFeed,inputTags_eq hk pad he,outputTags_eq pad he,dimensions_eq (Fact.out : p.Prime).pos,
    polyPush,mixLine,List.map_map,Function.comp_def]
  exact List.map_congr_left fun d _ => List.map_congr_left fun a _ => mixCell_eq d a

#print axioms mixFeed_poly
#print axioms mixFeed_eq
end
end AdaptiveTape.StrokeMinor.Control
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
