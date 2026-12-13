/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativeStrokeOrdinalBlocks
import AdaptiveNativeStrokeMixTags
import AdaptiveNativeStrokeGatherBlock

namespace AdaptiveTape.StrokeMinor.Control
open OAI.Computability.IntegerMultiplication.Code OAI.Computability.NearSquareRoot Interchange
open StageLedger StageRoute NativeSite.AstraMint AstraPivot BasicWire FunctionOrder EntryWire
noncomputable section
set_option maxHeartbeats 700000
set_option synthInstance.maxSize 512

abbrev DistArgs := (Tally × Tally) × CommonArgs × RefBook

def distEntry (q : DistArgs × PrepTicket) :=
  (blockRank (q.1.1,q.1.2.1.2.2.2,q.2.1),termRaw false (q.1.2.1,bindTicket ((q.1.2.2,false),q.2)))

theorem distEntry_poly : Poly distEntry := by
  have a : Poly (fun q : DistArgs × PrepTicket => (q.1.1,q.1.2.1.2.2.2,q.2.1)) := by fun_prop
  have b : Poly (fun q : DistArgs × PrepTicket => ((q.1.2.2,false),q.2)) := by fun_prop
  have c : Poly (fun q : DistArgs × PrepTicket => q.1.2.1) := by fun_prop
  exact (a.compose blockRank_poly).pair ((c.pair (b.compose bindTicket_poly)).compose (termRaw_poly false))

def distBlock (z : MarkInput × Tally) :=
  polyPush distEntry (((ruler (partialMarks z.1),minorSize z.1.2.2),blockArgs z,bookFor z.1.2.2),termFeed false z.1.2.2)

theorem distBlock_poly : Poly distBlock := by
  have c : Poly (fun z : MarkInput × Tally => z.1.2.2) := by fun_prop
  have a : Poly (fun z : MarkInput × Tally => ruler (partialMarks z.1)) :=
    (Easy.fst.poly.compose partialMarks_poly).compose (Easy.ruler Easy.identity).poly
  have d := (a.pair (c.compose minorSize_poly)).pair (blockArgs_poly.pair (c.compose bookFor_poly))
  exact (d.pair (c.compose (termFeed_poly false))).compose (Poly.push default default distEntry_poly)

variable {p k f m : ℕ} [Fact p.Prime] {rs : List (Key k (Fact.out : p.Prime).pos)}

theorem distBlock_eq (hp : 2 < p) (hk : 1 ≤ k) (hr : rs.Perm Finset.univ.toList)
    (he : packetKeys (core p k) = rs.map Incidence.key) (j : Fin m) :
    distBlock ((tally m,tally (2^f),core p k),tally j.val) = (orderedTerms false rs).map fun t =>
      (tally ((posEquiv (mixRows_perm hr)).symm (.inr (j,t.1))).val,
      (StrokeScript.compile hp f (.distribute j t)).code.map fun g =>
        (g.calls.map (ordinal (hammingReserve p k)),ScanRaw.rawScans g)) := by
  simp only [distBlock,blockArgs_eq,bookFor_eq rs he,partialMarks_eq _ he,minorSize_eq,
    orderedTerms_eq false hk he,polyPush,List.map_map,Function.comp_def]
  apply List.map_congr_left
  intro t _
  unfold distEntry
  refine Prod.ext ?_ ?_
  · have h := blockRank_eq (afterPartial_perm (m := m) hr) (queries_perm _) j t.1
    rw [queryPos] at h
    simp only [queries,List.length_ofFn] at h
    rw [← recover_tally (ruler _),ruler_length,List.length_map]
    exact h
  · simp only [bindTerm_eq hr]
    exact distributeRaw_eq hp _ j t

#print axioms distBlock_poly
#print axioms distBlock_eq
end
end AdaptiveTape.StrokeMinor.Control
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
