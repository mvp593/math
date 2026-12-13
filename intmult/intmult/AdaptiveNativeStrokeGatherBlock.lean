/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativeStrokeTermOrders

namespace AdaptiveTape.StrokeMinor.Control
open OAI.Computability.IntegerMultiplication.Code OAI.Computability.NearSquareRoot Interchange
open StageLedger StageRoute NativeSite.AstraMint AstraPivot BasicWire FunctionOrder
noncomputable section
set_option maxHeartbeats 700000
set_option synthInstance.maxSize 512

def blockArgs (z : MarkInput × Tally) : CommonArgs :=
  ((z.1.2.2.2.2.2.1,z.1.1),z.1.2.1,dimensions z.1.2.2,z.2)

theorem blockArgs_poly : Poly blockArgs := by
  have a : Poly (fun z : MarkInput × Tally => (z.1.2.2.2.2.2.1,z.1.1)) := by fun_prop
  have b : Poly (fun z : MarkInput × Tally => z.1.2.1) := by fun_prop
  have c : Poly (fun z : MarkInput × Tally => z.1.2.2) := by fun_prop
  exact a.pair (b.pair ((c.compose dimensions_poly).pair Easy.snd.poly))

def gatherBlock (z : MarkInput × Tally) :=
  polyPush gatherEntry ((blockArgs z,bookFor z.1.2.2,partialMarks z.1),termFeed true z.1.2.2)

theorem gatherBlock_poly : Poly gatherBlock := by
  have c : Poly (fun z : MarkInput × Tally => z.1.2.2) := by fun_prop
  have m := (c.compose bookFor_poly).pair (Easy.fst.poly.compose partialMarks_poly)
  exact ((blockArgs_poly.pair m).pair (c.compose (termFeed_poly true))).compose
    (Poly.push default default gatherEntry_poly)

variable {p k f m : ℕ} [Fact p.Prime] {rs : List (Key k (Fact.out : p.Prime).pos)}

theorem blockArgs_eq (j : Fin m) :
    blockArgs ((tally m,tally (2^f),core p k),tally j.val) =
      commonArgs (hammingReserve p k) f j p k := by
  simp only [blockArgs,dimensions_eq (Fact.out : p.Prime).pos]
  rfl

theorem gatherBlock_eq (hp : 2 < p) (hk : 1 ≤ k) (hr : rs.Perm Finset.univ.toList)
    (he : packetKeys (core p k) = rs.map Incidence.key) (j : Fin m) :
    gatherBlock ((tally m,tally (2^f),core p k),tally j.val) = (orderedTerms true rs).map fun t =>
      (tally ((posEquiv (afterPartial_perm hr)).symm
        (gatherFrom (nodeRectangles p k) (selectedAt p k true) j t)).val,
      (StrokeScript.compile hp f (.gather j t)).code.map fun g =>
        (g.calls.map (ordinal (hammingReserve p k)),ScanRaw.rawScans g)) := by
  simp only [gatherBlock,blockArgs_eq,bookFor_eq rs he,partialMarks_eq _ he,
    orderedTerms_eq true hk he,polyPush,List.map_map,Function.comp_def]
  exact List.map_congr_left fun t _ => gatherEntry_eq hp hr (hammingReserve p k) j t

#print axioms gatherBlock_poly
#print axioms gatherBlock_eq
end
end AdaptiveTape.StrokeMinor.Control
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
