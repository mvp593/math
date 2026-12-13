/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativeStrokeGatherBlock

namespace AdaptiveTape.StrokeMinor.Control
open OAI.Computability.IntegerMultiplication.Code OAI.Computability.NearSquareRoot Interchange
open StageLedger StageRoute NativeSite.AstraMint AstraPivot BasicWire FunctionOrder PrepareOrder35
noncomputable section
set_option maxHeartbeats 580000
set_option synthInstance.maxSize 512

def gatherControl (q : MarkInput) := keepPartial q ++ queryBlocks gatherBlock (q,q.1)

theorem gatherControl_poly : Poly gatherControl := by
  have h : Poly (fun q : MarkInput => (q,q.1)) := by fun_prop
  exact (keepPartial_poly.pair (h.compose (queryBlocks_poly gatherBlock_poly))).compose Easy.append.poly

variable {p k f m : ℕ} [Fact p.Prime] {rs : List (Key k (Fact.out : p.Prime).pos)}

def gatherSource : TermDest p k m true → Locations p k m :=
  Sum.elim id (fun z => gatherFrom (nodeRectangles p k) (selectedAt p k true) z.1 z.2)

def gatherMove : TermDest p k m true → Op p k m :=
  Sum.elim (fun _ => .idle) (fun z => .gather z.1 z.2)

theorem gatherControl_eq (hp : 2 < p) (hk : 1 ≤ k) (hr : rs.Perm Finset.univ.toList)
    (he : packetKeys (core p k) = rs.map Incidence.key) :
    gatherControl (tally m,tally (2^f),core p k) = (termRows m true rs).map fun d =>
      (tally ((posEquiv (afterPartial_perm hr)).symm (gatherSource d)).val,
      (StrokeScript.compile hp f (gatherMove d)).code.map fun g =>
        (g.calls.map (ordinal (hammingReserve p k)),ScanRaw.rawScans g)) := by
  simp only [gatherControl,keepPartial_eq _ hr he,termRows,sumBank,List.map_append,List.map_map,
    Function.comp_def]
  apply congrArg₂ List.append
  · rfl
  · apply queryBlocks_eq
    exact fun j => gatherBlock_eq (f := f) hp hk hr he j

#print axioms gatherControl_poly
#print axioms gatherControl_eq
end
end AdaptiveTape.StrokeMinor.Control
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
