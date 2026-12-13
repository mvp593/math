/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativeStrokeDistBlock

namespace AdaptiveTape.StrokeMinor.Control
open OAI.Computability.IntegerMultiplication.Code OAI.Computability.NearSquareRoot Interchange
open StageLedger StageRoute NativeSite.AstraMint AstraPivot BasicWire FunctionOrder PrepareOrder35 RankLinkSlim37
noncomputable section
set_option maxHeartbeats 580000
set_option synthInstance.maxSize 512

def distControl (q : MarkInput) := keepPartial q ++ queryBlocks distBlock (q,q.1)

theorem distControl_poly : Poly distControl := by
  have h : Poly (fun q : MarkInput => (q,q.1)) := by fun_prop
  exact (keepPartial_poly.pair (h.compose (queryBlocks_poly distBlock_poly))).compose Easy.append.poly

variable {p k f m : ℕ} [Fact p.Prime] {rs : List (Key k (Fact.out : p.Prime).pos)}

def distSource : TermDest p k m false → MixDest p k m :=
  Sum.map id (fun z => (z.1,z.2.1))

def distMove : TermDest p k m false → Op p k m :=
  Sum.elim (fun _ => .idle) (fun z => .distribute z.1 z.2)

theorem distControl_eq (hp : 2 < p) (hk : 1 ≤ k) (hr : rs.Perm Finset.univ.toList)
    (he : packetKeys (core p k) = rs.map Incidence.key) :
    distControl (tally m,tally (2^f),core p k) = (termRows m false rs).map fun d =>
      (tally ((posEquiv (mixRows_perm hr)).symm (distSource d)).val,
      (StrokeScript.compile hp f (distMove d)).code.map fun g =>
        (g.calls.map (ordinal (hammingReserve p k)),ScanRaw.rawScans g)) := by
  simp only [distControl,keepPartial_eq _ hr he,termRows,sumBank,List.map_append,List.map_map,
    Function.comp_def]
  apply congrArg₂ List.append
  · apply List.map_congr_left
    intro a _
    exact Prod.ext (congrArg tally (leftPos (afterPartial_perm hr)
      (perm_prodBank_univ (queries_perm m) (queries_perm (hammingLabelMatrix p (2^k)).rank)) a).symm) rfl
  · apply queryBlocks_eq
    exact fun j => distBlock_eq (f := f) hp hk hr he j

#print axioms distControl_poly
#print axioms distControl_eq
end
end AdaptiveTape.StrokeMinor.Control
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
