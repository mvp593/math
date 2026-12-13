/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativeStrokeUnalignBlock

namespace AdaptiveTape.StrokeMinor.Control
open OAI.Computability.IntegerMultiplication.Code OAI.Computability.NearSquareRoot Interchange
open StageLedger StageRoute NativeSite.AstraMint AstraPivot BasicWire FunctionOrder PrepareOrder35 RankLinkSlim37
open StrokeIdleTags46
noncomputable section
open scoped Classical
set_option maxHeartbeats 680000
set_option synthInstance.maxSize 512

def soloKeep (q : MarkInput) := idleTags (tally 0,(soloList q).map (fun _ => []))

def undoControl (q : MarkInput) := soloKeep q ++ queryBlocks undoBlock (q,q.1)

theorem undoControl_poly : Poly undoControl := by
  have h : Poly (fun q : MarkInput => (q,q.1)) := by fun_prop
  have z : Poly (fun _ : ScatterTag => ([] : List RawIssue)) := by fun_prop
  have a : Poly soloKeep := ((Easy.const (tally 0)).poly.pair (soloList_poly.compose (Poly.maps _ z))).compose idleTags_poly
  exact (a.pair (h.compose (queryBlocks_poly undoBlock_poly))).compose Easy.append.poly

variable {p k f m : ℕ} [Fact p.Prime] {rs : List (Key k (Fact.out : p.Prime).pos)}

abbrev UndoDest (p k m : ℕ) [Fact p.Prime] :=
  (Lbl p k ⊕ Fin m × Lbl p k) ⊕ Fin m × Endpt k (Fact.out : p.Prime).pos true

def undoRows (m : ℕ) (l : List (Key k (Fact.out : p.Prime).pos)) : List (UndoDest p k m) :=
  sumBank (soloRows p k m) (prodBank (queries m) (rightEnds l))

theorem rightPerm (hr : rs.Perm Finset.univ.toList) : (rightEnds rs).Perm Finset.univ.toList :=
  EndpointOrder.endpointList_perm_univ (LabelOrderEqSlim39.labelOrder_perm_univ p k) hr

theorem undoPerm (hr : rs.Perm Finset.univ.toList) : (undoRows m rs).Perm Finset.univ.toList :=
  perm_sumBank_univ (soloPerm p k m) (perm_prodBank_univ (queries_perm m) (rightPerm hr))

def undoSource : UndoDest p k m → ScatterDest p k m := Sum.map id (fun z => (z.1,z.2.2.1))

def undoMove : UndoDest p k m → Op p k m := Sum.elim (fun _ => .idle) (fun z => .unalign z.1 z.2)

theorem soloKeep_eq (p k m : ℕ) (pad : Tally) :
    soloKeep (tally m,pad,core p k) = (soloRows p k m).map fun d =>
      (tally ((posEquiv (soloPerm p k m)).symm d).val,[]) := by
  rw [soloKeep,soloList_eq,List.map_map]
  simpa only [Nat.zero_add,Function.comp_def] using idleTags_map_enc_eq
    (soloPerm p k m) (fun _ => []) 0

theorem undoControl_eq (hp : 2 < p) (hk : 1 ≤ k) (hr : rs.Perm Finset.univ.toList)
    (he : packetKeys (core p k) = rs.map Incidence.key) :
    undoControl (tally m,tally (2^f),core p k) = (undoRows m rs).map fun d =>
      (tally ((posEquiv (scatterPerm hr)).symm (undoSource d)).val,
      (StrokeScript.compile hp f (undoMove d)).code.map fun g =>
        (g.calls.map (ordinal (hammingReserve p k)),ScanRaw.rawScans g)) := by
  simp only [undoControl,soloKeep_eq,undoRows,sumBank,List.map_append,List.map_map,Function.comp_def]
  apply congrArg₂ List.append
  · apply List.map_congr_left
    intro a _
    exact Prod.ext (congrArg tally (leftPos (soloPerm p k m) (perm_prodBank_univ (queries_perm m) hr) a).symm) rfl
  · apply queryBlocks_eq
    exact fun j => undoBlock_eq (f := f) hp hk hr he j

#print axioms undoControl_poly
#print axioms undoControl_eq
end
end AdaptiveTape.StrokeMinor.Control
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
