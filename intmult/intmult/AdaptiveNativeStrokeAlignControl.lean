/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativeStrokeAlignBlock
import AdaptiveNativeStrokeQueryBlocks

namespace AdaptiveTape.StrokeMinor.Control
open OAI.Computability.IntegerMultiplication.Code OAI.Computability.NearSquareRoot Interchange
open AstraPivot NativeSite.AstraMint LabelOrder LabelOrderEqSlim39 StrokeIdleTags46
open VisitKeysSlim35 PrepareOrder35 RankLinkSlim37
noncomputable section
open scoped Classical
set_option maxHeartbeats 720000
set_option synthInstance.maxSize 512

def retainLabels (q : Core) : RawBank :=
  idleTags (tally 0,q.2.2.2.2.map (fun _ => []))

theorem retainLabels_poly : Poly retainLabels := by
  have h : Poly (fun q : Core => q.2.2.2.2.map (fun _ => ([] : List BasicWire.RawIssue))) := by
    have p : Poly (fun q : Core => q.2.2.2.2) := by fun_prop
    exact p.compose (Poly.maps (fun _ : Unit => ([] : List BasicWire.RawIssue)) (by fun_prop))
  exact ((show Poly (fun _ : Core => tally 0) by fun_prop).pair h).compose idleTags_poly

theorem retained (p k : ℕ) : retainLabels (core p k) =
    (labelOrder p k).map (fun v => (tally (labelIndex p k v).val,([] : List BasicWire.RawIssue))) := by
  have h := labelOrder_idleTags (p := p) (k := k) 0
  unfold retainLabels
  simpa only [core,List.map_const',tally_length,labelOrder,List.length_ofFn,Nat.zero_add] using h

def alignControl (q : PlanInput) := retainLabels q.2.2 ++ queryBlocks alignBlock (q,q.1)

theorem alignControl_poly : Poly alignControl := by
  have a : Poly (fun q : PlanInput => q.2.2) := by fun_prop
  have b : Poly (fun q : PlanInput => (q,q.1)) := by fun_prop
  exact ((a.compose retainLabels_poly).pair (b.compose (queryBlocks_poly alignBlock_poly))).compose Easy.append.poly

variable {p k f m : ℕ} [Fact p.Prime]

abbrev AlignDest (p k m : ℕ) [Fact p.Prime] :=
  Lbl p k ⊕ (Fin m × Endpt k (Fact.out : p.Prime).pos false)

def secondMove : AlignDest p k m → Op p k m :=
  Sum.elim (fun _ => .idle) (fun z => .align z.1 z.2)

def secondRows (m : ℕ) (rs : List (Key k (Fact.out : p.Prime).pos)) : List (AlignDest p k m) :=
  sumBank (labelOrder p k) (prodBank (queries m) (EndList rs))

theorem secondRows_perm {rs : List (Key k (Fact.out : p.Prime).pos)} (hr : rs.Perm Finset.univ.toList) :
    (secondRows m rs).Perm Finset.univ.toList := by
  have hl := LabelOrderEqSlim39.labelOrder_perm_univ p k
  exact perm_sumBank_univ hl (perm_prodBank_univ (queries_perm m)
    (EndpointOrder.endpointList_perm_univ hl hr))

theorem alignControl_eq (hp : 2 < p) (hk : 1 ≤ k) {rs : List (Key k (Fact.out : p.Prime).pos)}
    (hr : rs.Perm Finset.univ.toList) (he : packetKeys (core p k) = rs.map Incidence.key) :
    alignControl (tally m,tally (2^f),core p k) = (secondRows m rs).map fun d =>
      (tally (rank (prepList rs) (alignSrc hammingRectangle d)),
        (StrokeScript.compile hp f (secondMove d)).code.map fun g =>
          (g.calls.map (BasicWire.ordinal (hammingReserve p k)),ScanRaw.rawScans g)) := by
  simp only [alignControl,retained,secondRows,sumBank,List.map_append,List.map_map,Function.comp_def]
  apply congrArg₂ List.append
  · apply List.map_congr_left
    intro v hv
    refine Prod.ext ?_ rfl
    change tally _ = tally (rank (prepareBank hammingRectangle (labelOrder p k) (EndList rs)) (Sum.inl v))
    apply congrArg tally
    have hrank := rank_sumBank_inl (ys := EndList rs) hv
    rw [rank_labelOrder_eq_labelIndex] at hrank
    exact hrank.symm.trans rank_same
  · apply queryBlocks_eq
    intro j
    exact alignBlock_eq (f := f) hp hk hr he j

#print axioms alignControl_poly
#print axioms secondRows_perm
#print axioms alignControl_eq
end
end AdaptiveTape.StrokeMinor.Control
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
