/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativeStrokeCollectRows
import AdaptiveNativeStrokeRestoreRaw
import AdaptiveNativeStrokePrepCode
import AdaptiveNativeStrokeFirstControl
import AdaptiveNativeStrokeBoundEndpoints

namespace AdaptiveTape.StrokeMinor.Control
open OAI.Computability.IntegerMultiplication.Code OAI.Computability.NearSquareRoot Interchange
open AstraPivot NativeSite.AstraMint EntryWire PinWire VisitKeysSlim35 PrepareOrder35 Align36
open BasicWire StrokeRestoreRaw46 StrokePrep43 StrokeIdleTags46 BoundEndpoints45 FunctionOrder LabelOrder
noncomputable section
open scoped Classical
set_option maxHeartbeats 650000
set_option synthInstance.maxSize 512

def lastOp (z : TicketArgs × Pinned) := restoreRaw (z.1.1,z.1.2,z.2)

def lastTicket (z : TicketArgs × BoundRecord) := polyFlat lastOp (z.1,z.2.2.2)

def lastControl (q : PlanInput) := idleTags (tally 0,q.2.2.2.2.2.2.map (fun _ => []) ++
  polyPush lastTicket (ticketArgs q,boundEndpoints (true,q.2.2)))

theorem lastControl_poly : Poly lastControl := by
  have a : Easy (fun z : TicketArgs × Pinned => (z.1.1,z.1.2,z.2)) := by fun_prop
  have b : Poly lastOp := a.poly.compose restoreRaw_poly
  have c : Easy (fun z : TicketArgs × BoundRecord => (z.1,z.2.2.2)) := by fun_prop
  have d : Poly lastTicket := c.poly.compose (polyFlat_poly default default b)
  have l : Poly (fun q : PlanInput => q.2.2.2.2.2.2) := by fun_prop
  have e := l.compose (Poly.maps (fun _ : Unit => ([] : List RawIssue)) (by fun_prop))
  have f : Poly (fun q : PlanInput => (true,q.2.2)) := by fun_prop
  have g := (ticketArgs_poly.pair (f.compose boundEndpoints_poly)).compose (Poly.push default default d)
  exact ((Easy.const (tally 0)).poly.pair ((e.pair g).compose Easy.append.poly)).compose idleTags_poly

variable {p k m f : ℕ} [Fact p.Prime] {rs : List (Key k (Fact.out : p.Prime).pos)}

def lastMove : QueryDest p k → Op p k m := Sum.elim (fun _ => .idle) (fun e => .restore e)

theorem boundRight (hk : 1 ≤ k) (he : packetKeys (core p k) = rs.map Incidence.key) :
    boundEndpoints (true,core p k) = (rightEnds rs).map fun e => (tally 0,encLabel e.1,[pinned e]) := by
  obtain ⟨ls,_,eq,h⟩ := boundEndpoints_exact (p := p) hk
  have inj : Function.Injective (fun r : Key k (Fact.out : p.Prime).pos => Incidence.key r) :=
    fun _ _ h => FindKey39.key_inj h
  have same : ls = rs := List.map_injective_iff.mpr inj (eq.symm.trans he)
  subst ls
  exact h true

theorem lastControl_eq (hp : 2 < p) (hk : 1 ≤ k) (hr : rs.Perm Finset.univ.toList)
    (he : packetKeys (core p k) = rs.map Incidence.key) :
    lastControl (tally m,tally (2^f),core p k) = (queryRows rs).map fun d =>
      (tally ((posEquiv (queryPerm hr)).symm d).val,
      (StrokeScript.compile hp f (lastMove (m := m) d)).code.map fun g =>
        (g.calls.map (ordinal (hammingReserve p k)),ScanRaw.rawScans g)) := by
  let enc := fun d : QueryDest p k => (StrokeScript.compile hp f (lastMove (m := m) d)).code.map
    fun g => (g.calls.map (ordinal (hammingReserve p k)),ScanRaw.rawScans g)
  refine Eq.trans ?_ (show idleTags (tally 0,(queryRows rs).map enc) = _ by
    simpa only [Nat.zero_add] using idleTags_map_enc_eq (queryPerm hr) enc 0)
  unfold lastControl
  apply congrArg (fun l => idleTags (tally 0,l))
  simp only [boundRight hk he,queryRows,sumBank,List.map_append,List.map_map,Function.comp_def,polyPush]
  apply congrArg₂ List.append
  · change (tally (Fintype.card (Lbl p k))).map (fun _ => ([] : List RawIssue)) =
      (labelOrder p k).map (fun _ => [])
    simp only [List.map_const',tally_length,labelOrder,List.length_ofFn]
  · apply List.map_congr_left
    intro e _
    simp only [lastTicket,polyFlat,List.flatMap_cons,List.flatMap_nil,List.append_nil,lastOp,ticketArgs,
      dimensions_eq (Fact.out : p.Prime).pos,enc,lastMove,Sum.elim_inr,restore_code43]
    exact restoreRaw_eq (m := m) (f := f) hp (hammingReserve p k) e

#print axioms lastControl_poly
#print axioms lastControl_eq
end
end AdaptiveTape.StrokeMinor.Control
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
