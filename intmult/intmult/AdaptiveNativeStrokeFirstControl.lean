/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativeStrokePrepareWire
import AdaptiveNativeStrokePrepareBound

namespace AdaptiveTape.StrokeMinor.Control
open OAI.Computability.IntegerMultiplication.Code OAI.Computability.NearSquareRoot Interchange
open AstraPivot NativeSite.AstraMint EntryWire PinWire VisitKeysSlim35 PrepareOrder35 Align36
noncomputable section
set_option maxHeartbeats 700000
set_option synthInstance.maxSize 512

abbrev PlanInput := Tally × Tally × Core
abbrev TicketArgs := BasicWire.Context × Tally × Geometry

def ticketArgs (q : PlanInput) : TicketArgs := ((q.2.2.2.2.2.1,q.1),q.2.1,dimensions q.2.2)

theorem ticketArgs_poly : Poly ticketArgs := by
  have a : Poly (fun q : PlanInput => (q.2.2.2.2.2.1,q.1)) := by fun_prop
  have b : Poly (fun q : PlanInput => q.2.1) := by fun_prop
  have c : Poly (fun q : PlanInput => q.2.2) := by fun_prop
  exact a.pair (b.pair (c.compose dimensions_poly))

def firstOp (z : TicketArgs × Pinned) := prepareRaw (z.1.1,z.1.2,z.2)

theorem firstOp_poly : Poly firstOp := by
  have a : Easy (fun z : TicketArgs × Pinned => (z.1.1,z.1.2,z.2)) := by fun_prop
  exact a.poly.compose prepareRaw_poly

def firstTicket (z : TicketArgs × BoundRecord) := (z.2.1,polyFlat firstOp (z.1,z.2.2.2))

theorem firstTicket_poly : Poly firstTicket := by
  have a : Easy (fun z : TicketArgs × BoundRecord => (z.1,z.2.2.2)) := by fun_prop
  have b : Easy (fun z : TicketArgs × BoundRecord => z.2.1) := by fun_prop
  exact b.poly.pair (a.poly.compose (polyFlat_poly default default firstOp_poly))

def firstControl (q : PlanInput) := polyPush firstTicket (ticketArgs q,boundPrepare q.2.2)

theorem firstControl_poly : Poly firstControl :=
  (ticketArgs_poly.pair (Easy.snd.sndCompose.poly.compose boundPrepare_poly)).compose
    (Poly.push default default firstTicket_poly)

variable {p k m f : ℕ} [Fact p.Prime]

def firstCode (hp : 2 < p) (d : Lbl p k ⊕ Endpt k (Fact.out : p.Prime).pos false) :
    List (Gate p k (2^f) m) :=
  Sum.elim (fun _ => []) (fun e =>
    (StrokeScript.prepare (selPin e) (point e) (cval (p := p) (f := f)) (prime_unit hp f)).code) d

theorem firstControl_exact (hp : 2 < p) (hk : 1 ≤ k) :
    ∃ rs : List (Key k (Fact.out : p.Prime).pos), rs.Perm Finset.univ.toList ∧
      packetKeys (core p k) = rs.map Incidence.key ∧ (prepList rs).Perm Finset.univ.toList ∧
      firstControl (tally m,tally (2^f),core p k) = (prepList rs).map (fun d =>
        (tally (labelIndex p k (prepareSrc hammingRectangle d)).val,
          (firstCode (m := m) (f := f) hp d).map (fun g =>
            (g.calls.map (BasicWire.ordinal (hammingReserve p k)),ScanRaw.rawScans g)))) := by
  obtain ⟨rs,hr,he,hp',ht⟩ := boundPrepare_exact (p := p) hk
  refine ⟨rs,hr,he,hp',?_⟩
  simp only [firstControl,ht,polyPush,List.map_map,ticketArgs,dimensions_eq (Fact.out : p.Prime).pos]
  apply List.map_congr_left
  rintro (v|e) _
  · rfl
  · simp only [Function.comp_apply,firstTicket,Sum.elim_inr,polyFlat,List.flatMap_cons,
      List.flatMap_nil,List.append_nil,firstOp,firstCode]
    refine Prod.ext rfl ?_
    exact prepareRaw_eq (f := f) (m := m) hp (hammingReserve p k) e

#print axioms firstControl_poly
#print axioms firstControl_exact
end
end AdaptiveTape.StrokeMinor.Control
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
