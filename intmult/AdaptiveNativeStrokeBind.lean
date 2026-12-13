/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativeStrokeFetchPin
import AdaptiveNativeStrokePrepareSeed
import AdaptiveNativeStrokeAlignCode

namespace AdaptiveTape.StrokeMinor.Control
open OAI.Computability.IntegerMultiplication.Code OAI.Computability.NearSquareRoot.Interchange
open AstraPivot EntryWire PinWire AltWireSlim31 NativeSite.AstraMint.StrokeAnchor VisitKeysSlim35
noncomputable section
set_option maxHeartbeats 700000
set_option synthInstance.maxSize 512

abbrev RefBook := (Tally × List LabelCode) × List AtlasEntry
abbrev Pinned := Point × List Point × Record

def bindEntry (z : (RefBook × Point) × Incidence.Key) : List Pinned :=
  let q := z.1.1
  let ps := Incidence.pointsWire ((q.1.1,z.2),q.1.2)
  polyPush (fun w : (Point × List Point) × Record => (w.1.1,w.1.2,w.2))
    ((z.1.2,ps),fetchPin (z.2,q.2))

theorem bindEntry_poly : Poly bindEntry := by
  let Z := (RefBook × Point) × Incidence.Key
  have a : Poly (fun z : Z => ((z.1.1.1.1,z.2),z.1.1.1.2)) := by fun_prop
  have b : Poly (fun z : Z => (z.2,z.1.1.2)) := by fun_prop
  have c : Poly (fun z : Z => z.1.2) := by fun_prop
  have pack : Poly (fun w : (Point × List Point) × Record => (w.1.1,w.1.2,w.2)) := by fun_prop
  exact ((c.pair (a.compose Incidence.pointsWire_poly)).pair (b.compose fetchPin_poly)).compose
    (Poly.push default default pack)

def bindTicket (q : (RefBook × Bool) × PrepTicket) :=
  (q.2.1,q.2.2.1,polyFlat bindEntry ((q.1.1,q.1.2,q.2.2.1),q.2.2.2))

theorem bindTicket_poly : Poly bindTicket := by
  have a : Poly (fun q : (RefBook × Bool) × PrepTicket => ((q.1.1,q.1.2,q.2.2.1),q.2.2.2)) := by fun_prop
  have b : Poly (fun q : (RefBook × Bool) × PrepTicket => q.2.1) := by fun_prop
  have c : Poly (fun q : (RefBook × Bool) × PrepTicket => q.2.2.1) := by fun_prop
  exact b.pair (c.pair (a.compose (polyFlat_poly default default bindEntry_poly)))

variable {p k : ℕ} [Fact p.Prime]

def refBook (rs : List (Key k (Fact.out : p.Prime).pos)) : RefBook :=
  ((tally k,(labelFeed p k).2),rs.map libraryRow)

def pinned {s : Bool} (e : Endpt k (Fact.out : p.Prime).pos s) : Pinned :=
  (codePt encLabel (point e),points e.2.1,record e.2.1 (Align36.selPin e))

theorem bindTicket_eq (rs : List (Key k (Fact.out : p.Prime).pos)) (hr : rs.Perm Finset.univ.toList)
    (s : Bool) (e : Endpt k (Fact.out : p.Prime).pos s) (a : Tally) :
    bindTicket ((refBook rs,s),a,encLabel e.1,[Incidence.key e.2.1]) = (a,encLabel e.1,[pinned e]) := by
  have hd := hr.nodup_iff.mpr (Finset.nodup_toList _)
  have hm : e.2.1 ∈ rs := hr.mem_iff.mpr (by simp)
  have hp : pick e.2.1 = some (Align36.selPin e) := (Option.some_get _).symm
  have hw : Incidence.pointsWire ((tally k,Incidence.key e.2.1),(labelFeed p k).2) = points e.2.1 :=
    Incidence.pointsWire_eq _
  simp only [bindTicket,refBook,polyFlat,List.flatMap_cons,List.flatMap_nil,List.append_nil,
    bindEntry,fetchPin_eq _ _ hd hm,hw,hp]
  rfl

#print axioms bindTicket_poly
#print axioms bindTicket_eq
end
end AdaptiveTape.StrokeMinor.Control
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
