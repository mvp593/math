/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativeStrokeBind
import AdaptiveNativeStrokePrepareFeed
import AdaptiveNativeStrokePacketAtlas

namespace AdaptiveTape.StrokeMinor.Control
open OAI.Computability.IntegerMultiplication.Code OAI.Computability.NearSquareRoot.Interchange
open AstraPivot EntryWire PinWire PrepareOrder35
noncomputable section
set_option maxHeartbeats 740000
set_option synthInstance.maxSize 512

/-- The controls available to the per-destination compiler. The list is
empty on an idle destination and contains exactly one actual pin otherwise. -/
abbrev BoundRecord := Tally × LabelCode × List Pinned

def bookFor (q : Core) : RefBook :=
  ((q.2.1,(packetAtlas q).1.2),(packetAtlas q).2.2)

theorem bookFor_poly : Poly bookFor := by
  have a : Poly (fun q : Core => q.2.1) := by fun_prop
  have b := (packetAtlas_poly.compose Easy.fst.poly).compose Easy.snd.poly
  have c := (packetAtlas_poly.compose Easy.snd.poly).compose Easy.snd.poly
  exact (a.pair b).pair c

def bindAll (z : (RefBook × Bool) × List PrepTicket) : List BoundRecord := polyPush bindTicket z

theorem bindAll_poly : Poly bindAll := Poly.push default default bindTicket_poly

def boundPrepare (q : Core) := bindAll ((bookFor q,false),prepareFeed q)

theorem boundPrepare_poly : Poly boundPrepare :=
  ((bookFor_poly.pair (Easy.const false).poly).pair prepareFeed_poly).compose bindAll_poly

variable {p k : ℕ} [Fact p.Prime]

theorem bookFor_eq (rs : List (Key k (Fact.out : p.Prime).pos))
    (he : packetKeys (core p k) = rs.map Incidence.key) : bookFor (core p k) = refBook rs := by
  have ha : packetAtlas (core p k) = (labelFeed p k,compact (geometry p k),rs.map libraryRow) := by
    unfold packetAtlas
    rw [dimensions_eq (Fact.out : p.Prime).pos,he]
    exact atlasFeed_eq rs
  unfold bookFor
  rw [ha]
  rfl

theorem boundPrepare_exact (hk : 1 ≤ k) :
    ∃ rs : List (Key k (Fact.out : p.Prime).pos), rs.Perm Finset.univ.toList ∧
      packetKeys (core p k) = rs.map Incidence.key ∧ (prepList rs).Perm Finset.univ.toList ∧
      boundPrepare (core p k) = (prepList rs).map (fun d =>
        (tally (labelIndex p k (prepareSrc hammingRectangle d)).val,
          encLabel (prepareSrc hammingRectangle d),
          Sum.elim (fun _ => []) (fun e => [pinned e]) d)) := by
  obtain ⟨rs,hr,he,hp,ht⟩ := prepareFeed_exact (Fact.out : p.Prime).pos hk
  refine ⟨rs,hr,he,hp,?_⟩
  unfold boundPrepare
  rw [bookFor_eq rs he,ht]
  simp only [bindAll,polyPush,List.map_map]
  apply List.map_congr_left
  rintro (v|e) _
  · rfl
  · exact bindTicket_eq rs hr false e _

#print axioms boundPrepare_poly
#print axioms boundPrepare_exact
end
end AdaptiveTape.StrokeMinor.Control
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
