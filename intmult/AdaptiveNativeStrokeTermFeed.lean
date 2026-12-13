/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativeStrokeTermCodes
import AdaptiveNativeStrokeMinorSelectors
import AdaptiveNativeStrokeAtLabel
import AdaptiveNativeStrokePacketKeys

namespace AdaptiveTape.StrokeMinor.Control
open OAI.Computability.IntegerMultiplication.Code OAI.Computability.NearSquareRoot.Interchange
open StageLedger StageRoute EndpointOrder EntryWire PinWire AstraPivot LabelPack30
open MinorSelectors39 TermCodes39
noncomputable section
set_option maxHeartbeats 720000
set_option synthInstance.maxSize 512

def selectors (s : Bool) (q : SelInput39) :=
  bif s then rowSelectors39 q else colSelectors39 q

def termFeed (s : Bool) (q : Core) :=
  let g := dimensions q
  termCodes atLabel ((q.2.1,s,packetKeys q),selectors s (feed wordsT g,compact g))

theorem termFeed_poly (s : Bool) : Poly (termFeed s) := by
  have a : Poly (fun q : Core => (q.2.1,s)) := by fun_prop
  have b : Poly (fun q : Core => (q.2.1,s,packetKeys q)) :=
    (a.compose Easy.fst.poly).pair ((a.compose Easy.snd.poly).pair packetKeys_poly)
  have c := (dimensions_poly.compose (feed_poly wordsT_poly)).pair (dimensions_poly.compose compact_poly)
  have d : Poly (selectors s) := by
    cases s
    · exact colSelectors39_poly
    · exact rowSelectors39_poly
  exact (b.pair (c.compose d)).compose (termCodes_poly atLabel atLabel_poly)

variable {p k : ℕ} [Fact p.Prime]

def selectedAt (p k : ℕ) [Fact p.Prime] (s : Bool) : H p k → Lbl p k :=
  bif s then (AstraPivot.select p k).row else (AstraPivot.select p k).col

theorem termFeed_exact (hp : 0 < p) (hk : 1 ≤ k) :
    ∃ rs : List (HammingRectangleKey p k hp), rs.Perm Finset.univ.toList ∧
      packetKeys (core p k) = rs.map Incidence.key ∧ ∀ s,
      termFeed s (core p k) =
        (rankList hammingRectangle s (selectedAt p k s) (List.ofFn id) rs).map
          (fun t => (tally t.1.val,encLabel (selectedAt p k s t.1),
            t.2.toList.map (fun b => Incidence.key b.val))) := by
  obtain ⟨rs,hr,he⟩ := packetKeys_exact hp hk
  refine ⟨rs,hr,he,fun s => ?_⟩
  have hsel : selectors s (labelFeed p k,compact (geometry p k)) =
      List.ofFn (fun i : H p k => (tally i.val,encLabel (selectedAt p k s i))) := by
    cases s
    · exact colSelectors39_eq p k
    · exact rowSelectors39_eq p k
  have hspec : Spec atLabel (Blist := rs) s := fun v => atLabel_eq s v rs
  have eq := termCodes_eq atLabel (fun i : H p k => tally i.val) (selectedAt p k s) s hspec (List.ofFn id)
  rw [List.map_ofFn] at eq
  dsimp only [termFeed]
  rw [he,dimensions_eq hp,feed_eq wordsT_tally,hsel]
  exact eq

#print axioms termFeed_poly
#print axioms termFeed_exact
end
end AdaptiveTape.StrokeMinor.Control
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
