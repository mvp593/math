/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativeStrokePrepareSeed
import AdaptiveNativeStrokePacketKeys
import AdaptiveNativeStrokeLabelOrderEq
import AdaptiveNativeStrokeCompact

namespace AdaptiveTape.StrokeMinor.Control
open OAI.Computability.IntegerMultiplication.Code OAI.Computability.NearSquareRoot Interchange
open StageLedger StageRoute EndpointOrder EntryWire PinWire AstraPivot LabelPack30
open PrepareOrder35 FunctionOrder RankLinkSlim37 LabelOrderEqSlim39
noncomputable section
set_option maxHeartbeats 770000
set_option synthInstance.maxSize 512

def prepareFeed (q : Core) :=
  prepareSeed ((q.2.1,packetKeys q),(feed wordsT (dimensions q)).2)

theorem prepareFeed_poly : Poly prepareFeed := by
  have k : Poly (fun q : Core => q.2.1) := by fun_prop
  have xs := (dimensions_poly.compose (feed_poly wordsT_poly)).compose Easy.snd.poly
  exact ((k.pair packetKeys_poly).pair xs).compose prepareSeed_poly

variable {p k : ℕ} {hp : 0 < p}

def prepList (rs : List (HammingRectangleKey p k hp)) :=
  let xs := LabelOrder.labelOrder p k
  prepareBank hammingRectangle xs (endpointList hammingRectangle false xs rs)

theorem prepList_perm {rs : List (HammingRectangleKey p k hp)} (h : rs.Perm Finset.univ.toList) :
    (prepList rs).Perm Finset.univ.toList :=
  perm_sumBank_univ (labelOrder_perm_univ p k)
    (endpointList_perm_univ (r := hammingRectangle) (side := false) (labelOrder_perm_univ p k) h)

/-- Enumerate the actual destinations of the first route, including idle
rows, and attach the source rank in the original physical label bank. -/
theorem prepareFeed_exact (hp : 0 < p) (hk : 1 ≤ k) :
    ∃ rs : List (HammingRectangleKey p k hp), rs.Perm Finset.univ.toList ∧
      packetKeys (core p k) = rs.map Incidence.key ∧ (prepList rs).Perm Finset.univ.toList ∧
      prepareFeed (core p k) = (prepList rs).map (fun d =>
        (tally (labelIndex p k (prepareSrc hammingRectangle d)).val,
          encLabel (prepareSrc hammingRectangle d),
          Sum.elim (fun _ => []) (fun e => [Incidence.key e.2.1]) d)) := by
  obtain ⟨rs,hr,he⟩ := packetKeys_exact hp hk
  refine ⟨rs,hr,he,prepList_perm hr,?_⟩
  unfold prepareFeed
  rw [he,dimensions_eq hp,feed_eq wordsT_tally,labelFeed_snd_eq_map_encLabel_labelOrder]
  have e := prepareSeed_exact _ (labelOrder_perm_univ p k) rs
  simp only [← rank_eq_posEquiv_symm_val (labelOrder_perm_univ p k),rank_labelOrder_eq_labelIndex] at e
  exact e

#print axioms prepareFeed_poly
#print axioms prepareFeed_exact
end
end AdaptiveTape.StrokeMinor.Control
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
