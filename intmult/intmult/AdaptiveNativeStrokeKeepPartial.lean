/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativeStrokePartialMarkers
import AdaptiveNativeStrokeIdleTags
import AdaptiveNativeStrokeRankLink
import AdaptiveNativeStrokeLabelOrderEq

namespace AdaptiveTape.StrokeMinor.Control
open OAI.Computability.IntegerMultiplication.Code OAI.Computability.NearSquareRoot.Interchange
open AstraPivot StrokeIdleTags46 RankLinkSlim37 FunctionOrder
noncomputable section
open scoped Classical
set_option maxHeartbeats 560000
set_option synthInstance.maxSize 512

def partialMarks (q : MarkInput) := marked (q,packetKeys q.2.2)

theorem partialMarks_poly : Poly partialMarks := by
  have a : Poly (fun q : MarkInput => (q.2.2.2.2.2.2,q.1)) := by fun_prop
  have b : Poly (fun q : MarkInput => q.2.2) := by fun_prop
  exact (a.fstCompose.pair (a.sndCompose.pair (b.compose packetKeys_poly))).compose markBank_poly

def keepPartial (q : MarkInput) := idleTags (tally 0,(partialMarks q).map (fun _ => []))

theorem keepPartial_poly : Poly keepPartial := by
  have h : Poly (fun _ : Marker => ([] : List BasicWire.RawIssue)) := by fun_prop
  exact ((Easy.const (tally 0)).poly.pair (partialMarks_poly.compose (Poly.maps _ h))).compose idleTags_poly

variable {p k m : ℕ} [Fact p.Prime] {rs : List (Key k (Fact.out : p.Prime).pos)}

theorem afterPartial_perm (hr : rs.Perm Finset.univ.toList) :
    (afterPartial m rs).Perm Finset.univ.toList :=
  perm_sumBank_univ (LabelOrderEqSlim39.labelOrder_perm_univ p k)
    (perm_prodBank_univ (queries_perm m) hr)

theorem partialMarks_eq (pad : Tally) (he : packetKeys (core p k) = rs.map Incidence.key) :
    partialMarks (tally m,pad,core p k) = (afterPartial m rs).map (marker Incidence.key) := by
  unfold partialMarks
  rw [he]
  exact markBank_eq rs Incidence.key

theorem keepPartial_eq (pad : Tally) (hr : rs.Perm Finset.univ.toList)
    (he : packetKeys (core p k) = rs.map Incidence.key) :
    keepPartial (tally m,pad,core p k) = (afterPartial m rs).map fun d =>
      (tally ((posEquiv (afterPartial_perm hr)).symm d).val,[]) := by
  rw [keepPartial,partialMarks_eq pad he,List.map_map]
  simpa only [Nat.zero_add,Function.comp_def] using idleTags_map_enc_eq
    (afterPartial_perm (m := m) hr) (fun _ => []) 0

#print axioms partialMarks_poly
#print axioms keepPartial_poly
#print axioms keepPartial_eq
end
end AdaptiveTape.StrokeMinor.Control
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
