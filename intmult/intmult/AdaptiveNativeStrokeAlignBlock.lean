/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativeStrokeBoundEndpoints
import AdaptiveNativeStrokePinnedAlign
import AdaptiveNativeStrokeIdleTags
import AdaptiveNativeStrokeFirstControl
import AdaptiveNativeStrokeFindKey

namespace AdaptiveTape.StrokeMinor.Control
open OAI.Computability.IntegerMultiplication.Code OAI.Computability.NearSquareRoot Interchange
open AstraPivot NativeSite.AstraMint EntryWire LabelOrder LabelOrderEqSlim39
open StrokePinnedAlign45 StrokeIdleTags46 BoundEndpoints45 EndpointOrder
open VisitKeysSlim35 PrepareOrder35 RankLinkSlim37
noncomputable section
open scoped Classical
set_option maxHeartbeats 800000
set_option synthInstance.maxSize 512

abbrev RawBank := List (Tally × List BasicWire.RawIssue)
abbrev AlignHeader := Geometry × Tally × Tally

def alignPin (q : AlignHeader × Pinned) := pinnedAlign (q.1.1,q.1.2.1,q.1.2.2,q.2)

theorem alignPin_poly : Poly alignPin := by
  have a : Easy (fun q : AlignHeader × Pinned => (q.1.1,q.1.2.1,q.1.2.2,q.2)) := by fun_prop
  exact a.poly.compose pinnedAlign_poly

def alignEntry (q : AlignHeader × BoundRecord) := polyFlat alignPin (q.1,q.2.2.2)

theorem alignEntry_poly : Poly alignEntry := by
  have a : Easy (fun q : AlignHeader × BoundRecord => (q.1,q.2.2.2)) := by fun_prop
  exact a.poly.compose (polyFlat_poly default default alignPin_poly)

/-- Unlike one-based search tags, the physical bank ABI is zero-based. -/
def alignBlock (q : PlanInput × Tally) : RawBank :=
  idleTags (q.1.2.2.2.2.2.2,polyPush alignEntry
    ((dimensions q.1.2.2,q.1.2.1,q.2),boundEndpoints (false,q.1.2.2)))

theorem alignBlock_poly : Poly alignBlock := by
  have a : Poly (fun q : PlanInput × Tally => q.1.2.2.2.2.2.2) := by fun_prop
  have b : Poly (fun q : PlanInput × Tally => q.1.2.2) := by fun_prop
  have c : Poly (fun q : PlanInput × Tally => (q.1.2.1,q.2)) := by fun_prop
  have d : Poly (fun q : PlanInput × Tally => (false,q.1.2.2)) := by fun_prop
  have z := ((b.compose dimensions_poly).pair c).pair (d.compose boundEndpoints_poly)
  exact (a.pair (z.compose (Poly.push default default alignEntry_poly))).compose idleTags_poly

variable {p k f m : ℕ} [Fact p.Prime]

abbrev EndList (rs : List (Key k (Fact.out : p.Prime).pos)) :=
  endpointList hammingRectangle false (labelOrder p k) rs

theorem boundForKeys (hk : 1 ≤ k) {rs : List (Key k (Fact.out : p.Prime).pos)}
    (he : packetKeys (core p k) = rs.map Incidence.key) :
    boundEndpoints (false,core p k) = (EndList rs).map fun e => (tally 0,encLabel e.1,[pinned e]) := by
  obtain ⟨ls,_,eq,h⟩ := boundEndpoints_exact (p := p) hk
  have inj : Function.Injective (fun r : Key k (Fact.out : p.Prime).pos => Incidence.key r) :=
    fun _ _ h => FindKey39.key_inj h
  have same : ls = rs := List.map_injective_iff.mpr inj (eq.symm.trans he)
  subst ls
  exact h false

theorem rank_same {A : Type} {a b : DecidableEq A} {l : List A} {x : A} :
    @rank A a l x = @rank A b l x := by rw [Subsingleton.elim a b]

theorem alignBlock_eq (hp : 2 < p) (hk : 1 ≤ k) {rs : List (Key k (Fact.out : p.Prime).pos)}
    (hr : rs.Perm Finset.univ.toList) (he : packetKeys (core p k) = rs.map Incidence.key)
    (j : Fin m) :
    alignBlock ((tally m,tally (2^f),core p k),tally j.val) = (EndList rs).map fun e =>
      (tally (rank (prepList rs) (Sum.inr e)),(StrokeScript.compile hp f (.align j e)).code.map
        fun g => (g.calls.map (BasicWire.ordinal (hammingReserve p k)),ScanRaw.rawScans g)) := by
  have hl := LabelOrderEqSlim39.labelOrder_perm_univ p k
  have hx : (EndList rs).Perm Finset.univ.toList := endpointList_perm_univ hl hr
  simp only [alignBlock,boundForKeys hk he,dimensions_eq (Fact.out : p.Prime).pos,polyPush,List.map_map]
  change idleTags (tally (Fintype.card (Lbl p k)),_) = _
  rw [idleTags_map_enc_eq hx]
  apply List.map_congr_left
  intro e _
  refine Prod.ext ?_ ?_
  · simp only [prepList,prepareBank]
    rw [← rank_eq_posEquiv_symm_val hx]
    apply congrArg tally
    have hrank := rank_sumBank_inr (xs := labelOrder p k) (PrepareOrder35.mem_of_perm_univ hx e)
    rw [hl.length_eq,Finset.length_toList,Finset.card_univ] at hrank
    exact (congrArg (Fintype.card (Lbl p k) + ·) rank_same).trans (hrank.symm.trans rank_same)
  · simp only [Function.comp_apply,alignEntry,polyFlat,List.flatMap_cons,List.flatMap_nil,
      List.append_nil,alignPin]
    exact (pinnedAlign_main (f := f) hp (hammingReserve p k) j e).2.2.2.1

#print axioms alignBlock_poly
#print axioms alignBlock_eq
end
end AdaptiveTape.StrokeMinor.Control
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
