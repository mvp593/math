/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativeStrokeScatterSource

namespace AdaptiveTape.StrokeMinor.Control
open OAI.Computability.IntegerMultiplication.Code OAI.Computability.NearSquareRoot Interchange
open LabelOrder PrepareOrder35 AstraPivot FindKey39 RankLinkSlim37 LinearRows
noncomputable section
set_option maxHeartbeats 680000
set_option synthInstance.maxSize 512

def soloBlock (q : List Tally × Tally) := polyPush soloTag (q.2,q.1)
def soloMarks (z : Tally × Tally) :=
  (Iter.lineup z.1).map (fun i => plainTag (flagLabel i)) ++ queryBlocks soloBlock (Iter.lineup z.1,z.2)

def scatterTargets (z : MarkInput) := soloMarks (z.2.2.2.2.2.2,z.1) ++
  (queryBlocks markKeys (packetKeys z.2.2,z.1)).map plainTag

theorem soloMarks_poly : Poly soloMarks := by
  have a : Poly (fun q : List Tally × Tally => (q.2,q.1)) := by fun_prop
  have b : Poly soloTag := by unfold soloTag flagLabel; fun_prop
  have c : Poly (fun i => plainTag (flagLabel i)) := by unfold flagLabel plainTag; fun_prop
  have f : Poly (fun z : Tally × Tally => Iter.lineup z.1) := Easy.fst.poly.compose Iter.poly_line
  have h : Poly soloBlock := a.compose (Poly.push default default b)
  exact ((f.compose (Poly.maps _ c)).pair ((f.pair Easy.snd.poly).compose (queryBlocks_poly h))).compose Easy.append.poly

theorem scatterTargets_poly : Poly scatterTargets := by
  have a : Poly (fun z : MarkInput => (z.2.2.2.2.2.2,z.1)) := by fun_prop
  have c : Poly (fun q : List Incidence.Key × Tally => (q.2,q.1)) := by fun_prop
  have d : Poly markKeys := c.compose (Poly.push default default (show Poly flagKey by unfold flagKey; fun_prop))
  have f : Poly (fun z : MarkInput => z.2.2) := by fun_prop
  have e := ((f.compose packetKeys_poly).pair Easy.fst.poly).compose (queryBlocks_poly d)
  exact ((a.compose soloMarks_poly).pair (e.compose (Poly.maps _ (show Poly plainTag by unfold plainTag; fun_prop)))).compose Easy.append.poly

variable {p k m : ℕ} [Fact p.Prime] {rs : List (Key k (Fact.out : p.Prime).pos)}

def soloRows (p k m : ℕ) := sumBank (labelOrder p k) (prodBank (queries m) (labelOrder p k))
def scatterRows (m : ℕ) (l : List (Key k (Fact.out : p.Prime).pos)) : List (ScatterDest p k m) :=
  sumBank (soloRows p k m) (prodBank (queries m) l)

theorem soloPerm (p k m : ℕ) : (soloRows p k m).Perm Finset.univ.toList :=
  perm_sumBank_univ (LabelOrderEqSlim39.labelOrder_perm_univ p k)
    (perm_prodBank_univ (queries_perm m) (LabelOrderEqSlim39.labelOrder_perm_univ p k))

theorem scatterPerm (hr : rs.Perm Finset.univ.toList) : (scatterRows m rs).Perm Finset.univ.toList :=
  perm_sumBank_univ (soloPerm p k m) (perm_prodBank_univ (queries_perm m) hr)

theorem scatterInj : Function.Injective (scatterTag (p := p) (k := k) (m := m)) := by
  rintro ((v | ⟨j,v⟩) | ⟨j,b⟩) ((w | ⟨i,w⟩) | ⟨i,c⟩) h <;>
    simp [scatterTag,plainTag,soloTag,flagLabel,flagKey] at h ⊢
  · exact (labelIndex p k).injective (Fin.ext (tally_inj h))
  · exact ⟨Fin.ext (tally_inj h.2),(labelIndex p k).injective (Fin.ext (tally_inj h.1))⟩
  · exact ⟨Fin.ext (tally_inj h.1),key_inj h.2⟩

theorem scatterTargets_eq (pad : Tally) (he : packetKeys (core p k) = rs.map Incidence.key) :
    scatterTargets (tally m,pad,core p k) = (scatterRows m rs).map scatterTag := by
  simp only [scatterTargets,he,scatterRows,sumBank,List.map_append,List.map_map,Function.comp_def]
  apply congrArg₂ List.append
  · change soloMarks (tally (Fintype.card (Lbl p k)),tally m) = _
    simp only [soloMarks,soloRows,sumBank,List.map_append,List.map_map,Function.comp_def]
    apply congrArg₂ List.append
    · simp [Iter.lineup,labelOrder,List.map_ofFn,Function.comp_def,scatterTag]
    · apply queryBlocks_eq
      intro j
      simp [soloBlock,polyPush,Iter.lineup,labelOrder,List.map_ofFn,Function.comp_def,scatterTag]
  · rw [show queryBlocks markKeys (rs.map Incidence.key,tally m) =
        (prodBank (queries m) rs).map (fun z => flagKey (tally z.1.val,Incidence.key z.2)) by
        apply queryBlocks_eq; intro j; simp only [markKeys,polyPush,List.map_map]; rfl,List.map_map]
    rfl

#print axioms scatterTargets_poly
#print axioms scatterInj
#print axioms scatterTargets_eq
end
end AdaptiveTape.StrokeMinor.Control
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
