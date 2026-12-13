/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativeStrokeCollectIndex
import AdaptiveNativeStrokeUnalignControl

namespace AdaptiveTape.StrokeMinor.Control
open OAI.Computability.IntegerMultiplication.Code OAI.Computability.NearSquareRoot Interchange
open FunctionOrder PrepareOrder35 RankLinkSlim37 AstraPivot LabelOrder
noncomputable section
set_option maxHeartbeats 580000
set_option synthInstance.maxSize 512

def picks (q : MarkInput) :=
  let l := q.2.2.2.2.2.2
  let m := Iter.lineup q.1
  pickBlock true ((l,l),m) ++ pickBlock false
    ((ruler (soloList q),ruler (endpointFeed (true,q.2.2))),m)

theorem picks_poly : Poly picks := by
  have a : Poly (fun q : MarkInput => (q.2.2.2.2.2.2,q.2.2.2.2.2.2)) := by fun_prop
  have b : Poly (fun q : MarkInput => Iter.lineup q.1) := Easy.fst.poly.compose Iter.poly_line
  have c : Poly (fun q : MarkInput => (true,q.2.2)) := by fun_prop
  have d := (soloList_poly.compose (Easy.ruler Easy.identity).poly).pair
    ((c.compose endpointFeed_poly).compose (Easy.ruler Easy.identity).poly)
  exact (((a.pair b).compose (pickBlock_poly true)).pair
    ((d.pair b).compose (pickBlock_poly false))).compose Easy.append.poly

abbrev QueryDest (p k : ℕ) [Fact p.Prime] := Lbl p k ⊕ Endpt k (Fact.out : p.Prime).pos true
variable {p k m : ℕ} [Fact p.Prime] {rs : List (Key k (Fact.out : p.Prime).pos)}

def queryRows (l : List (Key k (Fact.out : p.Prime).pos)) := sumBank (labelOrder p k) (rightEnds l)

theorem queryPerm (hr : rs.Perm Finset.univ.toList) : (queryRows rs).Perm Finset.univ.toList :=
  perm_sumBank_univ (LabelOrderEqSlim39.labelOrder_perm_univ p k) (rightPerm hr)

def querySource (d : QueryDest p k) (j : Fin m) : UndoDest p k m :=
  d.elim (fun v => .inl (.inr (j,v))) (fun e => .inr (j,e))

def pickAt (idx : UndoDest p k m → Tally) (d : QueryDest p k) : Pick :=
  (d.isLeft,d.elim (fun v => idx (.inl (.inl v))) (fun _ => []),List.ofFn (fun j => idx (querySource d j)))

theorem picks_eq (hk : 1 ≤ k) (hr : rs.Perm Finset.univ.toList)
    (he : packetKeys (core p k) = rs.map Incidence.key) (pad : Tally) :
    picks (tally m,pad,core p k) = (queryRows rs).map (pickAt (m := m)
      (fun a => tally ((posEquiv (undoPerm hr)).symm a).val)) := by
  have hl := LabelOrderEqSlim39.labelOrder_perm_univ p k
  have hx := perm_prodBank_univ (queries_perm m) hl
  have hy := perm_prodBank_univ (queries_perm m) (rightPerm hr)
  have r {A : Type} (l : List A) : ruler l = tally l.length := by
    rw [← recover_tally (ruler l),ruler_length]
  simp only [picks,soloList_eq,rightFeed_eq hk he,r,List.length_map,queryRows,sumBank,List.map_append,
    List.map_map,Function.comp_def]
  apply congrArg₂ List.append
  · have h := pickBlock_eq true hl hl m
    conv_lhs at h => rw [hl.length_eq,Finset.length_toList,Finset.card_univ]
    refine h.trans ?_
    apply List.map_congr_left
    intro a _
    refine Prod.ext rfl (Prod.ext ?_ ?_)
    · exact congrArg tally ((leftPos (soloPerm p k m) hy (.inl a)).trans (leftPos hl hx a)).symm
    · exact congrArg List.ofFn (funext fun j => congrArg tally
        (leftPos (soloPerm p k m) hy (.inr (j,a))).symm)
  · exact pickBlock_eq false (soloPerm p k m) (rightPerm hr) m

#print axioms picks_poly
#print axioms picks_eq
end
end AdaptiveTape.StrokeMinor.Control
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
