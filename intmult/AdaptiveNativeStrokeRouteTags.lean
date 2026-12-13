/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativeStrokeRankLink
import AdaptiveNativeStrokeVisitKeys

namespace AdaptiveTape.StrokeMinor.RouteTags
open OAI.Computability.IntegerMultiplication.Code
open VisitKeysSlim35 PrepareOrder35 RankLinkSlim37 FunctionOrder
noncomputable section
variable {A X : Type} [Fintype A] [DecidableEq A] [Codec X]

/-- The semantic objects never need a codec. The polynomial tagging pass
works on their byte records and returns the actual source address of each. -/
theorem tagged_rank {l : List A} (hl : l.Perm Finset.univ.toList) (enc : A → X) :
    tagged (l.map enc) = l.map (fun a => (tally (rank l a),enc a)) := by
  apply List.ext_getElem
  · rw [tagged_length,List.length_map,List.length_map]
  intro i hi hj
  have h : i < l.length := by simpa using hj
  have he : rank l l[i] = i := rank_get (FunctionOrder.nodup hl) ⟨i,h⟩
  rw [tagged_getElem,List.getElem_map,List.getElem_map]
  simp only [he]

theorem tagged_pos {l : List A} (hl : l.Perm Finset.univ.toList) (enc : A → X) :
    tagged (l.map enc) = l.map (fun a => (tally ((posEquiv hl).symm a).val,enc a)) := by
  rw [tagged_rank hl]
  simp only [rank_eq_posEquiv_symm_val hl]

#print axioms tagged_rank
#print axioms tagged_pos
end
end AdaptiveTape.StrokeMinor.RouteTags
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
