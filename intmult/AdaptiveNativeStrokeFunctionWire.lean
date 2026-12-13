/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativeStrokeFunctionOrder
import AdaptiveNativeStrokeAssignWire
import AdaptiveNativeStrokeLabelPack

namespace AdaptiveTape.StrokeMinor.FunctionOrder
open OAI.Computability.IntegerMultiplication.Code AstraPivot AssignWire34 LabelPack30
noncomputable section
set_option maxHeartbeats 540000
variable {U V X : Type} [Fintype U] {l : List U} {M : ℕ}

/-- All assignments in the exact order used on the tape. -/
def layout (hl : l.Perm Finset.univ.toList) (e : V ≃ Fin M) : (U → V) ≃ Fin (M ^ l.length) :=
  (Equiv.arrowCongr (posEquiv hl).symm e).trans (Digits.packEquiv M l.length)

theorem functions_perm [Fintype (U → V)] (hl : l.Perm Finset.univ.toList) (e : V ≃ Fin M) :
    (functionsList hl e).Perm Finset.univ.toList := by
  have nd : (functionsList hl e).Nodup := List.nodup_ofFn.mpr (layout hl e).symm.injective
  refine (List.perm_ext_iff_of_nodup nd (Finset.nodup_toList _)).mpr fun f => ?_
  simp only [Finset.mem_toList,Finset.mem_univ,iff_true]
  exact List.mem_ofFn.mpr ⟨layout hl e f,(layout hl e).symm_apply_apply f⟩

variable [Codec X] [Inhabited X]

def assignAll (q : List Tally × List X × Tally) :=
  assign (q.1,q.2.1,wordsT (ruler q.2.1,ruler q.1,q.2.2))

theorem assignAll_poly : Poly (assignAll (X := X)) := by
  have h : Easy (fun q : List Tally × List X × Tally => (ruler q.2.1,ruler q.1,q.2.2)) := by fun_prop
  exact (Easy.fst.poly.pair (Easy.snd.fstCompose.poly.pair (h.poly.compose wordsT_poly))).compose assign_poly

private theorem count (xs : List X) : ruler xs = tally xs.length := by
  simp [ruler,tally,List.map_const']

theorem assignAll_eq (hl : l.Perm Finset.univ.toList) (e : V ≃ Fin M) (tag : U → Tally) (enc : V → X) :
    assignAll (l.map tag,List.ofFn (fun i => enc (e.symm i)),tally (M^l.length)) =
      (functionsList hl e).map (fun f => l.map fun u => (tag u,enc (f u))) := by
  simp only [assignAll,count,List.length_map,List.length_ofFn,wordsT_tally]
  rw [assign_ofFn_exact (Digits.packEquiv M l.length).symm (fun i => enc (e.symm i))
    (l.map tag) (List.length_map _), functions_map_eq]
  apply congrArg List.ofFn
  funext i
  apply List.ext_getElem
  · simp
  intro j hj hj'
  simp only [List.getElem_zip,List.getElem_map,List.getElem_ofFn,List.get_eq_getElem]

#print axioms functions_perm
#print axioms assignAll_poly
#print axioms assignAll_eq
end
end AdaptiveTape.StrokeMinor.FunctionOrder
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
