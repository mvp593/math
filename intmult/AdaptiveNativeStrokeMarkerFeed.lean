/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativeStrokeMarkerMatrix
import AdaptiveNativeStrokeQueryBlocks
import AdaptiveNativeStrokeGeometry
import AdaptiveNativeStrokeLabelOrder

namespace AdaptiveTape.StrokeMinor.Control
open OAI.Computability.IntegerMultiplication.Code OAI.Computability.NearSquareRoot Interchange
open LabelOrder PrepareOrder35 AstraPivot FindKey39
noncomputable section
set_option maxHeartbeats 620000
set_option synthInstance.maxSize 512

def flagLabel (i : Tally) : Marker := (false,i,default)
def flagKey (q : Tally × Incidence.Key) : Marker := (true,q)
def markKeys (q : List Incidence.Key × Tally) := polyPush flagKey (q.2,q.1)

def markBank (q : Tally × Tally × List Incidence.Key) :=
  (Iter.lineup q.1).map flagLabel ++ queryBlocks markKeys (q.2.2,q.2.1)

theorem markBank_poly : Poly markBank := by
  have a : Poly flagLabel := by unfold flagLabel; fun_prop
  have b : Poly flagKey := by unfold flagKey; fun_prop
  have c : Poly (fun q : List Incidence.Key × Tally => (q.2,q.1)) := by fun_prop
  have d : Poly (fun q : Tally × Tally × List Incidence.Key => (q.2.2,q.2.1)) := by fun_prop
  have e := queryBlocks_poly (op := markKeys) (c.compose (Poly.push default default b))
  exact (((Easy.fst.poly.compose Iter.poly_line).compose (Poly.maps _ a)).pair (d.compose e)).compose Easy.append.poly

variable {p k m : ℕ} {A : Type}

def marker (f : A → Incidence.Key) : Lbl p k ⊕ (Fin m × A) → Marker :=
  Sum.elim (fun v => flagLabel (tally (labelIndex p k v).val))
    (fun z => flagKey (tally z.1.val,f z.2))

theorem marker_inj {f : A → Incidence.Key} (hf : Function.Injective f) :
    Function.Injective (marker (p := p) (k := k) (m := m) f) := by
  rintro (v | ⟨j,b⟩) (w | ⟨i,c⟩) h
  · exact congrArg Sum.inl ((labelIndex p k).injective (Fin.ext (tally_inj (congrArg (·.2.1) h))))
  · exact False.elim (Bool.false_ne_true (congrArg Prod.fst h))
  · exact False.elim (Bool.false_ne_true (congrArg Prod.fst h.symm))
  · exact congrArg Sum.inr (Prod.ext (Fin.ext (tally_inj (congrArg (·.2.1) h)))
      (hf (congrArg (·.2.2) h)))

theorem markBank_eq (xs : List A) (f : A → Incidence.Key) :
    markBank (tally (Fintype.card (Lbl p k)),tally m,xs.map f) =
      (sumBank (labelOrder p k) (prodBank (queries m) xs)).map (marker f) := by
  simp only [markBank,sumBank,List.map_append,List.map_map]
  apply congrArg₂ List.append
  · simp [Iter.lineup,labelOrder,List.map_ofFn,Function.comp_def,marker]
  · apply queryBlocks_eq
    intro j
    simp only [markKeys,polyPush,List.map_map]
    rfl

#print axioms markBank_poly
#print axioms marker_inj
#print axioms markBank_eq
end
end AdaptiveTape.StrokeMinor.Control
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
