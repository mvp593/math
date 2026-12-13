/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativeStrokeFunctionWire
import AdaptiveNativeStrokeCappedPower

namespace AdaptiveTape.StrokeMinor.FunctionOrder
open OAI.Computability.IntegerMultiplication.Code CappedPower34
noncomputable section
variable {X : Type} [Codec X] [Inhabited X]

/-- Common fuel works across the entire family of active or inactive
supports; the individual cardinality is computed from the lists. -/
def assignments (q : List Tally × List X × Tally) :=
  assignAll (q.1,q.2.1,cappedPow (ruler q.2.1,ruler q.1,q.2.2))

theorem assignments_poly : Poly (assignments (X := X)) := by
  have h : Easy (fun q : List Tally × List X × Tally => (ruler q.2.1,ruler q.1,q.2.2)) := by fun_prop
  exact (Easy.fst.poly.pair (Easy.snd.fstCompose.poly.pair (h.poly.compose cappedPow_poly))).compose assignAll_poly

variable {U V : Type} [Fintype U] {l : List U} {M : ℕ}

theorem assignments_eq (hl : l.Perm Finset.univ.toList) (e : V ≃ Fin M)
    (tag : U → Tally) (enc : V → X) {fuel : ℕ} (h : M^l.length ≤ fuel) :
    assignments (l.map tag,List.ofFn (fun i => enc (e.symm i)),tally fuel) =
      (functionsList hl e).map (fun f => l.map fun u => (tag u,enc (f u))) := by
  have ruler_eq {A : Type} (xs : List A) : ruler xs = tally xs.length := by
    simp [ruler,tally,List.map_const']
  simp only [assignments,ruler_eq,List.length_map,List.length_ofFn,cappedPow_tally,min_eq_left h]
  exact assignAll_eq hl e tag enc

/-- Turn any effective permutation into the ordinal representation
required by `assignments`, preserving its literal order. -/
theorem table_eq (hl : l.Perm Finset.univ.toList) (enc : U → X) :
    l.map enc = List.ofFn (fun i => enc ((posEquiv hl).symm.symm i)) := by
  apply List.ext_getElem
  · simp
  intro i hi hi'
  rw [List.getElem_map,List.getElem_ofFn]
  rfl

#print axioms assignments_poly
#print axioms assignments_eq
#print axioms table_eq
end
end AdaptiveTape.StrokeMinor.FunctionOrder
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
