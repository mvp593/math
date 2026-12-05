import Submission.PrivateGeometry
import Submission.AnchorPositions

namespace GridRefinement
open UnitDistanceGrid
open OAI.PlanarUnitDistances OAI.PlanarUnitDistances.Radicals

universe u
variable {k F : Type u} [Field k] [CharZero k] [Field F] [CharZero F]
  [Algebra k F] [IsAlgClosed F]

/-- On a common line, only the projection along the separation enters the
system. The three-dimensional generator tuple leaves one of the four left
parameters transcendental. -/
theorem four_three_common_line (G : LabelGrid k F 4 3) (B : Subfield F)
    (I : F) (hI : I^2 = -1) (e c : B) (he : e ≠ 0)
    (hb : ∀ j, G.b j = (e : F)*G.a j+c)
    (hw : ∀ i, G.w i = (e : F)*G.z i+c)
    (hjoint : AlgebraicIndependent B
      (Sum.elim (fun ij : Fin 4 × Fin 1 => G.z ij.1) G.a)) : False := by
  let C := (PositionField B G.a).toSubfield
  have hC : B ≤ C := fun _ hx => position_base_mem G.a hx
  have hIC : I ∈ C := position_imaginary_mem G.a I hI
  have hr : ∀ j, G.a j ∈ C ∧ G.b j ∈ C := by
    intro j
    have ha := position_parameter_mem (B := B) G.a j
    refine ⟨ha, ?_⟩
    rw [hb]
    exact C.add_mem (C.mul_mem (hC e.property) ha) (hC c.property)
  have ha : AlgebraicIndependent B G.a := hjoint.comp Sum.inr Sum.inr_injective
  have hsep : G.a 1 ≠ G.a 0 := ha.injective.ne (by decide)
  have heF : (e : F) ≠ 0 := fun h => he (Subtype.ext h)
  obtain ⟨V,g,i,hp,hr',hR,hg,hi⟩ := prepare_line G C I hI hr hIC (e : F) (c : F)
    heF hb 0 1 hsep (fun ij : Fin 4 × Fin 1 => G.z ij.1)
    (independent_over_positions _ _ hjoint) (show 3 < 4 by decide)
    (fun V v hv s hs hT h0 h1 => line_anchor_generators_three V v hv s hs hT h0 h1)
  let K := Coeff C g
  have hCK : C ≤ K.toSubfield := fun _ hx => generator_field_le C g (base_mem g hx)
  have hBK : B ≤ K.toSubfield := hC.trans hCK
  let : Algebra B K := (Subfield.inclusion hBK).toAlgebra
  let : IsScalarTower B K F := IsScalarTower.of_algebraMap_eq fun _ => rfl
  let : IsAlgClosed K := IsAlgClosure.isAlgClosed (Generated C g)
  obtain ⟨r⟩ := exists_row_anchors G V i K.toSubfield I hI (hCK hIC)
    (fun j => ⟨hCK (hr j).1,hCK (hr j).2⟩) hp hr' hR hg
  have ha' : AlgebraicIndependent B r.a :=
    AlgebraicIndependent.of_comp (IsScalarTower.toAlgHom B K F) (by
      change AlgebraicIndependent B (fun j => (r.a j : F))
      simpa only [r.ha] using ha)
  have hb' (j) : r.b j = algebraMap B K e*r.a j+algebraMap B K c := by
    apply (algebraMap K F).injective
    change (r.b j : F) =
      ((algebraMap B K e*r.a j+algebraMap B K c : K) : F)
    have hK (q : K) : (algebraMap K F) q = (q : F) := rfl
    have hcomp (q : B) : (algebraMap K F) (algebraMap B K q) = (q : F) := by
      rw [← IsScalarTower.algebraMap_apply B K F q]
      rfl
    have hsum :
        ((algebraMap B K e*r.a j+algebraMap B K c : K) : F) =
          (e : F)*(r.a j : F)+(c : F) := by
      change (algebraMap K F)
        (algebraMap B K e*r.a j+algebraMap B K c) = _
      rw [map_add,map_mul,hcomp,hK]
      rfl
    rw [hsum,r.hb j,r.ha j]
    exact hb j
  apply line_normalized_obstruction I hI e c he (G.z i) (G.w i) (hi.transcendental 0)
    (hw i) r.a r.b r.da r.db r.t ha' hb' (G.l i) r.H r.A (G.label_ne_zero i) ?_ r.eqn (r.nz 2)
  intro j
  change (G.z i - (r.a j : F)) * (G.w i - (r.b j : F)) =
    2 - G.l i j - (G.l i j)⁻¹
  simpa only [← r.ha,← r.hb] using G.dist i j

end GridRefinement
