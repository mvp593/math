import TrustedStatement
import FinalGrid
import AnchorPositions

namespace GridRefinement
open Polynomial OAI.PlanarUnitDistances.BivariateMaps

universe u

variable {k F : Type u} [Field k] [CharZero k] [Field F] [CharZero F]
  [Algebra k F] [IsAlgClosed F]

theorem grid_obstruction_eight_four : GridObstruction (k := k) (F := F) 8 4 := by
  intro B I hI P hpos labels htrans hdist hrect
  let G : LabelGrid k F 8 4 := ⟨P.z, P.w, P.a, P.b, labels, htrans, hrect, hdist⟩
  cases hpos with
  | planePlane joint =>
      let x := PlaneParameters G.z G.w
      let y := PlaneParameters G.a G.b
      let C := (PositionField B y).toSubfield
      have hj : AlgebraicIndependent C x := independent_over_positions x y joint
      have hy : AlgebraicIndependent B y := joint.comp Sum.inr Sum.inr_injective
      have hinj (q : Fin 2) : Function.Injective (fun j => y (j,q)) :=
        hy.injective.comp (fun _ _ h => congrArg Prod.fst h)
      exact eight_four_plane G C I hI (position_imaginary_mem y I hI)
        (fun j => ⟨position_parameter_mem y (j,0), position_parameter_mem y (j,1)⟩)
        (hinj 0) (hinj 1) hj
  | planeCurve g hg right joint distinct =>
      exact plane_curve_witness G B I hI g hg right joint distinct (Or.inl rfl)
  | curvePlane f hf degree left joint =>
      exact eight_four_curve_plane G B I hI f hf degree left joint
  | curveCurve f g hf hg fd gd fs gs left right joint distinct nonunit =>
      exact curve_curve_witness G B I hI f g hf hg fd gd fs gs left right joint distinct
        (Or.inl rfl) nonunit

theorem bound_thirty_two : Bound.{u} 32 := by
  refine ⟨8, 4, inferInstance, inferInstance, by unfold RankTwoSelection; decide, by decide, ?_⟩
  intros
  exact grid_obstruction_eight_four

end GridRefinement

/-- Proposed verifier entry point for the rank-two final-grid step. -/
theorem Race.bound : GridRefinement.Bound 32 := GridRefinement.bound_thirty_two
