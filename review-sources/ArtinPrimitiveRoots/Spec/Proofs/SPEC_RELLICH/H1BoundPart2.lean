import ArtinPrimitiveRoots.Spec.Proofs.SPEC_RELLICH.H1BoundPart1

set_option autoImplicit false
set_option maxHeartbeats 5000000
open NumberField Matrix MeasureTheory Module Filter Topology
open scoped MatrixGroups ContDiff Classical ENNReal ArtinPrimitiveRoots.A1.Spec.RellichChart
noncomputable section
namespace ArtinPrimitiveRoots.A1.Spec
variable {F : Type} [Field F] [NumberField F] [IsTotallyComplex F]

theorem rellichH1Aux_rellichToLp_measurePreserving :
    MeasurePreserving (rellichH1Aux_rellichToLpMeasurableEquiv (F := F)) volume volume := by
  have hvol : (volume : Measure (RellichCoord F)) =
      Measure.map (@WithLp.toLp 2 (InfinitePlace F × Fin 3 → ℝ))
        (volume : Measure (InfinitePlace F × Fin 3 → ℝ)) := by
    rw [← addHaarMeasure_eq_volume_pi, ← Basis.parallelepiped_basisFun,
      ← Basis.addHaar_def, ← PiLp.coe_symm_continuousLinearEquiv 2 ℝ,
      Basis.map_addHaar]
    exact (EuclideanSpace.basisFun _ _).addHaar_eq_volume.symm
  exact ⟨(rellichH1Aux_rellichToLpMeasurableEquiv (F := F)).measurable, hvol.symm⟩

noncomputable def rellichH1Aux_rellichCoordEquiv : Coord F ≃ᵐ RellichCoord F :=
  (rellichH1Aux_rellichCoordToNestedEquiv (F := F)).trans
    ((rellichH1Aux_rellichProductCurry (F := F)).symm.trans
      (rellichH1Aux_rellichToLpMeasurableEquiv (F := F)))

theorem rellichH1Aux_rellichCoord_measurePreserving :
    MeasurePreserving (rellichH1Aux_rellichCoordEquiv (F := F)) volume volume := by
  exact (rellichH1Aux_rellichToLp_measurePreserving (F := F)).comp
    ((rellichH1Aux_rellichPiCurry_symm_measurePreserving (F := F)).comp
    (rellichH1Aux_rellichCoordToNested_measurePreserving (F := F)))

def rellichH1Aux_rellichFromCoord (q : Coord F) : RellichCoord F :=
  WithLp.toLp 2 fun wj : InfinitePlace F × Fin 3 =>
    match wj.2 with
    | 0 => (q wj.1).1.re
    | 1 => (q wj.1).1.im
    | 2 => (q wj.1).2

theorem rellichH1Aux_rellichFromCoord_continuous :
    Continuous (rellichH1Aux_rellichFromCoord (F := F)) := by
  have hpi : Continuous (fun q : Coord F => fun wj : InfinitePlace F × Fin 3 =>
      match wj.2 with
      | 0 => (q wj.1).1.re
      | 1 => (q wj.1).1.im
      | 2 => (q wj.1).2) := by
    apply continuous_pi
    intro wj
    rcases wj with ⟨w, j⟩
    fin_cases j <;> fun_prop
  change Continuous (fun q : Coord F => WithLp.toLp 2 fun wj : InfinitePlace F × Fin 3 =>
    match wj.2 with
    | 0 => (q wj.1).1.re
    | 1 => (q wj.1).1.im
    | 2 => (q wj.1).2)
  exact (PiLp.continuous_toLp 2 (fun _ : InfinitePlace F × Fin 3 => ℝ)).comp hpi

theorem rellichH1Aux_rellichCoordEquiv_apply (q : Coord F) :
    rellichH1Aux_rellichCoordEquiv (F := F) q = rellichH1Aux_rellichFromCoord (F := F) q := by
  ext wj
  rcases wj with ⟨w, j⟩
  fin_cases j
  · simpa [rellichH1Aux_rellichCoordEquiv, rellichH1Aux_rellichCoordToNestedEquiv, rellichH1Aux_rellichProductCurry,
      rellichH1Aux_rellichFromCoord, rellichH1Aux_rellichToLpMeasurableEquiv, WithLp.equiv] using
      rellichH1Aux_rellichFiberEquiv_zero (q w)
  · simpa [rellichH1Aux_rellichCoordEquiv, rellichH1Aux_rellichCoordToNestedEquiv, rellichH1Aux_rellichProductCurry,
      rellichH1Aux_rellichFromCoord, rellichH1Aux_rellichToLpMeasurableEquiv, WithLp.equiv] using
      rellichH1Aux_rellichFiberEquiv_one (q w)
  · simpa [rellichH1Aux_rellichCoordEquiv, rellichH1Aux_rellichCoordToNestedEquiv, rellichH1Aux_rellichProductCurry,
      rellichH1Aux_rellichFromCoord, rellichH1Aux_rellichToLpMeasurableEquiv, WithLp.equiv] using
      rellichH1Aux_rellichFiberEquiv_two (q w)

theorem rellichH1Aux_rellichFromCoord_toCoord (p : RellichCoord F) :
    rellichH1Aux_rellichFromCoord (F := F) (rellichToCoord F p) = p := by
  ext wj
  rcases wj with ⟨w, j⟩
  fin_cases j <;> simp [rellichH1Aux_rellichFromCoord, rellichToCoord]

theorem rellichH1Aux_rellichToCoord_fromCoord (q : Coord F) (hq : q ∈ posSet F) :
    rellichToCoord F (rellichH1Aux_rellichFromCoord (F := F) q) = q := by
  funext w
  apply Prod.ext
  · apply Complex.ext <;> simp [rellichH1Aux_rellichFromCoord, rellichToCoord]
  · simp [rellichH1Aux_rellichFromCoord, rellichToCoord]

theorem rellichH1Aux_rellichFromCoord_mem_posSet (q : Coord F) (hq : q ∈ posSet F) :
    rellichH1Aux_rellichFromCoord (F := F) q ∈ rellichPosSet F := by
  change ∀ w, 0 < (rellichH1Aux_rellichFromCoord (F := F) q) (w, 2)
  intro w
  simpa [rellichH1Aux_rellichFromCoord] using hq w

theorem rellichH1Aux_rellichCoordEquiv_pos_iff (q : Coord F) :
    rellichH1Aux_rellichCoordEquiv (F := F) q ∈ rellichPosSet F ↔ q ∈ posSet F := by
  rw [rellichH1Aux_rellichCoordEquiv_apply]
  constructor
  · intro hp
    change ∀ w, 0 < (q w).2
    intro w
    simpa [rellichH1Aux_rellichFromCoord] using hp w
  · exact rellichH1Aux_rellichFromCoord_mem_posSet (F := F) q


end ArtinPrimitiveRoots.A1.Spec
