import ArtinPrimitiveRoots.Spec.Proofs.SPEC_RELLICH.H1BoundPart4

set_option autoImplicit false
set_option maxHeartbeats 5000000
open NumberField Matrix MeasureTheory Module Filter Topology
open scoped MatrixGroups ContDiff Classical ENNReal ArtinPrimitiveRoots.A1.Spec.RellichChart
noncomputable section
namespace ArtinPrimitiveRoots.A1.Spec
variable {F : Type} [Field F] [NumberField F] [IsTotallyComplex F]

theorem rellichH1Aux_rellich_fullGradient_continuous
    (hcoordsXCont : Continuous (coordsX F))
    (hcoordPos : ∀ z : X F, coordsX F z ∈ posSet F)
    (hPosOpen : IsOpen (posSet F)) (f : X F → ℂ) (hf : IsSmoothX F f) :
    Continuous (fullGradient F f) := by
  have hdf : ContinuousOn (fderiv ℝ (fun q => f (ptX F q))) (posSet F) :=
    hf.continuousOn_fderiv_of_isOpen hPosOpen (by simp)
  have hdfGlob : Continuous (fun z : X F =>
      fderiv ℝ (fun q => f (ptX F q)) (coordsX F z)) := by
    apply continuousOn_univ.mp
    exact hdf.comp hcoordsXCont.continuousOn (fun z _ => hcoordPos z)
  have hpi : Continuous (fun z : X F => fun wj : InfinitePlace F × Fin 3 =>
      placeGradient F wj.1 f z wj.2) := by
    apply continuous_pi
    intro wj
    rcases wj with ⟨w, j⟩
    change Continuous (fun z : X F =>
      ((coordsX F z w).2 : ℂ) *
        fderiv ℝ (fun q => f (ptX F q)) (coordsX F z) (placeDirection F w j))
    have hy : Continuous (fun z : X F => ((coordsX F z w).2 : ℂ)) := by
      exact Complex.continuous_ofReal.comp
        (continuous_snd.comp ((continuous_apply w).comp hcoordsXCont))
    have hd : Continuous (fun z : X F =>
        fderiv ℝ (fun q => f (ptX F q)) (coordsX F z) (placeDirection F w j)) := by
      exact (ContinuousLinearMap.evalL ℝ (Coord F) ℂ (placeDirection F w j)).continuous.comp
        hdfGlob
    exact hy.mul hd
  change Continuous (fun z : X F => WithLp.toLp 2
    (fun wj : InfinitePlace F × Fin 3 => placeGradient F wj.1 f z wj.2))
  exact (PiLp.continuous_toLp 2 (fun _ : InfinitePlace F × Fin 3 => ℂ)).comp hpi

theorem rellichH1Aux_rellichPlaceDirection_norm (w : InfinitePlace F) (j : Fin 3) :
    ‖placeDirection F w j‖ = 1 := by
  fin_cases j
  · change ‖(Pi.single w ((1 : ℂ), (0 : ℝ)) : Coord F)‖ = 1
    rw [Pi.norm_single]
    simp [Prod.norm_def]
  · change ‖(Pi.single w (Complex.I, (0 : ℝ)) : Coord F)‖ = 1
    rw [Pi.norm_single]
    simp [Prod.norm_def]
  · change ‖(Pi.single w ((0 : ℂ), (1 : ℝ)) : Coord F)‖ = 1
    rw [Pi.norm_single]
    simp [Prod.norm_def]


end ArtinPrimitiveRoots.A1.Spec
