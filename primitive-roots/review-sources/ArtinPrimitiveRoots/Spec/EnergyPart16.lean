import ArtinPrimitiveRoots.Spec.EnergyPart15

set_option autoImplicit false

open NumberField Matrix MeasureTheory
open Filter
open scoped MatrixGroups ContDiff BoundedContinuousFunction
open scoped Topology

noncomputable section

namespace ArtinPrimitiveRoots.A1.Spec

open Classical

variable {F : Type} [Field F] [NumberField F] [IsTotallyComplex F]
theorem energyAux_t2_fullGradient_smul (c : ℂ) (f : X F → ℂ)
    (hf : IsSmoothX F f) (z : X F) :
    fullGradient F (c • f) z = c • fullGradient F f z := by
  classical
  obtain ⟨e, _, hecoords⟩ := energyAux_t2_chartEquiv (F := F)
  have hp : coordsX F z ∈ posSet F := by
    rw [← hecoords z]
    exact (e.symm z).property
  have hposOpen := energyAux_t2_posSet_open (F := F)
  have hfdiff : DifferentiableAt ℝ (fun p : Coord F => f (ptX F p)) (coordsX F z) :=
    hf.differentiableOn (by norm_num) |>.differentiableAt (hposOpen.mem_nhds hp)
  have hfun : (c • f) ∘ ptX F = fun p : Coord F => c * f (ptX F p) := by
    funext p
    simp [Pi.smul_apply, smul_eq_mul]
  ext wj
  change ((coordsX F z wj.1).2 : ℂ) *
      (fderiv ℝ (fun p : Coord F => c * f (ptX F p)) (coordsX F z))
        (placeDirection F wj.1 wj.2) = _
  rw [fderiv_const_mul hfdiff c]
  simp [fullGradient, placeGradient, PiLp.coe_symm_continuousLinearEquiv,
    Pi.smul_apply, smul_eq_mul, Function.comp_def]
  ring


end ArtinPrimitiveRoots.A1.Spec
