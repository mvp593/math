import ArtinPrimitiveRoots.Spec.EnergyPart23

set_option autoImplicit false

open NumberField Matrix MeasureTheory
open Filter
open scoped MatrixGroups ContDiff BoundedContinuousFunction
open scoped Topology

noncomputable section

namespace ArtinPrimitiveRoots.A1.Spec

open Classical

variable {F : Type} [Field F] [NumberField F] [IsTotallyComplex F]
theorem energyAux_t3_mul_smooth (f g : X F → ℂ)
    (hf : IsSmoothX F f) (hg : IsSmoothX F g) :
    IsSmoothX F (fun z => f z * g z) := by
  unfold IsSmoothX at *
  simpa only [Function.comp_def] using hf.mul hg

theorem energyAux_t3_placeGradBilinear_mul_right (w : InfinitePlace F)
    (a b c : X F → ℂ) (ha : IsSmoothX F a) (hb : IsSmoothX F b)
    (hc : IsSmoothX F c) (z : X F) :
    placeGradBilinear F w a (fun x => b x * c x) z =
      b z * placeGradBilinear F w a c z + c z * placeGradBilinear F w a b z := by
  unfold placeGradBilinear
  rw [show (fun j : Fin 3 => placeGradient F w a z j *
      placeGradient F w (fun x => b x * c x) z j) =
      (fun j => placeGradient F w a z j *
        (b z * placeGradient F w c z j + c z * placeGradient F w b z j)) by
    funext j
    rw [energyAux_t3_placeGradient_mul w b c hb hc z j]]
  calc
    _ = ∑ j : Fin 3,
        (b z * (placeGradient F w a z j * placeGradient F w c z j) +
          c z * (placeGradient F w a z j * placeGradient F w b z j)) := by
      apply Finset.sum_congr rfl
      intro j hj
      ring
    _ = _ := by rw [Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum]

theorem energyAux_t3_placeGradBilinear_star_left (w : InfinitePlace F)
    (f g : X F → ℂ) (hf : IsSmoothX F f) (hg : IsSmoothX F g) (z : X F) :
    placeGradBilinear F w (fun x => star (f x)) g z = placeGradInner F w f g z := by
  unfold placeGradBilinear placeGradInner
  apply Finset.sum_congr rfl
  intro j hj
  rw [energyAux_t3_placeGradient_star w f hf z j]

theorem energyAux_t3_placeGradBilinear_star_right (w : InfinitePlace F)
    (f g : X F → ℂ) (hf : IsSmoothX F f) (hg : IsSmoothX F g) (z : X F) :
    placeGradBilinear F w g (fun x => star (f x)) z = placeGradInner F w f g z := by
  unfold placeGradBilinear placeGradInner
  apply Finset.sum_congr rfl
  intro j hj
  rw [energyAux_t3_placeGradient_star w f hf z j]
  ring


end ArtinPrimitiveRoots.A1.Spec
