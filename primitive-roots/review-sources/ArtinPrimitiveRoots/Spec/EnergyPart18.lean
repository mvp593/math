import ArtinPrimitiveRoots.Spec.EnergyPart17

set_option autoImplicit false

open NumberField Matrix MeasureTheory
open Filter
open scoped MatrixGroups ContDiff BoundedContinuousFunction
open scoped Topology

noncomputable section

namespace ArtinPrimitiveRoots.A1.Spec

open Classical

variable {F : Type} [Field F] [NumberField F] [IsTotallyComplex F]
/-- Complex conjugation preserves smoothness on the product-coordinate chart. -/
theorem energyAux_t3_star_smooth (f : X F → ℂ) (hf : IsSmoothX F f) :
    IsSmoothX F (fun z => star (f z)) := by
  change ContDiffOn ℝ ∞ (fun p : Coord F => star (f (ptX F p))) (posSet F)
  change ContDiffOn ℝ ∞ (fun p : Coord F =>
    ((starL' ℝ : ℂ ≃L[ℝ] ℂ) (f (ptX F p)))) (posSet F)
  exact ContDiffOn.continuousLinearMap_comp
    ((starL' ℝ : ℂ ≃L[ℝ] ℂ) : ℂ →L[ℝ] ℂ) hf

theorem energyAux_t3_coord_differentiable (f : X F → ℂ) (hf : IsSmoothX F f)
    {p : Coord F} (hp : p ∈ posSet F) :
    DifferentiableAt ℝ (fun q : Coord F => f (ptX F q)) p := by
  have hposOpen := energyAux_t2_posSet_open (F := F)
  exact hf.differentiableOn (by norm_num) |>.differentiableAt (hposOpen.mem_nhds hp)

theorem energyAux_t3_placeGradient_mul (w : InfinitePlace F) (f g : X F → ℂ)
    (hf : IsSmoothX F f) (hg : IsSmoothX F g) (z : X F) (j : Fin 3) :
    placeGradient F w (fun x => f x * g x) z j =
      f z * placeGradient F w g z j + g z * placeGradient F w f z j := by
  obtain ⟨e, hept, hecoords⟩ := energyAux_t2_chartEquiv (F := F)
  have hp : coordsX F z ∈ posSet F := by
    rw [← hecoords z]
    exact (e.symm z).property
  have hpt : ptX F (coordsX F z) = z := by
    calc
      ptX F (coordsX F z) = ptX F ((e.symm z).1) := by rw [← hecoords z]
      _ = e (e.symm z) := (hept (e.symm z)).symm
      _ = z := e.apply_symm_apply z
  have hfd : DifferentiableAt ℝ (fun p : Coord F => f (ptX F p)) (coordsX F z) :=
    energyAux_t3_coord_differentiable f hf hp
  have hgd : DifferentiableAt ℝ (fun p : Coord F => g (ptX F p)) (coordsX F z) :=
    energyAux_t3_coord_differentiable g hg hp
  have hfun : (fun p : Coord F => (fun x => f x * g x) (ptX F p)) =
      (fun p => f (ptX F p)) * (fun p => g (ptX F p)) := by
    funext p
    rfl
  change ((coordsX F z w).2 : ℂ) *
      fderiv ℝ ((fun x => f x * g x) ∘ ptX F) (coordsX F z)
        (placeDirection F w j) = _
  rw [show ((fun x => f x * g x) ∘ ptX F) =
      (fun p => f (ptX F p)) * (fun p => g (ptX F p)) by exact hfun,
    fderiv_mul hfd hgd]
  simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
    placeGradient]
  rw [hpt]
  simp only [Function.comp_def]
  ring_nf

theorem energyAux_t3_placeGradient_star (w : InfinitePlace F) (f : X F → ℂ)
    (hf : IsSmoothX F f) (z : X F) (j : Fin 3) :
    placeGradient F w (fun x => star (f x)) z j = star (placeGradient F w f z j) := by
  have hp : coordsX F z ∈ posSet F := by
    obtain ⟨e, _, hecoords⟩ := energyAux_t2_chartEquiv (F := F)
    rw [← hecoords z]
    exact (e.symm z).property
  change ((coordsX F z w).2 : ℂ) *
      fderiv ℝ (fun p : Coord F => star (f (ptX F p))) (coordsX F z)
        (placeDirection F w j) = _
  rw [fderiv_star]
  simp [placeGradient, Function.comp_def]

theorem energyAux_t3_partialLap_star (w : InfinitePlace F) (f : X F → ℂ)
    (hf : IsSmoothX F f) (z : X F) :
    partialLap F w (fun x => star (f x)) z = star (partialLap F w f z) := by
  classical
  obtain ⟨e, _, hecoords⟩ := energyAux_t2_chartEquiv (F := F)
  let p := coordsX F z
  let q : Coord F → ℂ := fun x => f (ptX F x)
  have hp : p ∈ posSet F := by
    dsimp [p]
    rw [← hecoords z]
    exact (e.symm z).property
  have hposOpen := energyAux_t2_posSet_open (F := F)
  have hqcd : ContDiffAt ℝ 2 q p := by
    have h := hf.contDiffAt (hposOpen.mem_nhds hp)
    exact h.of_le (by norm_num)
  have hstar2 : iteratedFDeriv ℝ 2 (fun x : Coord F => star (q x)) p =
      ((starL' ℝ : ℂ ≃L[ℝ] ℂ) : ℂ →L[ℝ] ℂ).compContinuousMultilinearMap
        (iteratedFDeriv ℝ 2 q p) := by
    exact (starL' ℝ : ℂ ≃L[ℝ] ℂ).toContinuousLinearMap
      |>.iteratedFDeriv_comp_left hqcd (by norm_num)
  have hstar1Eval (v : Coord F) :
      fderiv ℝ (fun x : Coord F => star (q x)) p v =
        star (fderiv ℝ q p v) := by
    rw [fderiv_star]
    simp [Function.comp_def]
  have hstar2Eval (v u : Coord F) :
      iteratedFDeriv ℝ 2 (fun x : Coord F => star (q x)) p ![v, u] =
        star (iteratedFDeriv ℝ 2 q p ![v, u]) := by
    rw [hstar2]
    simp [ContinuousLinearMap.compContinuousMultilinearMap_coe, Function.comp_apply]
  -- The second derivative is obtained by applying conjugation to the value of the
  -- second iterated derivative; all coordinate directions are real.
  let e1 : Coord F := Pi.single w ((1 : ℂ), (0 : ℝ))
  let e2 : Coord F := Pi.single w (Complex.I, (0 : ℝ))
  let e3 : Coord F := Pi.single w ((0 : ℂ), (1 : ℝ))
  change ((p w).2 : ℂ) * fderiv ℝ (fun x : Coord F => star (q x)) p e3 -
      ((p w).2 : ℂ) ^ 2 *
        (iteratedFDeriv ℝ 2 (fun x : Coord F => star (q x)) p ![e1, e1] +
          iteratedFDeriv ℝ 2 (fun x : Coord F => star (q x)) p ![e2, e2] +
          iteratedFDeriv ℝ 2 (fun x : Coord F => star (q x)) p ![e3, e3]) =
      star (((p w).2 : ℂ) * fderiv ℝ q p e3 -
        ((p w).2 : ℂ) ^ 2 *
          (iteratedFDeriv ℝ 2 q p ![e1, e1] + iteratedFDeriv ℝ 2 q p ![e2, e2] +
            iteratedFDeriv ℝ 2 q p ![e3, e3]))
  rw [hstar1Eval, hstar2Eval, hstar2Eval, hstar2Eval]
  simp only [star_add, star_mul, star_pow, star_sub, Complex.star_def,
    Complex.conj_ofReal]
  ring

theorem energyAux_t3_placeGradient_continuous (w : InfinitePlace F) (f : X F → ℂ)
    (hf : IsSmoothX F f) (j : Fin 3) :
    Continuous (fun z => placeGradient F w f z j) := by
  have heval : Continuous (fun v : GradientField F => v.ofLp (w, j)) :=
    (continuous_apply (w, j)).comp (PiLp.continuous_ofLp 2 (fun _ : InfinitePlace F × Fin 3 => ℂ))
  have h := heval.comp (energyAux_t2_fullGradient_continuous f hf)
  have htarget : Continuous (fun z => (fullGradient F f z).ofLp (w, j)) := by
    change Continuous ((fun v : GradientField F => v.ofLp (w, j)) ∘ fullGradient F f)
    exact h
  have hEq : (fun z => placeGradient F w f z j) =
      (fun z => (fullGradient F f z).ofLp (w, j)) := by
    funext z
    simp [fullGradient, placeGradient, PiLp.coe_symm_continuousLinearEquiv]
  rw [hEq]
  exact htarget


end ArtinPrimitiveRoots.A1.Spec
