import ArtinPrimitiveRoots.Spec.Proofs.SPEC_CUSP.ResidueLinearCombinationPart012

/-! Common spectral data for the C3 residue argument. -/

set_option autoImplicit false
set_option maxHeartbeats 1000000

open NumberField Matrix MeasureTheory
open ArtinPrimitiveRoots.A1.Spec
open Classical
open scoped MatrixGroups ContDiff BoundedContinuousFunction Topology Pointwise

noncomputable section

namespace ArtinPrimitiveRoots.Proofs.spec_domcusp_sol

attribute [local instance] c3LogSpaceAddGroup
def specResidueAux_c3CoordY {F : Type} [Field F] [NumberField F]
    (v : InfinitePlace F) (p : Coord F) : ℝ := (p v).2

def specResidueAux_c3CoordYCLM {F : Type} [Field F] [NumberField F]
    (v : InfinitePlace F) : Coord F →L[ℝ] ℝ :=
  (ContinuousLinearMap.snd ℝ ℂ ℝ).comp
    (ContinuousLinearMap.proj (R := ℝ) (ι := InfinitePlace F) v)

theorem specResidueAux_c3CoordY_smooth {F : Type} [Field F] [NumberField F]
    (v : InfinitePlace F) : ContDiff ℝ ∞ (specResidueAux_c3CoordY (F := F) v) := by
  fun_prop [specResidueAux_c3CoordY]

theorem specResidueAux_c3CoordY_deriv {F : Type} [Field F] [NumberField F]
    [IsTotallyComplex F] (v : InfinitePlace F) (p : Coord F)
    (w : InfinitePlace F) (j : Fin 3) :
    fderiv ℝ (specResidueAux_c3CoordY (F := F) v) p (placeDirection F w j) =
      if v = w ∧ j = 2 then 1 else 0 := by
  have hlin : specResidueAux_c3CoordY (F := F) v = specResidueAux_c3CoordYCLM (F := F) v := by rfl
  rw [hlin, (specResidueAux_c3CoordYCLM (F := F) v).hasFDerivAt.fderiv]
  fin_cases j <;> by_cases hvw : v = w <;>
    simp [specResidueAux_c3CoordYCLM, placeDirection, Pi.single, Function.update, hvw, eq_comm]

theorem specResidueAux_c3CoordY_hessian {F : Type} [Field F] [NumberField F]
    [IsTotallyComplex F] (v : InfinitePlace F) (p : Coord F)
    (w : InfinitePlace F) (j : Fin 3) :
    specResidueAux_c3Hessian (specResidueAux_c3CoordY (F := F) v) p (placeDirection F w j)
      (placeDirection F w j) = 0 := by
  have hder (x : Coord F) : fderiv ℝ (specResidueAux_c3CoordY (F := F) v) x =
      specResidueAux_c3CoordYCLM (F := F) v :=
    (specResidueAux_c3CoordYCLM (F := F) v).hasFDerivAt.fderiv
  unfold specResidueAux_c3Hessian
  change (fderiv ℝ (fun x => fderiv ℝ (specResidueAux_c3CoordY (F := F) v) x) p
    (placeDirection F w j)) (placeDirection F w j) = 0
  rw [show (fun x => fderiv ℝ (specResidueAux_c3CoordY (F := F) v) x) =
      fun _ => specResidueAux_c3CoordYCLM (F := F) v from funext hder]
  simp

def specResidueAux_c3CoordHeightProd {F : Type} [Field F] [NumberField F]
    (s : Finset (InfinitePlace F)) (p : Coord F) : ℝ :=
  ∏ v ∈ s, specResidueAux_c3CoordY (F := F) v p

theorem specResidueAux_c3CoordHeightProd_smooth {F : Type} [Field F] [NumberField F]
    (s : Finset (InfinitePlace F)) : ContDiff ℝ ∞ (specResidueAux_c3CoordHeightProd (F := F) s) := by
  unfold specResidueAux_c3CoordHeightProd
  exact contDiff_prod (fun v hv => specResidueAux_c3CoordY_smooth v)

theorem specResidueAux_c3CoordHeightProd_fderiv {F : Type} [Field F] [NumberField F]
    [IsTotallyComplex F] (s : Finset (InfinitePlace F)) (w : InfinitePlace F)
    (j : Fin 3) (p : Coord F) :
    fderiv ℝ (specResidueAux_c3CoordHeightProd (F := F) s) p (placeDirection F w j) =
      if j = 2 ∧ w ∈ s then
        ∏ v ∈ s.erase w, specResidueAux_c3CoordY (F := F) v p else 0 := by
  classical
  have hformula : fderiv ℝ (specResidueAux_c3CoordHeightProd (F := F) s) p =
      ∑ v ∈ s, (∏ q ∈ s.erase v, specResidueAux_c3CoordY (F := F) q p) •
        fderiv ℝ (specResidueAux_c3CoordY (F := F) v) p := by
    unfold specResidueAux_c3CoordHeightProd
    exact fderiv_finsetProd (fun v hv =>
      (specResidueAux_c3CoordY_smooth (F := F) v).differentiable (by simp) p)
  rw [hformula]
  simp only [ContinuousLinearMap.sum_apply, ContinuousLinearMap.smul_apply, smul_eq_mul]
  simp_rw [specResidueAux_c3CoordY_deriv]
  by_cases hj : j = 2 <;> by_cases hw : w ∈ s <;> simp [hj, hw]

theorem specResidueAux_c3CoordHeightProd_hessian {F : Type} [Field F] [NumberField F]
    [IsTotallyComplex F] (s : Finset (InfinitePlace F)) (w : InfinitePlace F)
    (j : Fin 3) (p : Coord F) :
    specResidueAux_c3Hessian (specResidueAux_c3CoordHeightProd (F := F) s) p
      (placeDirection F w j) (placeDirection F w j) = 0 := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      change (fderiv ℝ (fun y => fderiv ℝ (fun _ : Coord F => (1 : ℝ)) y) p
        (placeDirection F w j)) (placeDirection F w j) = 0
      simp [specResidueAux_c3Hessian]
  | @insert i s his ih =>
      have hprod : specResidueAux_c3CoordHeightProd (F := F) (insert i s) = fun p =>
          specResidueAux_c3CoordY (F := F) i p * specResidueAux_c3CoordHeightProd (F := F) s p := by
        funext p
        simp [specResidueAux_c3CoordHeightProd, his]
      rw [hprod, specResidueAux_c3Hessian_mul (specResidueAux_c3CoordY_smooth (F := F) i)
        (specResidueAux_c3CoordHeightProd_smooth (F := F) s)]
      rw [ih, specResidueAux_c3CoordY_hessian]
      rw [specResidueAux_c3CoordHeightProd_fderiv, specResidueAux_c3CoordY_deriv]
      by_cases hiw : i = w
      · have hws : w ∉ s := by simpa [hiw] using his
        simp [hiw, hws]
      · simp [hiw]

theorem specResidueAux_c3FDeriv_ofReal {F : Type} [Field F] [NumberField F]
    {u : Coord F → ℝ} (p v : Coord F) (hu : DifferentiableAt ℝ u p) :
    fderiv ℝ (fun q => (u q : ℂ)) p v = (fderiv ℝ u p v : ℂ) := by
  have h := Complex.ofRealCLM.hasFDerivAt.comp p hu.hasFDerivAt
  change (fderiv ℝ (Complex.ofRealCLM ∘ u) p) v = _
  rw [h.fderiv]
  simp [ContinuousLinearMap.comp_apply, Complex.ofRealCLM_apply]

theorem specResidueAux_c3IteratedFDeriv_ofReal {F : Type} [Field F] [NumberField F]
    {u : Coord F → ℝ} (p v w : Coord F) (hu : ContDiff ℝ ∞ u) :
    iteratedFDeriv ℝ 2 (fun q => (u q : ℂ)) p ![v, w] =
      (iteratedFDeriv ℝ 2 u p ![v, w] : ℂ) := by
  have h := (Complex.ofRealCLM).iteratedFDeriv_comp_left
    (f := u) (x := p) hu.contDiffAt (by norm_num : 2 ≤ (∞ : ℕ∞ω))
  have happ := congrArg (fun D => D ![v, w]) h
  simp only [ContinuousLinearMap.compContinuousMultilinearMap_coe, Function.comp_apply] at happ
  have hfun : (fun q => (u q : ℂ)) = Complex.ofRealCLM ∘ u := rfl
  rw [hfun]
  exact happ

theorem specResidueAux_c3FDeriv_realCompAt {F : Type} [Field F] [NumberField F]
    {u : Coord F → ℝ} {ψ ψ' : ℝ → ℝ}
    (p v : Coord F) (hu : DifferentiableAt ℝ u p)
    (hψ : ∀ t, HasDerivAt ψ (ψ' t) t) :
    fderiv ℝ (ψ ∘ u) p v = ψ' (u p) * fderiv ℝ u p v := by
  have hcomp := (hψ (u p)).hasFDerivAt.comp p hu.hasFDerivAt
  rw [hcomp.fderiv]
  simp [ContinuousLinearMap.comp_apply]
  ring

def specResidueAux_c3CoordHeight {F : Type} [Field F] [NumberField F] [IsTotallyComplex F]
    (p : Coord F) : ℝ := ∏ v : InfinitePlace F, (p v).2

theorem specResidueAux_c3NormHeight_ptX {F : Type} [Field F] [NumberField F]
    [IsTotallyComplex F] (p : Coord F) (hp : p ∈ posSet F) :
    normHeight F (ptX F p) = specResidueAux_c3CoordHeight (F := F) p := by
  unfold normHeight specResidueAux_c3CoordHeight ptX
  simp only [height]
  congr 1
  funext w
  exact (G1_h3_basics (F := F)).1 (p w).1 (p w).2 (hp w)

theorem specResidueAux_c3PartialLap_realChart {F : Type} [Field F] [NumberField F]
    [IsTotallyComplex F] (u : Coord F → ℝ) (hu : ContDiff ℝ ∞ u)
    (p : Coord F) (hp : p ∈ posSet F) (w : InfinitePlace F) :
    partialLap F w (fun z => (u (coordsX F z) : ℂ)) (ptX F p) =
      ((p w).2 : ℂ) * (fderiv ℝ u p (placeDirection F w 2) : ℂ) -
        ((p w).2 : ℂ) ^ 2 *
          ((specResidueAux_c3Hessian u p (placeDirection F w 0) (placeDirection F w 0) : ℂ) +
            (specResidueAux_c3Hessian u p (placeDirection F w 1) (placeDirection F w 1) : ℂ) +
            (specResidueAux_c3Hessian u p (placeDirection F w 2) (placeDirection F w 2) : ℂ)) := by
  have hcoords : coordsX F (ptX F p) = p := by
    rcases G1_h3_basics (F := F) with ⟨_, _, _, _, _, _, hcoords, _, _, _, _, _⟩
    exact hcoords p hp
  have hEq : (fun q : Coord F =>
      ((u (coordsX F (ptX F q)) : ℝ) : ℂ)) =ᶠ[𝓝 p] (fun q => (u q : ℂ)) := by
    filter_upwards [specResidueAux_c3_posSet_open.mem_nhds hp] with q hq
    rw [(G1_h3_basics (F := F)).2.2.2.2.2.2.1 q hq]
  have h1 := Filter.EventuallyEq.fderiv_eq (𝕜 := ℝ) hEq
  have h2 := (Filter.EventuallyEq.iteratedFDeriv (𝕜 := ℝ) hEq 2).self_of_nhds
  dsimp [partialLap]
  simp only [Function.comp_def]
  rw [hcoords]
  simp only [placeDirection]
  rw [h1]
  rw [specResidueAux_c3FDeriv_ofReal _ _ (hu.differentiable (by simp) p)]
  rw [h2]
  rw [specResidueAux_c3IteratedFDeriv_ofReal p (Pi.single w (1, 0)) (Pi.single w (1, 0)) hu,
    specResidueAux_c3IteratedFDeriv_ofReal p (Pi.single w (Complex.I, 0)) (Pi.single w (Complex.I, 0)) hu,
    specResidueAux_c3IteratedFDeriv_ofReal p (Pi.single w (0, 1)) (Pi.single w (0, 1)) hu]
  simp only [specResidueAux_c3Hessian_eq_iteratedFDeriv]

theorem specResidueAux_c3PartialLap_normHeightBase {F : Type} [Field F] [NumberField F]
    [IsTotallyComplex F] (ψ : ℝ → ℝ) (hψ : ContDiff ℝ ∞ ψ)
    (p : Coord F) (hp : p ∈ posSet F) (w : InfinitePlace F) :
    partialLap F w (fun z => (ψ (normHeight F z) : ℂ)) (ptX F p) =
      ((specResidueAux_c3CoordHeight p * deriv ψ (specResidueAux_c3CoordHeight p) -
        specResidueAux_c3CoordHeight p ^ 2 * deriv (deriv ψ) (specResidueAux_c3CoordHeight p) : ℝ) : ℂ) := by
  let H : Coord F → ℝ := specResidueAux_c3CoordHeight (F := F)
  let u : Coord F → ℝ := ψ ∘ H
  have hHs : ContDiff ℝ ∞ H := by
    dsimp [H]
    exact specResidueAux_c3CoordHeightProd_smooth Finset.univ
  have hu : ContDiff ℝ ∞ u := hψ.comp hHs
  have hchart : (fun q : Coord F => ((ψ (normHeight F (ptX F q)) : ℝ) : ℂ)) =ᶠ[𝓝 p]
      (fun q => (u q : ℂ)) := by
    filter_upwards [specResidueAux_c3_posSet_open.mem_nhds hp] with q hq
    rw [specResidueAux_c3NormHeight_ptX q hq]
    rfl
  have h1 := Filter.EventuallyEq.fderiv_eq (𝕜 := ℝ) hchart
  have h2 := (Filter.EventuallyEq.iteratedFDeriv (𝕜 := ℝ) hchart 2).self_of_nhds
  have hψder : ContDiff ℝ ∞ (deriv ψ) := hψ.deriv'
  have hψHas (t : ℝ) : HasDerivAt ψ (deriv ψ t) t :=
    (hψ.differentiable (by simp) t).hasDerivAt
  have hψderHas (t : ℝ) : HasDerivAt (deriv ψ) (deriv (deriv ψ) t) t :=
    (hψder.differentiable (by simp) t).hasDerivAt
  have hHgrad (j : Fin 3) :
      fderiv ℝ H p (placeDirection F w j) =
        if j = 2 then ∏ v ∈ Finset.univ.erase w, specResidueAux_c3CoordY (F := F) v p else 0 := by
    rw [show H = specResidueAux_c3CoordHeightProd (F := F) Finset.univ by
      funext q; simp [H, specResidueAux_c3CoordHeight, specResidueAux_c3CoordHeightProd, specResidueAux_c3CoordY]]
    rw [specResidueAux_c3CoordHeightProd_fderiv]
    by_cases hj : j = 2
    · simp [hj]
    · simp [hj]
  have hHhess (j : Fin 3) :
      specResidueAux_c3Hessian H p (placeDirection F w j) (placeDirection F w j) = 0 := by
    rw [show H = specResidueAux_c3CoordHeightProd (F := F) Finset.univ by
      funext q; simp [H, specResidueAux_c3CoordHeight, specResidueAux_c3CoordHeightProd, specResidueAux_c3CoordY]]
    exact specResidueAux_c3CoordHeightProd_hessian Finset.univ w j p
  have hHderivErase :
      (p w).2 * (∏ v ∈ Finset.univ.erase w, specResidueAux_c3CoordY (F := F) v p) = H p := by
    rw [show H = specResidueAux_c3CoordHeightProd (F := F) Finset.univ by
      funext q; simp [H, specResidueAux_c3CoordHeight, specResidueAux_c3CoordHeightProd, specResidueAux_c3CoordY]]
    change (p w).2 * (∏ v ∈ Finset.univ.erase w, specResidueAux_c3CoordY (F := F) v p) =
      ∏ v ∈ Finset.univ, specResidueAux_c3CoordY (F := F) v p
    exact Finset.mul_prod_erase Finset.univ (fun v => specResidueAux_c3CoordY (F := F) v p)
      (Finset.mem_univ w)
  have hUgrad (j : Fin 3) :
      fderiv ℝ u p (placeDirection F w j) =
        deriv ψ (H p) * fderiv ℝ H p (placeDirection F w j) := by
    exact specResidueAux_c3FDeriv_realCompAt p (placeDirection F w j)
      (hHs.differentiable (by simp) p) hψHas
  have hUhess (j : Fin 3) :
      specResidueAux_c3Hessian u p (placeDirection F w j) (placeDirection F w j) =
        deriv (deriv ψ) (H p) *
          fderiv ℝ H p (placeDirection F w j) *
          fderiv ℝ H p (placeDirection F w j) +
        deriv ψ (H p) * specResidueAux_c3Hessian H p (placeDirection F w j) (placeDirection F w j) := by
    exact specResidueAux_c3Hessian_scalar_comp hHs hψHas hψderHas p _ _
  have hreal : partialLap F w (fun z => (u (coordsX F z) : ℂ)) (ptX F p) =
      ((H p * deriv ψ (H p) - H p ^ 2 * deriv (deriv ψ) (H p) : ℝ) : ℂ) := by
    rw [specResidueAux_c3PartialLap_realChart u hu p hp w]
    rw [hUgrad 2]
    rw [hUhess 0, hUhess 1, hUhess 2]
    simp_rw [hHhess, hHgrad]
    push_cast
    have hprodC :
        (↑(p w).2 : ℂ) *
            (∏ i ∈ Finset.univ.erase w, (specResidueAux_c3CoordY (F := F) i p : ℂ)) =
          (H p : ℂ) := by
      exact_mod_cast hHderivErase
    have hfirst :
        (↑(p w).2 : ℂ) *
            (((deriv (ψ : ℝ → ℝ) (H p) : ℝ) : ℂ) *
              ∏ i ∈ Finset.univ.erase w, (specResidueAux_c3CoordY (F := F) i p : ℂ)) =
          (H p : ℂ) * ((deriv (ψ : ℝ → ℝ) (H p) : ℝ) : ℂ) := by
      calc
        _ = ((deriv (ψ : ℝ → ℝ) (H p) : ℝ) : ℂ) *
            ((↑(p w).2 : ℂ) *
              ∏ i ∈ Finset.univ.erase w, (specResidueAux_c3CoordY (F := F) i p : ℂ)) := by ring
        _ = _ := by rw [hprodC]; ring
    have hsecond :
        (↑(p w).2 : ℂ) ^ 2 *
            (((deriv (deriv (ψ : ℝ → ℝ) : ℝ → ℝ) (H p) : ℝ) : ℂ) *
              (∏ i ∈ Finset.univ.erase w, (specResidueAux_c3CoordY (F := F) i p : ℂ)) ^ 2) =
          (H p : ℂ) ^ 2 * ((deriv (deriv (ψ : ℝ → ℝ) : ℝ → ℝ) (H p) : ℝ) : ℂ) := by
      calc
        _ = ((deriv (deriv (ψ : ℝ → ℝ) : ℝ → ℝ) (H p) : ℝ) : ℂ) *
            ((↑(p w).2 : ℂ) *
              ∏ i ∈ Finset.univ.erase w, (specResidueAux_c3CoordY (F := F) i p : ℂ)) ^ 2 := by ring
        _ = _ := by rw [hprodC]; ring
    ring_nf
    linear_combination hfirst - hsecond
  have hfun : (fun z => (ψ (normHeight F z) : ℂ)) =
      (fun z => (u (coordsX F z) : ℂ)) := by
    funext z
    have hpz : coordsX F z ∈ posSet F := by
      intro w
      change 0 < height (z w)
      rw [height_eq_hyperbolicHeight]
      exact OAI.CubicEisenstein.hyperbolicHeight_pos (z w)
    have hptz : ptX F (coordsX F z) = z := by
      rcases G1_h3_basics (F := F) with
        ⟨_, _, _, _, _, _, _, hpt, _, _, _, _⟩
      exact hpt z
    have hnormz : normHeight F z = specResidueAux_c3CoordHeight (coordsX F z) := by
      calc
        normHeight F z = normHeight F (ptX F (coordsX F z)) :=
          congrArg (normHeight F) hptz.symm
        _ = specResidueAux_c3CoordHeight (coordsX F z) := specResidueAux_c3NormHeight_ptX (coordsX F z) hpz
    exact congrArg (fun t : ℝ => (ψ t : ℂ)) hnormz
  rw [hfun]
  simpa [H, u] using hreal



end ArtinPrimitiveRoots.Proofs.spec_domcusp_sol

end
