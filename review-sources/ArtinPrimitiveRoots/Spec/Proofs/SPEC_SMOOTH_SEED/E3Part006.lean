import ArtinPrimitiveRoots.Spec.Proofs.SPEC_SMOOTH_SEED.E3Part005

set_option autoImplicit false

open NumberField Matrix MeasureTheory
open scoped MatrixGroups ContDiff BoundedContinuousFunction Topology Pointwise
open Classical

noncomputable section

namespace ArtinPrimitiveRoots.Proofs.spec_seed_p

variable {F : Type} [Field F] [NumberField F] [IsTotallyComplex F]

theorem seedAux_coordY_hessian (v w : InfinitePlace F) (j : Fin 3)
    (p : ArtinPrimitiveRoots.A1.Spec.Coord F) :
    seedAux_coordHessian (F := F) (seedAux_coordY (F := F) v) p
      (ArtinPrimitiveRoots.A1.Spec.placeDirection F w j)
      (ArtinPrimitiveRoots.A1.Spec.placeDirection F w j) = 0 := by
  have hder (x : ArtinPrimitiveRoots.A1.Spec.Coord F) :
      fderiv ℝ (seedAux_coordY (F := F) v) x = seedAux_coordYCLM (F := F) v := by
    exact (seedAux_coordYCLM (F := F) v).hasFDerivAt.fderiv
  unfold seedAux_coordHessian
  change (fderiv ℝ (fun x => fderiv ℝ (seedAux_coordY (F := F) v) x) p)
      (ArtinPrimitiveRoots.A1.Spec.placeDirection F w j)
      (ArtinPrimitiveRoots.A1.Spec.placeDirection F w j) = 0
  rw [show (fun x => fderiv ℝ (seedAux_coordY (F := F) v) x) =
      fun _ => seedAux_coordYCLM (F := F) v from funext hder]
  simp

theorem seedAux_coordHeightProduct_fderiv (t : Finset (InfinitePlace F))
    (w : InfinitePlace F) (j : Fin 3) (p : ArtinPrimitiveRoots.A1.Spec.Coord F) :
    fderiv ℝ (seedAux_coordHeightProduct (F := F) t) p
      (ArtinPrimitiveRoots.A1.Spec.placeDirection F w j) =
      if j = 2 ∧ w ∈ t then
        ∏ v ∈ t.erase w, seedAux_coordY (F := F) v p else 0 := by
  classical
  have hformula : fderiv ℝ (seedAux_coordHeightProduct (F := F) t) p =
      ∑ v ∈ t, (∏ q ∈ t.erase v, seedAux_coordY (F := F) q p) •
        fderiv ℝ (seedAux_coordY (F := F) v) p := by
    unfold seedAux_coordHeightProduct
    exact fderiv_finsetProd (fun v hv =>
      (seedAux_coordY_smooth (F := F) v).differentiable (by simp) p)
  rw [hformula]
  simp only [ContinuousLinearMap.sum_apply, ContinuousLinearMap.smul_apply, smul_eq_mul]
  simp_rw [seedAux_coordY_deriv]
  by_cases hj : j = 2 <;> by_cases hw : w ∈ t <;> simp [hj, hw]

theorem seedAux_coordHeightProduct_hessian (t : Finset (InfinitePlace F))
    (w : InfinitePlace F) (j : Fin 3) (p : ArtinPrimitiveRoots.A1.Spec.Coord F) :
    seedAux_coordHessian (F := F) (seedAux_coordHeightProduct (F := F) t) p
      (ArtinPrimitiveRoots.A1.Spec.placeDirection F w j)
      (ArtinPrimitiveRoots.A1.Spec.placeDirection F w j) = 0 := by
  classical
  induction t using Finset.induction_on with
  | empty =>
      change (fderiv ℝ (fun y => fderiv ℝ (fun _ : ArtinPrimitiveRoots.A1.Spec.Coord F =>
        (1 : ℝ)) y) p (ArtinPrimitiveRoots.A1.Spec.placeDirection F w j))
        (ArtinPrimitiveRoots.A1.Spec.placeDirection F w j) = 0
      simp [seedAux_coordHessian]
  | @insert i t hit ih =>
      have hprod : seedAux_coordHeightProduct (F := F) (insert i t) = fun p =>
          seedAux_coordY (F := F) i p * seedAux_coordHeightProduct (F := F) t p := by
        funext p
        simp [seedAux_coordHeightProduct, hit]
      rw [hprod, seedAux_coordHessian_mul (seedAux_coordY_smooth (F := F) i)
        (seedAux_coordHeightProduct_smooth (F := F) t)]
      rw [ih, seedAux_coordY_hessian]
      rw [seedAux_coordHeightProduct_fderiv]
      rw [seedAux_coordY_deriv]
      by_cases hiw : i = w
      · have hws : w ∉ t := by simpa [hiw] using hit
        simp [hiw, hws]
      · simp [hiw]

theorem seedAux_coordHessian_scalar_comp {f : ArtinPrimitiveRoots.A1.Spec.Coord F → ℝ}
    {g g' g'' : ℝ → ℝ} (hf : ContDiff ℝ ∞ f)
    (hg : ∀ t, HasDerivAt g (g' t) t) (hg' : ∀ t, HasDerivAt g' (g'' t) t)
    (p v w : ArtinPrimitiveRoots.A1.Spec.Coord F) :
    seedAux_coordHessian (F := F) (g ∘ f) p v w =
      g'' (f p) * fderiv ℝ f p v * fderiv ℝ f p w +
        g' (f p) * seedAux_coordHessian (F := F) f p v w := by
  have hf' (x : ArtinPrimitiveRoots.A1.Spec.Coord F) :=
    (hf.differentiable (by simp) x).hasFDerivAt
  have hG : (fun y => fderiv ℝ (g ∘ f) y) =
      (fun y => g' (f y) • fderiv ℝ f y) := by
    funext y
    exact ((hg (f y)).comp_hasFDerivAt y (hf' y)).fderiv
  have hfd : Differentiable ℝ (fun y => fderiv ℝ f y) :=
    (hf.fderiv_right (m := (∞ : ℕ∞ω)) (by simp)).differentiable (by simp)
  have hd := ((hg' (f p)).comp_hasFDerivAt p (hf' p)).smul
    (hfd p).hasFDerivAt
  unfold seedAux_coordHessian
  change ((fderiv ℝ (fun y => fderiv ℝ (g ∘ f) y) p) v) w = _
  rw [hG]
  change ((fderiv ℝ ((g' ∘ f) • fun y => fderiv ℝ f y) p) v) w = _
  rw [hd.fderiv]
  simp only [_root_.add_apply, ContinuousLinearMap.smulRight_apply,
    _root_.smul_apply, smul_eq_mul]
  rw [show (g' ∘ f) p = g' (f p) by rfl]
  rw [mul_comm (g' (f p))
    ((fderiv ℝ (fun y => fderiv ℝ f y) p v) w)]
  ac_rfl

theorem seedAux_coordFDeriv_realCompAt {u : ArtinPrimitiveRoots.A1.Spec.Coord F → ℝ}
    {ψ ψ' : ℝ → ℝ} (p v : ArtinPrimitiveRoots.A1.Spec.Coord F)
    (hu : DifferentiableAt ℝ u p) (hψ : ∀ t, HasDerivAt ψ (ψ' t) t) :
    fderiv ℝ (ψ ∘ u) p v = ψ' (u p) * fderiv ℝ u p v := by
  have hcomp := (hψ (u p)).hasFDerivAt.comp p hu.hasFDerivAt
  rw [hcomp.fderiv]
  simp [ContinuousLinearMap.comp_apply]
  ring

theorem seedAux_coordNormHeight_ptX (p : ArtinPrimitiveRoots.A1.Spec.Coord F)
    (hp : p ∈ ArtinPrimitiveRoots.A1.Spec.posSet F) :
    ArtinPrimitiveRoots.A1.Spec.normHeight F (ArtinPrimitiveRoots.A1.Spec.ptX F p) =
      seedAux_coordHeightProduct (F := F) Finset.univ p := by
  unfold ArtinPrimitiveRoots.A1.Spec.normHeight seedAux_coordHeightProduct seedAux_coordY
  simp only [ArtinPrimitiveRoots.A1.Spec.ptX, ArtinPrimitiveRoots.A1.Spec.height]
  congr 1
  funext w
  exact (ArtinPrimitiveRoots.A1.Spec.G1_h3_basics (F := F)).1
    (p w).1 (p w).2 (hp w)

theorem seedAux_coordFDeriv_ofReal {u : ArtinPrimitiveRoots.A1.Spec.Coord F → ℝ}
    (p v : ArtinPrimitiveRoots.A1.Spec.Coord F) (hu : DifferentiableAt ℝ u p) :
    fderiv ℝ (fun q => (u q : ℂ)) p v = (fderiv ℝ u p v : ℂ) := by
  have h := Complex.ofRealCLM.hasFDerivAt.comp p hu.hasFDerivAt
  change (fderiv ℝ (Complex.ofRealCLM ∘ u) p) v = _
  rw [h.fderiv]
  simp [ContinuousLinearMap.comp_apply, Complex.ofRealCLM_apply]

theorem seedAux_coordIteratedFDeriv_ofReal
    {u : ArtinPrimitiveRoots.A1.Spec.Coord F → ℝ}
    (p v w : ArtinPrimitiveRoots.A1.Spec.Coord F) (hu : ContDiff ℝ ∞ u) :
    iteratedFDeriv ℝ 2 (fun q => (u q : ℂ)) p ![v,w] =
      (iteratedFDeriv ℝ 2 u p ![v,w] : ℂ) := by
  have h := (Complex.ofRealCLM).iteratedFDeriv_comp_left
    (f := u) (x := p) hu.contDiffAt (by norm_num : 2 ≤ (∞ : ℕ∞ω))
  have happ := congrArg (fun D => D ![v,w]) h
  simp only [ContinuousLinearMap.compContinuousMultilinearMap_coe, Function.comp_apply] at happ
  have hfun : (fun q => (u q : ℂ)) = Complex.ofRealCLM ∘ u := rfl
  rw [hfun]
  exact happ

theorem seedAux_partialLap_realChart (u : ArtinPrimitiveRoots.A1.Spec.Coord F → ℝ)
    (hu : ContDiff ℝ ∞ u) (p : ArtinPrimitiveRoots.A1.Spec.Coord F)
    (hp : p ∈ ArtinPrimitiveRoots.A1.Spec.posSet F) (w : InfinitePlace F) :
    ArtinPrimitiveRoots.A1.Spec.partialLap F w
      (fun z => (u (ArtinPrimitiveRoots.A1.Spec.coordsX F z) : ℂ))
      (ArtinPrimitiveRoots.A1.Spec.ptX F p) =
      ((p w).2 : ℂ) * (fderiv ℝ u p (ArtinPrimitiveRoots.A1.Spec.placeDirection F w 2) : ℂ) -
        ((p w).2 : ℂ) ^ 2 *
          ((seedAux_coordHessian (F := F) u p
              (ArtinPrimitiveRoots.A1.Spec.placeDirection F w 0)
              (ArtinPrimitiveRoots.A1.Spec.placeDirection F w 0) : ℂ) +
            (seedAux_coordHessian (F := F) u p
              (ArtinPrimitiveRoots.A1.Spec.placeDirection F w 1)
              (ArtinPrimitiveRoots.A1.Spec.placeDirection F w 1) : ℂ) +
            (seedAux_coordHessian (F := F) u p
              (ArtinPrimitiveRoots.A1.Spec.placeDirection F w 2)
              (ArtinPrimitiveRoots.A1.Spec.placeDirection F w 2) : ℂ)) := by
  classical
  have hcoords : ArtinPrimitiveRoots.A1.Spec.coordsX F
      (ArtinPrimitiveRoots.A1.Spec.ptX F p) = p := by
    rcases ArtinPrimitiveRoots.A1.Spec.G1_h3_basics (F := F) with
      ⟨_, _, _, _, _, _, hcoords, _, _, _, _, _⟩
    exact hcoords p hp
  have hEq : (fun q : ArtinPrimitiveRoots.A1.Spec.Coord F =>
      ((u (ArtinPrimitiveRoots.A1.Spec.coordsX F
        (ArtinPrimitiveRoots.A1.Spec.ptX F q)) : ℝ) : ℂ)) =ᶠ[𝓝 p]
      (fun q => (u q : ℂ)) := by
    filter_upwards [(seedAux_posSet_isOpen (F := F)).mem_nhds hp] with q hq
    rw [(show ArtinPrimitiveRoots.A1.Spec.coordsX F
        (ArtinPrimitiveRoots.A1.Spec.ptX F q) = q from by
          rcases ArtinPrimitiveRoots.A1.Spec.G1_h3_basics (F := F) with
            ⟨_, _, _, _, _, _, hcoords, _, _, _, _, _⟩
          exact hcoords q hq)]
  have h1 := Filter.EventuallyEq.fderiv_eq (𝕜 := ℝ) hEq
  have h2 := (Filter.EventuallyEq.iteratedFDeriv (𝕜 := ℝ) hEq 2).self_of_nhds
  dsimp [ArtinPrimitiveRoots.A1.Spec.partialLap]
  simp only [Function.comp_def]
  rw [hcoords]
  simp only [ArtinPrimitiveRoots.A1.Spec.placeDirection]
  rw [h1]
  rw [seedAux_coordFDeriv_ofReal _ _ ((hu.differentiable (by simp) p))]
  rw [h2]
  rw [seedAux_coordIteratedFDeriv_ofReal p (Pi.single w (1,0)) (Pi.single w (1,0)) hu,
    seedAux_coordIteratedFDeriv_ofReal p (Pi.single w (Complex.I,0)) (Pi.single w (Complex.I,0)) hu,
    seedAux_coordIteratedFDeriv_ofReal p (Pi.single w (0,1)) (Pi.single w (0,1)) hu]
  rw [← seedAux_coordHessian_eq_iteratedFDeriv, ← seedAux_coordHessian_eq_iteratedFDeriv,
    ← seedAux_coordHessian_eq_iteratedFDeriv]



end ArtinPrimitiveRoots.Proofs.spec_seed_p
