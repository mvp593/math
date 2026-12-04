import ArtinPrimitiveRoots.Spec.Proofs.SPEC_CUSP.ResidueLinearCombinationPart011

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
theorem specResidueAux_c3_height_pos (z : H3) : 0 < height z := by
  rw [height_eq_hyperbolicHeight]
  exact OAI.CubicEisenstein.hyperbolicHeight_pos z

theorem specResidueAux_c3_horiz_smul_borel {F : Type} [Field F] [NumberField F]
    [IsTotallyComplex F] (g : SL(2,ℂ)) (hg : g 1 0 = 0) (z : H3) :
    horiz (g • z) = (g 0 0) ^ 2 * horiz z + g 0 0 * g 0 1 := by
  have hdet : g 0 0 * g 1 1 = 1 := by
    have h := g.property
    rw [Matrix.det_fin_two, hg] at h
    simpa using h
  have ha : g 0 0 ≠ 0 := by
    intro h
    simp [h] at hdet
  have hd : g 1 1 = (g 0 0)⁻¹ := eq_inv_of_mul_eq_one_right hdet
  have hz11 : herm z 1 1 ≠ 0 := by
    intro h
    have hpos := specResidueAux_c3_height_pos z
    simp [height, h] at hpos
  have hstar : star ((g 0 0)⁻¹) ≠ 0 := star_ne_zero.mpr (inv_ne_zero ha)
  have hherm := (G1_h3_basics (F := F)).2.2.2.1 g z
  have h01 := congrArg (fun H : Matrix (Fin 2) (Fin 2) ℂ => H 0 1) hherm
  have h11 := congrArg (fun H : Matrix (Fin 2) (Fin 2) ℂ => H 1 1) hherm
  simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.star_apply, hg] at h01 h11
  unfold horiz
  rw [h01, h11, hd]
  field_simp [ha, hz11, hstar]
  <;> ring

theorem specResidueAux_c3_height_smul_borel {F : Type} [Field F] [NumberField F]
    [IsTotallyComplex F] (g : SL(2,ℂ)) (hg : g 1 0 = 0) (z : H3) :
    height (g • z) = Complex.normSq (g 0 0) * height z := by
  have hdet : g 0 0 * g 1 1 = 1 := by
    have h := g.property
    rw [Matrix.det_fin_two, hg] at h
    simpa using h
  have hd : g 1 1 = (g 0 0)⁻¹ := eq_inv_of_mul_eq_one_right hdet
  have h := (G1_h3_basics (F := F)).2.2.1 g (horiz z) (height z) (specResidueAux_c3_height_pos z)
  rw [(G1_h3_basics (F := F)).2.2.2.2.2.1 z] at h
  simpa [hg, hd, Complex.normSq_inv, div_eq_mul_inv, mul_comm] using h

theorem specResidueAux_c3_cuspUnitMatrix_action {F : Type} [Field F] [NumberField F]
    [IsTotallyComplex F] (ε : (𝓞 F)ˣ) (μ : F)
    (x : InfinitePlace F → ℂ) (y : InfinitePlace F → ℝ) (hy : ∀ w, 0 < y w) :
    cuspUnitMatrix F ε μ • ptX' F x y =
      ptX' F (fun w => (w.embedding (algebraMap (𝓞 F) F (ε : 𝓞 F))) ^ 2 * x w +
        w.embedding (algebraMap (𝓞 F) F (ε : 𝓞 F)) * w.embedding μ)
        (unitHeightAction F ε y) := by
  funext w
  let g : SL(2,ℂ) := Matrix.SpecialLinearGroup.map w.embedding (cuspUnitMatrix F ε μ)
  change g • pt (x w) (y w) = _
  have hcoeg : (g : Matrix (Fin 2) (Fin 2) ℂ) =
      (cuspUnitMatrix F ε μ : Matrix (Fin 2) (Fin 2) F).map w.embedding :=
    Matrix.SpecialLinearGroup.map_apply_coe w.embedding (cuspUnitMatrix F ε μ)
  have hg : g 1 0 = 0 := by
    change (g : Matrix (Fin 2) (Fin 2) ℂ) 1 0 = 0
    rw [hcoeg]
    simp [Matrix.map_apply, cuspUnitMatrix]
  calc
    _ = pt (horiz (g • pt (x w) (y w))) (height (g • pt (x w) (y w))) :=
      ((G1_h3_basics (F := F)).2.2.2.2.2.1 _).symm
    _ = _ := by
      rw [specResidueAux_c3_horiz_smul_borel (F := F) g hg, specResidueAux_c3_height_smul_borel (F := F) g hg,
        (G1_h3_basics (F := F)).1 _ _ (hy w),
        (G1_h3_basics (F := F)).2.1 _ _ (hy w)]
      simp [hcoeg, Matrix.map_apply, cuspUnitMatrix, unitHeightAction, ptX']

theorem specResidueAux_c3_signedMatrix_action {F : Type} [Field F] [NumberField F]
    [IsTotallyComplex F] (ε : (𝓞 F)ˣ) (μ : F)
    (hε : (algebraMap (𝓞 F) F (ε : 𝓞 F)) ^ 2 = 1)
    (x : InfinitePlace F → ℂ) (y : InfinitePlace F → ℝ) (hy : ∀ w, 0 < y w) :
    signedCuspTranslationMatrix F ε μ hε • ptX' F x y =
      ptX' F (fun w => x w + w.embedding μ) y := by
  have hinv : (algebraMap (𝓞 F) F (ε : 𝓞 F))⁻¹ =
      algebraMap (𝓞 F) F (ε : 𝓞 F) :=
    (eq_inv_of_mul_eq_one_left (by simpa [pow_two] using hε)).symm
  have hmatrix : signedCuspTranslationMatrix F ε μ hε =
      cuspUnitMatrix F ε (algebraMap (𝓞 F) F (ε : 𝓞 F) * μ) := by
    apply Subtype.ext
    ext i j
    fin_cases i <;> fin_cases j <;> simp [signedCuspTranslationMatrix, cuspUnitMatrix, hinv]
  rw [hmatrix, specResidueAux_c3_cuspUnitMatrix_action ε _ x y hy]
  funext w
  have hw : (w.embedding (algebraMap (𝓞 F) F (ε : 𝓞 F))) ^ 2 = 1 := by
    rw [← map_pow, hε, map_one]
  have hn : Complex.normSq (w.embedding (algebraMap (𝓞 F) F (ε : 𝓞 F))) = 1 := by
    have hs := congrArg (fun z : ℂ => ‖z‖) hw
    simpa only [norm_pow, norm_one, Complex.normSq_eq_norm_sq] using hs
  have hx : (w.embedding (algebraMap (𝓞 F) F (ε : 𝓞 F))) ^ 2 * x w +
      w.embedding (algebraMap (𝓞 F) F (ε : 𝓞 F)) *
        w.embedding (algebraMap (𝓞 F) F (ε : 𝓞 F) * μ) = x w + w.embedding μ := by
    rw [map_mul]
    calc
      _ = (w.embedding (algebraMap (𝓞 F) F (ε : 𝓞 F))) ^ 2 * (x w + w.embedding μ) := by ring
      _ = _ := by rw [hw]; simp
  change pt _ _ = pt _ _
  dsimp only
  rw [hx]
  simp [unitHeightAction, hn]

theorem specResidueAux_c3_cusp_conjugate_action {F : Type} [Field F] [NumberField F]
    (Γ : Subgroup SL(2,𝓞 F)) (σ : SL(2,F)) (γ : Γ) (b : SL(2,F))
    (hb : σ⁻¹ * toSLF F (γ : SL(2,𝓞 F)) * σ = b) (z : X F) :
    (γ : SL(2,𝓞 F)) • (σ • z) = σ • (b • z) := by
  have hmul : toSLF F (γ : SL(2,𝓞 F)) * σ = σ * b := by
    have h := congrArg (fun g : SL(2,F) => σ * g) hb
    simpa only [← mul_assoc, mul_inv_cancel, one_mul] using h
  change toSLF F (γ : SL(2,𝓞 F)) • (σ • z) = σ • (b • z)
  rw [← mul_smul, hmul, mul_smul]

theorem specResidueAux_c3_unitHeightAction_product {F : Type} [Field F] [NumberField F]
    [IsTotallyComplex F]
    (ε : (𝓞 F)ˣ) (y : InfinitePlace F → ℝ) :
    (∏ w : InfinitePlace F, unitHeightAction F ε y w) = ∏ w, y w := by
  have hnorm : absUnitNorm F ε = 1 := by
    simpa [absUnitNorm, absFieldNorm_eq_abs_norm] using (NumberField.Units.norm F ε)
  unfold unitHeightAction
  rw [Finset.prod_mul_distrib]
  have hprod : ∏ w : InfinitePlace F,
      Complex.normSq (w.embedding (algebraMap (𝓞 F) F (ε : 𝓞 F))) = 1 := by
    simpa [absUnitNorm, absFieldNorm, Complex.normSq_eq_norm_sq] using hnorm
  rw [hprod, one_mul]

theorem specResidueAux_c3_normHeight_ptX' {F : Type} [Field F] [NumberField F]
    [IsTotallyComplex F] (x : InfinitePlace F → ℂ) (y : InfinitePlace F → ℝ)
    (hy : ∀ w, 0 < y w) : normHeight F (ptX' F x y) = ∏ w, y w := by
  have h := (G2_x_action (F := F)).1 (1 : SL(2,F)) x y hy
  simpa using h

def specResidueAux_c3Hessian {F : Type} [Field F] [NumberField F] [IsTotallyComplex F]
    (f : Coord F → ℝ) (p : Coord F) (v w : Coord F) : ℝ :=
  (fderiv ℝ (fun y => fderiv ℝ f y) p v) w

theorem specResidueAux_c3Hessian_eq_iteratedFDeriv
    {F : Type} [Field F] [NumberField F] [IsTotallyComplex F]
    (f : Coord F → ℝ) (p v w : Coord F) :
    specResidueAux_c3Hessian f p v w = iteratedFDeriv ℝ 2 f p ![v, w] := by
  rw [specResidueAux_c3Hessian, iteratedFDeriv_succ_apply_right, iteratedFDeriv_one_apply]
  rw [show Fin.init ![v, w] 0 = v from rfl]
  rw [show ![v, w] (Fin.last 1) = w from rfl]

theorem specResidueAux_c3Hessian_mul {F : Type} [Field F] [NumberField F]
    [IsTotallyComplex F] {f g : Coord F → ℝ}
    (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    (p v w : Coord F) :
    specResidueAux_c3Hessian (fun x => f x * g x) p v w =
      f p * specResidueAux_c3Hessian g p v w + g p * specResidueAux_c3Hessian f p v w +
        fderiv ℝ f p v * fderiv ℝ g p w + fderiv ℝ g p v * fderiv ℝ f p w := by
  have hf' (x : Coord F) := (hf.differentiable (by simp) x).hasFDerivAt
  have hg' (x : Coord F) := (hg.differentiable (by simp) x).hasFDerivAt
  have hG : (fun y => fderiv ℝ (fun z => f z * g z) y) =
      (fun y => f y • fderiv ℝ g y + g y • fderiv ℝ f y) := by
    funext y
    exact ((hf' y).mul (hg' y)).fderiv
  have hfd : Differentiable ℝ (fun y => fderiv ℝ f y) :=
    (hf.fderiv_right (m := (∞ : ℕ∞ω)) (by simp)).differentiable (by simp)
  have hgd : Differentiable ℝ (fun y => fderiv ℝ g y) :=
    (hg.fderiv_right (m := (∞ : ℕ∞ω)) (by simp)).differentiable (by simp)
  have hd := ((hf' p).smul (hgd p).hasFDerivAt).add
    ((hg' p).smul (hfd p).hasFDerivAt)
  unfold specResidueAux_c3Hessian
  change ((fderiv ℝ (fun y => fderiv ℝ (fun z => f z * g z) y) p v) w) = _
  rw [hG]
  change ((fderiv ℝ ((f • fun y => fderiv ℝ g y) +
    g • fun y => fderiv ℝ f y) p v) w) = _
  rw [hd.fderiv]
  simp only [_root_.add_apply, _root_.smul_apply, ContinuousLinearMap.smulRight_apply,
    smul_eq_mul]
  ring

theorem specResidueAux_c3Hessian_scalar_comp {F : Type} [Field F] [NumberField F]
    [IsTotallyComplex F] {f : Coord F → ℝ} {g g' g'' : ℝ → ℝ}
    (hf : ContDiff ℝ ∞ f) (hg : ∀ t, HasDerivAt g (g' t) t)
    (hg' : ∀ t, HasDerivAt g' (g'' t) t) (p v w : Coord F) :
    specResidueAux_c3Hessian (g ∘ f) p v w =
      g'' (f p) * fderiv ℝ f p v * fderiv ℝ f p w +
        g' (f p) * specResidueAux_c3Hessian f p v w := by
  have hf' (x : Coord F) := (hf.differentiable (by simp) x).hasFDerivAt
  have hG : (fun y => fderiv ℝ (g ∘ f) y) =
      (fun y => g' (f y) • fderiv ℝ f y) := by
    funext y
    exact ((hg (f y)).comp_hasFDerivAt y (hf' y)).fderiv
  have hfd : Differentiable ℝ (fun y => fderiv ℝ f y) :=
    (hf.fderiv_right (m := (∞ : ℕ∞ω)) (by simp)).differentiable (by simp)
  have hd := ((hg' (f p)).comp_hasFDerivAt p (hf' p)).smul
    (hfd p).hasFDerivAt
  unfold specResidueAux_c3Hessian
  change ((fderiv ℝ (fun y => fderiv ℝ (g ∘ f) y) p v) w) = _
  rw [hG]
  change ((fderiv ℝ ((g' ∘ f) • fun y => fderiv ℝ f y) p v) w) = _
  rw [hd.fderiv]
  simp only [_root_.add_apply, ContinuousLinearMap.smulRight_apply,
    _root_.smul_apply, smul_eq_mul, Function.comp_apply]
  ring



end ArtinPrimitiveRoots.Proofs.spec_domcusp_sol

end
