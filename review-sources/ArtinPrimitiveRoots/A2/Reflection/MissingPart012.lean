import ArtinPrimitiveRoots.A2.Reflection.MissingPart011

/-! A2 statement interfaces derived from the design lane. -/
set_option autoImplicit false
set_option maxHeartbeats 800000
open NumberField IsDedekindDomain MeasureTheory Filter Topology Asymptotics
open scoped Classical FourierTransform Pointwise
noncomputable section
namespace ArtinPrimitiveRoots.A2
open ArtinPrimitiveRoots A1 A2
variable {F : Type} [Field F] [NumberField F]
variable {CE : ℕ} {condη : Ideal (𝓞 F)}

section Reflection
variable {D : FieldData F} {S : SData F CE condη} {H : HilbertData F}
  {Bd : BData S H} {A : AddCharData F} {ϑ : HeckeChar F}
  {bc : BalancedChoices D S H Bd} {μ : ∀ v : FinPlace F, Theta.LocHaar v}
  {v0 : InfinitePlace F}
variable (R : ReflectionSetup D S H Bd A ϑ bc μ v0)

attribute [local instance] rfResidueMaximal rfResidueField
theorem reflectionAux_rf_t5_signed_point
    (u : UnitSix S) (a y : S.FSˣ) (ha : cls a ∈ Bd.B) :
    bCut (Bd := Bd) y * (Lvalue R u y)⁻¹ * unrotated R u (a * y) =
      Lvalue R u a * reflectionAux_rf_t5_radial R ((a * y : S.FSˣ) : S.FS) := by
  let z : S.FSˣ := a * y
  have hT5support := reflectionAux_rf_class_eq_one_of_T5_support R z
  by_cases hzU : (z : S.FS).1 ∈ R.T.U
  · have hclassz : cls z = 1 := hT5support hzU
    have hclassmul : cls z = cls a * cls y := by simp [z, cls]
    have hclassy : cls y = (cls a)⁻¹ := by
      have hmem : z ∈ (powMonoidHom 6 : S.FSˣ →* S.FSˣ).range := by
        change (QuotientGroup.mk z : S.V) = 1 at hclassz
        rw [QuotientGroup.eq_one_iff] at hclassz
        exact hclassz
      have hquot : (QuotientGroup.mk y : S.V) = QuotientGroup.mk (a⁻¹) := by
        apply QuotientGroup.eq_iff_div_mem.mpr
        change y / a⁻¹ ∈ (powMonoidHom 6 : S.FSˣ →* S.FSˣ).range
        have hcomm : y * a ∈ (powMonoidHom 6 : S.FSˣ →* S.FSˣ).range := by
          simpa [z, mul_comm] using hmem
        simpa [div_eq_mul_inv] using hcomm
      change (QuotientGroup.mk y : S.V) = (QuotientGroup.mk a : S.V)⁻¹
      exact hquot
    have hyB : cls y ∈ Bd.B := by
      rw [hclassy]
      exact Bd.B.inv_mem ha
    have hb : bCut (Bd := Bd) y = 1 := by
      simp [bCut, hyB]
    have hLmul : Lvalue R u z = Lvalue R u a * Lvalue R u y := by
      simp [z, Lvalue, map_mul]
    rw [hb, reflectionAux_rf_t5_unrotated_radial_factor R u z, hLmul]
    dsimp [z]
    have hne : Lvalue R u y ≠ 0 := by
      change (((R.chars.L u).L y : ℂˣ) : ℂ) ≠ 0
      exact Units.ne_zero _
    field_simp [hne] <;> ring
  · have hWzero : unrotated R u z = 0 := by
      have hT5 := R.T.T5 (R.chars.L u) (R.mem_family u) z
      change unrotated R u z = _ at hT5
      rw [hT5, if_neg hzU]
      simp
    have hRadzero : reflectionAux_rf_t5_radial R (z : S.FS) = 0 := by
      simp [reflectionAux_rf_t5_radial, hzU]
    rw [hWzero, hRadzero]
    simp [bCut]

theorem reflectionAux_rf_t5_norm_sheet_bound (u : UnitSix S) (σ C : ℝ)
    (hprofileBound : ∀ x : ℝ, 0 < x →
      ArtinPrimitiveRoots.A1.Theta.absProfile S μ v0 1
        (reflectionAux_rf_t5_ff R) (reflectionAux_rf_t5_fc R) 0 x ≤ C * x ^ (-σ)) :
    ∀ x : ℝ, 0 < x →
      Integrable (onUnits (fun y => (‖unrotated R u y‖ : ℂ))) (R.sheets.sheet x) ∧
      (sheetIntegral R x (fun y => (‖unrotated R u y‖ : ℂ))).re ≤ C * x ^ (-σ) := by
  letI : MeasurableSpace S.FSˣ := Units.instMeasurableSpace
  letI : OpensMeasurableSpace S.FSˣ := reflectionAux_rf_FS_units_opensMeasurable
  have hff : ∀ ℓ v, SheetHypFin v.1 (1 / 3) (reflectionAux_rf_t5_ff R ℓ v) := by
    intro ℓ v
    exact reflectionAux_rf_t5_finite_cutoff_sheetHyp v.1
  have hfc : ∀ ℓ w, SheetHypC (1 / 3) (reflectionAux_rf_t5_fc R ℓ w) := by
    intro ℓ w
    exact reflectionAux_rf_t5_arch_factor_sheetHyp (R.T.cS w) (R.T.cS_pos w)
  intro x hx
  let fE : S.FSˣ → ℂ := fun y => (reflectionAux_rf_t5_envelope R (y : S.FS) : ℂ)
  let fN : S.FSˣ → ℂ := fun y => (‖unrotated R u y‖ : ℂ)
  have hEnvAN := a2_bridge_ANALYSIS (G := R.sheets) (1 / 3) (by norm_num) 1
    (reflectionAux_rf_t5_ff R) (reflectionAux_rf_t5_fc R) hff hfc x hx
  have hEnvUnitInt : Integrable (onUnits fE) (R.sheets.sheet x) := by
    simpa [fE, reflectionAux_rf_t5_envelope, reflectionAux_rf_t5_ff, reflectionAux_rf_t5_fc, bridgeRotatedAbs] using hEnvAN
  have hNMeas : Measurable fN := by
    dsimp [fN]
    exact Complex.continuous_ofReal.measurable.comp
      (continuous_norm.measurable.comp (reflectionAux_rf_t5_unrotated_measurable R u))
  have hExtMeas : Measurable (Function.extend Units.val fN (fun _ => (0 : ℂ))) :=
    reflectionAux_rf_FS_units_val_measurableEmbedding.measurable_extend hNMeas measurable_const
  have hOnUnitsEq : onUnits fN = Function.extend Units.val fN (fun _ => (0 : ℂ)) := by
    funext y
    by_cases hy : IsUnit y
    · have hleft : onUnits fN y = fN hy.unit := by simp [onUnits, hy]
      rw [hleft]
      have hval : (hy.unit : S.FS) = y := hy.unit_spec
      calc
        fN hy.unit = Function.extend Units.val fN (fun _ => (0 : ℂ)) (hy.unit : S.FS) :=
          (Units.val_injective.extend_apply fN (fun _ => (0 : ℂ)) hy.unit).symm
        _ = Function.extend Units.val fN (fun _ => (0 : ℂ)) y := by rw [hval]
    · have hnot : ¬∃ z : S.FSˣ, (z : S.FS) = y := by
        rintro ⟨z, rfl⟩
        exact hy z.isUnit
      simp [onUnits, hy, Function.extend_apply', hnot]
  have hTargetAES : AEStronglyMeasurable (onUnits fN) (R.sheets.sheet x) := by
    rw [hOnUnitsEq]
    exact hExtMeas.aestronglyMeasurable
  have hunit : ∀ᵐ y ∂(R.sheets.sheet x), IsUnit y :=
    (R.sheets.sheet_support x hx).mono fun _ hy => hy.1
  have hEnvEq : onUnits fE =ᵐ[R.sheets.sheet x]
      fun y => (reflectionAux_rf_t5_envelope R y : ℂ) := by
    filter_upwards [hunit] with y hy
    simp [onUnits, fE, hy, hy.unit_spec]
  have hEnvRawInt : Integrable (fun y => (reflectionAux_rf_t5_envelope R y : ℂ))
      (R.sheets.sheet x) := hEnvUnitInt.congr hEnvEq
  have hTargetInt : Integrable (onUnits fN) (R.sheets.sheet x) := by
    apply hEnvUnitInt.norm.mono' hTargetAES
    filter_upwards [hunit] with y hy
    let yu : S.FSˣ := hy.unit
    have hval : (yu : S.FS) = y := hy.unit_spec
    have hp := reflectionAux_rf_t5_pointwise_norm_bound R u yu
    have hN : onUnits fN y = (‖unrotated R u yu‖ : ℂ) := by simp [onUnits, fN, yu, hy]
    have hE : onUnits fE y = (reflectionAux_rf_t5_envelope R (yu : S.FS) : ℂ) := by
      simp [onUnits, fE, yu, hy]
    rw [hN, hE]
    simp only [Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (norm_nonneg (unrotated R u yu)),
      abs_of_nonneg (reflectionAux_rf_t5_envelope_nonneg (R := R) (yu : S.FS))]
    exact hp
  have hTargetReInt : Integrable (fun y => (onUnits fN y).re) (R.sheets.sheet x) :=
    hTargetInt.re
  have hEnvReInt : Integrable (fun y => (onUnits fE y).re) (R.sheets.sheet x) :=
    hEnvUnitInt.re
  have hReDom : ∀ᵐ y ∂(R.sheets.sheet x),
      (onUnits fN y).re ≤ (onUnits fE y).re := by
    filter_upwards [hunit] with y hy
    let yu : S.FSˣ := hy.unit
    have hp := reflectionAux_rf_t5_pointwise_norm_bound R u yu
    have hN : onUnits fN y = (‖unrotated R u yu‖ : ℂ) := by simp [onUnits, fN, yu, hy]
    have hE : onUnits fE y = (reflectionAux_rf_t5_envelope R (yu : S.FS) : ℂ) := by
      simp [onUnits, fE, yu, hy]
    rw [hN, hE]
    simp only [Complex.ofReal_re]
    exact hp
  have hIntegralLe :
      (∫ y, (onUnits fN y).re ∂(R.sheets.sheet x)) ≤
        ∫ y, (onUnits fE y).re ∂(R.sheets.sheet x) :=
    integral_mono_ae hTargetReInt hEnvReInt hReDom
  have hEnvReEq :
      (∫ y, (onUnits fE y).re ∂(R.sheets.sheet x)) =
        (∫ y, (reflectionAux_rf_t5_envelope R y : ℂ) ∂(R.sheets.sheet x)).re := by
    have hAE :
      (fun y => (onUnits fE y).re) =ᵐ[R.sheets.sheet x]
          fun y => (reflectionAux_rf_t5_envelope R y : ℂ).re := by
      filter_upwards [hEnvEq] with y hy
      exact congrArg Complex.re hy
    calc
      _ = ∫ y, (reflectionAux_rf_t5_envelope R y : ℂ).re ∂(R.sheets.sheet x) :=
        integral_congr_ae hAE
      _ = (∫ y, (reflectionAux_rf_t5_envelope R y : ℂ) ∂(R.sheets.sheet x)).re :=
        integral_re hEnvRawInt
  have hArchProd (y : S.FS) :
      ‖reflectionAux_rf_t5_arch_factor (R.T.cS v0) (y.2 v0)‖ *
          ∏ w ∈ Finset.univ.erase v0, ‖reflectionAux_rf_t5_arch_factor (R.T.cS w) (y.2 w)‖ =
        ∏ w : InfinitePlace F, ‖reflectionAux_rf_t5_arch_factor (R.T.cS w) (y.2 w)‖ := by
    rw [mul_comm]
    exact Finset.prod_erase_mul (s := Finset.univ)
      (f := fun w : InfinitePlace F => ‖reflectionAux_rf_t5_arch_factor (R.T.cS w) (y.2 w)‖)
      (a := v0) (Finset.mem_univ v0)
  have hProfileIntegrand :
      (fun y : S.FS =>
        (((‖ArtinPrimitiveRoots.A1.normDeriv 0 (reflectionAux_rf_t5_fc R 0 v0) (y.2 v0)‖ *
          ∏ w ∈ Finset.univ.erase v0, ‖reflectionAux_rf_t5_fc R 0 w (y.2 w)‖) *
          ∏ v : S.Sf, ‖reflectionAux_rf_t5_ff R 0 v (y.1 v)‖ : ℝ) : ℂ)) =
        fun y => (reflectionAux_rf_t5_envelope R y : ℂ) := by
    funext y
    have hderiv : ArtinPrimitiveRoots.A1.normDeriv 0
        (reflectionAux_rf_t5_fc R 0 v0) (y.2 v0) = reflectionAux_rf_t5_fc R 0 v0 (y.2 v0) := by simp [ArtinPrimitiveRoots.A1.normDeriv]
    rw [hderiv]
    dsimp [reflectionAux_rf_t5_envelope, reflectionAux_rf_t5_ff, reflectionAux_rf_t5_fc]
    rw [hArchProd y]
    ring
  have hProfileEq :
      (∫ y, (reflectionAux_rf_t5_envelope R y : ℂ) ∂(R.sheets.sheet x)).re =
        ArtinPrimitiveRoots.A1.Theta.absProfile S μ v0 1
          (reflectionAux_rf_t5_ff R) (reflectionAux_rf_t5_fc R) 0 x := by
    have hs := R.sheets.sheetInt_eq x hx (fun y => (reflectionAux_rf_t5_envelope R y : ℂ)) hEnvRawInt
    rw [hs]
    symm
    unfold ArtinPrimitiveRoots.A1.Theta.absProfile
    simp only [Fin.sum_univ_one]
    rw [hProfileIntegrand]
  have hTargetRe :
      (sheetIntegral R x (fun y => (‖unrotated R u y‖ : ℂ))).re =
        ∫ y, (onUnits fN y).re ∂(R.sheets.sheet x) := by
    exact (integral_re hTargetInt).symm
  refine ⟨hTargetInt, ?_⟩
  rw [hTargetRe]
  calc
    _ ≤ ∫ y, (onUnits fE y).re ∂(R.sheets.sheet x) := hIntegralLe
    _ = ArtinPrimitiveRoots.A1.Theta.absProfile S μ v0 1
          (reflectionAux_rf_t5_ff R) (reflectionAux_rf_t5_fc R) 0 x := by rw [hEnvReEq, hProfileEq]
    _ ≤ C * x ^ (-σ) := hprofileBound x hx


end Reflection

end ArtinPrimitiveRoots.A2
