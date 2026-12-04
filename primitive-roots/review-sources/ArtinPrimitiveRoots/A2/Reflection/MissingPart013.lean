import ArtinPrimitiveRoots.A2.Reflection.MissingPart012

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
theorem reflectionAux_rf_t5_unrotated_integrable (u : UnitSix S) (σ C : ℝ)
    (hprofileBound : ∀ x : ℝ, 0 < x →
      ArtinPrimitiveRoots.A1.Theta.absProfile S μ v0 1
        (reflectionAux_rf_t5_ff R) (reflectionAux_rf_t5_fc R) 0 x ≤ C * x ^ (-σ))
    (x : ℝ) (hx : 0 < x) :
    Integrable (onUnits (fun y => unrotated R u y)) (R.sheets.sheet x) := by
  letI : MeasurableSpace S.FSˣ := Units.instMeasurableSpace
  letI : OpensMeasurableSpace S.FSˣ := reflectionAux_rf_FS_units_opensMeasurable
  let fU : S.FSˣ → ℂ := fun y => unrotated R u y
  let fN : S.FSˣ → ℂ := fun y => (‖unrotated R u y‖ : ℂ)
  have hNormInt := (reflectionAux_rf_t5_norm_sheet_bound R u σ C hprofileBound x hx).1
  have hFMeas : Measurable fU := by
    simpa [fU] using reflectionAux_rf_t5_unrotated_measurable R u
  have hExt : Measurable (Function.extend Units.val fU (fun _ => (0 : ℂ))) :=
    reflectionAux_rf_FS_units_val_measurableEmbedding.measurable_extend hFMeas measurable_const
  have hEq : onUnits fU = Function.extend Units.val fU (fun _ => (0 : ℂ)) := by
    funext y
    by_cases hy : IsUnit y
    · have hleft : onUnits fU y = fU hy.unit := by simp [onUnits, hy]
      rw [hleft]
      have hval : (hy.unit : S.FS) = y := hy.unit_spec
      calc
        fU hy.unit = Function.extend Units.val fU (fun _ => (0 : ℂ)) (hy.unit : S.FS) :=
          (Units.val_injective.extend_apply fU (fun _ => (0 : ℂ)) hy.unit).symm
        _ = Function.extend Units.val fU (fun _ => (0 : ℂ)) y := by rw [hval]
    · have hnot : ¬∃ z : S.FSˣ, (z : S.FS) = y := by
        rintro ⟨z, rfl⟩
        exact hy z.isUnit
      simp [onUnits, hy, Function.extend_apply', hnot]
  have hAES : AEStronglyMeasurable (onUnits fU) (R.sheets.sheet x) := by
    rw [hEq]
    exact hExt.aestronglyMeasurable
  have hbound : ∀ᵐ y ∂(R.sheets.sheet x),
      ‖onUnits fU y‖ ≤ ‖onUnits fN y‖ := by
    filter_upwards with y
    by_cases hy : IsUnit y
    · simp [onUnits, fU, fN, hy, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (norm_nonneg (unrotated R u hy.unit))]
    · simp [onUnits, fU, fN, hy]
  exact hNormInt.norm.mono' hAES hbound

set_option maxHeartbeats 5000000 in
theorem reflectionAux_rf_t5_radial_sheet_integral (u : UnitSix S) (σ C : ℝ)
    (hprofileBound : ∀ x : ℝ, 0 < x →
      ArtinPrimitiveRoots.A1.Theta.absProfile S μ v0 1
        (reflectionAux_rf_t5_ff R) (reflectionAux_rf_t5_fc R) 0 x ≤ C * x ^ (-σ))
    (x : ℝ) (hx : 0 < x) :
    Integrable (onUnits (fun y => reflectionAux_rf_t5_radial R (y : S.FS))) (R.sheets.sheet x) ∧
    bridgeSheetIntegral R.sheets x (fun y => reflectionAux_rf_t5_radial R (y : S.FS)) =
      Theta.thetaV S μ v0 R.T.U R.T.cS x := by
  letI : MeasurableSpace S.FSˣ := Units.instMeasurableSpace
  letI : OpensMeasurableSpace S.FSˣ := reflectionAux_rf_FS_units_opensMeasurable
  let radialU : S.FSˣ → ℂ := fun y => reflectionAux_rf_t5_radial R (y : S.FS)
  let radialRaw : S.FS → ℂ := fun y => reflectionAux_rf_t5_radial R y
  have hNormAt := reflectionAux_rf_t5_norm_sheet_bound R u σ C hprofileBound x hx
  have hRadMeas : Measurable radialU := by
    simpa [radialU] using reflectionAux_rf_t5_radial_measurable R u
  have hRadAES : AEStronglyMeasurable (onUnits radialU) (R.sheets.sheet x) :=
    (reflectionAux_rf_onUnits_measurable radialU hRadMeas).aestronglyMeasurable
  have hRadDom : ∀ᵐ y ∂(R.sheets.sheet x),
      ‖onUnits radialU y‖ ≤
        ‖onUnits (fun z => (‖unrotated R u z‖ : ℂ)) y‖ := by
    filter_upwards with y
    by_cases hy : IsUnit y
    · let yu : S.FSˣ := hy.unit
      have hleft : onUnits radialU y = radialU yu := by simp [onUnits, radialU, hy, yu]
      have hright : onUnits (fun z => (‖unrotated R u z‖ : ℂ)) y =
          (‖unrotated R u yu‖ : ℂ) := by simp [onUnits, hy, yu]
      rw [hleft, hright]
      rw [reflectionAux_rf_t5_radial_norm_eq R u yu]
      simp [radialU, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (norm_nonneg (unrotated R u yu))]
    · simp [onUnits, radialU, hy]
  have hRadInt : Integrable (onUnits radialU) (R.sheets.sheet x) :=
    hNormAt.1.norm.mono' hRadAES hRadDom
  have hRadRawAE : (onUnits radialU) =ᵐ[R.sheets.sheet x] radialRaw := by
    filter_upwards [R.sheets.sheet_support x hx] with y hy
    simp [onUnits, radialU, radialRaw, hy.1, hy.1.unit_spec]
  have hRadRawInt : Integrable radialRaw (R.sheets.sheet x) := hRadInt.congr hRadRawAE
  have hTheta : bridgeSheetIntegral R.sheets x radialU =
      Theta.thetaV S μ v0 R.T.U R.T.cS x := by
    change (∫ y, onUnits radialU y ∂(R.sheets.sheet x)) = _
    calc
      _ = ∫ y, radialRaw y ∂(R.sheets.sheet x) := integral_congr_ae hRadRawAE
      _ = Theta.sheetInt S μ v0 radialRaw x := R.sheets.sheetInt_eq x hx radialRaw hRadRawInt
      _ = Theta.thetaV S μ v0 R.T.U R.T.cS x := by rfl
  simpa [radialU] using ⟨hRadInt, hTheta⟩

set_option maxHeartbeats 5000000 in
theorem reflectionAux_rf_t5_signed_sheet_eq (u : UnitSix S) (a : S.FSˣ) (l x : ℝ)
    (hl : 0 < l) (hx : 0 < x) (σ C : ℝ)
    (hprofileBound : ∀ t : ℝ, 0 < t →
      ArtinPrimitiveRoots.A1.Theta.absProfile S μ v0 1
        (reflectionAux_rf_t5_ff R) (reflectionAux_rf_t5_fc R) 0 t ≤ C * t ^ (-σ))
    (hscale : S.absS (a : S.FS) * l = x) (haClass : cls a ∈ Bd.B) :
    bridgeSheetIntegral R.sheets l
        (fun y => bCut (Bd := Bd) y * (Lvalue R u y)⁻¹ * unrotated R u (a * y)) =
      Lvalue R u a * Theta.thetaV S μ v0 R.T.U R.T.cS x := by
  letI : MeasurableSpace S.FSˣ := Units.instMeasurableSpace
  letI : OpensMeasurableSpace S.FSˣ := reflectionAux_rf_FS_units_opensMeasurable
  let radialU : S.FSˣ → ℂ := fun y => reflectionAux_rf_t5_radial R (y : S.FS)
  let fSign : S.FSˣ → ℂ := fun y =>
    bCut (Bd := Bd) y * (Lvalue R u y)⁻¹ * unrotated R u (a * y)
  have hRadPair := reflectionAux_rf_t5_radial_sheet_integral R u σ C hprofileBound x hx
  have hRadAt : Integrable (onUnits radialU)
      (R.sheets.sheet (S.absS (a : S.FS) * l)) := by
    rw [hscale]
    simpa [radialU] using hRadPair.1
  have hRadTransport := a2_bridge_SHEET_transport
    (G := R.sheets) l hl a radialU hRadAt
  have hPoint (y : S.FSˣ) : fSign y = Lvalue R u a * radialU (a * y) := by
    simpa [fSign, radialU] using reflectionAux_rf_t5_signed_point R u a y haClass
  have hOnUnits : onUnits fSign = fun y =>
      Lvalue R u a * onUnits (fun y => radialU (a * y)) y := by
    funext y
    by_cases hy : IsUnit y
    · simpa [onUnits, hy] using hPoint hy.unit
    · simp [onUnits, hy]
  change (∫ y, onUnits fSign y ∂(R.sheets.sheet l)) = _
  rw [hOnUnits]
  calc
    _ = Lvalue R u a * bridgeSheetIntegral R.sheets l
        (fun y => radialU (a * y)) := by
      rw [bridgeSheetIntegral, integral_const_mul]
    _ = Lvalue R u a * bridgeSheetIntegral R.sheets x radialU := by
      congr 1
      simpa [hscale] using hRadTransport.2
    _ = Lvalue R u a * Theta.thetaV S μ v0 R.T.U R.T.cS x := by
      have hTheta : bridgeSheetIntegral R.sheets x radialU =
          Theta.thetaV S μ v0 R.T.U R.T.cS x := by
        simpa [radialU] using hRadPair.2
      rw [hTheta]

set_option maxHeartbeats 1000000 in
theorem reflectionAux_rf_forward_norm_unfold (u : UnitSix S) (I : S.ExtIdeal) (l : ℝ)
    (hl : 0 < l) (σ C : ℝ)
    (hProfileBound : ∀ x : ℝ, 0 < x →
      ArtinPrimitiveRoots.A1.Theta.absProfile S μ v0 1
        (reflectionAux_rf_t5_ff R) (reflectionAux_rf_t5_fc R) 0 x ≤ C * x ^ (-σ)) :
    let a := S.diagU (bc.gen I)
    let g : S.FSˣ → ℂ := fun y => (‖unrotated R u y‖ : ℂ)
    let gA : S.FSˣ → ℂ := fun y => g (a * y)
    (∀ γ : Gamma S, IntegrableOn (onUnits (fun y => gA (S.diagU (γ.1 : Fˣ) * y)))
      (omegaAt R l) (R.sheets.sheet l)) ∧
    Summable (fun γ : Gamma S => bridgeOmegaInt R.sheets l
      (fun y => gA (S.diagU (γ.1 : Fˣ) * y))) ∧
    (∑' γ : Gamma S, bridgeOmegaInt R.sheets l
      (fun y => gA (S.diagU (γ.1 : Fˣ) * y))) =
        bridgeSheetIntegral R.sheets (qI I.1 * l) g ∧
    (sheetIntegral R (qI I.1 * l) (fun y => (‖unrotated R u y‖ : ℂ))).re ≤
      C * (qI I.1 * l) ^ (-σ) := by
  dsimp only
  letI : MeasurableSpace S.FSˣ := Units.instMeasurableSpace
  letI : OpensMeasurableSpace S.FSˣ := reflectionAux_rf_FS_units_opensMeasurable
  let a := S.diagU (bc.gen I)
  let g : S.FSˣ → ℂ := fun y => (‖unrotated R u y‖ : ℂ)
  let gA : S.FSˣ → ℂ := fun y => g (a * y)
  have hq : 0 < qI I.1 := by
    have h := (a2_bridge_NORM D S).1 I
    simpa [qI, idealNorm] using h.1
  have hscale : S.absS (a : S.FS) = qI I.1 := by
    simpa [a, qI, idealNorm] using a2_bridge_NORM_gen D S H Bd bc I
  have hlA : 0 < qI I.1 * l := mul_pos hq hl
  have hNormAt := reflectionAux_rf_t5_norm_sheet_bound R u σ C hProfileBound (qI I.1 * l) hlA
  have hBaseInt : Integrable (onUnits g) (R.sheets.sheet (S.absS (a : S.FS) * l)) := by
    rw [hscale]
    exact hNormAt.1
  have hTransport := a2_bridge_SHEET_transport (G := R.sheets) l hl a g hBaseInt
  have hUnfold := a2_bridge_SHEET_unfold (G := R.sheets) l hl gA hTransport.1
  have hFirst : ∀ γ : Gamma S, IntegrableOn
      (onUnits (fun y => gA (S.diagU (γ.1 : Fˣ) * y)))
      (omegaAt R l) (R.sheets.sheet l) := by
    intro γ
    simpa only [omegaAt, bridgeOmegaAt] using hUnfold.1 γ
  have hSum : Summable (fun γ : Gamma S => bridgeOmegaInt R.sheets l
      (fun y => gA (S.diagU (γ.1 : Fˣ) * y))) := by
    simpa only [gA] using hUnfold.2.1
  have hSumEq : (∑' γ : Gamma S, bridgeOmegaInt R.sheets l
      (fun y => gA (S.diagU (γ.1 : Fˣ) * y))) =
        bridgeSheetIntegral R.sheets (qI I.1 * l) g := by
    calc
      _ = bridgeSheetIntegral R.sheets l gA := by
        simpa only [gA] using hUnfold.2.2
      _ = bridgeSheetIntegral R.sheets (S.absS (a : S.FS) * l) g := by
        simpa only [gA] using hTransport.2
      _ = bridgeSheetIntegral R.sheets (qI I.1 * l) g := by rw [hscale]
  have hBound : (sheetIntegral R (qI I.1 * l)
      (fun y => (‖unrotated R u y‖ : ℂ))).re ≤ C * (qI I.1 * l) ^ (-σ) := hNormAt.2
  exact ⟨hFirst, hSum, hSumEq, hBound⟩


end Reflection

end ArtinPrimitiveRoots.A2
