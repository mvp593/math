import ArtinPrimitiveRoots.A2.Reflection.MissingPart013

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
set_option maxHeartbeats 1000000 in
theorem reflectionAux_rf_forward_norm_first (u : UnitSix S) (I : S.ExtIdeal) (l : ℝ)
    (hl : 0 < l) (σ C : ℝ)
    (hProfileBound : ∀ x : ℝ, 0 < x →
      ArtinPrimitiveRoots.A1.Theta.absProfile S μ v0 1
        (reflectionAux_rf_t5_ff R) (reflectionAux_rf_t5_fc R) 0 x ≤ C * x ^ (-σ)) :
    let a := S.diagU (bc.gen I)
    let f := fun γ : Gamma S => fun y : S.FSˣ =>
      unrotated R u (S.diagU (γ.1 : Fˣ) * a * y)
    ∀ γ : Gamma S, IntegrableOn (onUnits (f γ)) (omegaAt R l) (R.sheets.sheet l) := by
  dsimp only
  letI : MeasurableSpace S.FSˣ := Units.instMeasurableSpace
  letI : OpensMeasurableSpace S.FSˣ := reflectionAux_rf_FS_units_opensMeasurable
  intro (γ : Gamma S)
  let a := S.diagU (bc.gen I)
  let f := fun γ : Gamma S => fun y : S.FSˣ =>
    unrotated R u (S.diagU (γ.1 : Fˣ) * a * y)
  let g : S.FSˣ → ℂ := fun y => (‖unrotated R u y‖ : ℂ)
  let gA : S.FSˣ → ℂ := fun y => g (a * y)
  have hData := reflectionAux_rf_forward_norm_unfold R u I l hl σ C hProfileBound
  have hOrbit (γ : Gamma S) (y : S.FSˣ) :
      gA (S.diagU (γ.1 : Fˣ) * y) = (‖f γ y‖ : ℂ) := by
    dsimp [gA, g, f]
    have hmul : a * (S.diagU (γ.1 : Fˣ) * y) = S.diagU (γ.1 : Fˣ) * a * y := by ac_rfl
    exact congrArg (fun z : S.FSˣ => (‖unrotated R u z‖ : ℂ)) hmul
  have hNormOrbitUnits (γ : Gamma S) :
      onUnits (fun y => (‖f γ y‖ : ℂ)) =
        onUnits (fun y => gA (S.diagU (γ.1 : Fˣ) * y)) := by
    funext y
    by_cases hy : IsUnit y
    · simpa [onUnits, hy] using (hOrbit γ hy.unit).symm
    · simp [onUnits, hy]
  have hNormOrbitInt : IntegrableOn (onUnits (fun y => (‖f γ y‖ : ℂ)))
      (omegaAt R l) (R.sheets.sheet l) := by
    rw [hNormOrbitUnits γ]
    exact hData.1 γ
  have hMeasOrbit : Measurable (f γ) := by
    dsimp [f]
    exact (reflectionAux_rf_t5_unrotated_measurable R u).comp
      (reflectionAux_rf_unit_mul_measurable (S.diagU (γ.1 : Fˣ) * a))
  have hAEM : AEStronglyMeasurable (onUnits (f γ))
      ((R.sheets.sheet l).restrict (omegaAt R l)) :=
    (reflectionAux_rf_onUnits_measurable (f γ) hMeasOrbit).aestronglyMeasurable
  have hdom : ∀ᵐ y ∂((R.sheets.sheet l).restrict (omegaAt R l)),
      ‖onUnits (f γ) y‖ ≤ ‖onUnits (fun y => (‖f γ y‖ : ℂ)) y‖ := by
    filter_upwards with y
    by_cases hy : IsUnit y
    · simp [onUnits, hy, Complex.norm_real, abs_of_nonneg (norm_nonneg (f γ hy.unit))]
    · simp [onUnits, hy]
  have hInt := hNormOrbitInt.norm.mono' hAEM hdom
  change Integrable (onUnits (f γ)) ((R.sheets.sheet l).restrict (omegaAt R l))
  exact hInt

set_option maxHeartbeats 1000000 in
theorem reflectionAux_rf_forward_norm_sum (u : UnitSix S) (I : S.ExtIdeal) (l : ℝ)
    (hl : 0 < l) (σ C : ℝ)
    (hProfileBound : ∀ x : ℝ, 0 < x →
      ArtinPrimitiveRoots.A1.Theta.absProfile S μ v0 1
        (reflectionAux_rf_t5_ff R) (reflectionAux_rf_t5_fc R) 0 x ≤ C * x ^ (-σ)) :
    let a := S.diagU (bc.gen I)
    let f := fun γ : Gamma S => fun y : S.FSˣ =>
      unrotated R u (S.diagU (γ.1 : Fˣ) * a * y)
    Summable (fun γ : Gamma S => (omegaInt R l (fun y => (‖f γ y‖ : ℂ))).re) ∧
    (∑' γ : Gamma S, (omegaInt R l (fun y => (‖f γ y‖ : ℂ))).re) =
      (sheetIntegral R (qI I.1 * l) (fun y => (‖unrotated R u y‖ : ℂ))).re ∧
    (sheetIntegral R (qI I.1 * l) (fun y => (‖unrotated R u y‖ : ℂ))).re ≤
      C * (qI I.1 * l) ^ (-σ) := by
  dsimp only
  letI : MeasurableSpace S.FSˣ := Units.instMeasurableSpace
  letI : OpensMeasurableSpace S.FSˣ := reflectionAux_rf_FS_units_opensMeasurable
  let a := S.diagU (bc.gen I)
  let f := fun γ : Gamma S => fun y : S.FSˣ =>
    unrotated R u (S.diagU (γ.1 : Fˣ) * a * y)
  let g : S.FSˣ → ℂ := fun y => (‖unrotated R u y‖ : ℂ)
  let gA : S.FSˣ → ℂ := fun y => g (a * y)
  have hData := reflectionAux_rf_forward_norm_unfold R u I l hl σ C hProfileBound
  have hOrbit (γ : Gamma S) (y : S.FSˣ) :
      gA (S.diagU (γ.1 : Fˣ) * y) = (‖f γ y‖ : ℂ) := by
    dsimp [gA, g, f]
    have hmul : a * (S.diagU (γ.1 : Fˣ) * y) = S.diagU (γ.1 : Fˣ) * a * y := by ac_rfl
    exact congrArg (fun z : S.FSˣ => (‖unrotated R u z‖ : ℂ)) hmul
  have hNormOrbitUnits (γ : Gamma S) :
      onUnits (fun y => (‖f γ y‖ : ℂ)) =
        onUnits (fun y => gA (S.diagU (γ.1 : Fˣ) * y)) := by
    funext y
    by_cases hy : IsUnit y
    · simpa [onUnits, hy] using (hOrbit γ hy.unit).symm
    · simp [onUnits, hy]
  have hTermEq (γ : Gamma S) :
      omegaInt R l (fun y => (‖f γ y‖ : ℂ)) =
        bridgeOmegaInt R.sheets l (fun y => gA (S.diagU (γ.1 : Fˣ) * y)) := by
    simp only [omegaInt, bridgeOmegaInt, omegaAt, bridgeOmegaAt]
    rw [hNormOrbitUnits γ]
  let T : Gamma S → ℂ := fun γ =>
    bridgeOmegaInt R.sheets l (fun y => gA (S.diagU (γ.1 : Fˣ) * y))
  have hTSummable : Summable T := by simpa only [T, a, g, gA] using hData.2.1
  have hTSumEq : (∑' γ, T γ) =
      bridgeSheetIntegral R.sheets (qI I.1 * l) g := by
    simpa only [T, a, g, gA] using hData.2.2.1
  have hSummable : Summable (fun γ =>
      (omegaInt R l (fun y => (‖f γ y‖ : ℂ))).re) := by
    have h := Complex.reCLM.summable hTSummable
    exact h.congr fun γ => congrArg Complex.re (hTermEq γ).symm
  have hSumEq :
      (∑' γ, (omegaInt R l (fun y => (‖f γ y‖ : ℂ))).re) =
        (sheetIntegral R (qI I.1 * l) (fun y => (‖unrotated R u y‖ : ℂ))).re := by
    have hMapRe : (∑' γ, T γ).re = ∑' γ, (T γ).re := Complex.re_tsum hTSummable
    calc
      _ = ∑' γ, (T γ).re := by
        apply tsum_congr
        intro γ
        rw [hTermEq γ]
      _ = (∑' γ, T γ).re := hMapRe.symm
      _ = (bridgeSheetIntegral R.sheets (qI I.1 * l) g).re := congrArg Complex.re hTSumEq
      _ = (sheetIntegral R (qI I.1 * l)
          (fun y => (‖unrotated R u y‖ : ℂ))).re := by rfl
  exact ⟨hSummable, hSumEq, hData.2.2.2⟩

set_option maxHeartbeats 1000000 in
theorem reflectionAux_rf_forward_norm_orbit (u : UnitSix S) (I : S.ExtIdeal) (l : ℝ)
    (hl : 0 < l) (σ C : ℝ)
    (hProfileBound : ∀ x : ℝ, 0 < x →
      ArtinPrimitiveRoots.A1.Theta.absProfile S μ v0 1
        (reflectionAux_rf_t5_ff R) (reflectionAux_rf_t5_fc R) 0 x ≤ C * x ^ (-σ)) :
    let a := S.diagU (bc.gen I)
    let f := fun γ : Gamma S => fun y : S.FSˣ =>
      unrotated R u (S.diagU (γ.1 : Fˣ) * a * y)
    (∀ γ, IntegrableOn (onUnits (f γ)) (omegaAt R l) (R.sheets.sheet l)) ∧
    Summable (fun γ => (omegaInt R l (fun y => (‖f γ y‖ : ℂ))).re) ∧
    (∑' γ, (omegaInt R l (fun y => (‖f γ y‖ : ℂ))).re) =
      (sheetIntegral R (qI I.1 * l) (fun y => (‖unrotated R u y‖ : ℂ))).re ∧
    (sheetIntegral R (qI I.1 * l) (fun y => (‖unrotated R u y‖ : ℂ))).re ≤
      C * (qI I.1 * l) ^ (-σ) := by
  dsimp only
  have hFirst := reflectionAux_rf_forward_norm_first R u I l hl σ C hProfileBound
  have hRest := reflectionAux_rf_forward_norm_sum R u I l hl σ C hProfileBound
  exact ⟨hFirst, hRest.1, hRest.2.1, hRest.2.2⟩

set_option maxHeartbeats 1000000 in
theorem reflectionAux_rf_forward_signed_setup (u : UnitSix S) (I : S.ExtIdeal) (l : ℝ)
    (hl : 0 < l) (σ C : ℝ)
    (hProfileBound : ∀ x : ℝ, 0 < x →
      ArtinPrimitiveRoots.A1.Theta.absProfile S μ v0 1
        (reflectionAux_rf_t5_ff R) (reflectionAux_rf_t5_fc R) 0 x ≤ C * x ^ (-σ)) :
    let a := S.diagU (bc.gen I)
    let f := fun γ : Gamma S => fun y : S.FSˣ =>
      unrotated R u (S.diagU (γ.1 : Fˣ) * a * y)
    let wA : S.FSˣ → ℂ := fun y => unrotated R u (a * y)
    let fSign : S.FSˣ → ℂ := fun y =>
      bCut (Bd := Bd) y * (Lvalue R u y)⁻¹ * wA y
    Integrable (onUnits fSign) (R.sheets.sheet l) ∧
    ∀ (γ : Gamma S) (y : S.FSˣ), fSign (S.diagU (γ.1 : Fˣ) * y) =
      bCut (Bd := Bd) y * (Lvalue R u y)⁻¹ * f γ y := by
  dsimp only
  letI : MeasurableSpace S.FSˣ := Units.instMeasurableSpace
  letI : OpensMeasurableSpace S.FSˣ := reflectionAux_rf_FS_units_opensMeasurable
  let a := S.diagU (bc.gen I)
  let f := fun γ : Gamma S => fun y : S.FSˣ =>
    unrotated R u (S.diagU (γ.1 : Fˣ) * a * y)
  have hq : 0 < qI I.1 := by
    have h := (a2_bridge_NORM D S).1 I
    simpa [qI, idealNorm] using h.1
  have hscale : S.absS (a : S.FS) = qI I.1 := by
    simpa [a, qI, idealNorm] using a2_bridge_NORM_gen D S H Bd bc I
  have hlA : 0 < qI I.1 * l := mul_pos hq hl
  have hWBaseInt := reflectionAux_rf_t5_unrotated_integrable R u σ C hProfileBound (qI I.1 * l) hlA
  have hWBaseAt : Integrable (onUnits (fun y => unrotated R u y))
      (R.sheets.sheet (S.absS (a : S.FS) * l)) := by
    rw [hscale]
    exact hWBaseInt
  have hWTransport := a2_bridge_SHEET_transport (G := R.sheets) l hl a
    (fun y => unrotated R u y) hWBaseAt
  let wA : S.FSˣ → ℂ := fun y => unrotated R u (a * y)
  let fSign : S.FSˣ → ℂ := fun y =>
    bCut (Bd := Bd) y * (Lvalue R u y)⁻¹ * wA y
  have hBcutMeas : Measurable (bCut (Bd := Bd)) := reflectionAux_rf_bCut_measurable R
  have hLinvMeas : Measurable (fun y : S.FSˣ => (Lvalue R u y)⁻¹) := by
    have hcont : Continuous (fun y : S.FSˣ => Lvalue R u y) := by
      simpa [Lvalue] using (R.chars.L u).cont
    exact measurable_inv.comp hcont.measurable
  have hwAMeas : Measurable wA := by
    dsimp [wA]
    exact (reflectionAux_rf_t5_unrotated_measurable R u).comp (reflectionAux_rf_unit_mul_measurable a)
  have hfSignMeas : Measurable fSign := by
    dsimp [fSign]
    exact (hBcutMeas.mul hLinvMeas).mul hwAMeas
  have hSignInt : Integrable (onUnits fSign) (R.sheets.sheet l) := by
    have hAES : AEStronglyMeasurable (onUnits fSign) (R.sheets.sheet l) :=
      (reflectionAux_rf_onUnits_measurable fSign hfSignMeas).aestronglyMeasurable
    have hBnorm (y : S.FSˣ) : ‖bCut (Bd := Bd) y‖ ≤ 1 := by
      unfold bCut
      split_ifs <;> simp
    have hLinvNorm (y : S.FSˣ) : ‖(Lvalue R u y)⁻¹‖ = 1 := by
      rw [norm_inv]
      have hLnorm : ‖Lvalue R u y‖ = 1 := by
        simpa [Lvalue] using (R.chars.L u).unitary y
      rw [hLnorm]
      norm_num
    have hdom : ∀ᵐ y ∂(R.sheets.sheet l), ‖onUnits fSign y‖ ≤ ‖onUnits wA y‖ := by
      filter_upwards with y
      by_cases hy : IsUnit y
      · let yu : S.FSˣ := hy.unit
        have hleft : onUnits fSign y = fSign yu := by simp [onUnits, fSign, hy, yu]
        have hright : onUnits wA y = wA yu := by simp [onUnits, wA, hy, yu]
        rw [hleft, hright]
        simp only [fSign, norm_mul]
        rw [hLinvNorm]
        calc
          _ = ‖bCut (Bd := Bd) yu‖ * ‖wA yu‖ := by ring
          _ ≤ 1 * ‖wA yu‖ := mul_le_mul_of_nonneg_right (hBnorm yu) (norm_nonneg _)
          _ = _ := by simp
      · simp [onUnits, fSign, wA, hy]
    exact hWTransport.1.norm.mono' hAES hdom
  have hdes := rf_descent R
  have hOrbit (γ : Gamma S) (y : S.FSˣ) :
      fSign (S.diagU (γ.1 : Fˣ) * y) =
        bCut (Bd := Bd) y * (Lvalue R u y)⁻¹ * f γ y := by
    have hb := hdes.2.2.1 γ y
    have hLg := hdes.2.2.2 u γ
    have hLmul : Lvalue R u (S.diagU (γ.1 : Fˣ) * y) =
        Lvalue R u (S.diagU (γ.1 : Fˣ)) * Lvalue R u y := by
      simp [Lvalue, map_mul]
    have hmul : a * (S.diagU (γ.1 : Fˣ) * y) =
        S.diagU (γ.1 : Fˣ) * a * y := by ac_rfl
    dsimp [fSign, wA, f]
    rw [hb, hLmul, hLg]
    simp [hmul]
  exact ⟨hSignInt, hOrbit⟩


end Reflection

end ArtinPrimitiveRoots.A2
