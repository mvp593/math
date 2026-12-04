import ArtinPrimitiveRoots.A2.Reflection.MissingGenerators
import ArtinPrimitiveRoots.A2.Reflection.MissingPart014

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
theorem reflectionAux_rf_forward_signed_integral (u : UnitSix S) (I : S.ExtIdeal) (l : ℝ)
    (hl : 0 < l) (σ C : ℝ)
    (hProfileBound : ∀ x : ℝ, 0 < x →
      ArtinPrimitiveRoots.A1.Theta.absProfile S μ v0 1
        (reflectionAux_rf_t5_ff R) (reflectionAux_rf_t5_fc R) 0 x ≤ C * x ^ (-σ)) :
    let a := S.diagU (bc.gen I)
    let f := fun γ : Gamma S => fun y : S.FSˣ =>
      unrotated R u (S.diagU (γ.1 : Fˣ) * a * y)
    let fSign : S.FSˣ → ℂ := fun y =>
      bCut (Bd := Bd) y * (Lvalue R u y)⁻¹ * unrotated R u (a * y)
    Summable (fun γ : Gamma S => omegaInt R l
      (fun y => bCut (Bd := Bd) y * (Lvalue R u y)⁻¹ * f γ y)) ∧
    (∑' γ : Gamma S, omegaInt R l
      (fun y => bCut (Bd := Bd) y * (Lvalue R u y)⁻¹ * f γ y)) =
        bridgeSheetIntegral R.sheets l fSign := by
  dsimp only
  letI : MeasurableSpace S.FSˣ := Units.instMeasurableSpace
  letI : OpensMeasurableSpace S.FSˣ := reflectionAux_rf_FS_units_opensMeasurable
  let a := S.diagU (bc.gen I)
  let f := fun γ : Gamma S => fun y : S.FSˣ =>
    unrotated R u (S.diagU (γ.1 : Fˣ) * a * y)
  let wA : S.FSˣ → ℂ := fun y => unrotated R u (a * y)
  let fSign : S.FSˣ → ℂ := fun y => bCut (Bd := Bd) y *
    (Lvalue R u y)⁻¹ * wA y
  have hsetup := reflectionAux_rf_forward_signed_setup R u I l hl σ C hProfileBound
  have hSignInt : Integrable (onUnits fSign) (R.sheets.sheet l) := by
    simpa [fSign, wA] using hsetup.1
  have hSignOrbit (γ : Gamma S) (y : S.FSˣ) :
      fSign (S.diagU (γ.1 : Fˣ) * y) =
        bCut (Bd := Bd) y * (Lvalue R u y)⁻¹ * f γ y := by
    simpa [fSign, wA] using hsetup.2 γ y
  have hSignOrbitUnits (γ : Gamma S) :
      onUnits (fun y => bCut (Bd := Bd) y * (Lvalue R u y)⁻¹ * f γ y) =
        onUnits (fun y => fSign (S.diagU (γ.1 : Fˣ) * y)) := by
    funext y
    by_cases hy : IsUnit y
    · simpa [onUnits, hy] using (hSignOrbit γ hy.unit).symm
    · simp [onUnits, hy]
  have hSignUnfold := a2_bridge_SHEET_unfold (G := R.sheets) l hl fSign hSignInt
  have hSignTermEq (γ : Gamma S) :
      omegaInt R l (fun y => bCut (Bd := Bd) y * (Lvalue R u y)⁻¹ * f γ y) =
        bridgeOmegaInt R.sheets l (fun y => fSign (S.diagU (γ.1 : Fˣ) * y)) := by
    simp only [omegaInt, bridgeOmegaInt, omegaAt, bridgeOmegaAt]
    rw [hSignOrbitUnits γ]
  have hSignedSummable : Summable (fun γ : Gamma S =>
      omegaInt R l (fun y => bCut (Bd := Bd) y * (Lvalue R u y)⁻¹ * f γ y)) :=
    hSignUnfold.2.1.congr fun γ => (hSignTermEq γ).symm
  have hSignedEq :
      (∑' γ : Gamma S, omegaInt R l
        (fun y => bCut (Bd := Bd) y * (Lvalue R u y)⁻¹ * f γ y)) =
          bridgeSheetIntegral R.sheets l fSign := by
    exact (tsum_congr hSignTermEq).trans hSignUnfold.2.2
  exact ⟨hSignedSummable, hSignedEq⟩

set_option maxHeartbeats 1000000 in
theorem reflectionAux_rf_forward_signed_orbit (u : UnitSix S) (I : S.ExtIdeal) (l : ℝ)
    (hl : 0 < l) (σ C : ℝ)
    (hProfileBound : ∀ x : ℝ, 0 < x →
      ArtinPrimitiveRoots.A1.Theta.absProfile S μ v0 1
        (reflectionAux_rf_t5_ff R) (reflectionAux_rf_t5_fc R) 0 x ≤ C * x ^ (-σ)) :
    let a := S.diagU (bc.gen I)
    let f := fun γ : Gamma S => fun y : S.FSˣ =>
      unrotated R u (S.diagU (γ.1 : Fˣ) * a * y)
    Summable (fun γ => omegaInt R l
      (fun y => bCut (Bd := Bd) y * (Lvalue R u y)⁻¹ * f γ y)) ∧
    (∑' γ, omegaInt R l
      (fun y => bCut (Bd := Bd) y * (Lvalue R u y)⁻¹ * f γ y)) =
        Lvalue R u a * Theta.thetaV S μ v0 R.T.U R.T.cS (qI I.1 * l) := by
  dsimp only
  letI : MeasurableSpace S.FSˣ := Units.instMeasurableSpace
  letI : OpensMeasurableSpace S.FSˣ := reflectionAux_rf_FS_units_opensMeasurable
  let a := S.diagU (bc.gen I)
  let f := fun γ : Gamma S => fun y : S.FSˣ =>
    unrotated R u (S.diagU (γ.1 : Fˣ) * a * y)
  let fSign : S.FSˣ → ℂ := fun y =>
    bCut (Bd := Bd) y * (Lvalue R u y)⁻¹ * unrotated R u (a * y)
  have hIntegral := reflectionAux_rf_forward_signed_integral R u I l hl σ C hProfileBound
  have hq : 0 < qI I.1 := by
    have h := (a2_bridge_NORM D S).1 I
    simpa [qI, idealNorm] using h.1
  have hscale : S.absS (a : S.FS) = qI I.1 := by
    simpa [a, qI, idealNorm] using a2_bridge_NORM_gen D S H Bd bc I
  have hlA : 0 < qI I.1 * l := mul_pos hq hl
  have hscaleL : S.absS (a : S.FS) * l = qI I.1 * l := by rw [hscale]
  have haClass : cls a ∈ Bd.B := by
    change Bd.Allowed (bc.gen I)
    exact (bc.gen_spec I).2
  have hSignedSheet := reflectionAux_rf_t5_signed_sheet_eq R u a l (qI I.1 * l) hl hlA
    σ C hProfileBound hscaleL haClass
  have hSignedEq :
      (∑' γ, omegaInt R l
        (fun y => bCut (Bd := Bd) y * (Lvalue R u y)⁻¹ * f γ y)) =
          Lvalue R u a * Theta.thetaV S μ v0 R.T.U R.T.cS (qI I.1 * l) := by
    calc
      _ = bridgeSheetIntegral R.sheets l fSign := by
        simpa [fSign] using hIntegral.2
      _ = Lvalue R u a * Theta.thetaV S μ v0 R.T.U R.T.cS (qI I.1 * l) := by
        simpa [fSign] using hSignedSheet
  exact ⟨hIntegral.1, hSignedEq⟩

set_option maxHeartbeats 1000000 in
/-- rf:forward-unfolding, 04:272–301. Integrability accompanies equalities to avoid total-integral traps. -/
theorem rf_forward_unfolding :
  ∀ σ : ℝ, 1 / 2 < σ → ∃ C : ℝ, 0 < C ∧ ∀ u (I : S.ExtIdeal) l, 0 < l →
    let a := S.diagU (bc.gen I)
    let f := fun γ : Gamma S => fun y : S.FSˣ => unrotated R u (S.diagU (γ.1 : Fˣ) * a * y)
    (∀ γ, IntegrableOn (onUnits (f γ)) (omegaAt R l) (R.sheets.sheet l)) ∧
    Summable (fun γ => (omegaInt R l (fun y => (‖f γ y‖ : ℂ))).re) ∧
    (∑' γ, (omegaInt R l (fun y => (‖f γ y‖ : ℂ))).re) =
      (sheetIntegral R (qI I.1 * l) (fun y => (‖unrotated R u y‖ : ℂ))).re ∧
    (sheetIntegral R (qI I.1 * l) (fun y => (‖unrotated R u y‖ : ℂ))).re ≤
      C * (qI I.1 * l) ^ (-σ) ∧
    Summable (fun γ => omegaInt R l (fun y => bCut (Bd := Bd) y * (Lvalue R u y)⁻¹ * f γ y)) ∧
    (∑' γ, omegaInt R l (fun y => bCut (Bd := Bd) y * (Lvalue R u y)⁻¹ * f γ y)) =
      Lvalue R u a * Theta.thetaV S μ v0 R.T.U R.T.cS (qI I.1 * l) := by
  intro σ hσ
  obtain ⟨C, hC, hProfileBound⟩ := reflectionAux_rf_t5_envelope_profile_bound R σ hσ
  refine ⟨C, hC, ?_⟩
  intro u I l hl
  have hNorm := reflectionAux_rf_forward_norm_orbit R u I l hl σ C hProfileBound
  have hSigned := reflectionAux_rf_forward_signed_orbit R u I l hl σ C hProfileBound
  exact ⟨hNorm.1, hNorm.2.1, hNorm.2.2.1, hNorm.2.2.2, hSigned.1, hSigned.2⟩

def forwardCoeff (r : ReflectionRow S) (p : S.SqfExtIdeal × S.ExtIdeal) : ℂ :=
  gamma D S A 2 p.1.1 (cgen R p.1) * (qI p.1.1 ^ (-(1 / 2 : ℝ)) / qI p.2.1 : ℝ) *
    Lvalue R (rowClass R r) (S.diagU (Agen R p.1 p.2)) *
      ∏ v ∈ R.exterior.support r.ideal,
        chiPow D v (Agen R p.1 p.2 : F) (digitExponent r v).1

def sphericalMajorant (σ : ℝ) : ℝ :=
  ∑' p : S.SqfExtIdeal × S.ExtIdeal, qI p.1.1 ^ (-1 / 2 - σ) * qI p.2.1 ^ (-1 - 3 * σ)

theorem reflectionAux_rf_forwardCoeff_norm (r : ReflectionRow S)
    (p : S.SqfExtIdeal × S.ExtIdeal) :
    ‖forwardCoeff R r p‖ ≤ qI p.1.1 ^ (-(1 / 2 : ℝ)) / qI p.2.1 := by
  classical
  let SB := a2_bridge_SYMBOL D S
  obtain ⟨c, hcEq, hcGen, hcAllowed⟩ := cgen_valid R p.1
  have hGauss : ‖gamma D S A 2 p.1.1 (cgen R p.1)‖ ≤ 1 := by
    rw [← hcEq]
    exact ArtinPrimitiveRoots.Proofs.a2_rffwd_sol.gamma_sqf_norm_le_one
      D S H Bd A p.1.1 p.1.property.1 p.1.property.2 c ⟨hcGen, hcAllowed⟩
  have hScalar : 0 ≤ qI p.1.1 ^ (-(1 / 2 : ℝ)) / qI p.2.1 :=
    div_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _) (Nat.cast_nonneg _)
  have hScalarNorm :
      ‖((qI p.1.1 ^ (-(1 / 2 : ℝ)) / qI p.2.1 : ℝ) : ℂ)‖ =
        qI p.1.1 ^ (-(1 / 2 : ℝ)) / qI p.2.1 := Complex.norm_of_nonneg hScalar
  have hL : ‖Lvalue R (rowClass R r) (S.diagU (Agen R p.1 p.2))‖ = 1 := by
    simpa [Lvalue] using (R.chars.L (rowClass R r)).unitary (S.diagU (Agen R p.1 p.2))
  have hProd : ‖∏ v ∈ R.exterior.support r.ideal,
      chiPow D v (Agen R p.1 p.2 : F) (digitExponent r v).1‖ ≤ 1 := by
    rw [norm_prod]
    exact Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) (fun v _ =>
      SB.chiPow_norm_le v (Agen R p.1 p.2 : F) (digitExponent r v).1)
  simp only [forwardCoeff, norm_mul, hScalarNorm, hL, mul_one]
  calc
    ‖gamma D S A 2 p.1.1 (cgen R p.1)‖ *
        (qI p.1.1 ^ (-(1 / 2 : ℝ)) / qI p.2.1) *
        ‖∏ v ∈ R.exterior.support r.ideal,
          chiPow D v (Agen R p.1 p.2 : F) (digitExponent r v).1‖ ≤
        ‖gamma D S A 2 p.1.1 (cgen R p.1)‖ *
          (qI p.1.1 ^ (-(1 / 2 : ℝ)) / qI p.2.1) := by
      simpa only [mul_one] using
        mul_le_mul_of_nonneg_left hProd (mul_nonneg (norm_nonneg _) hScalar)
    _ ≤ 1 * (qI p.1.1 ^ (-(1 / 2 : ℝ)) / qI p.2.1) :=
      mul_le_mul_of_nonneg_right hGauss hScalar
    _ = qI p.1.1 ^ (-(1 / 2 : ℝ)) / qI p.2.1 := one_mul _


end Reflection

end ArtinPrimitiveRoots.A2
