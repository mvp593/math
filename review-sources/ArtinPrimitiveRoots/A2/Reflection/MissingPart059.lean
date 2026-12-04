import ArtinPrimitiveRoots.A2.Reflection.MissingPart058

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
variable {R}
variable (R)
theorem reflectionAux_rf_pairing_masked_integrable
    (R : ReflectionSetup D S H Bd A ϑ bc μ v0)
    (r : ReflectionRow S) (d : Digits R r) (ν : Fˣ)
    (l : ℝ) (hl : 0 < l) :
    let W : S.FSˣ → ℂ := fun y =>
      R.T.W (R.chars.L (rowClass R r))
        (R.C.rat (diagGL ν) * R.C.rat weylGL * digitPoint R r y d)
    Integrable (fun y : S.FS => ‖onUnits W y‖) (R.sheets.sheet l) ∧
      Integrable (onUnits (fun y => bCut (Bd := Bd) y *
        (Lvalue R (rowClass R r) y)⁻¹ * W y)) (R.sheets.sheet l) := by
  classical
  let u := rowClass R r
  let W : S.FSˣ → ℂ := fun y => R.T.W (R.chars.L u)
    (R.C.rat (diagGL ν) * R.C.rat weylGL * digitPoint R r y d)
  let rot : S.FSˣ → ℂ := fun y => rotated R u (S.diagU ν / y)
  let cext : ℂ :=
    (∏ v : {v : FinPlace F // v ∈ R.exterior.support r.ideal},
      R.T.Wv v.1 (R.C.a v.1 (toLoc v.1 ν) * R.C.w v.1 *
        R.C.n v.1 (Multiplicative.ofAdd (algebraMap F _
          (algebraMap (𝓞 F) F (d v).out / (primeGen R v.1 : F)))))) *
    (∏ᶠ (v : FinPlace F) (_ : v ∉ S.Sf ∧ v ∉ R.exterior.support r.ideal),
      R.T.Wv v (R.C.a v (toLoc v ν)))
  change Integrable (fun y : S.FS => ‖onUnits W y‖) (R.sheets.sheet l) ∧
    Integrable (onUnits (fun y => bCut (Bd := Bd) y *
      (Lvalue R u y)⁻¹ * W y)) (R.sheets.sheet l)
  have hW (y : S.FSˣ) : W y =
      sCocycle (D := D) (H := H) (S.diagU ν) y⁻¹ * rot y * cext := by
    dsimp only [W, u, rot, cext]
    rw [reflectionAux_rf_pairing_masked_whittaker_factorization R r ν y d]
    ac_rfl
  have hCocNorm (y : S.FSˣ) :
      ‖sCocycle (D := D) (H := H) (S.diagU ν) y⁻¹‖ = 1 := by
    unfold sCocycle
    rw [← R.pairing.pair_eq, norm_pow, R.pairing.unitary]
    norm_num
  have hNormEq : (fun y : S.FS => ‖onUnits W y‖) =
      fun y => ‖cext‖ * ‖onUnits rot y‖ := by
    funext y
    by_cases hy : IsUnit y
    · simp only [onUnits, dif_pos hy, hW, norm_mul, hCocNorm, one_mul]
      ac_rfl
    · simp [onUnits, hy]
  have hRot := reflectionAux_rf_pairing_rotated_pullback_integrable R u ν l hl
  change Integrable (onUnits rot) (R.sheets.sheet l) at hRot
  constructor
  · rw [hNormEq]
    exact hRot.norm.const_mul ‖cext‖
  · let κ : S.V := cls (S.diagU ν)
    let g : S.FSˣ → ℂ := fun y =>
      (if κ * (cls y)⁻¹ ∈ Bd.B then 1 else 0) *
        R.pairing.pair κ (cls y) ^ 2 * Lvalue R u y * rotated R u y
    let z : ℂ := (Lvalue R u (S.diagU ν))⁻¹
    let signed : S.FSˣ → ℂ := fun y =>
      bCut (Bd := Bd) y * (Lvalue R u y)⁻¹ *
        sCocycle (D := D) (H := H) (S.diagU ν) y⁻¹ * rot y
    have hSigned (y : S.FSˣ) : signed y = z * g (S.diagU ν / y) := by
      have hm := reflectionAux_rf_S_orbit_multiplier R u (1 : Gamma S) ν y
      have hOne : ((1 : Gamma S).1 : Fˣ) = 1 := rfl
      rw [hOne, one_mul] at hm
      dsimp only [signed, rot, g, z, κ]
      rw [hm]
      ring
    have hProfile := (reflectionAux_rf_S_profile_pullback R u ν l hl).1
    change Integrable (onUnits (fun y => g (S.diagU ν / y)))
      (R.sheets.sheet l) at hProfile
    have hSignedEq : onUnits signed =
        fun y : S.FS => z * onUnits (fun x => g (S.diagU ν / x)) y := by
      funext y
      by_cases hy : IsUnit y
      · simp only [onUnits, dif_pos hy, hSigned]
      · simp [onUnits, hy]
    have hSignedInt : Integrable (onUnits signed) (R.sheets.sheet l) := by
      rw [hSignedEq]
      exact hProfile.const_mul z
    have hWeightedEq : onUnits (fun y => bCut (Bd := Bd) y *
        (Lvalue R u y)⁻¹ * W y) =
        fun y : S.FS => cext * onUnits signed y := by
      funext y
      by_cases hy : IsUnit y
      · simp only [onUnits, dif_pos hy, hW, signed]
        ring
      · simp [onUnits, hy]
    rw [hWeightedEq]
    exact hSignedInt.const_mul cext

theorem reflectionAux_rf_pairing_masked_norm_integral_bound
    (R : ReflectionSetup D S H Bd A ϑ bc μ v0)
    (r : ReflectionRow S) (d : Digits R r) (ν : Fˣ)
    (l : ℝ) (hl : 0 < l) :
    let W : S.FSˣ → ℂ := fun y =>
      R.T.W (R.chars.L (rowClass R r))
        (R.C.rat (diagGL ν) * R.C.rat weylGL * digitPoint R r y d)
    (∫ y in omegaAt R l,
      ‖onUnits (fun x => digitAlpha R r d * bCut (Bd := Bd) x *
        (Lvalue R (rowClass R r) x)⁻¹ * W x) y‖ ∂(R.sheets.sheet l)) ≤
      ‖digitAlpha R r d‖ *
        (omegaInt R l (fun y => (‖W y‖ : ℂ))).re := by
  classical
  let u := rowClass R r
  let W : S.FSˣ → ℂ := fun y => R.T.W (R.chars.L u)
    (R.C.rat (diagGL ν) * R.C.rat weylGL * digitPoint R r y d)
  let w : S.FSˣ → ℂ := fun y =>
    bCut (Bd := Bd) y * (Lvalue R u y)⁻¹ * W y
  let g : S.FSˣ → ℂ := fun y =>
    digitAlpha R r d * bCut (Bd := Bd) y * (Lvalue R u y)⁻¹ * W y
  let m := (R.sheets.sheet l).restrict (omegaAt R l)
  change (∫ y, ‖onUnits g y‖ ∂m) ≤
    ‖digitAlpha R r d‖ * (omegaInt R l (fun y => (‖W y‖ : ℂ))).re
  have hData := reflectionAux_rf_pairing_masked_integrable R r d ν l hl
  change Integrable (fun y : S.FS => ‖onUnits W y‖) (R.sheets.sheet l) ∧
    Integrable (onUnits w) (R.sheets.sheet l) at hData
  have hConst : onUnits g = fun y : S.FS => digitAlpha R r d * onUnits w y := by
    funext y
    by_cases hy : IsUnit y
    · simp only [onUnits, dif_pos hy, g, w, mul_assoc]
    · simp [onUnits, hy]
  have hG : Integrable (onUnits g) m := by
    rw [hConst]
    exact (hData.2.const_mul (digitAlpha R r d)).restrict
  have hNorm : Integrable (fun y : S.FS => ‖onUnits W y‖) m := hData.1.restrict
  have hBnorm (y : S.FSˣ) : ‖bCut (Bd := Bd) y‖ ≤ 1 := by
    unfold bCut
    split_ifs <;> simp
  have hLinvNorm (y : S.FSˣ) : ‖(Lvalue R u y)⁻¹‖ = 1 := by
    rw [norm_inv]
    have hLnorm : ‖Lvalue R u y‖ = 1 := by
      simpa only [Lvalue] using (R.chars.L u).unitary y
    rw [hLnorm, inv_one]
  have hDom (y : S.FS) : ‖onUnits g y‖ ≤
      ‖digitAlpha R r d‖ * ‖onUnits W y‖ := by
    by_cases hy : IsUnit y
    · simp only [onUnits, dif_pos hy, g, norm_mul, hLinvNorm, mul_one]
      calc
        ‖digitAlpha R r d‖ * ‖bCut (Bd := Bd) hy.unit‖ * ‖W hy.unit‖ =
            ‖digitAlpha R r d‖ * (‖bCut (Bd := Bd) hy.unit‖ * ‖W hy.unit‖) :=
          mul_assoc _ _ _
        _ ≤ ‖digitAlpha R r d‖ * ‖W hy.unit‖ :=
          mul_le_mul_of_nonneg_left
            (by simpa only [one_mul] using
              mul_le_mul_of_nonneg_right (hBnorm hy.unit) (norm_nonneg (W hy.unit)))
            (norm_nonneg _)
    · simp [onUnits, hy]
  have hLift : onUnits (fun y => (‖W y‖ : ℂ)) =
      fun y : S.FS => (‖onUnits W y‖ : ℂ) := by
    funext y
    by_cases hy : IsUnit y <;> simp [onUnits, hy]
  have hRe : (omegaInt R l (fun y => (‖W y‖ : ℂ))).re =
      ∫ y, ‖onUnits W y‖ ∂m := by
    change (∫ y, onUnits (fun x => (‖W x‖ : ℂ)) y ∂m).re = _
    rw [hLift, integral_complex_ofReal, Complex.ofReal_re]
  rw [hRe, ← integral_const_mul]
  exact integral_mono_ae hG.norm (hNorm.const_mul ‖digitAlpha R r d‖)
    (Filter.Eventually.of_forall hDom)

theorem reflectionAux_rf_pairing_orbit_norm_integrals
    (R : ReflectionSetup D S H Bd A ϑ bc μ v0)
    (u : UnitSix S) (ν : Fˣ) (l : ℝ) (hl : 0 < l) :
    let w : Gamma S → S.FSˣ → ℂ := fun γ y =>
      bCut (Bd := Bd) y * (Lvalue R u y)⁻¹ *
        sCocycle (D := D) (H := H) (S.diagU ((γ.1 : Fˣ) * ν)) y⁻¹ *
          rotated R u (S.diagU ((γ.1 : Fˣ) * ν) / y)
    (∀ γ, IntegrableOn (onUnits (w γ)) (omegaAt R l) (R.sheets.sheet l)) ∧
      Summable (fun γ => ∫ y in omegaAt R l, ‖onUnits (w γ) y‖
        ∂(R.sheets.sheet l)) ∧
      (∑' γ, ∫ y in omegaAt R l, ‖onUnits (w γ) y‖ ∂(R.sheets.sheet l)) ≤
        profileAbs R u (S.absS (S.diagU ν : S.FS) / l) := by
  classical
  let w : Gamma S → S.FSˣ → ℂ := fun γ y =>
    bCut (Bd := Bd) y * (Lvalue R u y)⁻¹ *
      sCocycle (D := D) (H := H) (S.diagU ((γ.1 : Fˣ) * ν)) y⁻¹ *
        rotated R u (S.diagU ((γ.1 : Fˣ) * ν) / y)
  let m := (R.sheets.sheet l).restrict (omegaAt R l)
  let major : Gamma S → S.FSˣ → ℂ := fun γ y =>
    (rotatedAbs R u (S.diagU ((γ.1 : Fˣ) * ν) / y) : ℂ)
  change (∀ γ, Integrable (onUnits (w γ)) m) ∧
    Summable (fun γ => ∫ y, ‖onUnits (w γ) y‖ ∂m) ∧
    (∑' γ, ∫ y, ‖onUnits (w γ) y‖ ∂m) ≤
      profileAbs R u (S.absS (S.diagU ν : S.FS) / l)
  obtain ⟨C, hC, hRef⟩ := rf_reflected_absolute R 1 (by norm_num)
  have hAbs := hRef u ν l hl
  change (∀ γ, Integrable (onUnits (major γ)) m) ∧
    Summable (fun γ => (∫ y, onUnits (major γ) y ∂m).re) ∧
    (∑' γ, (∫ y, onUnits (major γ) y ∂m).re) =
      profileAbs R u (S.absS (S.diagU ν : S.FS) / l) ∧
    profileAbs R u (S.absS (S.diagU ν : S.FS) / l) ≤
      C * (S.absS (S.diagU ν : S.FS) / l) ^ (-1 : ℝ) at hAbs
  have hSignedInt (γ : Gamma S) : Integrable (onUnits (w γ)) (R.sheets.sheet l) := by
    let ν0 : Fˣ := (γ.1 : Fˣ) * ν
    let κ : S.V := cls (S.diagU ν0)
    let g : S.FSˣ → ℂ := fun y =>
      (if κ * (cls y)⁻¹ ∈ Bd.B then 1 else 0) *
        R.pairing.pair κ (cls y) ^ 2 * Lvalue R u y * rotated R u y
    let z : ℂ := (Lvalue R u (S.diagU ν0))⁻¹
    have hSigned (y : S.FSˣ) : w γ y = z * g (S.diagU ν0 / y) := by
      have hm := reflectionAux_rf_S_orbit_multiplier R u (1 : Gamma S) ν0 y
      have hOne : ((1 : Gamma S).1 : Fˣ) = 1 := rfl
      rw [hOne, one_mul] at hm
      change bCut (Bd := Bd) y * (Lvalue R u y)⁻¹ *
        sCocycle (D := D) (H := H) (S.diagU ν0) y⁻¹ *
          rotated R u (S.diagU ν0 / y) = z * g (S.diagU ν0 / y)
      dsimp only [g, z, κ]
      rw [hm]
      ring
    have hProfile := (reflectionAux_rf_S_profile_pullback R u ν0 l hl).1
    change Integrable (onUnits (fun y => g (S.diagU ν0 / y)))
      (R.sheets.sheet l) at hProfile
    have hEq : onUnits (w γ) = fun y : S.FS =>
        z * onUnits (fun x => g (S.diagU ν0 / x)) y := by
      funext y
      by_cases hy : IsUnit y
      · simp only [onUnits, dif_pos hy, hSigned]
      · simp [onUnits, hy]
    rw [hEq]
    exact hProfile.const_mul z
  have hInt (γ : Gamma S) : Integrable (onUnits (w γ)) m := (hSignedInt γ).restrict
  have hRotNorm (y : S.FSˣ) : ‖rotated R u y‖ ≤ rotatedAbs R u y := by
    calc
      ‖rotated R u y‖ =
          ‖∑ ℓ : Fin (R.rotated u).J,
            (∏ v : S.Sf, (R.rotated u).ff ℓ v ((y : S.FS).1 v)) *
              ∏ a : InfinitePlace F, (R.rotated u).fc ℓ a ((y : S.FS).2 a)‖ := by
        simpa only [rotated, Theta.sumProd] using congrArg norm (R.rotated_eq u y)
      _ ≤ ∑ ℓ : Fin (R.rotated u).J,
          ‖(∏ v : S.Sf, (R.rotated u).ff ℓ v ((y : S.FS).1 v)) *
            ∏ a : InfinitePlace F, (R.rotated u).fc ℓ a ((y : S.FS).2 a)‖ :=
        norm_sum_le _ _
      _ = rotatedAbs R u y := by simp only [rotatedAbs, norm_mul, norm_prod]
  have hBnorm (y : S.FSˣ) : ‖bCut (Bd := Bd) y‖ ≤ 1 := by
    unfold bCut
    split_ifs <;> simp
  have hLinvNorm (y : S.FSˣ) : ‖(Lvalue R u y)⁻¹‖ = 1 := by
    rw [norm_inv]
    have hLnorm : ‖Lvalue R u y‖ = 1 := by
      simpa only [Lvalue] using (R.chars.L u).unitary y
    rw [hLnorm, inv_one]
  have hCocNorm (γ : Gamma S) (y : S.FSˣ) :
      ‖sCocycle (D := D) (H := H) (S.diagU ((γ.1 : Fˣ) * ν)) y⁻¹‖ = 1 := by
    unfold sCocycle
    rw [← R.pairing.pair_eq, norm_pow, R.pairing.unitary]
    norm_num
  have hDom (γ : Gamma S) (y : S.FS) :
      ‖onUnits (w γ) y‖ ≤ (onUnits (major γ) y).re := by
    by_cases hy : IsUnit y
    · simp only [onUnits, dif_pos hy, w, major, norm_mul,
        hLinvNorm, hCocNorm, mul_one, Complex.ofReal_re]
      calc
        ‖bCut (Bd := Bd) hy.unit‖ *
            ‖rotated R u (S.diagU ((γ.1 : Fˣ) * ν) / hy.unit)‖ ≤
            1 * ‖rotated R u (S.diagU ((γ.1 : Fˣ) * ν) / hy.unit)‖ :=
          mul_le_mul_of_nonneg_right (hBnorm hy.unit) (norm_nonneg _)
        _ = ‖rotated R u (S.diagU ((γ.1 : Fˣ) * ν) / hy.unit)‖ := one_mul _
        _ ≤ rotatedAbs R u (S.diagU ((γ.1 : Fˣ) * ν) / hy.unit) := hRotNorm _
    · simp [onUnits, hy]
  have hLe (γ : Gamma S) :
      (∫ y, ‖onUnits (w γ) y‖ ∂m) ≤ (∫ y, onUnits (major γ) y ∂m).re := by
    calc
      _ ≤ ∫ y, (onUnits (major γ) y).re ∂m :=
        integral_mono_ae (hInt γ).norm (hAbs.1 γ).re
          (Filter.Eventually.of_forall (hDom γ))
      _ = _ := integral_re (hAbs.1 γ)
  have hNonneg (γ : Gamma S) : 0 ≤ ∫ y, ‖onUnits (w γ) y‖ ∂m :=
    integral_nonneg (fun y => norm_nonneg _)
  have hs : Summable (fun γ => ∫ y, ‖onUnits (w γ) y‖ ∂m) :=
    Summable.of_nonneg_of_le hNonneg hLe hAbs.2.1
  refine ⟨hInt, hs, ?_⟩
  calc
    _ ≤ ∑' γ, (∫ y, onUnits (major γ) y ∂m).re := hs.tsum_le_tsum hLe hAbs.2.1
    _ = _ := hAbs.2.2.1


end Reflection

end ArtinPrimitiveRoots.A2
