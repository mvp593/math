import ArtinPrimitiveRoots.A2.Reflection.MissingPart033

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
theorem reflectionAux_rf_S_orbit_multiplier
    (R : ReflectionSetup D S H Bd A ϑ bc μ v0)
    (u : UnitSix S) (γ : Gamma S) (ν : Fˣ) (y : S.FSˣ) :
    bCut (Bd := Bd) y * (Lvalue R u y)⁻¹ *
      sCocycle (D := D) (H := H) (S.diagU ((γ.1 : Fˣ) * ν)) y⁻¹ =
    (Lvalue R u (S.diagU ν))⁻¹ *
      (if cls (S.diagU ν) * (cls (S.diagU ((γ.1 : Fˣ) * ν) / y))⁻¹ ∈ Bd.B then 1 else 0) *
      R.pairing.pair (cls (S.diagU ν)) (cls (S.diagU ((γ.1 : Fˣ) * ν) / y)) ^ 2 *
      Lvalue R u (S.diagU ((γ.1 : Fˣ) * ν) / y) := by
  classical
  let x : S.FSˣ := S.diagU ((γ.1 : Fˣ) * ν)
  obtain ⟨ε, hε⟩ := γ.property
  have hεpow : ε ^ (6 : ℕ) = γ.1 := hε
  have hγF : (γ.1 : Fˣ) = (ε : Fˣ) ^ (6 : ℕ) := by
    simpa only [SubgroupClass.coe_pow] using
      congrArg (fun z : S.US => (z : Fˣ)) hεpow.symm
  have hγclass : cls (S.diagU (γ.1 : Fˣ)) = 1 := by
    have hmem : S.diagU (γ.1 : Fˣ) ∈ (powMonoidHom 6 : S.FSˣ →* S.FSˣ).range := by
      refine ⟨S.diagU (ε : Fˣ), ?_⟩
      change (S.diagU (ε : Fˣ)) ^ (6 : ℕ) = S.diagU (γ.1 : Fˣ)
      rw [hγF, map_pow]
    exact (QuotientGroup.eq_one_iff (S.diagU (γ.1 : Fˣ))).2 hmem
  have hxclass : cls x = cls (S.diagU ν) := by
    calc
      cls x = cls (S.diagU (γ.1 : Fˣ)) * cls (S.diagU ν) := by
        simp only [x, map_mul, cls, QuotientGroup.mk_mul]
      _ = cls (S.diagU ν) := by
        rw [hγclass]
        exact one_mul (cls (S.diagU ν))
  have hyclass : cls y = cls (S.diagU ν) * (cls (x / y))⁻¹ := by
    calc
      cls y = cls (x / (x / y)) := by simp
      _ = cls x * (cls (x / y))⁻¹ := by
        simp only [cls, QuotientGroup.mk_div, QuotientGroup.mk_mul,
          QuotientGroup.mk_inv, div_eq_mul_inv]
      _ = _ := by rw [hxclass]
  have hLγ : (R.chars.L u).L (S.diagU (γ.1 : Fˣ)) = 1 :=
    (R.chars.L u).trivial_US (γ.1 : S.US) (γ.1 : S.US).property
  have hLx : (R.chars.L u).L x = (R.chars.L u).L (S.diagU ν) := by
    simp only [x, map_mul, hLγ, one_mul]
  have hLunits : ((R.chars.L u).L y)⁻¹ =
      ((R.chars.L u).L (S.diagU ν))⁻¹ * (R.chars.L u).L (x / y) := by
    rw [map_div, hLx]
    simp [div_eq_mul_inv, mul_assoc]
  have hLfact : (Lvalue R u y)⁻¹ =
      (Lvalue R u (S.diagU ν))⁻¹ * Lvalue R u (x / y) := by
    have h := congrArg (fun z : ℂˣ => (z : ℂ)) hLunits
    simpa only [Lvalue, Units.val_inv_eq_inv_val, Units.val_mul] using h
  have hHSmul (a b c : S.FSˣ) :
      S.HS H a (b * c) = S.HS H a b * S.HS H a c := by
    simp only [SData.HS, map_mul, H.mul_right, Finset.prod_mul_distrib]
  have hHSself : (S.HS H x x) ^ (2 : ℕ) = 1 := by
    simp only [pow_two, SData.HS]
    rw [← Finset.prod_mul_distrib]
    apply Finset.prod_eq_one
    intro v hv
    exact H.skew v.1 (S.compU v x) (S.compU v x)
  have hσself : D.σ0 (((S.HS H x x : Fˣ) : F)) ^ (2 : ℕ) = 1 := by
    have h := congrArg (fun z : rootsOfUnity 6 F => D.σ0 (((z : Fˣ) : F))) hHSself
    simpa using h
  have hHSz : S.HS H x (x / y) = S.HS H x x * S.HS H x y⁻¹ := by
    simpa only [div_eq_mul_inv] using hHSmul x x y⁻¹
  have hσz : D.σ0 (((S.HS H x (x / y) : Fˣ) : F)) =
      D.σ0 (((S.HS H x x : Fˣ) : F)) * D.σ0 (((S.HS H x y⁻¹ : Fˣ) : F)) := by
    have h := congrArg (fun z : rootsOfUnity 6 F => D.σ0 (((z : Fˣ) : F))) hHSz
    simpa using h
  have hpair : R.pairing.pair (cls (S.diagU ν)) (cls (x / y)) =
      D.σ0 (((S.HS H x (x / y) : Fˣ) : F)) := by
    rw [← hxclass]
    exact R.pairing.pair_eq x (x / y)
  have hcocycle : sCocycle (D := D) (H := H) x y⁻¹ =
      R.pairing.pair (cls (S.diagU ν)) (cls (x / y)) ^ (2 : ℕ) := by
    rw [hpair, hσz, mul_pow, hσself, one_mul]
    rfl
  change bCut (Bd := Bd) y * (Lvalue R u y)⁻¹ * sCocycle (D := D) (H := H) x y⁻¹ =
    (Lvalue R u (S.diagU ν))⁻¹ *
      (if cls (S.diagU ν) * (cls (x / y))⁻¹ ∈ Bd.B then 1 else 0) *
      R.pairing.pair (cls (S.diagU ν)) (cls (x / y)) ^ 2 * Lvalue R u (x / y)
  rw [hLfact, hcocycle]
  unfold bCut
  rw [hyclass]
  ring

theorem reflectionAux_rf_S_profile_integral
    (R : ReflectionSetup D S H Bd A ϑ bc μ v0)
    (u : UnitSix S) (κ : S.V) (l : ℝ) (hl : 0 < l) :
    let m : S.FSˣ → ℂ := fun y =>
      (if κ * (cls y)⁻¹ ∈ Bd.B then 1 else 0) *
        R.pairing.pair κ (cls y) ^ 2 * Lvalue R u y
    Integrable (onUnits (fun y => m y * rotated R u y)) (R.sheets.sheet l) ∧
      sheetIntegral R l (fun y => m y * rotated R u y) =
        ∑ ℓ : Fin (R.rotated u).J, profileH R u κ ℓ l := by
  classical
  let m : S.FSˣ → ℂ := fun y =>
    (if κ * (cls y)⁻¹ ∈ Bd.B then 1 else 0) *
      R.pairing.pair κ (cls y) ^ 2 * Lvalue R u y
  change Integrable (onUnits (fun y => m y * rotated R u y)) (R.sheets.sheet l) ∧
    sheetIntegral R l (fun y => m y * rotated R u y) =
      ∑ ℓ : Fin (R.rotated u).J, profileH R u κ ℓ l
  let b : S.V → ℂ := fun x =>
    (if κ * x⁻¹ ∈ Bd.B then 1 else 0) * R.pairing.pair κ x ^ 2
  have hb : ∀ x, ‖b x‖ ≤ 1 := by
    intro x
    by_cases hx : κ * x⁻¹ ∈ Bd.B <;> simp [b, hx, R.pairing.unitary κ x]
  have hm : Theta.SheetMultiplier S (onUnits m) := by
    refine ⟨R.chars.L u, 1, b, ⟨1, hb⟩, ?_⟩
    intro y
    have hunit : IsUnit (y : S.FS) := Units.isUnit y
    have hunit_eq : hunit.unit = y := by
      apply Units.ext
      exact hunit.unit_spec
    change (if h : IsUnit (y : S.FS) then m h.unit else 0) =
      (((R.chars.L u).L y : ℂˣ) : ℂ) ^ (1 : ℤ) * b (cls y)
    rw [dif_pos hunit, hunit_eq]
    by_cases hy : κ * (cls y)⁻¹ ∈ Bd.B
    · simp [m, b, Lvalue, hy, mul_comm, mul_left_comm]
    · simp [m, b, Lvalue, hy]
  let tensor : Fin (R.rotated u).J → S.FSˣ → ℂ := fun ℓ y =>
    m y * (∏ v : S.Sf, (R.rotated u).ff ℓ v ((y : S.FS).1 v)) *
      ∏ w : InfinitePlace F, (R.rotated u).fc ℓ w ((y : S.FS).2 w)
  have hTensor (ℓ : Fin (R.rotated u).J) :
      Integrable (onUnits (tensor ℓ)) (R.sheets.sheet l) :=
    a2_bridge_ANALYSIS_tensor (G := R.sheets) R.T.δ R.T.δ_pos
      (R.rotated u).J (R.rotated u).ff (R.rotated u).fc
      (R.rotated u).finite_bound (R.rotated u).complex_bound m hm ℓ l hl
  have hSum : onUnits (fun y => m y * rotated R u y) =
      fun y => ∑ ℓ : Fin (R.rotated u).J, onUnits (tensor ℓ) y := by
    funext y
    by_cases hy : IsUnit y
    · simp only [onUnits, dif_pos hy, tensor]
      rw [show rotated R u hy.unit =
        Theta.sumProd S (R.rotated u).J (R.rotated u).ff (R.rotated u).fc
          (hy.unit : S.FS) from R.rotated_eq u hy.unit]
      simp only [Theta.sumProd, Finset.mul_sum, mul_assoc]
    · simp [onUnits, hy]
  constructor
  · rw [hSum]
    exact integrable_finsetSum Finset.univ (fun ℓ _ => hTensor ℓ)
  · unfold sheetIntegral
    rw [hSum, integral_finsetSum Finset.univ (fun ℓ _ => hTensor ℓ)]
    rfl

theorem reflectionAux_rf_S_profile_pullback
    (R : ReflectionSetup D S H Bd A ϑ bc μ v0)
    (u : UnitSix S) (ν : Fˣ) (l : ℝ) (hl : 0 < l) :
    let κ : S.V := cls (S.diagU ν)
    let g : S.FSˣ → ℂ := fun y =>
      (if κ * (cls y)⁻¹ ∈ Bd.B then 1 else 0) *
        R.pairing.pair κ (cls y) ^ 2 * Lvalue R u y * rotated R u y
    Integrable (onUnits (fun y => g (S.diagU ν / y))) (R.sheets.sheet l) ∧
      sheetIntegral R l (fun y => g (S.diagU ν / y)) =
        ∑ ℓ : Fin (R.rotated u).J,
          profileH R u κ ℓ (S.absS (S.diagU ν : S.FS) / l) := by
  classical
  let κ : S.V := cls (S.diagU ν)
  let g : S.FSˣ → ℂ := fun y =>
    (if κ * (cls y)⁻¹ ∈ Bd.B then 1 else 0) *
      R.pairing.pair κ (cls y) ^ 2 * Lvalue R u y * rotated R u y
  change Integrable (onUnits (fun y => g (S.diagU ν / y))) (R.sheets.sheet l) ∧
    sheetIntegral R l (fun y => g (S.diagU ν / y)) =
      ∑ ℓ : Fin (R.rotated u).J,
        profileH R u κ ℓ (S.absS (S.diagU ν : S.FS) / l)
  have hnorm : 0 < S.absS (S.diagU ν : S.FS) :=
    (a2_bridge_NORM D S).2.2.1 (S.diagU ν)
  have hprofile := reflectionAux_rf_S_profile_integral R u κ
    (S.absS (S.diagU ν : S.FS) / l) (div_pos hnorm hl)
  change Integrable (onUnits g)
      (R.sheets.sheet (S.absS (S.diagU ν : S.FS) / l)) ∧
    sheetIntegral R (S.absS (S.diagU ν : S.FS) / l) g =
      ∑ ℓ : Fin (R.rotated u).J,
        profileH R u κ ℓ (S.absS (S.diagU ν : S.FS) / l) at hprofile
  have htranslate := a2_bridge_SHEET_transport (G := R.sheets)
    l⁻¹ (inv_pos.mpr hl) (S.diagU ν) g
      (by simpa only [div_eq_mul_inv] using hprofile.1)
  have hinvert := a2_bridge_SHEET_inversion (G := R.sheets) l hl
    (fun y => g (S.diagU ν * y)) htranslate.1
  constructor
  · simpa only [div_eq_mul_inv] using hinvert.1
  · calc
      sheetIntegral R l (fun y => g (S.diagU ν / y)) =
          bridgeSheetIntegral R.sheets l⁻¹ (fun y => g (S.diagU ν * y)) := by
        simpa only [sheetIntegral, bridgeSheetIntegral, div_eq_mul_inv] using hinvert.2
      _ = sheetIntegral R (S.absS (S.diagU ν : S.FS) / l) g := by
        simpa only [sheetIntegral, bridgeSheetIntegral, div_eq_mul_inv] using htranslate.2
      _ = ∑ ℓ : Fin (R.rotated u).J,
          profileH R u κ ℓ (S.absS (S.diagU ν : S.FS) / l) := hprofile.2


end Reflection

end ArtinPrimitiveRoots.A2
