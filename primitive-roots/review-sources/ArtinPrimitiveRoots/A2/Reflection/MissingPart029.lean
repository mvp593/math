import ArtinPrimitiveRoots.A2.Reflection.MissingPart028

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
/-- lem:reflection-local-Weyl, 04:339-431. The three power ranges and zero digit are separate. -/
theorem lem_reflection_local_Weyl :
  ∀ v, v ∉ S.Sf → ∀ j : Fin 6, ∀ e : ℤ, ∀ t : (v.adicCompletion F)ˣ,
    (t : v.adicCompletion F) ∈ v.adicCompletionIntegers F →
    ((t⁻¹ : (v.adicCompletion F)ˣ) : v.adicCompletion F) ∈ v.adicCompletionIntegers F →
    (e < 0 → localR R v j e t = 0) ∧
    (0 ≤ e → localR R v j e t = localW R v e * localChi D v t ^ (4 + 2 * e) *
      ∑ᶠ x : 𝓞 F ⧸ v.asIdeal, if x = 0 then 0 else
        maskAlpha D A v (primeGen R v) j x * chi D v (algebraMap (𝓞 F) F x.out) ^ 4 *
          A.ψ v (((toLoc v (primeGen R v) ^ (e - 1) * t : (v.adicCompletion F)ˣ) : _) /
            algebraMap F _ (algebraMap (𝓞 F) F x.out))) ∧
    (j = 1 → 0 < e → localR R v j e t = 0) ∧
    (j = 1 → e = 0 → localR R v j e t = localOmega R v * localChi D v t) ∧
    ‖localOmega R v‖ = 1 ∧ ‖localR R v j 0 t‖ ≤ 1 ∧
    (0 < e → ‖localR R v j e t‖ ≤ qI v.asIdeal ^ (1 / 2 : ℝ) * ‖localW R v e‖) ∧
    (0 ≤ e → localR R v j e t = localR R v j e 1 * localChi D v t ^ localB j e.toNat) ∧
    (0 < e → j ≠ 4 → localR R v j e 1 = 0) ∧
    (0 ≤ e → e % 3 = 2 → localR R v j e 1 = 0) := by
  classical
  intro v hv j e t ht htinv
  letI := ArtinPrimitiveRoots.A2.bridgeResidueField v
  letI := ArtinPrimitiveRoots.A2.bridgeResidueFintype v
  have htLoc : ArtinPrimitiveRoots.A1.Theta.IsLocUnit v t := ⟨ht, htinv⟩
  have hOneLoc : ArtinPrimitiveRoots.A1.Theta.IsLocUnit v (1 : (v.adicCompletion F)ˣ) := by
    constructor <;> simp [HeightOneSpectrum.mem_adicCompletionIntegers]
  have hpgen : S.IsGen (primeGen R v : F) v.asIdeal := by
    simpa [primeGen, hv, R.exterior.prime_val] using
      (bc.gen_spec (R.exterior.prime v hv)).1
  obtain ⟨_, ⟨χ, hχorder, hχval⟩, ⟨ψ, hψprim, hψval⟩⟩ :=
    ArtinPrimitiveRoots.A2.a2_bridge_FINITE_CHAR D S A v hv (primeGen R v) hpgen
  let SB := ArtinPrimitiveRoots.A2.a2_bridge_SYMBOL D S
  have hlocalChiNorm : ‖localChi D v t‖ = 1 := SB.localChi_norm v hv t htLoc
  have htau (j' : Fin 6) :
      maskTau D A v (primeGen R v) j' = gaussSum (χ ^ (-(j'.1 : ℤ))) ψ :=
    reflectionAux_rf_local_maskTau_gaussSum D S A v (primeGen R v) χ ψ hχval hψval j'
  have hnormCard : Fintype.card (𝓞 F ⧸ v.asIdeal) = Ideal.absNorm v.asIdeal := by
    rw [Ideal.absNorm_apply, Submodule.cardQuot_apply, Nat.card_eq_fintype_card]
  have hphaseSum (he : 0 < e) (u : (v.adicCompletion F)ˣ)
      (hu : ArtinPrimitiveRoots.A1.Theta.IsLocUnit v u) :
      (∑ᶠ x : 𝓞 F ⧸ v.asIdeal, if x = 0 then 0 else
        maskAlpha D A v (primeGen R v) j x * chi D v
          (algebraMap (𝓞 F) F x.out) ^ 4 *
          A.ψ v (((toLoc v (primeGen R v) ^ (e - 1) * u :
            (v.adicCompletion F)ˣ) : _) /
              algebraMap F _ (algebraMap (𝓞 F) F x.out))) =
      ∑ᶠ x : 𝓞 F ⧸ v.asIdeal, if x = 0 then 0 else
        maskAlpha D A v (primeGen R v) j x * chi D v
          (algebraMap (𝓞 F) F x.out) ^ 4 := by
    let f : (𝓞 F ⧸ v.asIdeal) → ℂ := fun x => if x = 0 then 0 else
      maskAlpha D A v (primeGen R v) j x * chi D v
        (algebraMap (𝓞 F) F x.out) ^ 4 *
        A.ψ v (((toLoc v (primeGen R v) ^ (e - 1) * u :
          (v.adicCompletion F)ˣ) : _) /
            algebraMap F _ (algebraMap (𝓞 F) F x.out))
    let g : (𝓞 F ⧸ v.asIdeal) → ℂ := fun x => if x = 0 then 0 else
      maskAlpha D A v (primeGen R v) j x * chi D v
        (algebraMap (𝓞 F) F x.out) ^ 4
    have hf := ArtinPrimitiveRoots.A2.a2_bridge_FINITE_CHAR_finsum v f
    have hg := ArtinPrimitiveRoots.A2.a2_bridge_FINITE_CHAR_finsum v g
    calc
      (∑ᶠ x, f x) = ∑ x, f x := hf
      _ = ∑ x, g x := by
        apply Finset.sum_congr rfl
        intro x _
        by_cases hx : x = 0
        · simp [f, g, hx]
        · simp only [f, g, if_neg hx]
          rw [reflectionAux_rf_localWeyl_positive_phase R v hv e he u hu x hx]
          simp
      _ = ∑ᶠ x, g x := hg.symm
  have hv6 : (6 : 𝓞 F) ∉ v.asIdeal := by
    intro h6
    exact hv (S.over6 v h6)
  obtain ⟨a, ha, hcloseT⟩ := reflectionAux_rf_localChi_has_approximant D v hv6 t htLoc
  let aF : F := algebraMap (𝓞 F) F a
  let τ : 𝓞 F ⧸ v.asIdeal := residue v aF
  have hτeq : τ = Ideal.Quotient.mk v.asIdeal a := by
    simpa [τ, aF] using SB.residue_algebraMap v a
  have hτne : τ ≠ 0 := by
    intro hzero
    apply ha
    exact (Ideal.Quotient.eq_zero_iff_mem).1 (hτeq.symm.trans hzero)
  have hlocalChiA : localChi D v t = chi D v aF :=
    SB.localChi_approximant v hv t htLoc a ha hcloseT
  have hresτ (x : 𝓞 F ⧸ v.asIdeal) : residue v
      (algebraMap (𝓞 F) F x.out) = x := by
    simpa using SB.residue_algebraMap v x.out
  have hchiTau : χ τ = localChi D v t := by
    have hresTauNe : residue v (algebraMap (𝓞 F) F τ.out) ≠ 0 := by
      rw [hresτ]
      exact hτne
    have hresSame : residue v (algebraMap (𝓞 F) F τ.out) = residue v aF := by
      rw [hresτ]
    calc
      χ τ = chiPow D v (algebraMap (𝓞 F) F τ.out) 1 := hχval τ
      _ = chi D v (algebraMap (𝓞 F) F τ.out) := by
        rw [SB.chiPow_nonzero v _ 1 hresTauNe]
        simp
      _ = chi D v aF := SB.chi_congr v _ _ hresSame
      _ = localChi D v t := hlocalChiA.symm
  have hlocalChiSix : localChi D v t ^ (6 : ℕ) = 1 :=
    SB.localChi_six v hv t htLoc
  let phi : (𝓞 F ⧸ v.asIdeal) → (𝓞 F ⧸ v.asIdeal) :=
    reflectionAux_rf_localResidueInversion τ
  have hphiInvol : Function.Involutive phi := reflectionAux_rf_localResidueInversion_involutive τ hτne
  have hphiBij : Function.Bijective phi := hphiInvol.bijective
  have hphi0 : phi 0 = 0 := by
    change (if h : (0 : 𝓞 F ⧸ v.asIdeal) = 0 then 0 else τ / 0) = 0
    exact if_pos (show (0 : 𝓞 F ⧸ v.asIdeal) = 0 by rfl)
  have hphiProduct (x : 𝓞 F ⧸ v.asIdeal) (hx : x ≠ 0) : phi x * x = τ := by
    have hphiX : phi x = τ / x := by
      change (if h : x = 0 then 0 else τ / x) = τ / x
      exact if_neg hx
    rw [hphiX]
    exact div_mul_cancel₀ τ hx
  have hchiEval (x : 𝓞 F ⧸ v.asIdeal) (hx : x ≠ 0) :
      chi D v (algebraMap (𝓞 F) F x.out) = χ x := by
    have hresne : residue v (algebraMap (𝓞 F) F x.out) ≠ 0 := by
      rw [hresτ x]
      exact hx
    calc
      chi D v (algebraMap (𝓞 F) F x.out) =
          chiPow D v (algebraMap (𝓞 F) F x.out) 1 := by
            rw [SB.chiPow_nonzero v _ 1 hresne]
            simp
      _ = (χ ^ (1 : ℤ)) x :=
        (reflectionAux_rf_local_mulchar_zpow_eval D S v χ hχval (1 : ℤ) x).symm
      _ = χ x := by simp
  have hchiMinus3 (y : 𝓞 F ⧸ v.asIdeal) (hy : y ≠ 0) :
      (χ y) ^ (-(3 : ℤ)) = (χ ^ (-(3 : ℤ))) y := by
    have hyresne : residue v (algebraMap (𝓞 F) F y.out) ≠ 0 := by
      rw [hresτ y]
      exact hy
    calc
      (χ y) ^ (-(3 : ℤ)) =
          chi D v (algebraMap (𝓞 F) F y.out) ^ (-(3 : ℤ)) := by rw [hchiEval y hy]
      _ = chiPow D v (algebraMap (𝓞 F) F y.out) (-(3 : ℤ)) :=
        (SB.chiPow_nonzero v _ _ hyresne).symm
      _ = (χ ^ (-(3 : ℤ))) y :=
        (reflectionAux_rf_local_mulchar_zpow_eval D S v χ hχval (-(3 : ℤ)) y).symm
  have hphaseZero (x : 𝓞 F ⧸ v.asIdeal) (hx : x ≠ 0) :
      A.ψ v ((((toLoc v (primeGen R v))⁻¹ * t : (v.adicCompletion F)ˣ) : _) /
        algebraMap F _ (algebraMap (𝓞 F) F x.out)) = ψ (phi x) := by
    have hxrep : x.out ∉ v.asIdeal := reflectionAux_rf_local_residue_not_mem D S v x hx
    let xF : F := algebraMap (𝓞 F) F x.out
    have hxFne : xF ≠ 0 := by
      intro hzero
      have hxval : v.valuation F xF = 1 := reflectionAux_rf_local_residue_val_one D S v x hx
      rw [hzero] at hxval
      norm_num at hxval
    let xu : Fˣ := Units.mk0 xF hxFne
    let xLoc : (v.adicCompletion F)ˣ := toLoc v xu
    have hxLocMap : (xLoc : v.adicCompletion F) =
        algebraMap F (v.adicCompletion F) xF := by
      change algebraMap F (v.adicCompletion F) (xu : F) = _
      simp [xu]
    have hxLocVal : Valued.v (xLoc : v.adicCompletion F) = 1 := by
      calc
        Valued.v (xLoc : v.adicCompletion F) =
            Valued.v (algebraMap F (v.adicCompletion F) xF) := by rw [hxLocMap]
        _ = v.valuation F xF := v.valuedAdicCompletion_eq_valuation' xF
        _ = 1 := reflectionAux_rf_local_residue_val_one D S v x hx
    have hxLocUnit : ArtinPrimitiveRoots.A1.Theta.IsLocUnit v xLoc := by
      constructor
      · rw [HeightOneSpectrum.mem_adicCompletionIntegers, hxLocVal]
      · rw [HeightOneSpectrum.mem_adicCompletionIntegers]
        have hinv : Valued.v
            (((xLoc⁻¹ : (v.adicCompletion F)ˣ) : v.adicCompletion F)) = 1 := by
          simp [Units.val_inv_eq_inv_val, hxLocVal]
        rw [hinv]
    let u : (v.adicCompletion F)ˣ := t / xLoc
    have huLoc : ArtinPrimitiveRoots.A1.Theta.IsLocUnit v u := by
      change u ∈ reflectionAux_rf_localUnitSubgroup v
      exact Subgroup.div_mem _ htLoc hxLocUnit
    obtain ⟨b, hb, hcloseU⟩ := reflectionAux_rf_localChi_has_approximant D v hv6 u huLoc
    have hresProduct := reflectionAux_rf_local_residue_t_mul_digit R v hv x hx xF rfl
      xLoc hxLocMap hxLocVal t u rfl a ha hcloseT b hb hcloseU
    have hbQne : (Ideal.Quotient.mk v.asIdeal b : 𝓞 F ⧸ v.asIdeal) ≠ 0 := by
      simpa only [ne_eq, Ideal.Quotient.eq_zero_iff_mem] using hb
    have hphiEq := reflectionAux_rf_localResidueInversion_of_mul_eq τ hτne x hx
      (Ideal.Quotient.mk v.asIdeal b) hbQne hresProduct
    calc
      A.ψ v ((((toLoc v (primeGen R v))⁻¹ * t : (v.adicCompletion F)ˣ) : _) /
          algebraMap F _ (algebraMap (𝓞 F) F x.out)) =
          A.ψ v ((((toLoc v (primeGen R v))⁻¹ * t : (v.adicCompletion F)ˣ) : _) /
            algebraMap F _ xF) := by rfl
      _ = ψ (Ideal.Quotient.mk v.asIdeal b) :=
        reflectionAux_rf_local_inverse_phase_residue R v hv xF xLoc hxLocMap t u rfl b hb hcloseU
          ψ hψval
      _ = ψ (phi x) := by rw [hphiEq]
  have hphaseOne (x : 𝓞 F ⧸ v.asIdeal) (hx : x ≠ 0) :
      A.ψ v ((((toLoc v (primeGen R v))⁻¹ * (1 : (v.adicCompletion F)ˣ) :
        (v.adicCompletion F)ˣ) : _) /
          algebraMap F _ (algebraMap (𝓞 F) F x.out)) = ψ (x⁻¹) := by
    have hxrep : x.out ∉ v.asIdeal := reflectionAux_rf_local_residue_not_mem D S v x hx
    let xF : F := algebraMap (𝓞 F) F x.out
    have hxFne : xF ≠ 0 := by
      intro hzero
      have hxval : v.valuation F xF = 1 := reflectionAux_rf_local_residue_val_one D S v x hx
      rw [hzero] at hxval
      norm_num at hxval
    let xu : Fˣ := Units.mk0 xF hxFne
    let xLoc : (v.adicCompletion F)ˣ := toLoc v xu
    have hxLocMap : (xLoc : v.adicCompletion F) = algebraMap F _ xF := by
      change algebraMap F (v.adicCompletion F) (xu : F) = _
      simp [xu]
    have hxLocVal : Valued.v (xLoc : v.adicCompletion F) = 1 := by
      calc
        Valued.v (xLoc : v.adicCompletion F) =
            Valued.v (algebraMap F (v.adicCompletion F) xF) := by rw [hxLocMap]
        _ = v.valuation F xF := v.valuedAdicCompletion_eq_valuation' xF
        _ = 1 := reflectionAux_rf_local_residue_val_one D S v x hx
    have hxLocUnit : ArtinPrimitiveRoots.A1.Theta.IsLocUnit v xLoc := by
      constructor
      · rw [HeightOneSpectrum.mem_adicCompletionIntegers, hxLocVal]
      · rw [HeightOneSpectrum.mem_adicCompletionIntegers]
        have hinv : Valued.v
            (((xLoc⁻¹ : (v.adicCompletion F)ˣ) : v.adicCompletion F)) = 1 := by
          simp [Units.val_inv_eq_inv_val, hxLocVal]
        rw [hinv]
    let u : (v.adicCompletion F)ˣ := (1 : (v.adicCompletion F)ˣ) / xLoc
    have huLoc : ArtinPrimitiveRoots.A1.Theta.IsLocUnit v u := by
      change u ∈ reflectionAux_rf_localUnitSubgroup v
      exact Subgroup.div_mem _ hOneLoc hxLocUnit
    obtain ⟨b, hb, hcloseU⟩ := reflectionAux_rf_localChi_has_approximant D v hv6 u huLoc
    have h1not : (1 : 𝓞 F) ∉ v.asIdeal := by
      intro hmem
      exact v.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem v.asIdeal hmem isUnit_one)
    have hcloseOne : Valued.v
        ((1 : v.adicCompletion F) - algebraMap F _ (algebraMap (𝓞 F) F 1)) < 1 := by
      simp
    have hresProduct := reflectionAux_rf_local_residue_t_mul_digit R v hv x hx xF rfl
      xLoc hxLocMap hxLocVal 1 u rfl 1 h1not hcloseOne b hb hcloseU
    have hresOne : residue v (algebraMap (𝓞 F) F (1 : 𝓞 F)) = 1 := by
      simpa using SB.residue_algebraMap v (1 : 𝓞 F)
    have hresB : Ideal.Quotient.mk v.asIdeal b * x = 1 := by
      rw [hresOne] at hresProduct
      exact hresProduct
    have hBInv : Ideal.Quotient.mk v.asIdeal b = x⁻¹ := by
      exact (mul_eq_one_iff_eq_inv₀ hx).1 hresB
    calc
      A.ψ v ((((toLoc v (primeGen R v))⁻¹ * (1 : (v.adicCompletion F)ˣ) :
          (v.adicCompletion F)ˣ) : _) /
            algebraMap F _ (algebraMap (𝓞 F) F x.out)) =
          ψ (Ideal.Quotient.mk v.asIdeal b) := by
            simpa [xF, u] using
              (reflectionAux_rf_local_inverse_phase_residue R v hv xF xLoc hxLocMap 1 u rfl
                b hb hcloseU ψ hψval)
      _ = ψ (x⁻¹) := by rw [hBInv]
  have hphiScale (y : 𝓞 F ⧸ v.asIdeal) (hy : y ≠ 0) :
      phi (τ * y) = y⁻¹ := by
    have hxy : τ * y ≠ 0 := mul_ne_zero hτne hy
    have hprod := hphiProduct (τ * y) hxy
    have hprod' : (phi (τ * y) * y) * τ = 1 * τ := by
      calc
        (phi (τ * y) * y) * τ = phi (τ * y) * (y * τ) := by ac_rfl
        _ = phi (τ * y) * (τ * y) := by rw [mul_comm y τ]
        _ = τ := hprod
        _ = 1 * τ := by simp
    have hmul : phi (τ * y) * y = 1 := mul_right_cancel₀ hτne hprod'
    exact (mul_eq_one_iff_eq_inv₀ hy).1 hmul
  have hpSpec : S.IsGen (primeGen R v : F) v.asIdeal ∧ Bd.Allowed (primeGen R v) := by
    have h := bc.gen_spec (R.exterior.prime v hv)
    simpa [primeGen, hv, R.exterior.prime_val] using h
  have hmaskFourierOne (k : Fin 6) :
      (∑ᶠ x : 𝓞 F ⧸ v.asIdeal,
        maskAlpha D A v (primeGen R v) k x * maskPhase A v (primeGen R v) 1 x) = 1 := by
    have h := ArtinPrimitiveRoots.A2.rf_mask_identity D S H Bd A v hv
      (primeGen R v) hpSpec k (1 : 𝓞 F ⧸ v.asIdeal)
    have hresOne : residue v (algebraMap (𝓞 F) F
        (1 : 𝓞 F ⧸ v.asIdeal).out) = 1 := hresτ 1
    have hresOneNe : residue v (algebraMap (𝓞 F) F
        (1 : 𝓞 F ⧸ v.asIdeal).out) ≠ 0 := by rw [hresOne]; norm_num
    have hχone : χ (1 : 𝓞 F ⧸ v.asIdeal) = 1 := MulChar.map_one χ
    have hχpowone : chiPow D v
        (algebraMap (𝓞 F) F (1 : 𝓞 F ⧸ v.asIdeal).out) 1 = 1 :=
      (hχval 1).symm.trans hχone
    have hchiRepOne : chi D v
        (algebraMap (𝓞 F) F (1 : 𝓞 F ⧸ v.asIdeal).out) = 1 := by
      calc
        _ = chiPow D v
            (algebraMap (𝓞 F) F (1 : 𝓞 F ⧸ v.asIdeal).out) 1 := by
              rw [SB.chiPow_nonzero v _ 1 hresOneNe]
              simp
        _ = 1 := hχpowone
    have hχpow : chiPow D v
        (algebraMap (𝓞 F) F (1 : 𝓞 F ⧸ v.asIdeal).out) (k.1 : ℤ) = 1 := by
      calc
        _ = chi D v (algebraMap (𝓞 F) F (1 : 𝓞 F ⧸ v.asIdeal).out) ^ (k.1 : ℤ) :=
          SB.chiPow_nonzero v _ _ hresOneNe
        _ = 1 := by rw [hchiRepOne]; simp
    rw [hχpow] at h
    simpa using h
  have hOmegaRatio : localOmega R v =
      maskTau D A v (primeGen R v) 3 / maskTau D A v (primeGen R v) 1 := by
    unfold localOmega
    rw [reflectionAux_rf_localOmega_numerator_maskTau R v hv ψ hψval]
  have hchiZpowEval (n : ℤ) (y : 𝓞 F ⧸ v.asIdeal) (hy : y ≠ 0) :
      (χ ^ n) y = (χ y) ^ n := by
    have hyresne : residue v (algebraMap (𝓞 F) F y.out) ≠ 0 := by
      rw [hresτ y]
      exact hy
    calc
      (χ ^ n) y = chiPow D v (algebraMap (𝓞 F) F y.out) n :=
        reflectionAux_rf_local_mulchar_zpow_eval D S v χ hχval n y
      _ = chi D v (algebraMap (𝓞 F) F y.out) ^ n :=
        SB.chiPow_nonzero v _ n hyresne
      _ = (χ y) ^ n := by rw [hchiEval y hy]
  have hchiQuot (x : 𝓞 F ⧸ v.asIdeal) (hx : x ≠ 0)
      (hy : phi x ≠ 0) : χ x = localChi D v t / χ (phi x) := by
    have hprodχ : χ (phi x) * χ x = χ τ := by
      calc
        χ (phi x) * χ x = χ (phi x * x) := (map_mul χ (phi x) x).symm
        _ = χ τ := by rw [hphiProduct x hx]
    have hyχne : χ (phi x) ≠ 0 :=
      (MulChar.apply_ne_zero_iff).2 (isUnit_iff_ne_zero.mpr hy)
    rw [eq_div_iff hyχne]
    calc
      χ x * χ (phi x) = χ (phi x) * χ x := by ring
      _ = χ τ := hprodχ
      _ = localChi D v t := hchiTau
  have hchiOrbitPow (x : 𝓞 F ⧸ v.asIdeal) (hx : x ≠ 0)
      (hy : phi x ≠ 0) (n : ℤ) :
      (χ x) ^ n = localChi D v t ^ n * (χ (phi x)) ^ (-n) := by
    rw [hchiQuot x hx hy, div_zpow, div_eq_mul_inv, zpow_neg]
  have hchiOrbitPowNorm (n : ℤ) : ‖localChi D v t ^ n‖ = 1 := by
    rw [norm_zpow, hlocalChiNorm]
    simp
  have hmaskedGauss (n : ℤ) :
      (∑ y : 𝓞 F ⧸ v.asIdeal, if y = 0 then 0 else (χ ^ n) y * ψ y) =
        gaussSum (χ ^ n) ψ := by
    classical
    rw [gaussSum]
    apply Finset.sum_congr rfl
    intro y _
    by_cases hy : y = 0
    · subst y
      simp only [if_pos rfl]
      have hzero : (χ ^ n) (0 : 𝓞 F ⧸ v.asIdeal) = 0 :=
        MulChar.map_nonunit _ (by simp : ¬ IsUnit (0 : 𝓞 F ⧸ v.asIdeal))
      rw [hzero]
      simp
    · simp [hy]
  have hψne : ψ ≠ 1 := by
    intro h
    apply hψprim (a := (1 : 𝓞 F ⧸ v.asIdeal)) one_ne_zero
    simpa [h]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro he
    rw [reflectionAux_rf_localR_formula R v hv j e t htLoc]
    rw [reflectionAux_rf_localW_zero_of_negative R v hv e he]
    simp
  · intro he
    exact reflectionAux_rf_localR_formula R v hv j e t htLoc
  · intro hj1 he
    subst j
    rw [reflectionAux_rf_localR_formula R v hv 1 e t htLoc, hphaseSum he t htLoc]
    rw [reflectionAux_rf_local_positive_alpha_chi_sum D S A v (primeGen R v) χ hχval hχorder 1]
    norm_num
  · intro hj1 he0
    subst j
    subst e
    have hW0 : localW R v 0 = 1 := by
      rw [reflectionAux_rf_localW_table R v hv 0]
      simp [sphericalTable]
    let c : ℂ := (maskTau D A v (primeGen R v) 1)⁻¹ *
      localChi D v t ^ (3 : ℕ)
    let f : (𝓞 F ⧸ v.asIdeal) → ℂ := fun x => if x = 0 then 0 else
      maskAlpha D A v (primeGen R v) 1 x *
        chi D v (algebraMap (𝓞 F) F x.out) ^ 4 * ψ (phi x)
    let fψ : (𝓞 F ⧸ v.asIdeal) → ℂ := fun x => if x = 0 then 0 else
      maskAlpha D A v (primeGen R v) 1 x *
        chi D v (algebraMap (𝓞 F) F x.out) ^ 4 *
          A.ψ v (((toLoc v (primeGen R v) ^ ((0 : ℤ) - 1) * t :
            (v.adicCompletion F)ˣ) : _) /
              algebraMap F _ (algebraMap (𝓞 F) F x.out))
    have hfψ := ArtinPrimitiveRoots.A2.a2_bridge_FINITE_CHAR_finsum v fψ
    have hf := ArtinPrimitiveRoots.A2.a2_bridge_FINITE_CHAR_finsum v f
    have hphaseFinsum : (∑ᶠ x, fψ x) = ∑ᶠ x, f x := by
      calc
        (∑ᶠ x, fψ x) = ∑ x, fψ x := hfψ
        _ = ∑ x, f x := by
          apply Finset.sum_congr rfl
          intro x _
          by_cases hx : x = 0
          · simp [fψ, f, hx]
          · simp only [fψ, f, if_neg hx]
            have hphase := hphaseZero x hx
            have hphase' : A.ψ v (((toLoc v (primeGen R v) ^
                ((0 : ℤ) - 1) * t : (v.adicCompletion F)ˣ) : _) /
                  algebraMap F _ (algebraMap (𝓞 F) F x.out)) = ψ (phi x) := by
              simpa using hphase
            rw [hphase']
        _ = ∑ᶠ x, f x := hf.symm
    have hcoef (x : 𝓞 F ⧸ v.asIdeal) (hx : x ≠ 0) :
        maskAlpha D A v (primeGen R v) 1 x *
          chi D v (algebraMap (𝓞 F) F x.out) ^ 4 =
        c * ((χ ^ (-(3 : ℤ))) (phi x)) := by
      have hy : phi x ≠ 0 := by
        intro hzero
        have hEq : phi x = phi 0 := by rw [hzero, hphi0]
        exact hx (hphiBij.1 hEq)
      have hxchi := hchiEval x hx
      have hychi := hchiEval (phi x) hy
      have hprodχ : χ (phi x) * χ x = χ τ := by
        calc
          χ (phi x) * χ x = χ (phi x * x) := (map_mul χ (phi x) x).symm
          _ = χ τ := by rw [hphiProduct x hx]
      have hyχne : χ (phi x) ≠ 0 :=
        (MulChar.apply_ne_zero_iff).2 (isUnit_iff_ne_zero.mpr hy)
      have hxχne : χ x ≠ 0 :=
        (MulChar.apply_ne_zero_iff).2 (isUnit_iff_ne_zero.mpr hx)
      have hquotχ : χ x = localChi D v t / χ (phi x) := by
        rw [eq_div_iff hyχne]
        calc
          χ x * χ (phi x) = χ (phi x) * χ x := by ring
          _ = χ τ := hprodχ
          _ = localChi D v t := hchiTau
      have hpowχ : (χ x) ^ (3 : ℤ) =
          localChi D v t ^ (3 : ℤ) * χ (phi x) ^ (-(3 : ℤ)) := by
        rw [hquotχ]
        field_simp [hyχne]
      have hchiYpow : (χ ^ (-(3 : ℤ))) (phi x) =
          (χ (phi x)) ^ (-(3 : ℤ)) := by
        have hyresne : residue v
            (algebraMap (𝓞 F) F (phi x).out) ≠ 0 := by
          rw [hresτ (phi x)]
          exact hy
        calc
          (χ ^ (-(3 : ℤ))) (phi x) = chiPow D v
              (algebraMap (𝓞 F) F (phi x).out) (-(3 : ℤ)) :=
            reflectionAux_rf_local_mulchar_zpow_eval D S v χ hχval (-(3 : ℤ)) (phi x)
          _ = chi D v (algebraMap (𝓞 F) F (phi x).out) ^ (-(3 : ℤ)) :=
            SB.chiPow_nonzero v _ (-(3 : ℤ)) hyresne
          _ = (χ (phi x)) ^ (-(3 : ℤ)) := by rw [hychi]
      have hα : maskAlpha D A v (primeGen R v) 1 x =
          (maskTau D A v (primeGen R v) 1)⁻¹ *
            chi D v (algebraMap (𝓞 F) F x.out) ^ (-1 : ℤ) := by
        simp [maskAlpha, hx]
      have hcombine : (χ x) ^ (-1 : ℤ) * (χ x) ^ (4 : ℤ) =
          (χ x) ^ (3 : ℤ) := by
        calc
          _ = (χ x) ^ ((-1 : ℤ) + 4) := (zpow_add₀ hxχne _ _).symm
          _ = _ := by congr 1 <;> norm_num
      calc
        maskAlpha D A v (primeGen R v) 1 x *
            chi D v (algebraMap (𝓞 F) F x.out) ^ 4 =
          (maskTau D A v (primeGen R v) 1)⁻¹ *
            ((χ x) ^ (-1 : ℤ) * (χ x) ^ (4 : ℤ)) := by
              rw [hα, hxchi]
              ac_rfl
        _ = (maskTau D A v (primeGen R v) 1)⁻¹ * (χ x) ^ (3 : ℤ) := by
          rw [hcombine]
        _ = (maskTau D A v (primeGen R v) 1)⁻¹ *
            (localChi D v t ^ (3 : ℤ) * χ (phi x) ^ (-(3 : ℤ))) := by
          rw [hpowχ]
        _ = c * ((χ ^ (-(3 : ℤ))) (phi x)) := by
          dsimp [c]
          rw [← hchiYpow]
          ac_rfl
    let g : (𝓞 F ⧸ v.asIdeal) → ℂ := fun y => if y = 0 then 0 else
      c * (χ y) ^ (-(3 : ℤ)) * ψ y
    have hpoint (x : 𝓞 F ⧸ v.asIdeal) : f x = g (phi x) := by
      by_cases hx : x = 0
      · subst x
        simp [f, g, hphi0]
      · have hy : phi x ≠ 0 := by
          intro hzero
          have hEq : phi x = phi 0 := by rw [hzero, hphi0]
          exact hx (hphiBij.1 hEq)
        simp only [f, g, if_neg hx, if_neg hy]
        rw [hcoef x hx]
        rw [hchiMinus3 (phi x) hy]
    have hsumChange : (∑ x : 𝓞 F ⧸ v.asIdeal, f x) =
        ∑ y : 𝓞 F ⧸ v.asIdeal, g y :=
      Fintype.sum_bijective phi hphiBij f g hpoint
    have hcharSum :
        (∑ y : 𝓞 F ⧸ v.asIdeal, if y = 0 then 0 else
          (χ ^ (-(3 : ℤ))) y * ψ y) = maskTau D A v (primeGen R v) 3 := by
      have hgauss : (∑ y : 𝓞 F ⧸ v.asIdeal,
          if y = 0 then 0 else (χ ^ (-(3 : ℤ))) y * ψ y) =
          gaussSum (χ ^ (-(3 : ℤ))) ψ := by
        change (∑ y : 𝓞 F ⧸ v.asIdeal,
          if y = 0 then 0 else (χ ^ (-(3 : ℤ))) y * ψ y) =
          ∑ y : 𝓞 F ⧸ v.asIdeal, (χ ^ (-(3 : ℤ))) y * ψ y
        apply Finset.sum_congr rfl
        intro y _
        by_cases hy : y = 0
        · subst y
          have hzeroChar : (χ ^ (-(3 : ℤ)))
              (0 : 𝓞 F ⧸ v.asIdeal) = 0 :=
            MulChar.map_nonunit _ (by simp : ¬ IsUnit (0 : 𝓞 F ⧸ v.asIdeal))
          simp only [if_pos rfl]
          rw [hzeroChar]
          simp
        · simp [hy]
      calc
        _ = gaussSum (χ ^ (-(3 : ℤ))) ψ := hgauss
        _ = maskTau D A v (primeGen R v) 3 := (htau 3).symm
    have hsumG : (∑ y : 𝓞 F ⧸ v.asIdeal, g y) = c *
      maskTau D A v (primeGen R v) 3 := by
      calc
        (∑ y, g y) = ∑ y, c * (if y = 0 then 0 else
            (χ ^ (-(3 : ℤ))) y * ψ y) := by
          apply Finset.sum_congr rfl
          intro y _
          by_cases hy : y = 0
          · simp [g, hy]
          · simp only [g, if_neg hy]
            rw [hchiMinus3 y hy]
            ac_rfl
        _ = c * ∑ y, if y = 0 then 0 else
            (χ ^ (-(3 : ℤ))) y * ψ y := by rw [Finset.mul_sum]
        _ = _ := by rw [hcharSum]
    have hzeroFinsum : (∑ᶠ x, f x) = c *
        maskTau D A v (primeGen R v) 3 := by
      calc
        (∑ᶠ x, f x) = ∑ x, f x := hf
        _ = c * maskTau D A v (primeGen R v) 3 := hsumChange.trans hsumG
    have hformula := reflectionAux_rf_localR_formula R v hv 1 0 t htLoc
    rw [hformula, hW0, hphaseFinsum, hzeroFinsum]
    have hchiPow7 : localChi D v t ^ (7 : ℕ) = localChi D v t := by
      rw [show (7 : ℕ) = 6 + 1 by norm_num, pow_add, hlocalChiSix]
      simp
    rw [hOmegaRatio]
    simp only [mul_zero, add_zero, one_mul]
    change localChi D v t ^ (4 : ℕ) * (c * maskTau D A v (primeGen R v) 3) =
      (maskTau D A v (primeGen R v) 3 / maskTau D A v (primeGen R v) 1) *
        localChi D v t
    dsimp [c]
    rw [div_eq_mul_inv]
    calc
      _ = localChi D v t ^ (7 : ℕ) *
          (maskTau D A v (primeGen R v) 1)⁻¹ *
            maskTau D A v (primeGen R v) 3 := by ring
      _ = localChi D v t *
          (maskTau D A v (primeGen R v) 1)⁻¹ *
            maskTau D A v (primeGen R v) 3 := by rw [hchiPow7]
      _ = maskTau D A v (primeGen R v) 3 /
          maskTau D A v (primeGen R v) 1 * localChi D v t := by
            rw [div_eq_mul_inv]
            ring
  · have hΩ : localOmega R v =
        maskTau D A v (primeGen R v) 3 / maskTau D A v (primeGen R v) 1 := by
      unfold localOmega
      rw [reflectionAux_rf_localOmega_numerator_maskTau R v hv ψ hψval]
    have hχneg3ne : χ ^ (-(3 : ℤ)) ≠ 1 := by
      apply reflectionAux_rf_local_mulchar_zpow_ne_one hχorder (-3)
      norm_num
    have hχneg1ne : χ ^ (-(1 : ℤ)) ≠ 1 := by
      apply reflectionAux_rf_local_mulchar_zpow_ne_one hχorder (-1)
      norm_num
    have hnorm3 : ‖maskTau D A v (primeGen R v) 3‖ =
        Real.sqrt (Fintype.card (𝓞 F ⧸ v.asIdeal) : ℝ) := by
      rw [htau 3]
      exact reflectionAux_rf_gauss_sum_norm (χ ^ (-(3 : ℤ))) ψ hχneg3ne hψprim
    have hnorm1 : ‖maskTau D A v (primeGen R v) 1‖ =
        Real.sqrt (Fintype.card (𝓞 F ⧸ v.asIdeal) : ℝ) := by
      rw [htau 1]
      exact reflectionAux_rf_gauss_sum_norm (χ ^ (-(1 : ℤ))) ψ hχneg1ne hψprim
    have hcardpos : 0 < (Fintype.card (𝓞 F ⧸ v.asIdeal) : ℝ) := by
      exact_mod_cast Fintype.card_pos
    rw [hΩ, norm_div, hnorm3, hnorm1]
    exact div_self (ne_of_gt (Real.sqrt_pos.2 hcardpos))
  ·
    let qC : ℂ := (Ideal.absNorm v.asIdeal : ℂ)
    have hqC : qC = (Fintype.card (𝓞 F ⧸ v.asIdeal) : ℂ) := by
      dsimp [qC]
      exact_mod_cast hnormCard.symm
    have hqRgt : 1 < (Fintype.card (𝓞 F ⧸ v.asIdeal) : ℝ) := by
      rw [hnormCard]
      exact_mod_cast NumberField.HeightOneSpectrum.one_lt_absNorm v
    have hqRpos : 0 < (Fintype.card (𝓞 F ⧸ v.asIdeal) : ℝ) := by positivity
    let fψ : (𝓞 F ⧸ v.asIdeal) → ℂ := fun x => if x = 0 then 0 else
      maskAlpha D A v (primeGen R v) j x *
        chi D v (algebraMap (𝓞 F) F x.out) ^ 4 *
          A.ψ v (((toLoc v (primeGen R v) ^ ((0 : ℤ) - 1) * t :
            (v.adicCompletion F)ˣ) : _) /
              algebraMap F _ (algebraMap (𝓞 F) F x.out))
    let f : (𝓞 F ⧸ v.asIdeal) → ℂ := fun x => if x = 0 then 0 else
      maskAlpha D A v (primeGen R v) j x *
        chi D v (algebraMap (𝓞 F) F x.out) ^ 4 * ψ (phi x)
    have hfψ := ArtinPrimitiveRoots.A2.a2_bridge_FINITE_CHAR_finsum v fψ
    have hf := ArtinPrimitiveRoots.A2.a2_bridge_FINITE_CHAR_finsum v f
    have hphaseFinsum : (∑ᶠ x, fψ x) = ∑ᶠ x, f x := by
      calc
        (∑ᶠ x, fψ x) = ∑ x, fψ x := hfψ
        _ = ∑ x, f x := by
          apply Finset.sum_congr rfl
          intro x _
          by_cases hx : x = 0
          · simp [fψ, f, hx]
          · simp only [fψ, f, if_neg hx]
            have hphase := hphaseZero x hx
            have hphase' : A.ψ v (((toLoc v (primeGen R v) ^
                ((0 : ℤ) - 1) * t : (v.adicCompletion F)ˣ) : _) /
                  algebraMap F _ (algebraMap (𝓞 F) F x.out)) = ψ (phi x) := by
              simpa using hphase
            rw [hphase']
        _ = ∑ᶠ x, f x := hf.symm
    have hW0 : localW R v 0 = 1 := by
      rw [reflectionAux_rf_localW_table R v hv 0]
      simp [sphericalTable]
    have hyne (x : 𝓞 F ⧸ v.asIdeal) (hx : x ≠ 0) : phi x ≠ 0 := by
      intro hzero
      have hEq : phi x = phi 0 := by rw [hzero, hphi0]
      exact hx (hphiBij.1 hEq)
    have hOrbitZero (j0 : Fin 6) (hj0 : j0 = 0) :
        (∑ᶠ x : 𝓞 F ⧸ v.asIdeal, if x = 0 then 0 else
          maskAlpha D A v (primeGen R v) j0 x *
            chi D v (algebraMap (𝓞 F) F x.out) ^ 4 * ψ (phi x)) =
        (-qC⁻¹ * localChi D v t ^ (4 : ℤ)) *
          gaussSum (χ ^ (-(4 : ℤ))) ψ := by
      subst j0
      let f0 : (𝓞 F ⧸ v.asIdeal) → ℂ := fun x => if x = 0 then 0 else
        maskAlpha D A v (primeGen R v) 0 x *
          chi D v (algebraMap (𝓞 F) F x.out) ^ 4 * ψ (phi x)
      let g : (𝓞 F ⧸ v.asIdeal) → ℂ := fun y => if y = 0 then 0 else
        (-qC⁻¹ * localChi D v t ^ (4 : ℤ)) *
          ((χ ^ (-(4 : ℤ))) y * ψ y)
      have hf0 := ArtinPrimitiveRoots.A2.a2_bridge_FINITE_CHAR_finsum v f0
      have hpoint (x : 𝓞 F ⧸ v.asIdeal) : f0 x = g (phi x) := by
        by_cases hx : x = 0
        · subst x
          simp [f0, g, hphi0]
        · have hy := hyne x hx
          have hα : maskAlpha D A v (primeGen R v) 0 x = -qC⁻¹ := by
            simp [maskAlpha, hx, qC]
          have hpow := hchiOrbitPow x hx hy (4 : ℤ)
          simp only [f0, g, if_neg hx, if_neg hy]
          rw [hα, hchiEval x hx]
          have hnat : (χ x) ^ (4 : ℕ) = (χ x) ^ (4 : ℤ) :=
            (zpow_natCast (χ x) 4).symm
          rw [hnat, hpow, ← hchiZpowEval (-(4 : ℤ)) (phi x) hy]
          ring
      have hsumChange : (∑ x, f0 x) = ∑ y, g y :=
        Fintype.sum_bijective phi hphiBij f0 g hpoint
      have hsumG : (∑ y, g y) =
          (-qC⁻¹ * localChi D v t ^ (4 : ℤ)) *
            gaussSum (χ ^ (-(4 : ℤ))) ψ := by
        calc
          (∑ y, g y) = ∑ y, (-qC⁻¹ * localChi D v t ^ (4 : ℤ)) *
              (if y = 0 then 0 else (χ ^ (-(4 : ℤ))) y * ψ y) := by
                apply Finset.sum_congr rfl
                intro y _
                by_cases hy : y = 0 <;> simp [g, hy]
          _ = (-qC⁻¹ * localChi D v t ^ (4 : ℤ)) *
              ∑ y, if y = 0 then 0 else (χ ^ (-(4 : ℤ))) y * ψ y := by
                rw [Finset.mul_sum]
          _ = _ := by rw [hmaskedGauss]
      calc
        (∑ᶠ x, f0 x) = ∑ x, f0 x := hf0
        _ = _ := hsumChange.trans hsumG
    have hOrbitNonzero (j : Fin 6) (hj0 : j ≠ 0) :
        (∑ᶠ x : 𝓞 F ⧸ v.asIdeal, if x = 0 then 0 else
          maskAlpha D A v (primeGen R v) j x *
            chi D v (algebraMap (𝓞 F) F x.out) ^ 4 * ψ (phi x)) =
          (maskTau D A v (primeGen R v) j)⁻¹ *
            localChi D v t ^ ((4 : ℤ) - j.1) *
              gaussSum (χ ^ ((j.1 : ℤ) - 4)) ψ := by
      let n : ℤ := (j.1 : ℤ) - 4
      let k : ℤ := (4 : ℤ) - j.1
      let fj : (𝓞 F ⧸ v.asIdeal) → ℂ := fun x => if x = 0 then 0 else
        maskAlpha D A v (primeGen R v) j x *
          chi D v (algebraMap (𝓞 F) F x.out) ^ 4 * ψ (phi x)
      let gj : (𝓞 F ⧸ v.asIdeal) → ℂ := fun y => if y = 0 then 0 else
        (maskTau D A v (primeGen R v) j)⁻¹ * localChi D v t ^ k *
          ((χ ^ n) y * ψ y)
      have hfinsum := ArtinPrimitiveRoots.A2.a2_bridge_FINITE_CHAR_finsum v fj
      have hpoint (x : 𝓞 F ⧸ v.asIdeal) : fj x = gj (phi x) := by
        by_cases hx : x = 0
        · subst x
          simp [fj, gj, hphi0]
        · have hy := hyne x hx
          have hα : maskAlpha D A v (primeGen R v) j x =
              (maskTau D A v (primeGen R v) j)⁻¹ *
                chi D v (algebraMap (𝓞 F) F x.out) ^ (-(j.1 : ℤ)) := by
            simp [maskAlpha, hj0, hx]
          have hpow := hchiOrbitPow x hx hy k
          have hnat : (χ x) ^ (4 : ℕ) = (χ x) ^ (4 : ℤ) :=
            (zpow_natCast _ 4).symm
          have hcombine : (χ x) ^ (-(j.1 : ℤ)) * (χ x) ^ (4 : ℤ) =
              (χ x) ^ k := by
            calc
              _ = (χ x) ^ ((-(j.1 : ℤ)) + 4) := (zpow_add₀
                ((MulChar.apply_ne_zero_iff).2 (isUnit_iff_ne_zero.mpr hx)) _ _).symm
              _ = _ := by congr 1 <;> dsimp [k] <;> ring
          simp only [fj, gj, if_neg hx, if_neg hy]
          rw [hα, hchiEval x hx, hnat]
          calc
            _ = ((maskTau D A v (primeGen R v) j)⁻¹ *
                (χ x ^ (-(j.1 : ℤ)) * χ x ^ (4 : ℤ))) * ψ (phi x) := by ac_rfl
            _ = ((maskTau D A v (primeGen R v) j)⁻¹ * (χ x ^ k)) * ψ (phi x) := by
              rw [hcombine]
            _ = (maskTau D A v (primeGen R v) j)⁻¹ * localChi D v t ^ k *
                ((χ ^ n) (phi x) * ψ (phi x)) := by
              rw [hpow]
              have hnEq : n = -k := by dsimp [n, k]; ring
              have hchar : (χ (phi x)) ^ (-k) = (χ ^ n) (phi x) := by
                rw [← hnEq]
                exact (hchiZpowEval n (phi x) hy).symm
              rw [hchar]
              ring
      have hsumChange : (∑ x, fj x) = ∑ y, gj y :=
        Fintype.sum_bijective phi hphiBij fj gj hpoint
      have hsumG : (∑ y, gj y) =
          (maskTau D A v (primeGen R v) j)⁻¹ * localChi D v t ^ k *
            gaussSum (χ ^ n) ψ := by
        calc
          (∑ y, gj y) = ∑ y, (maskTau D A v (primeGen R v) j)⁻¹ *
              localChi D v t ^ k *
                (if y = 0 then 0 else (χ ^ n) y * ψ y) := by
                  apply Finset.sum_congr rfl
                  intro y _
                  by_cases hy : y = 0 <;> simp [gj, hy]
          _ = (maskTau D A v (primeGen R v) j)⁻¹ * localChi D v t ^ k *
              ∑ y, if y = 0 then 0 else (χ ^ n) y * ψ y := by
                rw [Finset.mul_sum]
          _ = _ := by rw [hmaskedGauss]
      calc
        _ = ∑ x, fj x := hfinsum
        _ = ∑ y, gj y := hsumChange
        _ = _ := hsumG
    rw [reflectionAux_rf_localR_formula R v hv j 0 t htLoc, hphaseFinsum, hW0]
    simp only [mul_zero, add_zero, one_mul]
    by_cases hj0 : j = 0
    · have hsum0 : (∑ᶠ x, f x) =
          (-qC⁻¹ * localChi D v t ^ (4 : ℤ)) *
            gaussSum (χ ^ (-(4 : ℤ))) ψ := by
        simpa [f, hj0] using hOrbitZero j hj0
      rw [hsum0]
      have hχm4ne : χ ^ (-(4 : ℤ)) ≠ 1 := by
        apply reflectionAux_rf_local_mulchar_zpow_ne_one hχorder
        norm_num
      have hgaussNorm : ‖gaussSum (χ ^ (-(4 : ℤ))) ψ‖ =
          Real.sqrt (Fintype.card (𝓞 F ⧸ v.asIdeal) : ℝ) :=
        reflectionAux_rf_gauss_sum_norm _ _ hχm4ne hψprim
      have hqcnorm : ‖qC‖ = (Fintype.card (𝓞 F ⧸ v.asIdeal) : ℝ) := by
        rw [hqC]
        simp
      have hbound : (Fintype.card (𝓞 F ⧸ v.asIdeal) : ℝ)⁻¹ *
          Real.sqrt (Fintype.card (𝓞 F ⧸ v.asIdeal) : ℝ) ≤ 1 := by
        have hsqrt : 1 ≤ Real.sqrt (Fintype.card (𝓞 F ⧸ v.asIdeal) : ℝ) := by
          calc
            1 = Real.sqrt 1 := by norm_num
            _ ≤ Real.sqrt (Fintype.card (𝓞 F ⧸ v.asIdeal) : ℝ) :=
              Real.sqrt_le_sqrt hqRgt.le
        have hrootpos := Real.sqrt_pos.2 hqRpos
        have hprod : (Fintype.card (𝓞 F ⧸ v.asIdeal) : ℝ)⁻¹ *
            Real.sqrt (Fintype.card (𝓞 F ⧸ v.asIdeal) : ℝ) =
              1 / Real.sqrt (Fintype.card (𝓞 F ⧸ v.asIdeal) : ℝ) := by
          field_simp [ne_of_gt hqRpos, ne_of_gt hrootpos]
          nlinarith [Real.sq_sqrt hqRpos.le]
        rw [hprod]
        exact (div_le_one₀ hrootpos).2 hsqrt
      calc
        ‖localChi D v t ^ (4 : ℤ) *
            ((-qC⁻¹ * localChi D v t ^ (4 : ℤ)) *
              gaussSum (χ ^ (-(4 : ℤ))) ψ)‖ =
              (Fintype.card (𝓞 F ⧸ v.asIdeal) : ℝ)⁻¹ *
                Real.sqrt (Fintype.card (𝓞 F ⧸ v.asIdeal) : ℝ) := by
          have hcharpow : χ ^ (-(4 : ℤ)) = (χ ^ (4 : ℤ))⁻¹ := by
            rw [zpow_neg]
          rw [hcharpow] at hgaussNorm
          simp [norm_mul, norm_zpow, hlocalChiNorm, hqcnorm]
          exact hgaussNorm
        _ ≤ 1 := hbound
    · rw [hOrbitNonzero j hj0]
      have hτne : χ ^ (-(j.1 : ℤ)) ≠ 1 := by
        apply reflectionAux_rf_local_mulchar_zpow_ne_one hχorder
        have hjpos : 0 < j.1 := Nat.pos_of_ne_zero (by
          intro h
          exact hj0 (Fin.ext h))
        have hjlt : j.1 < 6 := j.isLt
        omega
      have hτnorm : ‖maskTau D A v (primeGen R v) j‖ =
          Real.sqrt (Fintype.card (𝓞 F ⧸ v.asIdeal) : ℝ) := by
        rw [htau j]
        exact reflectionAux_rf_gauss_sum_norm _ _ hτne hψprim
      have hkEval : (4 : ℤ) - j.1 + ((j.1 : ℤ) - 4) = 0 := by ring
      have hnumCase : j = 4 ∨ j ≠ 4 := eq_or_ne j 4
      rcases hnumCase with hj4 | hj4
      · subst j
        have hgaussOne : gaussSum (χ ^ ((4 : ℤ) - 4)) ψ = -1 := by
          convert gaussSum_one_left hψne using 1 <;> rfl
        have hrootpos : 0 < Real.sqrt (Fintype.card (𝓞 F ⧸ v.asIdeal) : ℝ) :=
          Real.sqrt_pos.2 hqRpos
        have hdenpos : 0 < ‖maskTau D A v (primeGen R v) (4 : Fin 6)‖ := by
          rw [hτnorm]
          exact hrootpos
        calc
          ‖localChi D v t ^ (4 : ℤ) *
              ((maskTau D A v (primeGen R v) (4 : Fin 6))⁻¹ *
                localChi D v t ^ (4 - 4 : ℤ) *
                  gaussSum (χ ^ ((4 : ℤ) - 4)) ψ)‖ =
              ‖maskTau D A v (primeGen R v) (4 : Fin 6)‖⁻¹ := by
            rw [hgaussOne]
            simp only [norm_mul, norm_zpow, hlocalChiNorm, inv_one, mul_one,
              norm_inv, norm_neg, norm_one]
            ring
          _ ≤ 1 := by
            rw [hτnorm]
            have hsqrt : 1 ≤ Real.sqrt (Fintype.card (𝓞 F ⧸ v.asIdeal) : ℝ) := by
              calc
                1 = Real.sqrt 1 := by norm_num
                _ ≤ Real.sqrt (Fintype.card (𝓞 F ⧸ v.asIdeal) : ℝ) :=
                  Real.sqrt_le_sqrt hqRgt.le
            simpa [one_div] using (div_le_one₀ hrootpos).2 hsqrt
      · have hnne : (j.1 : ℤ) - 4 ≠ 0 := by
          intro h
          apply hj4
          apply Fin.ext
          omega
        have hnumNe : χ ^ ((j.1 : ℤ) - 4) ≠ 1 := by
          apply reflectionAux_rf_local_mulchar_zpow_ne_one hχorder
          have hjpos : 0 < j.1 := Nat.pos_of_ne_zero (by
            intro h
            exact hj0 (Fin.ext h))
          have hjlt : j.1 < 6 := j.isLt
          omega
        have hnumNorm : ‖gaussSum (χ ^ ((j.1 : ℤ) - 4)) ψ‖ =
            Real.sqrt (Fintype.card (𝓞 F ⧸ v.asIdeal) : ℝ) :=
          reflectionAux_rf_gauss_sum_norm _ _ hnumNe hψprim
        calc
          ‖localChi D v t ^ (4 : ℤ) *
              ((maskTau D A v (primeGen R v) j)⁻¹ *
                localChi D v t ^ ((4 : ℤ) - j.1) *
                  gaussSum (χ ^ ((j.1 : ℤ) - 4)) ψ)‖ = 1 := by
            simp [norm_mul, hchiOrbitPowNorm, hτnorm, hnumNorm,
              Real.sqrt_ne_zero'.mpr hqRpos]
            rw [hlocalChiNorm]
            norm_num
          _ ≤ 1 := le_rfl
  · intro he
    by_cases hj4 : j = 4
    · subst j
      have hR : localR R v 4 e t =
          localW R v e * localChi D v t ^ (4 + 2 * e) *
            (((Ideal.absNorm v.asIdeal : ℂ) - 1) / maskTau D A v (primeGen R v) 4) := by
        rw [reflectionAux_rf_localR_formula R v hv 4 e t htLoc, hphaseSum he t htLoc]
        rw [reflectionAux_rf_local_positive_alpha_chi_sum D S A v (primeGen R v) χ hχval hχorder 4]
        simp
      let q : ℝ := qI v.asIdeal
      have hqpos : 1 < q := by
        dsimp [q, qI]
        exact_mod_cast NumberField.HeightOneSpectrum.one_lt_absNorm v
      have hqcard : (Fintype.card (𝓞 F ⧸ v.asIdeal) : ℝ) = q := by
        dsimp [q, qI]
        exact_mod_cast hnormCard
      have hχ4ne : χ ^ (-(4 : ℤ)) ≠ 1 := by
        apply reflectionAux_rf_local_mulchar_zpow_ne_one hχorder
        norm_num
      have hτ4norm : ‖maskTau D A v (primeGen R v) 4‖ = Real.sqrt q := by
        rw [htau 4]
        have h := reflectionAux_rf_gauss_sum_norm (χ ^ (-(4 : ℤ))) ψ hχ4ne hψprim
        rw [hqcard] at h
        exact h
      have hchiPowNorm (n : ℤ) : ‖localChi D v t ^ n‖ = 1 := by
        rw [norm_zpow, hlocalChiNorm]
        simp
      have hqminuspos : 0 < q - 1 := by linarith
      have hnumNorm : ‖((Ideal.absNorm v.asIdeal : ℂ) - 1)‖ = q - 1 := by
        have hcast : (Ideal.absNorm v.asIdeal : ℂ) - 1 = ((q - 1 : ℝ) : ℂ) := by
          simp [q, qI]
        rw [hcast, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hqminuspos]
      have hcoeffNorm :
          ‖((Ideal.absNorm v.asIdeal : ℂ) - 1) / maskTau D A v (primeGen R v) 4‖ =
            (q - 1) / Real.sqrt q := by
        rw [norm_div, hnumNorm, hτ4norm]
      have hrootPos : 0 < Real.sqrt q := Real.sqrt_pos.2 (by linarith)
      have hrootSq : (Real.sqrt q) ^ 2 = q := Real.sq_sqrt (by linarith : 0 ≤ q)
      have hcoeffBound : (q - 1) / Real.sqrt q ≤ Real.sqrt q := by
        apply (div_le_iff₀ hrootPos).2
        nlinarith [hrootSq]
      have hRzero : localR R v 4 e t =
          localW R v e * localChi D v t ^ (4 + 2 * e) *
            (((Ideal.absNorm v.asIdeal : ℂ) - 1) / maskTau D A v (primeGen R v) 4) := hR
      calc
        ‖localR R v 4 e t‖ = ‖localW R v e‖ * ((q - 1) / Real.sqrt q) := by
          rw [hRzero]
          simp only [norm_mul, hchiPowNorm, hcoeffNorm, mul_one]
        _ ≤ ‖localW R v e‖ * Real.sqrt q :=
          mul_le_mul_of_nonneg_left hcoeffBound (norm_nonneg _)
        _ = Real.sqrt q * ‖localW R v e‖ := by ring
        _ = qI v.asIdeal ^ (1 / 2 : ℝ) * ‖localW R v e‖ := by
          rw [Real.sqrt_eq_rpow]
    · have hRzero : localR R v j e t = 0 := by
        rw [reflectionAux_rf_localR_formula R v hv j e t htLoc, hphaseSum he t htLoc]
        rw [reflectionAux_rf_local_positive_alpha_chi_sum D S A v (primeGen R v) χ hχval hχorder j]
        simp [hj4]
      rw [hRzero]
      simp only [norm_zero]
      have hqnonneg : 0 ≤ qI v.asIdeal := by
        dsimp [qI]
        positivity
      exact mul_nonneg (Real.rpow_nonneg hqnonneg _) (norm_nonneg _)
  · intro he
    by_cases he0 : e = 0
    · subst e
      let qC : ℂ := (Ideal.absNorm v.asIdeal : ℂ)
      have hWzero : localW R v 0 = 1 := by
        rw [reflectionAux_rf_localW_table R v hv 0]
        simp [sphericalTable]
      let ftψ : (𝓞 F ⧸ v.asIdeal) → ℂ := fun x => if x = 0 then 0 else
        maskAlpha D A v (primeGen R v) j x *
          chi D v (algebraMap (𝓞 F) F x.out) ^ 4 *
            A.ψ v (((toLoc v (primeGen R v) ^ ((0 : ℤ) - 1) * t :
              (v.adicCompletion F)ˣ) : _) /
                algebraMap F _ (algebraMap (𝓞 F) F x.out))
      let ft : (𝓞 F ⧸ v.asIdeal) → ℂ := fun x => if x = 0 then 0 else
        maskAlpha D A v (primeGen R v) j x *
          chi D v (algebraMap (𝓞 F) F x.out) ^ 4 * ψ (phi x)
      have hftψ := ArtinPrimitiveRoots.A2.a2_bridge_FINITE_CHAR_finsum v ftψ
      have hft := ArtinPrimitiveRoots.A2.a2_bridge_FINITE_CHAR_finsum v ft
      have hphaseFinsumT : (∑ᶠ x, ftψ x) = ∑ᶠ x, ft x := by
        calc
          (∑ᶠ x, ftψ x) = ∑ x, ftψ x := hftψ
          _ = ∑ x, ft x := by
            apply Finset.sum_congr rfl
            intro x _
            by_cases hx : x = 0
            · simp [ftψ, ft, hx]
            · simp only [ftψ, ft, if_neg hx]
              have hphase := hphaseZero x hx
              have hphase' : A.ψ v (((toLoc v (primeGen R v) ^
                  ((0 : ℤ) - 1) * t : (v.adicCompletion F)ˣ) : _) /
                    algebraMap F _ (algebraMap (𝓞 F) F x.out)) = ψ (phi x) := by
                simpa using hphase
              rw [hphase']
          _ = ∑ᶠ x, ft x := hft.symm
      let f1ψ : (𝓞 F ⧸ v.asIdeal) → ℂ := fun y => if y = 0 then 0 else
        maskAlpha D A v (primeGen R v) j y *
          chi D v (algebraMap (𝓞 F) F y.out) ^ 4 *
            A.ψ v (((toLoc v (primeGen R v) ^ ((0 : ℤ) - 1) *
              (1 : (v.adicCompletion F)ˣ) : (v.adicCompletion F)ˣ) : _) /
                algebraMap F _ (algebraMap (𝓞 F) F y.out))
      let f1 : (𝓞 F ⧸ v.asIdeal) → ℂ := fun y => if y = 0 then 0 else
        maskAlpha D A v (primeGen R v) j y *
          chi D v (algebraMap (𝓞 F) F y.out) ^ 4 * ψ (y⁻¹)
      have hf1ψ := ArtinPrimitiveRoots.A2.a2_bridge_FINITE_CHAR_finsum v f1ψ
      have hf1 := ArtinPrimitiveRoots.A2.a2_bridge_FINITE_CHAR_finsum v f1
      have hphaseFinsumOne : (∑ᶠ y, f1ψ y) = ∑ᶠ y, f1 y := by
        calc
          (∑ᶠ y, f1ψ y) = ∑ y, f1ψ y := hf1ψ
          _ = ∑ y, f1 y := by
            apply Finset.sum_congr rfl
            intro y _
            by_cases hy : y = 0
            · simp [f1ψ, f1, hy]
            · simp only [f1ψ, f1, if_neg hy]
              have hphase := hphaseOne y hy
              have hphase' : A.ψ v (((toLoc v (primeGen R v) ^
                  ((0 : ℤ) - 1) * (1 : (v.adicCompletion F)ˣ) :
                    (v.adicCompletion F)ˣ) : _) /
                    algebraMap F _ (algebraMap (𝓞 F) F y.out)) = ψ (y⁻¹) := by
                simpa using hphase
              rw [hphase']
          _ = ∑ᶠ y, f1 y := hf1.symm
      have hlocalChiOne : localChi D v (1 : (v.adicCompletion F)ˣ) = 1 :=
        (ArtinPrimitiveRoots.A1.Theta.localChi_basic (D := D) (v := v) hv6).1
      have hlocalChiNe : localChi D v t ≠ 0 := by
        intro hzero
        rw [hzero] at hlocalChiNorm
        norm_num at hlocalChiNorm
      have hchiInv (y : 𝓞 F ⧸ v.asIdeal) (hy : y ≠ 0) :
          χ (y⁻¹) = (χ y)⁻¹ := by
        have hχyne : χ y ≠ 0 :=
          (MulChar.apply_ne_zero_iff).2 (isUnit_iff_ne_zero.mpr hy)
        have hprod : χ (y⁻¹) * χ y = 1 := by
          calc
            χ (y⁻¹) * χ y = χ (y⁻¹ * y) := (map_mul χ (y⁻¹) y).symm
            _ = χ 1 := congrArg χ (inv_mul_cancel₀ hy)
            _ = 1 := MulChar.map_one χ
        have hdiv : χ (y⁻¹) = 1 / χ y := (eq_div_iff hχyne).2 hprod
        simpa [one_div] using hdiv
      have hcoeffScale (y : 𝓞 F ⧸ v.asIdeal) (hy : y ≠ 0) :
          maskAlpha D A v (primeGen R v) j (τ * y) *
              chi D v (algebraMap (𝓞 F) F (τ * y).out) ^ 4 =
            localChi D v t ^ ((4 : ℤ) - j.1) *
              (maskAlpha D A v (primeGen R v) j y *
                chi D v (algebraMap (𝓞 F) F y.out) ^ 4) := by
        let x : 𝓞 F ⧸ v.asIdeal := τ * y
        have hx : x ≠ 0 := mul_ne_zero hτne hy
        have hphix : phi x ≠ 0 := by
          rw [show x = τ * y by rfl, hphiScale y hy]
          exact inv_ne_zero hy
        have hχx : chi D v (algebraMap (𝓞 F) F x.out) = χ x := hchiEval x hx
        have hχy : chi D v (algebraMap (𝓞 F) F y.out) = χ y := hchiEval y hy
        have hnatX : (χ x) ^ (4 : ℕ) = (χ x) ^ (4 : ℤ) :=
          (zpow_natCast (χ x) 4).symm
        have hnatY : (χ y) ^ (4 : ℕ) = (χ y) ^ (4 : ℤ) :=
          (zpow_natCast (χ y) 4).symm
        by_cases hj0 : j = 0
        · subst j
          have hαx : maskAlpha D A v (primeGen R v) 0 x = -qC⁻¹ := by
            simp [maskAlpha, hx, qC]
          have hαy : maskAlpha D A v (primeGen R v) 0 y = -qC⁻¹ := by
            simp [maskAlpha, hy, qC]
          have horbit := hchiOrbitPow x hx hphix (4 : ℤ)
          have hinvpow : χ (y⁻¹) ^ (-(4 : ℤ)) = (χ y) ^ (4 : ℤ) := by
            rw [hchiInv y hy, inv_zpow]
            simp
          calc
            _ = (-qC⁻¹) * (χ x) ^ (4 : ℤ) := by
              rw [hαx, hχx, hnatX]
            _ = (-qC⁻¹) *
                (localChi D v t ^ (4 : ℤ) * χ (phi x) ^ (-(4 : ℤ))) := by
              rw [horbit]
            _ = localChi D v t ^ (4 : ℤ) *
                (maskAlpha D A v (primeGen R v) 0 y *
                  chi D v (algebraMap (𝓞 F) F y.out) ^ 4) := by
              rw [show phi x = y⁻¹ by
                rw [show x = τ * y by rfl, hphiScale y hy], hinvpow,
                hαy, hχy, hnatY]
              ring
        · have hαxG : maskAlpha D A v (primeGen R v) j x =
              (maskTau D A v (primeGen R v) j)⁻¹ *
                chi D v (algebraMap (𝓞 F) F x.out) ^ (-(j.1 : ℤ)) := by
            simp [maskAlpha, hj0, hx]
          have hαyG : maskAlpha D A v (primeGen R v) j y =
              (maskTau D A v (primeGen R v) j)⁻¹ *
                chi D v (algebraMap (𝓞 F) F y.out) ^ (-(j.1 : ℤ)) := by
            simp [maskAlpha, hj0, hy]
          have hαx : maskAlpha D A v (primeGen R v) j x =
              (maskTau D A v (primeGen R v) j)⁻¹ * (χ x) ^ (-(j.1 : ℤ)) := by
            rw [hαxG, hχx]
          have hαy : maskAlpha D A v (primeGen R v) j y =
              (maskTau D A v (primeGen R v) j)⁻¹ * (χ y) ^ (-(j.1 : ℤ)) := by
            rw [hαyG, hχy]
          have hχxne : χ x ≠ 0 :=
            (MulChar.apply_ne_zero_iff).2 (isUnit_iff_ne_zero.mpr hx)
          have hχyne : χ y ≠ 0 :=
            (MulChar.apply_ne_zero_iff).2 (isUnit_iff_ne_zero.mpr hy)
          let k : ℤ := (4 : ℤ) - j.1
          have hcombineX : (χ x) ^ (-(j.1 : ℤ)) * (χ x) ^ (4 : ℤ) = (χ x) ^ k := by
            calc
              _ = (χ x) ^ ((-(j.1 : ℤ)) + 4) :=
                (zpow_add₀ hχxne _ _).symm
              _ = _ := by congr 1 <;> dsimp [k] <;> ring
          have hcombineY : (χ y) ^ (-(j.1 : ℤ)) * (χ y) ^ (4 : ℤ) = (χ y) ^ k := by
            calc
              _ = (χ y) ^ ((-(j.1 : ℤ)) + 4) :=
                (zpow_add₀ hχyne _ _).symm
              _ = _ := by congr 1 <;> dsimp [k] <;> ring
          have horbit := hchiOrbitPow x hx hphix k
          have hinvpow : χ (y⁻¹) ^ (-k) = (χ y) ^ k := by
            rw [hchiInv y hy, inv_zpow]
            simp
          calc
            _ = (maskTau D A v (primeGen R v) j)⁻¹ *
                ((χ x) ^ (-(j.1 : ℤ)) * (χ x) ^ (4 : ℤ)) := by
              rw [hαx, hχx, hnatX]
              ac_rfl
            _ = (maskTau D A v (primeGen R v) j)⁻¹ * (χ x) ^ k := by
              rw [hcombineX]
            _ = (maskTau D A v (primeGen R v) j)⁻¹ *
                (localChi D v t ^ k * χ (phi x) ^ (-k)) := by
              rw [horbit]
            _ = localChi D v t ^ k *
                ((maskTau D A v (primeGen R v) j)⁻¹ * (χ y) ^ k) := by
              rw [show phi x = y⁻¹ by
                rw [show x = τ * y by rfl, hphiScale y hy], hinvpow]
              ac_rfl
            _ = localChi D v t ^ k *
                (maskAlpha D A v (primeGen R v) j y *
                  chi D v (algebraMap (𝓞 F) F y.out) ^ 4) := by
              rw [hαy, hχy, hnatY, ← hcombineY]
              ac_rfl
      let g : (𝓞 F ⧸ v.asIdeal) → ℂ := fun y => ft (τ * y)
      have hbijInv : Function.Bijective (fun x : 𝓞 F ⧸ v.asIdeal => τ⁻¹ * x) :=
        mulLeft_bijective₀ τ⁻¹ (inv_ne_zero hτne)
      have hsumReindex : (∑ x : 𝓞 F ⧸ v.asIdeal, ft x) =
          ∑ y : 𝓞 F ⧸ v.asIdeal, ft (τ * y) := by
        have hτcancel : τ * τ⁻¹ = 1 := mul_inv_cancel₀ hτne
        have hmul (x : 𝓞 F ⧸ v.asIdeal) : τ * (τ⁻¹ * x) = x := by
          calc
            τ * (τ⁻¹ * x) = (τ * τ⁻¹) * x := by ac_rfl
            _ = 1 * x := congrArg (fun z : 𝓞 F ⧸ v.asIdeal => z * x) hτcancel
            _ = x := by simp
        have hpoint (x : 𝓞 F ⧸ v.asIdeal) : ft x = g (τ⁻¹ * x) := by
          dsimp [g]
          exact (congrArg ft (hmul x)).symm
        simpa [g] using Fintype.sum_bijective
          (fun x : 𝓞 F ⧸ v.asIdeal => τ⁻¹ * x) hbijInv ft g hpoint
      have hsumScale : (∑ᶠ x, ft x) =
          localChi D v t ^ ((4 : ℤ) - j.1) * ∑ᶠ y, f1 y := by
        calc
          (∑ᶠ x, ft x) = ∑ x, ft x := hft
          _ = ∑ y, ft (τ * y) := hsumReindex
          _ = ∑ y, localChi D v t ^ ((4 : ℤ) - j.1) * f1 y := by
            apply Finset.sum_congr rfl
            intro y _
            by_cases hy : y = 0
            · subst y
              simp [ft, f1]
            · have hxy := hcoeffScale y hy
              have hph := hphiScale y hy
              simp only [ft, f1, if_neg (mul_ne_zero hτne hy), if_neg hy]
              rw [hxy, hph]
              ring
          _ = localChi D v t ^ ((4 : ℤ) - j.1) * ∑ y, f1 y := by
            rw [Finset.mul_sum]
          _ = localChi D v t ^ ((4 : ℤ) - j.1) * ∑ᶠ y, f1 y := by rw [← hf1]
      have hlocalChiOne : localChi D v (1 : (v.adicCompletion F)ˣ) = 1 :=
        (ArtinPrimitiveRoots.A1.Theta.localChi_basic (D := D) (v := v) hv6).1
      have hRt : localR R v j 0 t =
          localChi D v t ^ (4 : ℤ) * ∑ᶠ x, ft x := by
        rw [reflectionAux_rf_localR_formula R v hv j 0 t htLoc, hphaseFinsumT, hWzero]
        simp only [mul_zero, add_zero, one_mul]
      have hRone : localR R v j 0 1 = ∑ᶠ y, f1 y := by
        rw [reflectionAux_rf_localR_formula R v hv j 0 1 hOneLoc, hphaseFinsumOne, hWzero]
        simp [hlocalChiOne]
      have hlocalChiNonzero : localChi D v t ≠ 0 := by
        intro hz
        rw [hz] at hlocalChiNorm
        norm_num at hlocalChiNorm
      have hB : localB j (Int.toNat (0 : ℤ)) =
          (4 : ℤ) + ((4 : ℤ) - j.1) := by
        simp [localB]
        ring
      rw [hRt, hRone, hsumScale]
      calc
        localChi D v t ^ (4 : ℤ) *
            (localChi D v t ^ ((4 : ℤ) - j.1) * ∑ᶠ y, f1 y) =
          localChi D v t ^ ((4 : ℤ) + ((4 : ℤ) - j.1)) * ∑ᶠ y, f1 y := by
            calc
              _ = (localChi D v t ^ (4 : ℤ) *
                    localChi D v t ^ ((4 : ℤ) - j.1)) * ∑ᶠ y, f1 y := by ac_rfl
              _ = localChi D v t ^ ((4 : ℤ) + ((4 : ℤ) - j.1)) * ∑ᶠ y, f1 y := by
                exact congrArg (fun z : ℂ => z * ∑ᶠ y, f1 y)
                  ((zpow_add₀ hlocalChiNonzero (4 : ℤ) ((4 : ℤ) - j.1)).symm)
        _ = (∑ᶠ y, f1 y) *
            localChi D v t ^ localB j (Int.toNat (0 : ℤ)) := by
              rw [hB]
              ac_rfl
    · have hepos : 0 < e := by omega
      have hlocalChiOne : localChi D v (1 : (v.adicCompletion F)ˣ) = 1 :=
        (ArtinPrimitiveRoots.A1.Theta.localChi_basic (D := D) (v := v) hv6).1
      have hnatPos : e.toNat ≠ 0 := by omega
      have hnat : (e.toNat : ℤ) = e := Int.toNat_of_nonneg he
      have hB : localB j e.toNat = (4 : ℤ) + 2 * e := by
        simp [localB, hnatPos, hnat]
      let sum0 : ℂ := ∑ᶠ x : 𝓞 F ⧸ v.asIdeal, if x = 0 then 0 else
        maskAlpha D A v (primeGen R v) j x *
          chi D v (algebraMap (𝓞 F) F x.out) ^ 4
      have hRt : localR R v j e t =
          localW R v e * localChi D v t ^ (4 + 2 * e) * sum0 := by
        rw [reflectionAux_rf_localR_formula R v hv j e t htLoc, hphaseSum hepos t htLoc]
      have hRone : localR R v j e 1 =
          localW R v e * localChi D v (1 : (v.adicCompletion F)ˣ) ^ (4 + 2 * e) * sum0 := by
        rw [reflectionAux_rf_localR_formula R v hv j e 1 hOneLoc, hphaseSum hepos 1 hOneLoc]
      rw [hRt, hRone, hlocalChiOne, hB]
      rw [one_zpow]
      ring
  · intro he hj4
    rw [reflectionAux_rf_localR_formula R v hv j e 1 hOneLoc, hphaseSum he 1 hOneLoc]
    rw [reflectionAux_rf_local_positive_alpha_chi_sum D S A v (primeGen R v) χ hχval hχorder j]
    simp [hj4]
  · intro he hmod
    have hWzero : localW R v e = 0 := by
      rw [reflectionAux_rf_localW_table R v hv e]
      simp [sphericalTable, not_lt.mpr he, hmod]
    rw [reflectionAux_rf_localR_formula R v hv j e 1 hOneLoc, hWzero]
    simp

end Reflection

end ArtinPrimitiveRoots.A2
