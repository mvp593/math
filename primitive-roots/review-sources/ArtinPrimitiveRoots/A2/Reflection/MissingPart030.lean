import ArtinPrimitiveRoots.A2.Reflection.MissingPrimeNorm
import ArtinPrimitiveRoots.A2.Reflection.MissingPart029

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
/-- lem:reflection-local-Weyl, 04:339-431. The zero residue has its own masked value. -/
theorem rf_local_zero_digit : ∀ v, v ∉ S.Sf → ∀ ν : Fˣ,
  maskAlpha D A v (primeGen R v) 0 0 * R.T.Wv v (R.C.a v (toLoc v ν) * R.C.w v) =
    (1 - (qI v.asIdeal : ℂ)⁻¹) * R.T.Wv v (R.C.a v (toLoc v ν)) := by
  intro v hv ν
  have hmask : maskAlpha D A v (primeGen R v) 0 0 =
      1 - (qI v.asIdeal : ℂ)⁻¹ := by
    simp [maskAlpha, qI]
  rw [hmask, R.T.Wv_right v hv (R.C.a v (toLoc v ν)) (R.C.w v)
    (R.C.w_Kext v hv) (R.C.w_mem v)]
/-- def:rf-active: ideal support and inactive scalar, completing the old partial node. -/
def activeFactor (h f : S.ExtIdeal) : Prop :=
  Squarefree f.1 ∧ (∀ v ∈ R.exterior.support f, v ∈ R.exterior.support h) ∧
    ∀ v ∈ R.exterior.support h, idealExp v h.1 % 6 ≠ 0 → v ∈ R.exterior.support f

def activeNumerator (f a : S.ExtIdeal) : Prop :=
  (∀ v ∈ R.exterior.support a, v ∈ R.exterior.support f) ∧
    ∀ v ∈ R.exterior.support f, idealExp v a.1 % 3 = 0 ∨ idealExp v a.1 % 3 = 1

def inactiveScalar (h f : S.ExtIdeal) : ℂ :=
  ((R.exterior.support h).filter (fun v => v ∉ R.exterior.support f)).prod
    (fun v : FinPlace F => 1 - (qI v.asIdeal : ℂ)⁻¹)

theorem reflectionAux_rf_local_g2_norm_one
    (R : ReflectionSetup D S H Bd A ϑ bc μ v0) (v : FinPlace F)
    (hv : v ∉ S.Sf) : ‖ArtinPrimitiveRoots.A1.g2 D A v‖ = 1 := by
  classical
  let Q := 𝓞 F ⧸ v.asIdeal
  letI := ArtinPrimitiveRoots.A2.bridgeResidueField v
  letI : Fintype Q := ArtinPrimitiveRoots.A2.bridgeResidueFintype v
  have hv6 : (6 : 𝓞 F) ∉ v.asIdeal := fun h => hv (S.over6 v h)
  have hpgen : S.IsGen (primeGen R v : F) v.asIdeal := by
    simpa [primeGen, hv, R.exterior.prime_val] using
      (bc.gen_spec (R.exterior.prime v hv)).1
  obtain ⟨_, ⟨χ₁, hχord, hχval⟩, ⟨ψ, hψprim, hψval⟩⟩ :=
    ArtinPrimitiveRoots.A2.a2_bridge_FINITE_CHAR D S A v hv (primeGen R v) hpgen
  let χ₂ : MulChar Q ℂ := χ₁ ^ 2
  have hχ₂val (x : Q) : χ₂ x = chiPow D v (algebraMap (𝓞 F) F x.out) 2 := by
    change (χ₁ ^ 2) x = chiPow D v (algebraMap (𝓞 F) F x.out) 2
    rw [MulChar.pow_apply' χ₁ (by norm_num : (2 : ℕ) ≠ 0) x]
    by_cases hx : x = 0
    · subst x
      have hres := (ArtinPrimitiveRoots.A2.a2_bridge_SYMBOL D S).residue_algebraMap
        v (0 : 𝓞 F)
      simp only [map_zero] at hres
      simp [hχval, chiPow, hres]
    · have hres := (ArtinPrimitiveRoots.A2.a2_bridge_SYMBOL D S).residue_algebraMap v x.out
      have hr : residue v (algebraMap (𝓞 F) F x.out) ≠ 0 := by
        rw [hres, Ideal.Quotient.mk_out]
        exact hx
      rw [hχval x,
        (ArtinPrimitiveRoots.A2.a2_bridge_SYMBOL D S).chiPow_nonzero v
          (algebraMap (𝓞 F) F x.out) 1 hr,
        (ArtinPrimitiveRoots.A2.a2_bridge_SYMBOL D S).chiPow_nonzero v
          (algebraMap (𝓞 F) F x.out) 2 hr]
      simp
  have hχ₂ne : χ₂ ≠ 1 := by
    intro h
    have hpow : χ₁ ^ 2 = 1 := by simpa [χ₂] using h
    have hdiv : orderOf χ₁ ∣ 2 := orderOf_dvd_of_pow_eq_one hpow
    rw [hχord] at hdiv
    norm_num at hdiv
  let pLoc := toLoc v (primeGen R v)
  let πLoc := toLoc v (Units.mk0 (unif v) (unif_ne_zero v))
  let bLoc : (v.adicCompletion F)ˣ := pLoc / πLoc
  have hbLoc : ArtinPrimitiveRoots.A1.Theta.IsLocUnit v bLoc :=
    (reflectionAux_rf_local_primeGen_ratio_isLocUnit R v hv).2
  obtain ⟨a, ha, hclose⟩ := reflectionAux_rf_localChi_has_approximant D v hv6 bLoc hbLoc
  let τ : Q := Ideal.Quotient.mk v.asIdeal a
  have hτne : τ ≠ 0 := by
    intro h
    exact ha ((Ideal.Quotient.eq_zero_iff_mem).1 h)
  have hτunit : τ * τ⁻¹ = 1 := mul_inv_cancel₀ hτne
  have hτinvunit : τ⁻¹ * τ = 1 := inv_mul_cancel₀ hτne
  have hχcharpow : χ₁ ^ 6 = 1 := by
    have h := pow_orderOf_eq_one χ₁
    simpa [hχord] using h
  have hχroot : (χ₁ τ) ^ 6 = 1 := by
    have h := congrArg (fun χ : MulChar Q ℂ => χ τ) hχcharpow
    calc
      (χ₁ τ) ^ 6 = (χ₁ ^ 6) τ :=
        (MulChar.pow_apply' χ₁ (by norm_num : (6 : ℕ) ≠ 0) τ).symm
      _ = (1 : MulChar Q ℂ) τ := h
      _ = 1 := by
        change (1 : MulChar Q ℂ) (Units.mk0 τ hτne : Q) = 1
        exact MulChar.one_apply_coe (Units.mk0 τ hτne)
  have hχnorm : ‖χ₁ τ‖ = 1 :=
    (isOfFinOrder_iff_pow_eq_one).2 ⟨6, by norm_num, hχroot⟩ |>.norm_eq_one
  have hχinvEval : χ₁ (τ⁻¹) = (χ₁ τ)⁻¹ := by
    have hmul : χ₁ τ * χ₁ (τ⁻¹) = 1 := by
      calc
        χ₁ τ * χ₁ (τ⁻¹) = χ₁ (τ * τ⁻¹) := (map_mul χ₁ τ (τ⁻¹)).symm
        _ = χ₁ 1 := by rw [hτunit]
        _ = 1 := map_one χ₁
    exact eq_inv_of_mul_eq_one_right hmul
  have hχ₂inv : χ₂ (τ⁻¹) = (χ₁ τ) ^ (-(2 : ℤ)) := by
    change (χ₁ ^ 2) (τ⁻¹) = _
    rw [MulChar.pow_apply' χ₁ (by norm_num : (2 : ℕ) ≠ 0) (τ⁻¹), hχinvEval]
    simp [zpow_neg]
  have hχfactorNorm : ‖χ₂ (τ⁻¹)‖ = 1 := by
    rw [hχ₂inv, norm_zpow, hχnorm]
    norm_num
  have hχphase (x : Q) (hx : x ≠ 0) :
      A.ψ v (algebraMap F (v.adicCompletion F)
        (algebraMap (𝓞 F) F x.out / (unif v : F))) = ψ (x * τ) := by
    let xF : F := algebraMap (𝓞 F) F x.out
    have hxFne : xF ≠ 0 := by
      intro hzero
      have hxval := reflectionAux_rf_local_residue_val_one D S v x hx
      have hzero' : algebraMap (𝓞 F) F x.out = 0 := by
        simpa [xF] using hzero
      rw [hzero'] at hxval
      norm_num at hxval
    let xUnit : Fˣ := Units.mk0 xF hxFne
    let xLoc : (v.adicCompletion F)ˣ := toLoc v xUnit
    have hxLocMap : (xLoc : v.adicCompletion F) =
        algebraMap F (v.adicCompletion F) xF := by
      change algebraMap F (v.adicCompletion F) (xUnit : F) = _
      simp [xUnit]
    have hxLocVal : Valued.v (xLoc : v.adicCompletion F) = 1 := by
      calc
        Valued.v (xLoc : v.adicCompletion F) =
            Valued.v (algebraMap F (v.adicCompletion F) xF) :=
          congrArg Valued.v hxLocMap
        _ = v.valuation F xF := v.valuedAdicCompletion_eq_valuation' xF
        _ = 1 := by simpa [xF] using reflectionAux_rf_local_residue_val_one D S v x hx
    have hmem : x.out * a ∉ v.asIdeal := by
      intro hm
      have hz : Ideal.Quotient.mk v.asIdeal (x.out * a) = 0 :=
        (Ideal.Quotient.eq_zero_iff_mem).2 hm
      have hprod : Ideal.Quotient.mk v.asIdeal (x.out * a) = x * τ := by
        rw [map_mul]
        simp [τ]
      apply mul_ne_zero hx hτne
      calc
        x * τ = Ideal.Quotient.mk v.asIdeal (x.out * a) := hprod.symm
        _ = 0 := hz
    have hcloseProd :
        Valued.v (((xLoc * bLoc : (v.adicCompletion F)ˣ) : v.adicCompletion F) -
          algebraMap F (v.adicCompletion F)
            (algebraMap (𝓞 F) F (x.out * a))) < 1 := by
      have hdiff :
          ((xLoc * bLoc : (v.adicCompletion F)ˣ) : v.adicCompletion F) -
              algebraMap F (v.adicCompletion F) (algebraMap (𝓞 F) F (x.out * a)) =
            algebraMap F (v.adicCompletion F) xF *
              ((bLoc : v.adicCompletion F) -
                algebraMap F (v.adicCompletion F) (algebraMap (𝓞 F) F a)) := by
        simp only [Units.val_mul, hxLocMap, map_mul]
        dsimp [xF]
        ring
      calc
        _ = Valued.v (algebraMap F (v.adicCompletion F) xF) *
              Valued.v ((bLoc : v.adicCompletion F) -
                algebraMap F (v.adicCompletion F) (algebraMap (𝓞 F) F a)) := by
              rw [hdiff, map_mul]
        _ = 1 * Valued.v ((bLoc : v.adicCompletion F) -
              algebraMap F (v.adicCompletion F) (algebraMap (𝓞 F) F a)) := by
              rw [← hxLocMap, hxLocVal]
        _ < 1 := by simpa using hclose
    have hphaseArg :
        (((pLoc⁻¹ * (xLoc * bLoc) : (v.adicCompletion F)ˣ) : v.adicCompletion F)) =
          algebraMap F (v.adicCompletion F)
            (algebraMap (𝓞 F) F x.out / (unif v : F)) := by
      have hunit : pLoc⁻¹ * (xLoc * bLoc) = xLoc / πLoc := by
        apply Units.ext
        simp only [Units.val_mul, Units.val_inv_eq_inv_val, Units.val_div_eq_div_val]
        dsimp [bLoc]
        rw [Units.val_div_eq_div_val]
        change (pLoc : v.adicCompletion F)⁻¹ *
            ((xLoc : v.adicCompletion F) *
              ((pLoc : v.adicCompletion F) / (πLoc : v.adicCompletion F))) =
          (xLoc : v.adicCompletion F) / (πLoc : v.adicCompletion F)
        field_simp [Units.ne_zero pLoc, Units.ne_zero πLoc]
      rw [hunit, Units.val_div_eq_div_val, hxLocMap]
      change (algebraMap F (v.adicCompletion F) xF) /
          (algebraMap F (v.adicCompletion F) (unif v : F)) = _
      rw [← map_div₀]
    have happrox := reflectionAux_rf_local_phase_approximant R v hv (xLoc * bLoc)
      (x.out * a) hmem hcloseProd
    have hfinitePhase := reflectionAux_rf_local_addchar_out_phase R v hv ψ hψval (x.out * a) hmem
    have hquot : Ideal.Quotient.mk v.asIdeal (x.out * a) = x * τ := by
      rw [map_mul]
      simp [τ]
    calc
      A.ψ v (algebraMap F (v.adicCompletion F)
          (algebraMap (𝓞 F) F x.out / (unif v : F))) =
          A.ψ v (((pLoc⁻¹ * (xLoc * bLoc) : (v.adicCompletion F)ˣ) : v.adicCompletion F)) :=
            congrArg (A.ψ v) hphaseArg.symm
      _ = A.ψ v (algebraMap F (v.adicCompletion F)
          (algebraMap (𝓞 F) F (x.out * a) / (primeGen R v : F))) := happrox
      _ = ψ (Ideal.Quotient.mk v.asIdeal (x.out * a)) := hfinitePhase.symm
      _ = ψ (x * τ) := by rw [hquot]
  have hsumDigits :
      (∑ᶠ x : Q, chiPow D v (algebraMap (𝓞 F) F x.out) 2 *
          A.ψ v (algebraMap F (v.adicCompletion F)
            (algebraMap (𝓞 F) F x.out / (unif v : F))) ) =
        ∑ x : Q, χ₂ x * ψ (x * τ) := by
    rw [finsum_eq_sum_of_fintype]
    apply Finset.sum_congr rfl
    intro x hx
    by_cases hx0 : x = 0
    · subst x
      have hres0 : residue v
          (algebraMap (𝓞 F) F ((0 : Q).out)) = 0 := by
        simpa using (ArtinPrimitiveRoots.A2.a2_bridge_SYMBOL D S).residue_algebraMap
          v ((0 : Q).out)
      rw [hχ₂val 0]
      simp [chiPow, hres0]
    · rw [← hχ₂val x, hχphase x hx0]
  let e : Q ≃ Q :=
    { toFun := fun x => x * τ
      invFun := fun x => x * τ⁻¹
      left_inv := by
        intro x
        calc
          (x * τ) * τ⁻¹ = x * (τ * τ⁻¹) := by ac_rfl
          _ = x * 1 := by rw [hτunit]
          _ = x := by simp
      right_inv := by
        intro x
        calc
          (x * τ⁻¹) * τ = x * (τ⁻¹ * τ) := by ac_rfl
          _ = x * 1 := by rw [hτinvunit]
          _ = x := by simp }
  have hsumScale :
      (∑ x : Q, χ₂ x * ψ (x * τ)) = χ₂ (τ⁻¹) * gaussSum χ₂ ψ := by
    let f : Q → ℂ := fun y => χ₂ (y * τ⁻¹) * ψ ((y * τ⁻¹) * τ)
    have hcancel (y : Q) : (y * τ⁻¹) * τ = y := by
      calc
        (y * τ⁻¹) * τ = y * (τ⁻¹ * τ) := by ac_rfl
        _ = y * 1 := by rw [hτinvunit]
        _ = y := by simp
    have hf (x : Q) : f (e x) = χ₂ x * ψ (x * τ) := by
      dsimp [f, e]
      rw [show (x * τ) * τ⁻¹ = x by
        calc
          (x * τ) * τ⁻¹ = x * (τ * τ⁻¹) := by ac_rfl
          _ = x * 1 := by rw [hτunit]
          _ = x := by simp]
    calc
      _ = ∑ x : Q, f (e x) := by
        apply Finset.sum_congr rfl
        intro x hx
        exact (hf x).symm
      _ = ∑ y : Q, f y := Equiv.sum_comp e f
      _ = ∑ y : Q, (χ₂ y * χ₂ (τ⁻¹)) * ψ y := by
        apply Finset.sum_congr rfl
        intro y hy
        dsimp [f]
        rw [map_mul, hcancel y]
      _ = χ₂ (τ⁻¹) * ∑ y : Q, χ₂ y * ψ y := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro y hy
        ring
      _ = χ₂ (τ⁻¹) * gaussSum χ₂ ψ := by simp [gaussSum]
  have hg2 : ArtinPrimitiveRoots.A1.g2 D A v =
      (((Ideal.absNorm v.asIdeal : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) *
        (χ₂ (τ⁻¹) * gaussSum χ₂ ψ) := by
    unfold ArtinPrimitiveRoots.A1.g2
    rw [hsumDigits, hsumScale]
  have hqpos : 0 < qI v.asIdeal := lt_trans zero_lt_one (qI_prime_gt_one v)
  have hqcard : (Ideal.absNorm v.asIdeal : ℝ) = (Fintype.card Q : ℝ) := by
    rw [Ideal.absNorm_apply, Submodule.cardQuot_apply, Nat.card_eq_fintype_card]
  have hgauss := reflectionAux_rf_gauss_sum_norm χ₂ ψ hχ₂ne hψprim
  have hgauss' : ‖gaussSum χ₂ ψ‖ =
      Real.sqrt (Ideal.absNorm v.asIdeal : ℝ) :=
    hgauss.trans (congrArg Real.sqrt hqcard).symm
  have hscale : ‖(((Ideal.absNorm v.asIdeal : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ)‖ =
      Ideal.absNorm v.asIdeal ^ (-(1 / 2 : ℝ)) := by
    calc
      _ = |(Ideal.absNorm v.asIdeal : ℝ) ^ (-(1 / 2 : ℝ))| := Complex.norm_real _
      _ = (Ideal.absNorm v.asIdeal : ℝ) ^ (-(1 / 2 : ℝ)) :=
        abs_of_nonneg (Real.rpow_nonneg (by positivity) _)
  rw [hg2, norm_mul, norm_mul, hscale, hχfactorNorm, one_mul, hgauss']
  have hpow :
      (Ideal.absNorm v.asIdeal : ℝ) ^ (-(1 / 2 : ℝ)) *
        Real.sqrt (Ideal.absNorm v.asIdeal : ℝ) = 1 := by
    rw [Real.sqrt_eq_rpow]
    rw [← Real.rpow_add (by positivity : (0 : ℝ) < Ideal.absNorm v.asIdeal)]
    norm_num
  exact hpow


end Reflection

end ArtinPrimitiveRoots.A2
