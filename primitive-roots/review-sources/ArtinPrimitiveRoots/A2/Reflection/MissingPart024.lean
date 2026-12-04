import ArtinPrimitiveRoots.A2.Reflection.MissingPart023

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
theorem reflectionAux_rf_localWeyl_cover_group
    (R : ReflectionSetup D S H Bd A ϑ bc μ v0) (v : FinPlace F) (hv : v ∉ S.Sf)
    (Hh X : (v.adicCompletion F)ˣ) :
    ∃ ζ : rootsOfUnity 3 ℂ,
      ((ζ : ℂˣ) : ℂ) = extCocycle D v X (-(Hh⁻¹ * Hh⁻¹)) ∧
      R.C.a v X * R.C.w v * R.C.n v (Multiplicative.ofAdd (Hh : v.adicCompletion F)) =
        R.C.z ζ *
          (R.C.n v (Multiplicative.ofAdd ((Hh⁻¹ * X : (v.adicCompletion F)ˣ) : _)) *
            R.C.a v (X * (-(Hh⁻¹ * Hh⁻¹))) *
            R.C.nbar v (Multiplicative.ofAdd ((Hh⁻¹ : (v.adicCompletion F)ˣ) : _))) := by
  obtain ⟨ζ, hζ, hmul⟩ := R.C.a_mul v hv X (-(Hh⁻¹ * Hh⁻¹))
  have hna :
      R.C.n v (Multiplicative.ofAdd ((Hh⁻¹ * X : (v.adicCompletion F)ˣ) : _)) *
        R.C.a v X =
      R.C.a v X * R.C.n v (Multiplicative.ofAdd ((Hh⁻¹ : (v.adicCompletion F)ˣ) : _)) := by
    simpa [mul_assoc] using R.C.lift_na v
      ((Hh⁻¹ * X : (v.adicCompletion F)ˣ) : v.adicCompletion F) X
  refine ⟨ζ, hζ, ?_⟩
  calc
    R.C.a v X * R.C.w v * R.C.n v (Multiplicative.ofAdd (Hh : v.adicCompletion F)) =
        R.C.a v X * (R.C.w v * R.C.n v (Multiplicative.ofAdd (Hh : v.adicCompletion F))) := by
          rw [mul_assoc]
    _ = R.C.a v X *
        (R.C.n v (Multiplicative.ofAdd ((Hh⁻¹ : (v.adicCompletion F)ˣ) : _)) *
          R.C.a v (-(Hh⁻¹ * Hh⁻¹)) *
          R.C.nbar v (Multiplicative.ofAdd ((Hh⁻¹ : (v.adicCompletion F)ˣ) : _))) := by
          rw [R.C.lift_wn v Hh]
    _ = (R.C.a v X *
          R.C.n v (Multiplicative.ofAdd ((Hh⁻¹ : (v.adicCompletion F)ˣ) : _))) *
          R.C.a v (-(Hh⁻¹ * Hh⁻¹)) *
          R.C.nbar v (Multiplicative.ofAdd ((Hh⁻¹ : (v.adicCompletion F)ˣ) : _)) := by
          simp [mul_assoc]
    _ = (R.C.n v (Multiplicative.ofAdd ((Hh⁻¹ * X : (v.adicCompletion F)ˣ) : _)) *
          R.C.a v X) * R.C.a v (-(Hh⁻¹ * Hh⁻¹)) *
          R.C.nbar v (Multiplicative.ofAdd ((Hh⁻¹ : (v.adicCompletion F)ˣ) : _)) := by
          rw [← hna]
    _ = R.C.n v (Multiplicative.ofAdd ((Hh⁻¹ * X : (v.adicCompletion F)ˣ) : _)) *
          (R.C.a v X * R.C.a v (-(Hh⁻¹ * Hh⁻¹))) *
          R.C.nbar v (Multiplicative.ofAdd ((Hh⁻¹ : (v.adicCompletion F)ˣ) : _)) := by
          simp [mul_assoc]
    _ = R.C.n v (Multiplicative.ofAdd ((Hh⁻¹ * X : (v.adicCompletion F)ˣ) : _)) *
          (R.C.z ζ * R.C.a v (X * (-(Hh⁻¹ * Hh⁻¹)))) *
          R.C.nbar v (Multiplicative.ofAdd ((Hh⁻¹ : (v.adicCompletion F)ˣ) : _)) := by
          rw [hmul]
    _ = R.C.z ζ *
          (R.C.n v (Multiplicative.ofAdd ((Hh⁻¹ * X : (v.adicCompletion F)ˣ) : _)) *
            R.C.a v (X * (-(Hh⁻¹ * Hh⁻¹))) *
            R.C.nbar v (Multiplicative.ofAdd ((Hh⁻¹ : (v.adicCompletion F)ˣ) : _))) := by
          calc
            _ = (R.C.n v (Multiplicative.ofAdd
                  ((Hh⁻¹ * X : (v.adicCompletion F)ˣ) : _)) * R.C.z ζ) *
                  (R.C.a v (X * (-(Hh⁻¹ * Hh⁻¹))) *
                    R.C.nbar v (Multiplicative.ofAdd ((Hh⁻¹ : (v.adicCompletion F)ˣ) : _))) := by
                  simp [mul_assoc]
            _ = (R.C.z ζ * R.C.n v (Multiplicative.ofAdd
                  ((Hh⁻¹ * X : (v.adicCompletion F)ˣ) : _))) *
                  (R.C.a v (X * (-(Hh⁻¹ * Hh⁻¹))) *
                    R.C.nbar v (Multiplicative.ofAdd ((Hh⁻¹ : (v.adicCompletion F)ˣ) : _))) := by
                  rw [R.C.z_central ζ]
            _ = _ := by simp [mul_assoc]

theorem reflectionAux_rf_localWeyl_nonzero_summand
    (R : ReflectionSetup D S H Bd A ϑ bc μ v0) (v : FinPlace F) (hv : v ∉ S.Sf)
    (e : ℤ) (t : (v.adicCompletion F)ˣ)
    (ht : ArtinPrimitiveRoots.A1.Theta.IsLocUnit v t)
    (x : 𝓞 F ⧸ v.asIdeal) (hx : x ≠ 0) :
    R.T.Wv v (R.C.a v (toLoc v (primeGen R v) ^ (e - 2) * t) * R.C.w v *
      R.C.n v (Multiplicative.ofAdd (algebraMap F _
        (algebraMap (𝓞 F) F x.out / (primeGen R v : F))))) =
    localW R v e * localChi D v t ^ (4 + 2 * e) *
      chi D v (algebraMap (𝓞 F) F x.out) ^ 4 *
        A.ψ v (((toLoc v (primeGen R v) ^ (e - 1) * t :
          (v.adicCompletion F)ˣ) : _) / algebraMap F _ (algebraMap (𝓞 F) F x.out)) := by
  classical
  let SB := ArtinPrimitiveRoots.A2.a2_bridge_SYMBOL D S
  let xF : F := algebraMap (𝓞 F) F x.out
  have hres : residue v xF = x := by simpa [xF] using SB.residue_algebraMap v x.out
  have hnotMem : x.out ∉ v.asIdeal := reflectionAux_rf_local_residue_not_mem D S v x hx
  have hxFne : xF ≠ 0 := by
    intro hz
    have hzero : residue v (0 : F) = 0 := by
      have h := SB.residue_algebraMap v (0 : 𝓞 F)
      simpa using h
    apply hx
    calc
      x = residue v xF := hres.symm
      _ = residue v 0 := by rw [hz]
      _ = 0 := hzero
  let xu : Fˣ := Units.mk0 xF hxFne
  let xLoc : (v.adicCompletion F)ˣ := toLoc v xu
  have hxVal : v.valuation F xF = 1 := reflectionAux_rf_local_residue_val_one D S v x hx
  have hxLocVal : Valued.v (xLoc : v.adicCompletion F) = 1 := by
    change Valued.v (algebraMap F (v.adicCompletion F) xF) = 1
    simp only [HeightOneSpectrum.algebraMap_adicCompletion, Function.comp_apply,
      Algebra.algebraMap_self, RingHom.id_apply, v.valuedAdicCompletion_eq_valuation', hxVal]
  have hxLoc : ArtinPrimitiveRoots.A1.Theta.IsLocUnit v xLoc := by
    constructor
    · rw [HeightOneSpectrum.mem_adicCompletionIntegers, hxLocVal]
    · rw [HeightOneSpectrum.mem_adicCompletionIntegers]
      have hi : Valued.v (((xLoc⁻¹ : (v.adicCompletion F)ˣ) : v.adicCompletion F)) = 1 := by
        simp [Units.val_inv_eq_inv_val, hxLocVal]
      rw [hi]
  have hchiX : localChi D v xLoc = chi D v xF :=
    reflectionAux_rf_localChi_algInt_unit D S v hv x.out hnotMem
  let p : Fˣ := primeGen R v
  let pLoc : (v.adicCompletion F)ˣ := toLoc v p
  let π : (v.adicCompletion F)ˣ := toLoc v (Units.mk0 (unif v) (unif_ne_zero v))
  let b : (v.adicCompletion F)ˣ := pLoc / π
  let X : (v.adicCompletion F)ˣ := pLoc ^ (e - 2) * t
  let Hh : (v.adicCompletion F)ˣ := xLoc / pLoc
  let Q : (v.adicCompletion F)ˣ := -(Hh⁻¹ * Hh⁻¹)
  let U : (v.adicCompletion F)ˣ := pLoc ^ e * t
  let V : (v.adicCompletion F)ˣ := -(xLoc ^ (-2 : ℤ))
  have hxLocMap : (xLoc : v.adicCompletion F) = algebraMap F (v.adicCompletion F) xF := by
    change algebraMap F (v.adicCompletion F) (xu : F) = _
    simp [xu]
  have hpLocMap : (pLoc : v.adicCompletion F) = algebraMap F (v.adicCompletion F) (p : F) := by
    change algebraMap F (v.adicCompletion F) (p : F) = _
    rfl
  have hHroot : (Hh : v.adicCompletion F) =
      algebraMap F (v.adicCompletion F) (xF / (p : F)) := by
    dsimp [Hh]
    rw [Units.val_div_eq_div_val, hxLocMap, hpLocMap, ← map_div₀]
  have hHinvRoot : (Hh⁻¹ : v.adicCompletion F) =
      algebraMap F (v.adicCompletion F) ((p : F) / xF) := by
    calc
      (Hh⁻¹ : v.adicCompletion F) = ((Hh : v.adicCompletion F)⁻¹) := by simp
      _ = (algebraMap F (v.adicCompletion F) (xF / (p : F)))⁻¹ := by rw [hHroot]
      _ = algebraMap F (v.adicCompletion F) ((xF / (p : F))⁻¹) := by simp
      _ = algebraMap F (v.adicCompletion F) ((p : F) / xF) := by rw [inv_div]
  have hHinvVal : Valued.v (Hh⁻¹ : v.adicCompletion F) = WithZero.exp (-1 : ℤ) := by
    rw [hHinvRoot]
    calc
      Valued.v (algebraMap F (v.adicCompletion F) ((p : F) / xF)) =
          v.valuation F ((p : F) / xF) := v.valuedAdicCompletion_eq_valuation' ((p : F) / xF)
      _ = v.valuation F (p : F) / v.valuation F xF := by rw [map_div₀]
      _ = WithZero.exp (-1 : ℤ) := by
        rw [reflectionAux_rf_local_primeGen_valuation R v hv, hxVal]
        simp
  have hHinvLT : Valued.v (Hh⁻¹ : v.adicCompletion F) < 1 := by
    rw [hHinvVal, WithZero.exp_lt_one_iff]
    norm_num
  have hbProps := reflectionAux_rf_local_primeGen_ratio_isLocUnit R v hv
  have hbLoc : ArtinPrimitiveRoots.A1.Theta.IsLocUnit v b := by
    simpa [b, pLoc, π, p] using hbProps.2
  have hpOrd : ordv v pLoc = 1 := by simpa [pLoc, p] using reflectionAux_rf_local_primeGen_ord R v hv
  have htOrd : ordv v t = 0 := reflectionAux_rf_ordv_zero_of_localUnit v t ht
  have hxOrd : ordv v xLoc = 0 := reflectionAux_rf_ordv_zero_of_localUnit v xLoc hxLoc
  have hOrdX : ordv v X = e - 2 := by
    dsimp [X]
    rw [reflectionAux_rf_local_ordv_mul, reflectionAux_rf_local_ordv_zpow, hpOrd, htOrd]
    ring
  have hOrdU : ordv v U = e := by
    dsimp [U]
    rw [reflectionAux_rf_local_ordv_mul, reflectionAux_rf_local_ordv_zpow, hpOrd, htOrd]
    ring
  have hminusLoc : ArtinPrimitiveRoots.A1.Theta.IsLocUnit v (-1 : (v.adicCompletion F)ˣ) := by
    constructor <;> simp [HeightOneSpectrum.mem_adicCompletionIntegers]
  have hVLoc : ArtinPrimitiveRoots.A1.Theta.IsLocUnit v V := by
    change V ∈ reflectionAux_rf_localUnitSubgroup v
    have hxPow : xLoc ^ (-2 : ℤ) ∈ reflectionAux_rf_localUnitSubgroup v :=
      (reflectionAux_rf_localUnitSubgroup v).zpow_mem hxLoc _
    have hneg : (-1 : (v.adicCompletion F)ˣ) ∈ reflectionAux_rf_localUnitSubgroup v := hminusLoc
    have hmul := (reflectionAux_rf_localUnitSubgroup v).mul_mem hneg hxPow
    change -(xLoc ^ (-2 : ℤ)) ∈ reflectionAux_rf_localUnitSubgroup v
    rw [neg_eq_neg_one_mul]
    exact hmul
  have hOrdV : ordv v V = 0 := reflectionAux_rf_ordv_zero_of_localUnit v V hVLoc
  have hQrel : Q = pLoc ^ (2 : ℤ) * V := by
    simpa [Q, V, Hh] using reflectionAux_rf_localWeyl_torus_units xLoc pLoc (1 : (v.adicCompletion F)ˣ) 2
  have hOrdQ : ordv v Q = 2 := by
    rw [hQrel, reflectionAux_rf_local_ordv_mul, reflectionAux_rf_local_ordv_zpow, hpOrd, hOrdV]
    ring
  have hunitX : unitPart v X = b ^ (e - 2) * t := by
    dsimp [X, pLoc, p]
    exact reflectionAux_rf_local_unitPart_primePower R v hv (e - 2) t ht
  have hunitU : unitPart v U = b ^ e * t := by
    dsimp [U, pLoc, p]
    exact reflectionAux_rf_local_unitPart_primePower R v hv e t ht
  have hunitV : unitPart v V = V := by simp [unitPart, hOrdV]
  have hpLoc : pLoc = π * b := by
    dsimp [b]
    calc
      pLoc = (pLoc / π) * π := (div_mul_cancel _ _).symm
      _ = π * (pLoc / π) := by rw [mul_comm]
  have hunitQ : unitPart v Q = V * b ^ (2 : ℤ) := by
    calc
      unitPart v Q = Q * π ^ (-(2 : ℤ)) := by
        simp only [unitPart]
        rw [hOrdQ]
      _ = pLoc ^ (2 : ℤ) * V * π ^ (-(2 : ℤ)) := by rw [hQrel]
      _ = (π ^ (2 : ℤ) * b ^ (2 : ℤ) * V) * π ^ (-(2 : ℤ)) := by
        rw [hpLoc, mul_zpow]
      _ = V * b ^ (2 : ℤ) := by
        simp only [zpow_neg]
        calc
          π ^ (2 : ℤ) * b ^ (2 : ℤ) * V * (π ^ (2 : ℤ))⁻¹ =
              (π ^ (2 : ℤ) * (π ^ (2 : ℤ))⁻¹) * (V * b ^ (2 : ℤ)) := by ac_rfl
          _ = V * b ^ (2 : ℤ) := by simp
  let hv6 : (6 : 𝓞 F) ∉ v.asIdeal := fun h => hv (S.over6 v h)
  have hbasic := ArtinPrimitiveRoots.A1.Theta.localChi_basic (D := D) (v := v) hv6
  have hchiT6 : localChi D v t ^ (6 : ℕ) = 1 := hbasic.2.2.2.1 t ht
  have hchiB6 : localChi D v b ^ (6 : ℕ) = 1 := hbasic.2.2.2.1 b hbLoc
  have hchiXLoc6 : localChi D v xLoc ^ (6 : ℕ) = 1 := hbasic.2.2.2.1 xLoc hxLoc
  have hBne : localChi D v b ≠ 0 := by
    intro hzero
    rw [hzero] at hchiB6
    norm_num at hchiB6
  have hTne : localChi D v t ≠ 0 := by
    intro hzero
    rw [hzero] at hchiT6
    norm_num at hchiT6
  have hXne : localChi D v xLoc ≠ 0 := by
    intro hzero
    rw [hzero] at hchiXLoc6
    norm_num at hchiXLoc6
  let cB : ℂˣ := Units.mk0 (localChi D v b) hBne
  let cT : ℂˣ := Units.mk0 (localChi D v t) hTne
  let cX : ℂˣ := Units.mk0 (localChi D v xLoc) hXne
  have hCB : (cB : ℂ) = localChi D v b := rfl
  have hCT : (cT : ℂ) = localChi D v t := rfl
  have hCX : (cX : ℂ) = chi D v xF := hchiX
  have hCX6 : cX ^ (6 : ℕ) = 1 := by
    apply Units.ext
    exact hchiXLoc6
  have hBpow : ArtinPrimitiveRoots.A1.Theta.IsLocUnit v (b ^ (e - 2)) := by
    change b ^ (e - 2) ∈ reflectionAux_rf_localUnitSubgroup v
    exact (reflectionAux_rf_localUnitSubgroup v).zpow_mem hbLoc _
  have hChiUnitX : localChi D v (unitPart v X) =
      ((cB ^ (e - 2) * cT : ℂˣ) : ℂ) := by
    rw [hunitX]
    calc
      localChi D v (b ^ (e - 2) * t) =
          localChi D v (b ^ (e - 2)) * localChi D v t := hbasic.2.2.1 _ _ hBpow ht
      _ = ((cB ^ (e - 2) : ℂˣ) : ℂ) * (cT : ℂ) := by
        rw [reflectionAux_rf_localChi_zpow D v hv6 b hbLoc (e - 2)]
        simp only [← hCB, ← hCT, Units.val_zpow_eq_zpow_val]
      _ = ((cB ^ (e - 2) * cT : ℂˣ) : ℂ) := by simp
  have hB2Loc : ArtinPrimitiveRoots.A1.Theta.IsLocUnit v (b ^ (2 : ℤ)) := by
    change b ^ (2 : ℤ) ∈ reflectionAux_rf_localUnitSubgroup v
    exact (reflectionAux_rf_localUnitSubgroup v).zpow_mem hbLoc _
  have hXminus2Loc : ArtinPrimitiveRoots.A1.Theta.IsLocUnit v (xLoc ^ (-2 : ℤ)) := by
    change xLoc ^ (-2 : ℤ) ∈ reflectionAux_rf_localUnitSubgroup v
    exact (reflectionAux_rf_localUnitSubgroup v).zpow_mem hxLoc _
  have hChiV : localChi D v V = ((cX ^ (-2 : ℤ) : ℂˣ) : ℂ) := by
    have hVmul : V = (-1 : (v.adicCompletion F)ˣ) * xLoc ^ (-2 : ℤ) := by
      dsimp [V]
      exact neg_eq_neg_one_mul _
    have hmul := hbasic.2.2.1 (-1) (xLoc ^ (-2 : ℤ)) hminusLoc hXminus2Loc
    calc
      localChi D v V = localChi D v ((-1 : (v.adicCompletion F)ˣ) * xLoc ^ (-2 : ℤ)) := by
        rw [hVmul]
      _ = localChi D v (-1) * localChi D v (xLoc ^ (-2 : ℤ)) := hmul
      _ = (cX ^ (-2 : ℤ) : ℂˣ) := by
        rw [hbasic.2.1, reflectionAux_rf_localChi_zpow D v hv6 xLoc hxLoc (-2), hchiX, ← hCX]
        simp only [one_mul, Units.val_zpow_eq_zpow_val]
      _ = ((cX ^ (-2 : ℤ) : ℂˣ) : ℂ) := rfl
  have hChiUnitQ : localChi D v (unitPart v Q) =
      ((cX ^ (-2 : ℤ) * cB ^ (2 : ℤ) : ℂˣ) : ℂ) := by
    rw [hunitQ]
    have hmul := hbasic.2.2.1 V (b ^ (2 : ℤ)) hVLoc hB2Loc
    calc
      localChi D v (V * b ^ (2 : ℤ)) = localChi D v V * localChi D v (b ^ (2 : ℤ)) := hmul
      _ = ((cX ^ (-2 : ℤ) : ℂˣ) : ℂ) *
          ((cB ^ (2 : ℤ) : ℂˣ) : ℂ) := by
        rw [hChiV, reflectionAux_rf_localChi_zpow D v hv6 b hbLoc (2 : ℤ)]
        simp only [← hCB, Units.val_zpow_eq_zpow_val]
      _ = ((cX ^ (-2 : ℤ) * cB ^ (2 : ℤ) : ℂˣ) : ℂ) := by simp
  have hChiUnitU : localChi D v (unitPart v U) =
      ((cB ^ e * cT : ℂˣ) : ℂ) := by
    rw [hunitU]
    have hBpow' : ArtinPrimitiveRoots.A1.Theta.IsLocUnit v (b ^ e) := by
      change b ^ e ∈ reflectionAux_rf_localUnitSubgroup v
      exact (reflectionAux_rf_localUnitSubgroup v).zpow_mem hbLoc _
    calc
      localChi D v (b ^ e * t) = localChi D v (b ^ e) * localChi D v t :=
        hbasic.2.2.1 _ _ hBpow' ht
      _ = ((cB ^ e : ℂˣ) : ℂ) * (cT : ℂ) := by
        rw [reflectionAux_rf_localChi_zpow D v hv6 b hbLoc e]
        simp only [← hCB, ← hCT, Units.val_zpow_eq_zpow_val]
      _ = ((cB ^ e * cT : ℂˣ) : ℂ) := by simp
  have hscalar1Unit :
      (cB ^ (e - 2) * cT) ^ (4 : ℤ) *
        (cX ^ (-2 : ℤ) * cB ^ (2 : ℤ)) ^ (-2 * (e - 2)) =
      cT ^ (4 : ℤ) * cX ^ (4 * (e - 2)) := by
    calc
      _ = (cB ^ (e - 2)) ^ (4 : ℤ) * cT ^ (4 : ℤ) *
          ((cX ^ (-2 : ℤ)) ^ (-2 * (e - 2)) *
            (cB ^ (2 : ℤ)) ^ (-2 * (e - 2))) := by
              rw [mul_zpow, mul_zpow]
      _ = cB ^ ((e - 2) * 4) * cT ^ (4 : ℤ) *
          (cX ^ ((-2 : ℤ) * (-2 * (e - 2))) *
            cB ^ (2 * (-2 * (e - 2)))) := by
              rw [← zpow_mul, ← zpow_mul, ← zpow_mul]
      _ = (cB ^ ((e - 2) * 4) * cB ^ (2 * (-2 * (e - 2)))) *
          cT ^ (4 : ℤ) * cX ^ ((-2 : ℤ) * (-2 * (e - 2))) := by ac_rfl
      _ = cB ^ ((e - 2) * 4 + 2 * (-2 * (e - 2))) * cT ^ (4 : ℤ) *
          cX ^ ((-2 : ℤ) * (-2 * (e - 2))) := by
              rw [← zpow_add]
      _ = cT ^ (4 : ℤ) * cX ^ (4 * (e - 2)) := by
            have hBexp : (e - 2) * 4 + 2 * (-2 * (e - 2)) = 0 := by ring
            have hXexp : (-2 : ℤ) * (-2 * (e - 2)) = 4 * (e - 2) := by ring
            rw [hBexp, hXexp, zpow_zero]
            simp
  have hcentral1 : extCocycle D v X Q =
      ((cT ^ (4 : ℤ) * cX ^ (4 * (e - 2)) : ℂˣ) : ℂ) := by
    unfold extCocycle
    rw [hOrdQ, hOrdX, hChiUnitX, hChiUnitQ]
    norm_num
    simpa [Units.val_mul, Units.val_zpow_eq_zpow_val] using
      congrArg (fun z : ℂˣ => (z : ℂ)) hscalar1Unit
  have hscalar2Unit :
      (cX ^ (-2 : ℤ)) ^ (-2 * e) = cX ^ (4 * e) := by
    calc
      (cX ^ (-2 : ℤ)) ^ (-2 * e) = cX ^ ((-2 : ℤ) * (-2 * e)) :=
        (zpow_mul cX (-2 : ℤ) (-2 * e)).symm
      _ = cX ^ (4 * e) := by congr 1 <;> ring
  have hcentral2 : extCocycle D v U V =
      ((cX ^ (4 * e) : ℂˣ) : ℂ) := by
    unfold extCocycle
    rw [hOrdV, hOrdU, hChiUnitU, hunitV, hChiV]
    simp only [mul_zero, zpow_zero, one_mul]
    have hmap := congrArg (fun z : ℂˣ => (z : ℂ)) hscalar2Unit
    rw [Units.val_zpow_eq_zpow_val] at hmap
    convert hmap using 1 <;> ring
  have hOneLoc : ArtinPrimitiveRoots.A1.Theta.IsLocUnit v (1 : (v.adicCompletion F)ˣ) := by
    constructor <;> simp [HeightOneSpectrum.mem_adicCompletionIntegers]
  have hunitP : unitPart v (pLoc ^ e) = b ^ e := by
    simpa using reflectionAux_rf_local_unitPart_primePower R v hv e 1 hOneLoc
  have hunitT : unitPart v t = t := by
    simp [unitPart, htOrd]
  have hcentral3 : extCocycle D v (pLoc ^ e) t =
      ((cT ^ (-2 * e) : ℂˣ) : ℂ) := by
    unfold extCocycle
    rw [hunitP, hunitT, htOrd, reflectionAux_rf_local_ordv_zpow v pLoc e, hpOrd]
    simp [hCT, Units.val_zpow_eq_zpow_val]
  have hscalar := reflectionAux_rf_localWeyl_scalar_factor cT cX hCX6 e
  have htotal : extCocycle D v X Q * (extCocycle D v U V)⁻¹ *
      (extCocycle D v (pLoc ^ e) t)⁻¹ =
      localChi D v t ^ (4 + 2 * e) * chi D v xF ^ 4 := by
    calc
      _ = ((cT ^ (4 : ℤ) * cX ^ (4 * (e - 2)) : ℂˣ) : ℂ) *
          (((cX ^ (4 * e) : ℂˣ) : ℂ))⁻¹ * (((cT ^ (-2 * e) : ℂˣ) : ℂ))⁻¹ := by
            rw [hcentral1, hcentral2, hcentral3]
      _ = ((cT ^ (4 : ℤ) * cX ^ (4 * (e - 2)) *
            (cX ^ (4 * e))⁻¹ * (cT ^ (-2 * e))⁻¹ : ℂˣ) : ℂ) := by simp
      _ = ((cT ^ (4 + 2 * e) * cX ^ (4 : ℤ) : ℂˣ) : ℂ) :=
        congrArg (fun z : ℂˣ => (z : ℂ)) hscalar
      _ = localChi D v t ^ (4 + 2 * e) * chi D v xF ^ 4 := by
        simp [hCT, hCX, Units.val_zpow_eq_zpow_val, Units.val_mul]
  have hXQ : X * Q = U * V := by
    simpa [X, Q, U, V, Hh] using reflectionAux_rf_localWeyl_torus_units xLoc pLoc t e
  obtain ⟨ζ₁, hζ₁, hcover⟩ := reflectionAux_rf_localWeyl_cover_group R v hv Hh X
  have hnarg :
      algebraMap F (v.adicCompletion F)
          (algebraMap (𝓞 F) F x.out / (primeGen R v : F)) =
        (Hh : v.adicCompletion F) := by
    simpa [xF, p] using hHroot.symm
  have hHinvLTunit : Valued.v ((Hh⁻¹ : (v.adicCompletion F)ˣ) : v.adicCompletion F) < 1 := by
    simpa using hHinvLT
  have hinput :
      R.C.a v X * R.C.w v * R.C.n v (Multiplicative.ofAdd
          (algebraMap F (v.adicCompletion F)
            (algebraMap (𝓞 F) F x.out / (primeGen R v : F)))) =
        R.C.a v X * R.C.w v * R.C.n v (Multiplicative.ofAdd (Hh : v.adicCompletion F)) := by
    rw [hnarg]
  have hbarK : R.C.nbar v (Multiplicative.ofAdd ((Hh⁻¹ : (v.adicCompletion F)ˣ) : _)) ∈ R.C.Kext :=
    R.C.nbar_Kext v hv ((Hh⁻¹ : (v.adicCompletion F)ˣ) : v.adicCompletion F) hHinvLTunit
  have hbarLoc : R.C.nbar v (Multiplicative.ofAdd ((Hh⁻¹ : (v.adicCompletion F)ˣ) : _)) ∈ R.C.Gloc v :=
    R.C.nbar_mem v ((Hh⁻¹ : (v.adicCompletion F)ˣ) : v.adicCompletion F)
  have hbarRight := R.T.Wv_right v hv (R.C.a v (X * Q))
    (R.C.nbar v (Multiplicative.ofAdd ((Hh⁻¹ : (v.adicCompletion F)ˣ) : _))) hbarK hbarLoc
  obtain ⟨ζ₂, hζ₂, hmul₂⟩ := R.C.a_mul v hv U V
  have hVcompact : R.C.a v V ∈ R.C.Kext := R.C.a_Kext v hv V hVLoc.1 hVLoc.2
  have hVright := R.T.Wv_right v hv (R.C.a v U) (R.C.a v V) hVcompact (R.C.a_mem v V)
  have hζ₂ne : ((ζ₂ : ℂˣ) : ℂ) ≠ 0 := Units.ne_zero (ζ₂ : ℂˣ)
  have hUVlocal : R.T.Wv v (R.C.a v (U * V)) =
      ((ζ₂ : ℂˣ) : ℂ)⁻¹ * R.T.Wv v (R.C.a v U) := by
    calc
      R.T.Wv v (R.C.a v (U * V)) =
          ((ζ₂ : ℂˣ) : ℂ)⁻¹ * (((ζ₂ : ℂˣ) : ℂ) * R.T.Wv v (R.C.a v (U * V))) := by
            rw [← mul_assoc, inv_mul_cancel₀ hζ₂ne, one_mul]
      _ = ((ζ₂ : ℂˣ) : ℂ)⁻¹ * R.T.Wv v (R.C.a v U) := by
            rw [← hVright, hmul₂, R.T.Wv_genuine v hv ζ₂ (R.C.a v (U * V))]
  obtain ⟨ζ₃, hζ₃, hmul₃⟩ := R.C.a_mul v hv (pLoc ^ e) t
  have htcompact : R.C.a v t ∈ R.C.Kext := R.C.a_Kext v hv t ht.1 ht.2
  have htright := R.T.Wv_right v hv (R.C.a v (pLoc ^ e)) (R.C.a v t)
    htcompact (R.C.a_mem v t)
  have hζ₃ne : ((ζ₃ : ℂˣ) : ℂ) ≠ 0 := Units.ne_zero (ζ₃ : ℂˣ)
  have hUlocal : R.T.Wv v (R.C.a v U) =
      ((ζ₃ : ℂˣ) : ℂ)⁻¹ * localW R v e := by
    calc
      R.T.Wv v (R.C.a v U) =
          ((ζ₃ : ℂˣ) : ℂ)⁻¹ * (((ζ₃ : ℂˣ) : ℂ) * R.T.Wv v (R.C.a v U)) := by
            rw [← mul_assoc, inv_mul_cancel₀ hζ₃ne, one_mul]
      _ = ((ζ₃ : ℂˣ) : ℂ)⁻¹ * R.T.Wv v (R.C.a v (pLoc ^ e)) := by
            rw [← htright, hmul₃, R.T.Wv_genuine v hv ζ₃ (R.C.a v U)]
      _ = ((ζ₃ : ℂˣ) : ℂ)⁻¹ * localW R v e := by rfl
  have hWeylTable : R.T.Wv v (R.C.a v (X * Q)) =
      (extCocycle D v U V)⁻¹ *
        ((extCocycle D v (pLoc ^ e) t)⁻¹ * localW R v e) := by
    calc
      R.T.Wv v (R.C.a v (X * Q)) = R.T.Wv v (R.C.a v (U * V)) := by rw [hXQ]
      _ = ((ζ₂ : ℂˣ) : ℂ)⁻¹ * R.T.Wv v (R.C.a v U) := hUVlocal
      _ = ((ζ₂ : ℂˣ) : ℂ)⁻¹ * (((ζ₃ : ℂˣ) : ℂ)⁻¹ * localW R v e) := by rw [hUlocal]
      _ = (extCocycle D v U V)⁻¹ *
          ((extCocycle D v (pLoc ^ e) t)⁻¹ * localW R v e) := by rw [hζ₂, hζ₃]
  have hfactor : ((ζ₁ : ℂˣ) : ℂ) * (extCocycle D v U V)⁻¹ *
      (extCocycle D v (pLoc ^ e) t)⁻¹ =
      localChi D v t ^ (4 + 2 * e) * chi D v xF ^ 4 := by
    rw [hζ₁]
    exact htotal
  calc
    R.T.Wv v (R.C.a v (toLoc v (primeGen R v) ^ (e - 2) * t) * R.C.w v *
        R.C.n v (Multiplicative.ofAdd (algebraMap F _
          (algebraMap (𝓞 F) F x.out / (primeGen R v : F)))) ) =
        R.T.Wv v (R.C.a v X * R.C.w v *
          R.C.n v (Multiplicative.ofAdd (Hh : v.adicCompletion F)) ) := by
            rw [← hinput]
    _ = R.T.Wv v (R.C.z ζ₁ *
          (R.C.n v (Multiplicative.ofAdd ((Hh⁻¹ * X : (v.adicCompletion F)ˣ) : _)) *
            R.C.a v (X * Q) *
            R.C.nbar v (Multiplicative.ofAdd ((Hh⁻¹ : (v.adicCompletion F)ˣ) : _)))) := by
              rw [hcover]
    _ = ((ζ₁ : ℂˣ) : ℂ) *
          R.T.Wv v (R.C.n v (Multiplicative.ofAdd ((Hh⁻¹ * X : (v.adicCompletion F)ˣ) : _)) *
            (R.C.a v (X * Q) *
              R.C.nbar v (Multiplicative.ofAdd ((Hh⁻¹ : (v.adicCompletion F)ˣ) : _)))) := by
              rw [R.T.Wv_genuine v hv ζ₁]
              congr 1
              simp only [mul_assoc]
    _ = ((ζ₁ : ℂˣ) : ℂ) *
          (A.ψ v ((Hh⁻¹ * X : (v.adicCompletion F)ˣ) : v.adicCompletion F) *
            R.T.Wv v (R.C.a v (X * Q) *
              R.C.nbar v (Multiplicative.ofAdd ((Hh⁻¹ : (v.adicCompletion F)ˣ) : _)))) := by
              rw [R.T.Wv_equiv v hv
                ((Hh⁻¹ * X : (v.adicCompletion F)ˣ) : v.adicCompletion F)
                (R.C.a v (X * Q) *
                  R.C.nbar v (Multiplicative.ofAdd ((Hh⁻¹ : (v.adicCompletion F)ˣ) : _)))]
    _ = ((ζ₁ : ℂˣ) : ℂ) *
          (A.ψ v ((Hh⁻¹ * X : (v.adicCompletion F)ˣ) : v.adicCompletion F) *
            R.T.Wv v (R.C.a v (X * Q))) := by rw [hbarRight]
    _ = (((ζ₁ : ℂˣ) : ℂ) *
          (A.ψ v ((Hh⁻¹ * X : (v.adicCompletion F)ˣ) : v.adicCompletion F))) *
          ((extCocycle D v U V)⁻¹ *
            ((extCocycle D v (pLoc ^ e) t)⁻¹ * localW R v e)) := by rw [hWeylTable]; ac_rfl
    _ = localW R v e * localChi D v t ^ (4 + 2 * e) * chi D v xF ^ 4 *
          A.ψ v (((toLoc v (primeGen R v) ^ (e - 1) * t : (v.adicCompletion F)ˣ) : _) /
            algebraMap F _ (algebraMap (𝓞 F) F x.out)) := by
              have hphase : Hh⁻¹ * X = (pLoc ^ (e - 1) * t) / xLoc := by
                simpa [Hh, X] using reflectionAux_rf_localWeyl_phase_units xLoc pLoc t e
              have hphaseArg :
                  ((Hh⁻¹ * X : (v.adicCompletion F)ˣ) : v.adicCompletion F) =
                    (((pLoc ^ (e - 1) * t : (v.adicCompletion F)ˣ) : v.adicCompletion F) /
                      algebraMap F (v.adicCompletion F) xF) := by
                rw [hphase, Units.val_div_eq_div_val, hxLocMap]
              have hphaseRhs :
                  (((pLoc ^ (e - 1) * t : (v.adicCompletion F)ˣ) : v.adicCompletion F) /
                      algebraMap F (v.adicCompletion F) xF) =
                    (((toLoc v (primeGen R v) ^ (e - 1) * t : (v.adicCompletion F)ˣ) : _) /
                      algebraMap F _ (algebraMap (𝓞 F) F x.out)) := by
                simp [pLoc, p, xF]
              calc
                ((ζ₁ : ℂˣ) : ℂ) *
                    (A.ψ v ((Hh⁻¹ * X : (v.adicCompletion F)ˣ) : v.adicCompletion F)) *
                    ((extCocycle D v U V)⁻¹ *
                      ((extCocycle D v (pLoc ^ e) t)⁻¹ * localW R v e)) =
                  localW R v e *
                    (((ζ₁ : ℂˣ) : ℂ) * (extCocycle D v U V)⁻¹ *
                      (extCocycle D v (pLoc ^ e) t)⁻¹) *
                    A.ψ v ((Hh⁻¹ * X : (v.adicCompletion F)ˣ) : v.adicCompletion F) := by ac_rfl
                _ = localW R v e *
                    (localChi D v t ^ (4 + 2 * e) * chi D v xF ^ 4) *
                    A.ψ v ((Hh⁻¹ * X : (v.adicCompletion F)ˣ) : v.adicCompletion F) := by
                      rw [hfactor]
                _ = localW R v e * localChi D v t ^ (4 + 2 * e) * chi D v xF ^ 4 *
                    A.ψ v (((toLoc v (primeGen R v) ^ (e - 1) * t : (v.adicCompletion F)ˣ) : _) /
                      algebraMap F _ (algebraMap (𝓞 F) F x.out)) := by
                  have hψeq := congrArg (A.ψ v) (hphaseArg.trans hphaseRhs)
                  rw [hψeq] <;> ac_rfl


end Reflection

end ArtinPrimitiveRoots.A2
