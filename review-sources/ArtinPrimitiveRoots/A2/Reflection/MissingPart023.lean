import ArtinPrimitiveRoots.A2.Reflection.MissingPart022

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
theorem reflectionAux_rf_local_unitPart_primePower
    (R : ReflectionSetup D S H Bd A ϑ bc μ v0) (v : FinPlace F) (hv : v ∉ S.Sf)
    (e : ℤ) (t : (v.adicCompletion F)ˣ)
    (ht : ArtinPrimitiveRoots.A1.Theta.IsLocUnit v t) :
    unitPart v (toLoc v (primeGen R v) ^ e * t) =
      (toLoc v (primeGen R v) /
        toLoc v (Units.mk0 (unif v) (unif_ne_zero v))) ^ e * t := by
  let pLoc := toLoc v (primeGen R v)
  let π := toLoc v (Units.mk0 (unif v) (unif_ne_zero v))
  let b := pLoc / π
  have hbProps := reflectionAux_rf_local_primeGen_ratio_isLocUnit R v hv
  have hbLoc : ArtinPrimitiveRoots.A1.Theta.IsLocUnit v b := by
    simpa [b, pLoc, π] using hbProps.2
  have hpOrd : ordv v pLoc = 1 := by
    simpa [pLoc] using reflectionAux_rf_local_primeGen_ord R v hv
  have hbOrd : ordv v b = 0 := reflectionAux_rf_ordv_zero_of_localUnit v b hbLoc
  have htOrd : ordv v t = 0 := reflectionAux_rf_ordv_zero_of_localUnit v t ht
  have hOrder : ordv v (pLoc ^ e * t) = e := by
    rw [reflectionAux_rf_local_ordv_mul, reflectionAux_rf_local_ordv_zpow, hpOrd, htOrd]
    ring
  have hpLoc : pLoc = π * b := by
    dsimp [b]
    calc
      pLoc = (pLoc / π) * π := (div_mul_cancel _ _).symm
      _ = π * (pLoc / π) := by rw [mul_comm]
  calc
    unitPart v (pLoc ^ e * t) = pLoc ^ e * t * π ^ (-e) := by
      dsimp [unitPart, π]
      rw [hOrder]
    _ = (π ^ e * b ^ e) * t * π ^ (-e) := by rw [hpLoc, mul_zpow]
    _ = b ^ e * t := by simp [zpow_neg, mul_assoc, mul_left_comm, mul_comm]

theorem reflectionAux_rf_localChi_algInt_unit (D : FieldData F) (S : SData F CE condη)
    (v : FinPlace F) (hv : v ∉ S.Sf) (a : 𝓞 F) (ha : a ∉ v.asIdeal) :
    localChi D v (toLoc v (Units.mk0 (algebraMap (𝓞 F) F a)
      (by
        intro hzero
        exact ha (by
          have hmem : a ∈ v.asIdeal := by
            apply (Ideal.Quotient.eq_zero_iff_mem).1
            calc
              Ideal.Quotient.mk v.asIdeal a = residue v (algebraMap (𝓞 F) F a) :=
                ((ArtinPrimitiveRoots.A2.a2_bridge_SYMBOL D S).residue_algebraMap v a).symm
              _ = residue v 0 := by rw [hzero]
              _ = 0 := by
                have h0 := (ArtinPrimitiveRoots.A2.a2_bridge_SYMBOL D S).residue_algebraMap
                  v (0 : 𝓞 F)
                simpa using h0
          exact hmem)))) = chi D v (algebraMap (𝓞 F) F a) := by
  let x : F := algebraMap (𝓞 F) F a
  have hxres : residue v x ≠ 0 := by
    have h := (ArtinPrimitiveRoots.A2.a2_bridge_SYMBOL D S).residue_algebraMap v a
    rw [h]
    exact fun hz => ha ((Ideal.Quotient.eq_zero_iff_mem).1 hz)
  have hxval : v.valuation F x = 1 := by
    apply ((ArtinPrimitiveRoots.A2.a2_bridge_SYMBOL D S).residue_ne_zero v x
      (by simpa [x] using v.valuation_le_one a)).1
    exact hxres
  have hx0 : x ≠ 0 := by
    intro hzero
    apply hxres
    calc
      residue v x = residue v 0 := by rw [hzero]
      _ = 0 := by
        have h0 := (ArtinPrimitiveRoots.A2.a2_bridge_SYMBOL D S).residue_algebraMap
          v (0 : 𝓞 F)
        simpa using h0
  let u : Fˣ := Units.mk0 x hx0
  let t := toLoc v u
  have htLoc : ArtinPrimitiveRoots.A1.Theta.IsLocUnit v t := by
    have htval : Valued.v (t : v.adicCompletion F) = 1 := by
      change Valued.v (algebraMap F (v.adicCompletion F) x) = 1
      simpa only [HeightOneSpectrum.algebraMap_adicCompletion, Function.comp_apply,
        Algebra.algebraMap_self, RingHom.id_apply, v.valuedAdicCompletion_eq_valuation', hxval]
    constructor
    · rw [HeightOneSpectrum.mem_adicCompletionIntegers, htval]
    · rw [HeightOneSpectrum.mem_adicCompletionIntegers]
      have hinv : Valued.v (((t⁻¹ : (v.adicCompletion F)ˣ) : v.adicCompletion F)) = 1 := by
        simp [Units.val_inv_eq_inv_val, htval]
      rw [hinv]
  have hclose : Valued.v ((t : v.adicCompletion F) -
      algebraMap F _ (algebraMap (𝓞 F) F a)) < 1 := by
    have htEq : (t : v.adicCompletion F) = algebraMap F _ x := by
      change algebraMap F _ (u : F) = algebraMap F _ x
      simp [u]
    rw [htEq]
    simp [x]
  simpa [t, u, x] using
    (ArtinPrimitiveRoots.A2.a2_bridge_SYMBOL D S).localChi_approximant v hv t htLoc a ha hclose

theorem reflectionAux_rf_local_residue_not_mem (D : FieldData F) (S : SData F CE condη)
    (v : FinPlace F) (x : 𝓞 F ⧸ v.asIdeal) (hx : x ≠ 0) : x.out ∉ v.asIdeal := by
  intro hmem
  have hzero : (Ideal.Quotient.mk v.asIdeal x.out : 𝓞 F ⧸ v.asIdeal) = 0 :=
    (Ideal.Quotient.eq_zero_iff_mem).2 hmem
  apply hx
  calc
    x = Ideal.Quotient.mk v.asIdeal x.out := by simp
    _ = 0 := hzero

theorem reflectionAux_rf_local_residue_val_one (D : FieldData F) (S : SData F CE condη)
    (v : FinPlace F) (x : 𝓞 F ⧸ v.asIdeal) (hx : x ≠ 0) :
    v.valuation F (algebraMap (𝓞 F) F x.out) = 1 := by
  let SB := ArtinPrimitiveRoots.A2.a2_bridge_SYMBOL D S
  have hres : residue v (algebraMap (𝓞 F) F x.out) = x := by
    simpa using SB.residue_algebraMap v x.out
  have hxres : residue v (algebraMap (𝓞 F) F x.out) ≠ 0 := by
    rw [hres]
    exact hx
  exact (SB.residue_ne_zero v (algebraMap (𝓞 F) F x.out)
    (v.valuation_le_one x.out)).mp hxres

theorem reflectionAux_rf_localWeyl_phase_units {v : FinPlace F}
    (x p t : (v.adicCompletion F)ˣ) (e : ℤ) :
    (x / p)⁻¹ * (p ^ (e - 2) * t) = (p ^ (e - 1) * t) / x := by
  have hp : p * p ^ (e - 2) = p ^ (e - 1) := by
    calc
      p * p ^ (e - 2) = p ^ (1 : ℤ) * p ^ (e - 2) := by simp
      _ = p ^ ((1 : ℤ) + (e - 2)) := (zpow_add p _ _).symm
      _ = p ^ (e - 1) := by congr 1 <;> omega
  rw [inv_div]
  calc
    p / x * (p ^ (e - 2) * t) = (p * p ^ (e - 2) * t) / x := by
      simp only [div_eq_mul_inv]
      ac_rfl
    _ = (p ^ (e - 1) * t) / x := by rw [hp]

theorem reflectionAux_rf_localWeyl_torus_units {v : FinPlace F}
    (x p t : (v.adicCompletion F)ˣ) (e : ℤ) :
    (p ^ (e - 2) * t) * -((x / p)⁻¹ * (x / p)⁻¹) =
      (p ^ e * t) * -(x ^ (-2 : ℤ)) := by
  have hsq : (p / x) * (p / x) = p ^ 2 / x ^ 2 := by
    calc
      (p / x) * (p / x) = p * p / (x * x) := div_mul_div_comm _ _ _ _
      _ = p ^ 2 / x ^ 2 := by simp [pow_two]
  have hpow : p ^ (e - 2) * p ^ 2 = p ^ e := by
    calc
      p ^ (e - 2) * p ^ 2 = p ^ (e - 2) * p ^ (2 : ℤ) := by congr 1
      _ = p ^ ((e - 2) + 2) := (zpow_add p _ _).symm
      _ = p ^ e := by congr 1 <;> omega
  have hxpow : (x ^ 2)⁻¹ = x ^ (-2 : ℤ) := by
    calc
      (x ^ (2 : ℕ))⁻¹ = (x ^ (2 : ℤ))⁻¹ :=
        congrArg Inv.inv (zpow_natCast x 2).symm
      _ = x ^ (-(2 : ℤ)) := (zpow_neg x 2).symm
      _ = x ^ (-2 : ℤ) := by norm_num
  have hpos : (p ^ (e - 2) * t) * (p ^ 2 / x ^ 2) =
      (p ^ e * t) * x ^ (-2 : ℤ) := by
    calc
      (p ^ (e - 2) * t) * (p ^ 2 / x ^ 2) =
          (p ^ (e - 2) * p ^ 2 * t) * (x ^ 2)⁻¹ := by
            rw [div_eq_mul_inv]
            ac_rfl
      _ = (p ^ e * t) * (x ^ 2)⁻¹ := by rw [hpow]
      _ = (p ^ e * t) * x ^ (-2 : ℤ) := by rw [hxpow]
  rw [inv_div, hsq]
  calc
    (p ^ (e - 2) * t) * -(p ^ 2 / x ^ 2) =
        -((p ^ (e - 2) * t) * (p ^ 2 / x ^ 2)) := by rw [mul_neg]
    _ = -((p ^ e * t) * x ^ (-2 : ℤ)) := congrArg Neg.neg hpos
    _ = (p ^ e * t) * -(x ^ (-2 : ℤ)) := (mul_neg _ _).symm

theorem reflectionAux_rf_localWeyl_scalar_factor (ct cx : ℂˣ) (hcx6 : cx ^ (6 : ℕ) = 1)
    (e : ℤ) :
    (ct ^ (4 : ℤ) * cx ^ (4 * (e - 2))) * (cx ^ (4 * e))⁻¹ *
        (ct ^ (-2 * e))⁻¹ = ct ^ (4 + 2 * e) * cx ^ (4 : ℤ) := by
  have hred : cx ^ (-8 : ℤ) = cx ^ (4 : ℤ) := by
    simpa using (zpow_eq_zpow_emod' (-8 : ℤ) hcx6)
  have hct : ct ^ (4 : ℤ) * (ct ^ (-2 * e))⁻¹ = ct ^ (4 + 2 * e) := by
    rw [← zpow_neg]
    rw [show -(-2 * e) = 2 * e by ring]
    exact (zpow_add ct (4 : ℤ) (2 * e)).symm
  have hcx : cx ^ (4 * (e - 2)) * (cx ^ (4 * e))⁻¹ = cx ^ (-8 : ℤ) := by
    rw [← zpow_neg]
    rw [(zpow_add cx (4 * (e - 2)) (-(4 * e))).symm]
    congr 1 <;> ring
  calc
    _ = (ct ^ (4 : ℤ) * (ct ^ (-2 * e))⁻¹) *
          (cx ^ (4 * (e - 2)) * (cx ^ (4 * e))⁻¹) := by ac_rfl
    _ = ct ^ (4 + 2 * e) * cx ^ (-8 : ℤ) := by rw [hct, hcx]
    _ = ct ^ (4 + 2 * e) * cx ^ (4 : ℤ) := by rw [hred]


end Reflection

end ArtinPrimitiveRoots.A2
