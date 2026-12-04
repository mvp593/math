import ArtinPrimitiveRoots.A2.Reflection.MissingPart025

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
theorem reflectionAux_rf_local_inverse_phase_residue
    (R : ReflectionSetup D S H Bd A ϑ bc μ v0) (v : FinPlace F) (hv : v ∉ S.Sf)
    (xF : F) (xLoc : (v.adicCompletion F)ˣ)
    (hxLocMap : (xLoc : v.adicCompletion F) = algebraMap F _ xF)
    (t u : (v.adicCompletion F)ˣ)
    (huEq : u = t / xLoc)
    (b : 𝓞 F) (hb : b ∉ v.asIdeal)
    (hclose : Valued.v ((u : v.adicCompletion F) -
      algebraMap F _ (algebraMap (𝓞 F) F b)) < 1)
    (ψ : AddChar (𝓞 F ⧸ v.asIdeal) ℂ)
    (hψval : ∀ a b, ψ (a * b) = A.ψ v (algebraMap F _
      (algebraMap (𝓞 F) F b.out * algebraMap (𝓞 F) F a.out /
        (primeGen R v : F)))) :
    A.ψ v ((((toLoc v (primeGen R v))⁻¹ * t : (v.adicCompletion F)ˣ) : _) /
      algebraMap F _ xF) = ψ (Ideal.Quotient.mk v.asIdeal b) := by
  classical
  let pLoc := toLoc v (primeGen R v)
  have hunit : (pLoc⁻¹ * t) / xLoc = pLoc⁻¹ * u := by
    rw [div_eq_mul_inv, huEq, div_eq_mul_inv]
    ac_rfl
  have hphaseArg :
      ((((pLoc⁻¹ * t : (v.adicCompletion F)ˣ) : v.adicCompletion F) /
        algebraMap F (v.adicCompletion F) xF)) =
        (((pLoc⁻¹ * u : (v.adicCompletion F)ˣ) : v.adicCompletion F)) := by
    calc
      _ = ((pLoc⁻¹ * t : (v.adicCompletion F)ˣ) : v.adicCompletion F) /
          (xLoc : v.adicCompletion F) := by rw [hxLocMap]
      _ = ((((pLoc⁻¹ * t) / xLoc : (v.adicCompletion F)ˣ) :
          v.adicCompletion F)) := (Units.val_div_eq_div_val _ _).symm
      _ = (((pLoc⁻¹ * u : (v.adicCompletion F)ˣ) :
          v.adicCompletion F)) := congrArg Units.val hunit
  calc
    A.ψ v ((((pLoc⁻¹ * t : (v.adicCompletion F)ˣ) :
        v.adicCompletion F) /
          algebraMap F (v.adicCompletion F) xF)) =
        A.ψ v (((pLoc⁻¹ * u : (v.adicCompletion F)ˣ) :
          v.adicCompletion F)) := by rw [hphaseArg]
    _ = A.ψ v (algebraMap F (v.adicCompletion F)
        (algebraMap (𝓞 F) F b / (primeGen R v : F))) :=
          reflectionAux_rf_local_phase_approximant R v hv u b hb hclose
    _ = ψ (Ideal.Quotient.mk v.asIdeal b) := by
      exact (reflectionAux_rf_local_addchar_out_phase R v hv ψ hψval b hb).symm

theorem reflectionAux_rf_local_residue_t_mul_digit
    (R : ReflectionSetup D S H Bd A ϑ bc μ v0) (v : FinPlace F) (hv : v ∉ S.Sf)
    (x : 𝓞 F ⧸ v.asIdeal) (hx : x ≠ 0) (xF : F)
    (hxF : xF = algebraMap (𝓞 F) F x.out)
    (xLoc : (v.adicCompletion F)ˣ)
    (hxLocMap : (xLoc : v.adicCompletion F) = algebraMap F _ xF)
    (hxLocVal : Valued.v (xLoc : v.adicCompletion F) = 1)
    (t u : (v.adicCompletion F)ˣ) (huEq : u = t / xLoc)
    (a : 𝓞 F) (ha : a ∉ v.asIdeal)
    (hcloseT : Valued.v ((t : v.adicCompletion F) -
      algebraMap F _ (algebraMap (𝓞 F) F a)) < 1)
    (b : 𝓞 F) (hb : b ∉ v.asIdeal)
    (hcloseU : Valued.v ((u : v.adicCompletion F) -
      algebraMap F _ (algebraMap (𝓞 F) F b)) < 1) :
    Ideal.Quotient.mk v.asIdeal b * x = residue v (algebraMap (𝓞 F) F a) := by
  classical
  letI := ArtinPrimitiveRoots.A2.bridgeResidueField v
  let SB := ArtinPrimitiveRoots.A2.a2_bridge_SYMBOL D S
  let aF : F := algebraMap (𝓞 F) F a
  let bF : F := algebraMap (𝓞 F) F b
  have hresX : residue v xF = x := by
    rw [hxF]
    simpa using SB.residue_algebraMap v x.out
  have hxresne : residue v xF ≠ 0 := by
    rw [hresX]
    exact hx
  have hxvalLe : v.valuation F xF ≤ 1 := by
    rw [hxF]
    exact v.valuation_le_one x.out
  have hxval : v.valuation F xF = 1 :=
    (SB.residue_ne_zero v xF hxvalLe).1 hxresne
  have hxFne : xF ≠ 0 := by
    intro hz
    rw [hz] at hxval
    norm_num at hxval
  have hresAne : residue v aF ≠ 0 := by
    rw [SB.residue_algebraMap]
    simpa only [ne_eq, Ideal.Quotient.eq_zero_iff_mem] using ha
  have haval : v.valuation F aF = 1 :=
    (SB.residue_ne_zero v aF (v.valuation_le_one a)).1 hresAne
  have hresBne : residue v bF ≠ 0 := by
    rw [SB.residue_algebraMap]
    simpa only [ne_eq, Ideal.Quotient.eq_zero_iff_mem] using hb
  have hbval : v.valuation F bF = 1 :=
    (SB.residue_ne_zero v bF (v.valuation_le_one b)).1 hresBne
  have hratioVal : v.valuation F (aF / xF) = 1 := by
    rw [map_div₀, haval, hxval]
    simp
  have hratioMap : algebraMap F (v.adicCompletion F) (aF / xF) =
      algebraMap F (v.adicCompletion F) aF /
        algebraMap F (v.adicCompletion F) xF := by
    rw [map_div₀]
  have huVal : (u : v.adicCompletion F) =
      (t : v.adicCompletion F) / (xLoc : v.adicCompletion F) := by
    rw [huEq, Units.val_div_eq_div_val]
  have hcloseNeg : Valued.v
      (algebraMap F (v.adicCompletion F) aF - (t : v.adicCompletion F)) < 1 := by
    have hneg : algebraMap F (v.adicCompletion F) aF - (t : v.adicCompletion F) =
        -((t : v.adicCompletion F) - algebraMap F (v.adicCompletion F) aF) := by ring
    rw [hneg]
    simpa only [(Valued.v).map_neg] using hcloseT
  have hfracDiff :
      algebraMap F (v.adicCompletion F) (aF / xF) - (u : v.adicCompletion F) =
        (algebraMap F (v.adicCompletion F) aF - (t : v.adicCompletion F)) /
          (xLoc : v.adicCompletion F) := by
    calc
      _ = algebraMap F (v.adicCompletion F) aF /
          algebraMap F (v.adicCompletion F) xF - (t : v.adicCompletion F) /
            (xLoc : v.adicCompletion F) := by rw [hratioMap, huVal]
      _ = algebraMap F (v.adicCompletion F) aF /
          (xLoc : v.adicCompletion F) - (t : v.adicCompletion F) /
            (xLoc : v.adicCompletion F) := by rw [← hxLocMap]
      _ = (algebraMap F (v.adicCompletion F) aF - (t : v.adicCompletion F)) /
            (xLoc : v.adicCompletion F) := by rw [← sub_div]
  have hcloseFrac : Valued.v
      (algebraMap F (v.adicCompletion F) (aF / xF) - (u : v.adicCompletion F)) < 1 := by
    rw [hfracDiff, map_div₀, hxLocVal]
    simpa using hcloseNeg
  have hcloseRatio : Valued.v
      (algebraMap F (v.adicCompletion F) (aF / xF) -
        algebraMap F (v.adicCompletion F) bF) < 1 := by
    have hdecomp :
        algebraMap F (v.adicCompletion F) (aF / xF) -
            algebraMap F (v.adicCompletion F) bF =
          (algebraMap F (v.adicCompletion F) (aF / xF) - (u : v.adicCompletion F)) +
            ((u : v.adicCompletion F) - algebraMap F (v.adicCompletion F) bF) := by
      abel
    rw [hdecomp]
    exact (Valued.v).map_add_lt hcloseFrac hcloseU
  have hcloseField : v.valuation F (aF / xF - bF) < 1 := by
    calc
      v.valuation F (aF / xF - bF) =
          Valued.v (algebraMap F (v.adicCompletion F) (aF / xF - bF)) :=
            (v.valuedAdicCompletion_eq_valuation' (aF / xF - bF)).symm
      _ = Valued.v (algebraMap F (v.adicCompletion F) (aF / xF) -
          algebraMap F (v.adicCompletion F) bF) := by rw [map_sub]
      _ < 1 := hcloseRatio
  have hresRatio : residue v (aF / xF) = residue v bF :=
    SB.residue_congr v (aF / xF) bF (le_of_eq hratioVal) (le_of_eq hbval) hcloseField
  have hprod : residue v ((aF / xF) * xF) =
      residue v (aF / xF) * residue v xF :=
    SB.residue_mul v (aF / xF) xF (le_of_eq hratioVal) (le_of_eq hxval)
  have hprodF : (aF / xF) * xF = aF := by
    exact div_mul_cancel₀ aF hxFne
  calc
    Ideal.Quotient.mk v.asIdeal b * x = residue v bF * residue v xF := by
      rw [SB.residue_algebraMap, hresX]
    _ = residue v (aF / xF) * residue v xF := by rw [← hresRatio]
    _ = residue v ((aF / xF) * xF) := hprod.symm
    _ = residue v aF := by rw [hprodF]

theorem reflectionAux_rf_gauss_sum_norm_sq
    {K : Type*} [Field K] [Fintype K] (χ : MulChar K ℂ) (ψ : AddChar K ℂ)
    (hχ : χ ≠ 1) (hψ : ψ.IsPrimitive) :
    ‖gaussSum χ ψ‖ ^ 2 = (Fintype.card K : ℝ) := by
  have hprod : gaussSum χ ψ * star (gaussSum χ ψ) = (Fintype.card K : ℂ) := by
    rw [star_gaussSum_eq χ ψ]
    exact gaussSum_mul_gaussSum_eq_card hχ hψ
  have hnorm := congrArg (fun z : ℂ => ‖z‖) hprod
  simpa [norm_mul, pow_two] using hnorm

theorem reflectionAux_rf_local_mulchar_zpow_eval
    (D : FieldData F) (S : SData F CE condη) (v : FinPlace F)
    (χ : MulChar (𝓞 F ⧸ v.asIdeal) ℂ)
    (hχval : ∀ x, χ x = chiPow D v (algebraMap (𝓞 F) F x.out) 1)
    (e : ℤ) (x : 𝓞 F ⧸ v.asIdeal) :
    (χ ^ e) x = chiPow D v (algebraMap (𝓞 F) F x.out) e := by
  classical
  letI := ArtinPrimitiveRoots.A2.bridgeResidueField v
  letI := ArtinPrimitiveRoots.A2.bridgeResidueFintype v
  let SB := ArtinPrimitiveRoots.A2.a2_bridge_SYMBOL D S
  have hres (y : 𝓞 F ⧸ v.asIdeal) :
      residue v (algebraMap (𝓞 F) F y.out) = y := by
    simpa using SB.residue_algebraMap v y.out
  by_cases hx : x = 0
  · subst x
    have hz : residue v
        (algebraMap (𝓞 F) F (0 : 𝓞 F ⧸ v.asIdeal).out) = 0 := by rw [hres]
    rw [MulChar.map_nonunit _ (by simp : ¬ IsUnit (0 : 𝓞 F ⧸ v.asIdeal)),
      SB.chiPow_zero v _ e hz]
  · let u : (𝓞 F ⧸ v.asIdeal)ˣ := Units.mk0 x hx
    have hEval : (χ ^ e) (u : 𝓞 F ⧸ v.asIdeal) = (χ u) ^ e := by
      calc
        (χ ^ e) (u : 𝓞 F ⧸ v.asIdeal) = χ (u ^ e : (𝓞 F ⧸ v.asIdeal)ˣ) :=
          MulChar.zpow_apply_coe χ e u
        _ = (χ u) ^ e := by
          change ((χ.toUnitHom (u ^ e) : ℂˣ) : ℂ) =
            ((χ.toUnitHom u : ℂˣ) : ℂ) ^ e
          rw [map_zpow, Units.val_zpow_eq_zpow_val]
    have hresne : residue v (algebraMap (𝓞 F) F x.out) ≠ 0 := by
      rw [hres x]
      exact hx
    calc
      (χ ^ e) x = (χ x) ^ e := by
        change (χ ^ e) (u : 𝓞 F ⧸ v.asIdeal) = (χ u) ^ e
        exact hEval
      _ = (chiPow D v (algebraMap (𝓞 F) F x.out) 1) ^ e := by rw [hχval x]
      _ = chiPow D v (algebraMap (𝓞 F) F x.out) e := by
        rw [SB.chiPow_nonzero v _ 1 hresne, SB.chiPow_nonzero v _ e hresne]
        simp


end Reflection

end ArtinPrimitiveRoots.A2
