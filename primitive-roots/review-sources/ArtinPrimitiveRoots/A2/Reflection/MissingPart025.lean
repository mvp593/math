import ArtinPrimitiveRoots.A2.Reflection.MissingPart024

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
theorem reflectionAux_rf_localWeyl_positive_phase
    (R : ReflectionSetup D S H Bd A ϑ bc μ v0) (v : FinPlace F) (hv : v ∉ S.Sf)
    (e : ℤ) (he : 0 < e) (t : (v.adicCompletion F)ˣ)
    (ht : ArtinPrimitiveRoots.A1.Theta.IsLocUnit v t)
    (x : 𝓞 F ⧸ v.asIdeal) (hx : x ≠ 0) :
    A.ψ v (((toLoc v (primeGen R v) ^ (e - 1) * t : (v.adicCompletion F)ˣ) : _) /
      algebraMap F _ (algebraMap (𝓞 F) F x.out)) = 1 := by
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
  have hxLocMap : (xLoc : v.adicCompletion F) =
      algebraMap F (v.adicCompletion F) xF := by
    change algebraMap F (v.adicCompletion F) (xu : F) = _
    simp [xu]
  have hxLocVal : Valued.v (xLoc : v.adicCompletion F) = 1 := by
    calc
      Valued.v (xLoc : v.adicCompletion F) =
          Valued.v (algebraMap F (v.adicCompletion F) xF) := by rw [hxLocMap]
      _ = v.valuation F xF := v.valuedAdicCompletion_eq_valuation' xF
      _ = 1 := hxVal
  have hxLoc : ArtinPrimitiveRoots.A1.Theta.IsLocUnit v xLoc := by
    constructor
    · rw [HeightOneSpectrum.mem_adicCompletionIntegers, hxLocVal]
    · rw [HeightOneSpectrum.mem_adicCompletionIntegers]
      have hinv : Valued.v (((xLoc⁻¹ : (v.adicCompletion F)ˣ) : v.adicCompletion F)) = 1 := by
        simp [Units.val_inv_eq_inv_val, hxLocVal]
      rw [hinv]
  let pLoc := toLoc v (primeGen R v)
  have hpOrd : ordv v pLoc = 1 := reflectionAux_rf_local_primeGen_ord R v hv
  have htOrd : ordv v t = 0 := reflectionAux_rf_ordv_zero_of_localUnit v t ht
  have hxOrd : ordv v xLoc = 0 := reflectionAux_rf_ordv_zero_of_localUnit v xLoc hxLoc
  have huOrd : ordv v (pLoc ^ (e - 1) * t) = e - 1 := by
    rw [reflectionAux_rf_local_ordv_mul, reflectionAux_rf_local_ordv_zpow, hpOrd, htOrd]
    ring
  have hxInvOrd : ordv v xLoc⁻¹ = 0 := by
    have h := reflectionAux_rf_local_ordv_zpow v xLoc (-1)
    rw [hxOrd] at h
    simpa using h
  have hphaseOrd : ordv v ((pLoc ^ (e - 1) * t) / xLoc) = e - 1 := by
    calc
      ordv v ((pLoc ^ (e - 1) * t) / xLoc) =
          ordv v ((pLoc ^ (e - 1) * t) * xLoc⁻¹) := by rw [div_eq_mul_inv]
      _ = ordv v (pLoc ^ (e - 1) * t) + ordv v xLoc⁻¹ := reflectionAux_rf_local_ordv_mul _ _ _
      _ = e - 1 := by rw [huOrd, hxInvOrd]; ring
  have hphaseval :
      ((pLoc ^ (e - 1) * t / xLoc : (v.adicCompletion F)ˣ) : v.adicCompletion F) =
        (((toLoc v (primeGen R v) ^ (e - 1) * t : (v.adicCompletion F)ˣ) : _) /
          algebraMap F _ (algebraMap (𝓞 F) F x.out)) := by
    rw [Units.val_div_eq_div_val, hxLocMap]
  rw [← hphaseval]
  apply reflectionAux_rf_local_addchar_trivial_of_ord_nonneg v _ ?_
  rw [hphaseOrd]
  omega

theorem reflectionAux_rf_localR_formula
    (R : ReflectionSetup D S H Bd A ϑ bc μ v0) (v : FinPlace F) (hv : v ∉ S.Sf)
    (j : Fin 6) (e : ℤ) (t : (v.adicCompletion F)ˣ)
    (ht : ArtinPrimitiveRoots.A1.Theta.IsLocUnit v t) :
    localR R v j e t = localW R v e * localChi D v t ^ (4 + 2 * e) *
      ∑ᶠ x : 𝓞 F ⧸ v.asIdeal, if x = 0 then 0 else
        maskAlpha D A v (primeGen R v) j x * chi D v (algebraMap (𝓞 F) F x.out) ^ 4 *
          A.ψ v (((toLoc v (primeGen R v) ^ (e - 1) * t :
            (v.adicCompletion F)ˣ) : _) /
              algebraMap F _ (algebraMap (𝓞 F) F x.out)) := by
  classical
  letI := ArtinPrimitiveRoots.A2.bridgeResidueFintype v
  let c := localW R v e * localChi D v t ^ (4 + 2 * e)
  let f : (𝓞 F ⧸ v.asIdeal) → ℂ := fun x =>
    if x = 0 then 0 else maskAlpha D A v (primeGen R v) j x *
      R.T.Wv v (R.C.a v (toLoc v (primeGen R v) ^ (e - 2) * t) * R.C.w v *
        R.C.n v (Multiplicative.ofAdd (algebraMap F _
          (algebraMap (𝓞 F) F x.out / (primeGen R v : F)))))
  let g : (𝓞 F ⧸ v.asIdeal) → ℂ := fun x =>
    if x = 0 then 0 else maskAlpha D A v (primeGen R v) j x *
      chi D v (algebraMap (𝓞 F) F x.out) ^ 4 *
        A.ψ v (((toLoc v (primeGen R v) ^ (e - 1) * t :
          (v.adicCompletion F)ˣ) : _) /
            algebraMap F _ (algebraMap (𝓞 F) F x.out))
  have hfinsum := ArtinPrimitiveRoots.A2.a2_bridge_FINITE_CHAR_finsum v f
  have hginsum := ArtinPrimitiveRoots.A2.a2_bridge_FINITE_CHAR_finsum v g
  have hpoint (x : 𝓞 F ⧸ v.asIdeal) : f x = c * g x := by
    by_cases hx : x = 0
    · simp [f, g, hx]
    · simp only [f, g, if_neg hx]
      rw [reflectionAux_rf_localWeyl_nonzero_summand R v hv e t ht x hx]
      ring
  calc
    localR R v j e t = ∑ x : 𝓞 F ⧸ v.asIdeal, f x := by
      unfold localR
      rw [hfinsum]
    _ = c * ∑ x : 𝓞 F ⧸ v.asIdeal, g x := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro x _
      exact hpoint x
    _ = localW R v e * localChi D v t ^ (4 + 2 * e) * ∑ᶠ x, g x := by
      rw [← hginsum]
    _ = _ := by rfl

theorem reflectionAux_rf_local_addchar_out_phase
    (R : ReflectionSetup D S H Bd A ϑ bc μ v0) (v : FinPlace F) (hv : v ∉ S.Sf)
    (ψ : AddChar (𝓞 F ⧸ v.asIdeal) ℂ)
    (hψval : ∀ a b, ψ (a * b) = A.ψ v (algebraMap F _
      (algebraMap (𝓞 F) F b.out * algebraMap (𝓞 F) F a.out /
        (primeGen R v : F))))
    (b : 𝓞 F) (hb : b ∉ v.asIdeal) :
    ψ (Ideal.Quotient.mk v.asIdeal b) = A.ψ v (algebraMap F (v.adicCompletion F)
      (algebraMap (𝓞 F) F b / (primeGen R v : F))) := by
  classical
  let SB := ArtinPrimitiveRoots.A2.a2_bridge_SYMBOL D S
  let y : 𝓞 F ⧸ v.asIdeal := Ideal.Quotient.mk v.asIdeal b
  let yRep : 𝓞 F := y.out
  let oneRep : 𝓞 F := (1 : 𝓞 F ⧸ v.asIdeal).out
  let yF : F := algebraMap (𝓞 F) F yRep
  let oneF : F := algebraMap (𝓞 F) F oneRep
  let bF : F := algebraMap (𝓞 F) F b
  let deltaO : 𝓞 F := yRep * oneRep - b
  let deltaF : F := algebraMap (𝓞 F) F deltaO
  let pLoc := toLoc v (primeGen R v)
  have hyRep : Ideal.Quotient.mk v.asIdeal yRep = y := by
    simp [yRep]
  have hmkOne : Ideal.Quotient.mk v.asIdeal oneRep = 1 := by
    simp [oneRep]
  have hdeltaMk : Ideal.Quotient.mk v.asIdeal deltaO = 0 := by
    dsimp [deltaO]
    rw [map_sub, map_mul, hyRep, hmkOne]
    simp [y]
  have hdeltaRes : residue v deltaF = 0 := by
    rw [SB.residue_algebraMap]
    exact hdeltaMk
  have hdeltaLe : v.valuation F deltaF ≤ 1 := by
    exact v.valuation_le_one deltaO
  have hdeltaLt : v.valuation F deltaF < 1 := by
    by_contra hnot
    have heq : v.valuation F deltaF = 1 := le_antisymm hdeltaLe (le_of_not_gt hnot)
    exact ((SB.residue_ne_zero v deltaF hdeltaLe).2 heq) hdeltaRes
  have hdeltaComp : Valued.v (algebraMap F (v.adicCompletion F) deltaF) ≤
      WithZero.exp (-1 : ℤ) :=
    reflectionAux_rf_valued_lt_one_le_exp_neg_one v _ (by
      calc
        Valued.v (algebraMap F (v.adicCompletion F) deltaF) =
            v.valuation F deltaF := v.valuedAdicCompletion_eq_valuation' deltaF
        _ < 1 := hdeltaLt)
  have hdeltaValExp : v.valuation F deltaF ≤ WithZero.exp (-1 : ℤ) := by
    calc
      v.valuation F deltaF = Valued.v (algebraMap F (v.adicCompletion F) deltaF) :=
        (v.valuedAdicCompletion_eq_valuation' deltaF).symm
      _ ≤ WithZero.exp (-1 : ℤ) := hdeltaComp
  have hpPos : 0 < WithZero.exp (-1 : ℤ) :=
    lt_of_le_of_ne zero_le (Ne.symm WithZero.exp_ne_zero)
  have hdeltaLoc : Valued.v
      (algebraMap F (v.adicCompletion F) (deltaF / (primeGen R v : F))) ≤ 1 := by
    calc
      Valued.v (algebraMap F (v.adicCompletion F) (deltaF / (primeGen R v : F))) =
          v.valuation F (deltaF / (primeGen R v : F)) :=
            v.valuedAdicCompletion_eq_valuation' _
      _ = v.valuation F deltaF / v.valuation F (primeGen R v : F) := by
        rw [map_div₀]
      _ ≤ 1 := by
        rw [reflectionAux_rf_local_primeGen_valuation R v hv]
        exact (div_le_one₀ hpPos).2 hdeltaValExp
  have hdeltaInt : algebraMap F (v.adicCompletion F) (deltaF / (primeGen R v : F)) ∈
      v.adicCompletionIntegers F := by
    rw [HeightOneSpectrum.mem_adicCompletionIntegers]
    exact hdeltaLoc
  have hargsF : yF * oneF / (primeGen R v : F) =
      bF / (primeGen R v : F) + deltaF / (primeGen R v : F) := by
    dsimp [deltaF, deltaO, yF, oneF, bF]
    rw [map_sub, map_mul]
    field_simp [Units.ne_zero (primeGen R v)]
    ring
  have hargs : algebraMap F (v.adicCompletion F) (yF * oneF / (primeGen R v : F)) =
      algebraMap F (v.adicCompletion F) (bF / (primeGen R v : F)) +
        algebraMap F (v.adicCompletion F) (deltaF / (primeGen R v : F)) := by
    calc
      _ = algebraMap F (v.adicCompletion F)
          (bF / (primeGen R v : F) + deltaF / (primeGen R v : F)) :=
            congrArg (algebraMap F (v.adicCompletion F)) hargsF
      _ = _ := by rw [map_add]
  have hψ := hψval (1 : 𝓞 F ⧸ v.asIdeal) y
  have hψ' : ψ y = A.ψ v (algebraMap F (v.adicCompletion F)
      (yF * oneF / (primeGen R v : F))) := by
    simpa [y, yF, oneF] using hψ
  calc
    ψ y = A.ψ v (algebraMap F (v.adicCompletion F)
        (yF * oneF / (primeGen R v : F))) := hψ'
    _ = A.ψ v (algebraMap F (v.adicCompletion F)
        (bF / (primeGen R v : F))) := by
          rw [hargs, (A.ψ v).map_add_eq_mul, A.integral v _ hdeltaInt, mul_one]


end Reflection

end ArtinPrimitiveRoots.A2
