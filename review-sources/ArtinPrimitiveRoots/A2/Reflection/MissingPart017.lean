import ArtinPrimitiveRoots.A2.Reflection.MissingPart016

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
theorem reflectionAux_rf_forward_kernel_integral (r : ReflectionRow S) (Z : ℝ)
    (hZ : 0 < Z) :
    IntegrableOn (fun t : ℝ => R.K t *
      (∑' p : S.SqfExtIdeal × S.ExtIdeal, forwardCoeff R r p *
        Theta.thetaV S μ v0 R.T.U R.T.cS (qI (Aideal R p.1 p.2).1 * t / Z)) /
          (t : ℂ)) (Set.Ioi 0) ∧
    (∫ t in Set.Ioi (0 : ℝ), R.K t *
      (∑' p : S.SqfExtIdeal × S.ExtIdeal, forwardCoeff R r p *
        Theta.thetaV S μ v0 R.T.U R.T.cS (qI (Aideal R p.1 p.2).1 * t / Z)) /
          (t : ℂ)) =
      ∑' p : S.SqfExtIdeal × S.ExtIdeal,
        forwardCoeff R r p * (PG (qI (Aideal R p.1 p.2).1 / Z) : ℂ) := by
  letI : Countable F := Finsupp.Countable.of_moduleFinite (R := ℚ)
  letI : Countable (𝓞 F) := inferInstance
  have hspan : Function.Surjective
      (fun s : Finset (𝓞 F) => Ideal.span (s : Set (𝓞 F))) := by
    intro I
    exact Ideal.fg_of_isNoetherianRing I
  letI : Countable (Ideal (𝓞 F)) := hspan.countable
  letI : Countable S.ExtIdeal :=
    inferInstanceAs (Countable {I : Ideal (𝓞 F) // S.IsExterior I})
  letI : Countable S.SqfExtIdeal :=
    inferInstanceAs (Countable {I : Ideal (𝓞 F) // S.IsExterior I ∧ Squarefree I})
  let q : S.SqfExtIdeal × S.ExtIdeal → ℝ := fun p => qI (Aideal R p.1 p.2).1
  have hq (p : S.SqfExtIdeal × S.ExtIdeal) : 0 < q p := by
    dsimp [q, qI]
    exact_mod_cast (Nat.pos_of_ne_zero (fun h =>
      (Aideal R p.1 p.2).property.1 (Ideal.absNorm_eq_zero_iff.mp h)))
  have hV : Measurable (Theta.thetaV S μ v0 R.T.U R.T.cS) :=
    ArtinPrimitiveRoots.Proofs.a2_rffwd_sol.thetaV_measurable
      S μ v0 R.T.U R.T.U_spec.1.measurableSet R.T.cS
  have hK : AEStronglyMeasurable R.K (volume.restrict (Set.Ioi (0 : ℝ))) :=
    R.K_smooth.continuousOn.aestronglyMeasurable measurableSet_Ioi
  obtain ⟨C, hC, hAbs⟩ := ((rf_forward_assembly R).2 1 (by norm_num)).2
  have hSeries (l : ℝ) (hl : 0 < l) := reflectionAux_rf_forward_series_summable R r l hl
  exact ArtinPrimitiveRoots.Proofs.a2_rffwd_sol.integral_kernel_series
    q hq (forwardCoeff R r) (Theta.thetaV S μ v0 R.T.U R.T.cS) hV
    R.K hK hSeries (fun u => (PG u : ℂ)) R.K_gaussian Z hZ (hAbs r Z hZ).1

set_option maxHeartbeats 1000000 in
theorem reflectionAux_rf_forward_Bm_series (r : ReflectionRow S) (Z : ℝ)
    (hZ : 0 < Z) :
    Bm D S A ϑ (cgen R) (r.m : F) Z =
      ∑' p : S.SqfExtIdeal × S.ExtIdeal,
        forwardCoeff R r p * (PG (qI (Aideal R p.1 p.2).1 / Z) : ℂ) := by
  classical
  have hRow : R.chars.rowEps r = rowEpsilon S bc r := by
    apply Subtype.ext
    have h1 := R.chars.rowEps_spec r
    have h2 := Classical.choose_spec (exists_rowUnit S bc r)
    exact mul_right_cancel (h1.symm.trans h2)
  have hClass : unitSixClass S (R.chars.eps (rowClass R r)) =
      unitSixClass S (rowEpsilon S bc r) := by
    rw [R.chars.eps_class]
    dsimp only [rowClass]
    rw [hRow]
  have hExp (v : FinPlace F) :
      rowPrimeExponent S r v = ((digitExponent r v).1 : ℤ) := by
    unfold rowPrimeExponent rowExponentModSix
    rw [FractionalIdeal.count_coe F v
      (by simpa only [Ideal.zero_eq_bot] using r.ideal.property.1)]
    change (idealExp v r.ideal.1 : ℤ) % 6 = ((idealExp v r.ideal.1 % 6 : ℕ) : ℤ)
    norm_cast
  unfold Bm
  apply tsum_congr
  intro p
  let a := Agen R p.1 p.2
  let I := Aideal R p.1 p.2
  have ha : S.IsGen (a : F) I.1 ∧ Bd.Allowed a :=
    ArtinPrimitiveRoots.Proofs.a2_rffwd_sol.exterior_cube_generator D S H Bd bc
      R.exterior p.1 p.2
  have hL : Lvalue R (rowClass R r) (S.diagU a) =
      ϑ.idealValue I.1 * chiIdealPow D I.1 ((rowEpsilon S bc r : Fˣ) : F) 1 := by
    unfold Lvalue
    rw [R.chars.L_value]
    exact ArtinPrimitiveRoots.Proofs.a2_rffwd_sol.rfSCharacter_generator_class
      D S H Bd ϑ R.vartheta_unramified
      (R.chars.eps (rowClass R r)) (rowEpsilon S bc r) hClass
      I.1 I.property a ha
  have hProd : (∏ᶠ v : FinPlace F, if v.asIdeal ∣ r.ideal.1 then
      chiPow D v (a : F) (rowPrimeExponent S r v) else 1) =
      ∏ v ∈ R.exterior.support r.ideal,
        chiPow D v (a : F) (digitExponent r v).1 := by
    let f : FinPlace F → ℂ := fun v => if v.asIdeal ∣ r.ideal.1 then
      chiPow D v (a : F) (rowPrimeExponent S r v) else 1
    have hSupport : Function.mulSupport f ⊆ R.exterior.support r.ideal := by
      intro v hv
      apply (R.exterior.mem_support r.ideal v).mpr
      by_contra hn
      exact hv (by simp [f, hn])
    calc
      _ = ∏ v ∈ R.exterior.support r.ideal, f v :=
        finprod_eq_prod_of_mulSupport_subset f hSupport
      _ = _ := by
        apply Finset.prod_congr rfl
        intro v hv
        dsimp only [f]
        rw [if_pos ((R.exterior.mem_support r.ideal v).mp hv), hExp]
  have hTwist := rf_moving_twist D S H Bd bc r I.1 I.property a ha
  rw [hProd] at hTwist
  have hI : I.1 = p.1.1 * p.2.1 ^ (3 : ℕ) := by
    simp only [I, Aideal, R.exterior.mul_val, R.exterior.ofSqf_val, R.exterior.pow_val]
  have hm : (r.m : F) = ((rowElement S r : Fˣ) : F) := rfl
  rw [← hI, hm, hTwist]
  dsimp only [forwardCoeff]
  rw [hL]
  simp only [qI, div_eq_mul_inv, Complex.ofReal_mul, Complex.ofReal_inv]
  ring

set_option maxHeartbeats 1000000 in
theorem reflectionAux_rf_forward_constant_integrable (r : ReflectionRow S) (l : ℝ)
    (hl : 0 < l) :
    IntegrableOn (onUnits (fun y : S.FSˣ => bCut (Bd := Bd) y *
      (Lvalue R (rowClass R r) y)⁻¹ * digitSum R r false true y))
      (omegaAt R l) (R.sheets.sheet l) := by
  classical
  letI : MeasurableSpace S.FSˣ := Units.instMeasurableSpace
  letI : OpensMeasurableSpace S.FSˣ := reflectionAux_rf_FS_units_opensMeasurable
  letI : ∀ v : {v : FinPlace F // v ∈ R.exterior.support r.ideal},
      Fintype (𝓞 F ⧸ v.1.asIdeal) := fun v => bridgeResidueFintype v.1
  letI : Fintype (Digits R r) := inferInstance
  let L := R.chars.L (rowClass R r)
  let nd (d : Digits R r) : R.C.G :=
    ((R.exterior.support r.ideal).attach.toList.map (fun v =>
      R.C.n v.1 (Multiplicative.ofAdd (algebraMap F _
        (algebraMap (𝓞 F) F (d v).out / (primeGen R v.1 : F)))))).prod
  have hN (d : Digits R r) :
      Continuous (fun y : S.FSˣ => R.T.θN L (R.C.aS y * nd d)) := by
    simpa only [one_mul] using
      R.T.cont_N L (R.mem_family (rowClass R r)) 1 (nd d)
  have hSum : Continuous (fun y : S.FSˣ =>
      ∑ d : Digits R r, digitAlpha R r d * R.T.θN L (R.C.aS y * nd d)) := by
    apply continuous_finsetSum Finset.univ
    intro d hd
    exact continuous_const.mul (hN d)
  have hDigitCont : Continuous (fun y : S.FSˣ => digitSum R r false true y) := by
    simpa [digitSum, digitPoint, L, nd, finsum_eq_sum_of_fintype] using hSum
  have hLcont : Continuous (fun y : S.FSˣ => Lvalue R (rowClass R r) y) := by
    simpa [Lvalue] using L.cont
  let f : S.FSˣ → ℂ := fun y => bCut (Bd := Bd) y *
    (Lvalue R (rowClass R r) y)⁻¹ * digitSum R r false true y
  have hfMeas : Measurable f :=
    ((reflectionAux_rf_bCut_measurable R).mul (measurable_inv.comp hLcont.measurable)).mul
      hDigitCont.measurable
  have hAES : AEStronglyMeasurable (onUnits f)
      ((R.sheets.sheet l).restrict (omegaAt R l)) :=
    (reflectionAux_rf_onUnits_measurable f hfMeas).aestronglyMeasurable
  have hData := a2_bridge_SHEET (D := D) (S := S) (G := R.sheets) l hl
  have hOmegaMeas : MeasurableSet (omegaAt R l) := hData.1.1
  have hOmegaUnit : ∀ y ∈ omegaAt R l, IsUnit y ∧ S.absS y = l := hData.1.2.1
  have hMass : R.sheets.sheet l (omegaAt R l) < ⊤ := hData.2.1
  obtain ⟨K, hK, hOmegaK⟩ := R.sheets.omega_bounded
  let a := (R.sheets.ellU l : S.FS)
  let Kl : Set S.FS := (fun y : S.FS => a * y) '' K
  have hMul : Continuous (fun y : S.FS => a * y) :=
    continuous_const.mul continuous_id
  have hKl : IsCompact Kl := hK.image hMul
  have hOmegaKl : omegaAt R l ⊆ Kl := by
    intro y hy
    rcases hy with ⟨x, hx, hxy⟩
    exact ⟨x, hOmegaK hx, hxy.symm⟩
  obtain ⟨C, hC⟩ :=
    ArtinPrimitiveRoots.Proofs.a2_rffwd_sol.continuous_unit_function_bound_on_sheet
      S Kl hKl l hl (fun y => digitSum R r false true y) hDigitCont
  have hBnorm (y : S.FSˣ) : ‖bCut (Bd := Bd) y‖ ≤ 1 := by
    unfold bCut
    split_ifs <;> simp
  have hLinvNorm (y : S.FSˣ) : ‖(Lvalue R (rowClass R r) y)⁻¹‖ = 1 := by
    rw [norm_inv]
    have hLnorm : ‖Lvalue R (rowClass R r) y‖ = 1 := by
      simpa [Lvalue] using L.unitary y
    rw [hLnorm]
    norm_num
  have hBound : ∀ᵐ y ∂((R.sheets.sheet l).restrict (omegaAt R l)),
      ‖onUnits f y‖ ≤ C := by
    filter_upwards [ae_restrict_mem hOmegaMeas] with y hy
    obtain ⟨hyUnit, hyNorm⟩ := hOmegaUnit y hy
    let u : S.FSˣ := hyUnit.unit
    have hval : (u : S.FS) = y := hyUnit.unit_spec
    have hleft : onUnits f y = f u := by simp [onUnits, hyUnit, u]
    rw [hleft]
    have hD : ‖digitSum R r false true u‖ ≤ C :=
      hC u (by rw [hval]; exact hOmegaKl hy) (by rw [hval]; exact hyNorm)
    calc
      ‖f u‖ = ‖bCut (Bd := Bd) u‖ * ‖digitSum R r false true u‖ := by
        simp only [f, norm_mul, hLinvNorm, mul_one]
      _ ≤ 1 * ‖digitSum R r false true u‖ :=
        mul_le_mul_of_nonneg_right (hBnorm u) (norm_nonneg _)
      _ ≤ C := by simpa only [one_mul] using hD
  exact IntegrableOn.of_bound hMass hAES C hBound


end Reflection

end ArtinPrimitiveRoots.A2
