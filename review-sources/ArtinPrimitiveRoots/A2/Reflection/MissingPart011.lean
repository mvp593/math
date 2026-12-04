import ArtinPrimitiveRoots.A2.Reflection.MissingPart010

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
theorem reflectionAux_rf_FS_units_sixthPower_range_eq_preimage :
    Set.range (fun y : S.FSˣ => y ^ 6) =
      (Units.val : S.FSˣ → S.FS) ⁻¹' Set.range (fun y : S.FS => y ^ 6) := by
  ext u
  constructor
  · rintro ⟨v, hv⟩
    exact ⟨(v : S.FS), congrArg Units.val hv⟩
  · rintro ⟨z, hz⟩
    change z ^ 6 = (u : S.FS) at hz
    have hunitpow : IsUnit (z ^ 6) := by rw [hz]; exact u.isUnit
    obtain ⟨q, hq₁, hq₂⟩ := isUnit_iff_exists.mp hunitpow
    have hzunit : IsUnit z := by
      rw [isUnit_iff_exists]
      refine ⟨z ^ 5 * q, ?_, ?_⟩
      · calc
          z * (z ^ 5 * q) = z ^ 6 * q := by ring
          _ = 1 := hq₁
      · calc
          (z ^ 5 * q) * z = q * z ^ 6 := by ring
          _ = 1 := hq₂
    let v : S.FSˣ := hzunit.unit
    refine ⟨v, ?_⟩
    apply Units.ext
    calc
      ((v ^ 6 : S.FSˣ) : S.FS) = (v : S.FS) ^ 6 := by simp
      _ = z ^ 6 := by rw [hzunit.unit_spec]
      _ = (u : S.FS) := hz

theorem reflectionAux_rf_FS_units_sixthPower_range_closed :
    IsClosed ((powMonoidHom 6 : S.FSˣ →* S.FSˣ).range : Set S.FSˣ) := by
  change IsClosed (Set.range (fun y : S.FSˣ => y ^ 6))
  rw [reflectionAux_rf_FS_units_sixthPower_range_eq_preimage]
  exact reflectionAux_rf_FS_sixthPower_range_closed.preimage Units.continuous_val

theorem reflectionAux_rf_cls_fiber_measurable (q : S.V) :
    MeasurableSet {y : S.FSˣ | cls y = q} := by
  classical
  letI : MeasurableSpace S.FSˣ := Units.instMeasurableSpace
  letI : OpensMeasurableSpace S.FSˣ := reflectionAux_rf_FS_units_opensMeasurable
  obtain ⟨u, hu⟩ := QuotientGroup.mk_surjective q
  let H : Subgroup S.FSˣ := (powMonoidHom 6 : S.FSˣ →* S.FSˣ).range
  have hpre : {y : S.FSˣ | cls y = q} =
      (fun y : S.FSˣ => y / u) ⁻¹' (H : Set S.FSˣ) := by
    ext y
    change (QuotientGroup.mk y : S.V) = q ↔ y / u ∈ H
    rw [← hu]
    exact QuotientGroup.eq_iff_div_mem
  rw [hpre]
  have hdiv : Measurable (fun y : S.FSˣ => y / u) := by
    change Measurable[MeasurableSpace.comap Units.val
      (inferInstance : MeasurableSpace S.FS)] (fun y : S.FSˣ => y / u)
    rw [measurable_comap_iff]
    have hc : Continuous (fun z : S.FS => z / (u : S.FS)) := by fun_prop
    convert hc.measurable.comp (comap_measurable Units.val) using 1
    funext y
    simp
  exact reflectionAux_rf_FS_units_sixthPower_range_closed.measurableSet.preimage hdiv

theorem reflectionAux_rf_bCut_measurable
    (R : ReflectionSetup D S H Bd A ϑ bc μ v0) : Measurable (bCut (Bd := Bd)) := by
  classical
  letI : Fintype S.V := R.sheets.classFinite
  letI : MeasurableSpace S.FSˣ := Units.instMeasurableSpace
  letI : OpensMeasurableSpace S.FSˣ := reflectionAux_rf_FS_units_opensMeasurable
  have hset : MeasurableSet {y : S.FSˣ | cls y ∈ Bd.B} := by
    have hEq : {y : S.FSˣ | cls y ∈ Bd.B} =
        ⋃ q : S.V, if q ∈ Bd.B then {y : S.FSˣ | cls y = q} else ∅ := by
      ext y
      simp
    rw [hEq]
    apply MeasurableSet.iUnion
    intro q
    by_cases hq : q ∈ Bd.B
    · simpa [hq] using reflectionAux_rf_cls_fiber_measurable (q := q)
    · simp [hq]
  unfold bCut
  exact Measurable.ite hset measurable_const measurable_const

theorem reflectionAux_rf_omegaAng_measurable (m : ℤ) :
    Measurable (fun z : ℂ => ArtinPrimitiveRoots.A1.omegaAng m z) := by
  refine measurable_of_continuousOn_compl_singleton (0 : ℂ) ?_
  have hcont : ContinuousOn (fun z : ℂ => ArtinPrimitiveRoots.A1.omegaAng m z)
      {z | z ≠ 0} := by
    intro z hz
    have hden : ContinuousAt (fun z : ℂ => (‖z‖ : ℂ)) z := by fun_prop
    have hbase : ContinuousAt (fun z : ℂ => z / (‖z‖ : ℂ)) z :=
      continuousAt_id.div hden (Complex.ofReal_ne_zero.mpr (norm_pos_iff.mpr hz).ne')
    have hbaseNe : z / (‖z‖ : ℂ) ≠ 0 := by
      apply div_ne_zero hz
      exact Complex.ofReal_ne_zero.mpr (norm_pos_iff.mpr hz).ne'
    simpa [ArtinPrimitiveRoots.A1.omegaAng] using
      (hbase.zpow₀ m (Or.inl hbaseNe)).continuousWithinAt
  convert hcont using 1
  ext z
  simp

theorem reflectionAux_rf_omegaAng_mul (m : ℤ) (z : ℂ) (hz : z ≠ 0) :
    ArtinPrimitiveRoots.A1.omegaAng 1 z * ArtinPrimitiveRoots.A1.omegaAng (m - 1) z =
      ArtinPrimitiveRoots.A1.omegaAng m z := by
  unfold ArtinPrimitiveRoots.A1.omegaAng
  have hq : z / (‖z‖ : ℂ) ≠ 0 := by
    apply div_ne_zero hz
    exact Complex.ofReal_ne_zero.mpr (norm_pos_iff.mpr hz).ne'
  rw [← zpow_add₀ hq (1 : ℤ) (m - 1)]
  congr 1
  omega

theorem reflectionAux_rf_unit_mul_measurable (c : S.FSˣ) :
    Measurable (fun y : S.FSˣ => c * y) := by
  letI : MeasurableSpace S.FSˣ := Units.instMeasurableSpace
  change Measurable[MeasurableSpace.comap Units.val
    (inferInstance : MeasurableSpace S.FS)] (fun y : S.FSˣ => c * y)
  rw [measurable_comap_iff]
  have hc : Continuous (fun z : S.FS => (c : S.FS) * z) := by fun_prop
  exact hc.measurable.comp (comap_measurable Units.val)

theorem reflectionAux_rf_t5_unrotated_measurable (u : UnitSix S) :
    Measurable (fun y : S.FSˣ => unrotated R u y) := by
  classical
  letI : MeasurableSpace S.FSˣ := Units.instMeasurableSpace
  letI : OpensMeasurableSpace S.FSˣ := reflectionAux_rf_FS_units_opensMeasurable
  have hUmeas : MeasurableSet R.T.U := R.T.U_spec.1.measurableSet
  have hfinCoord : Measurable (fun y : S.FSˣ => (y : S.FS).1) :=
    measurable_fst.comp (comap_measurable Units.val)
  have hcutMeas : Measurable (fun y : S.FSˣ =>
      if (y : S.FS).1 ∈ R.T.U then (1 : ℂ) else 0) :=
    Measurable.ite (hUmeas.preimage hfinCoord) measurable_const measurable_const
  have hcoord (w : InfinitePlace F) : Measurable (fun y : S.FSˣ => (y : S.FS).2 w) :=
    (measurable_pi_apply w).comp (measurable_snd.comp (comap_measurable Units.val))
  let t5Arch : InfinitePlace F → S.FSˣ → ℂ := fun w y =>
    ((Complex.normSq ((y : S.FS).2 w) : ℝ) : ℂ) *
      ArtinPrimitiveRoots.A1.omegaAng ((R.chars.L u).m w) ((y : S.FS).2 w) *
      (ArtinPrimitiveRoots.A1.besselK (1 / 3)
        (R.T.cS w * ‖(y : S.FS).2 w‖) : ℂ)
  have hRadMeas (w : InfinitePlace F) : Measurable (fun y : S.FSˣ =>
      reflectionAux_rf_t5_arch_factor (R.T.cS w) ((y : S.FS).2 w)) :=
    (bridgeSheetHypC_measurable (1 / 3) (reflectionAux_rf_t5_arch_factor (R.T.cS w))
      (reflectionAux_rf_t5_arch_factor_sheetHyp (R.T.cS w) (R.T.cS_pos w))).comp (hcoord w)
  have hPhaseMeas (w : InfinitePlace F) : Measurable (fun y : S.FSˣ =>
      ArtinPrimitiveRoots.A1.omegaAng ((R.chars.L u).m w - 1) ((y : S.FS).2 w)) :=
    (reflectionAux_rf_omegaAng_measurable ((R.chars.L u).m w - 1)).comp (hcoord w)
  have hArchEq (w : InfinitePlace F) (y : S.FSˣ) :
      t5Arch w y = reflectionAux_rf_t5_arch_factor (R.T.cS w) ((y : S.FS).2 w) *
        ArtinPrimitiveRoots.A1.omegaAng ((R.chars.L u).m w - 1) ((y : S.FS).2 w) := by
    have hz : (y : S.FS).2 w ≠ 0 := by
      have hprod := (Prod.isUnit_iff.mp y.isUnit).2
      have hpi := (Pi.isUnit_iff.mp hprod) w
      exact (isUnit_iff_ne_zero.mp hpi)
    have hω := reflectionAux_rf_omegaAng_mul ((R.chars.L u).m w) ((y : S.FS).2 w) hz
    simp only [t5Arch, reflectionAux_rf_t5_arch_factor]
    rw [← hω]
    ring
  have hArchMeas (w : InfinitePlace F) : Measurable (t5Arch w) := by
    have hprod := (hRadMeas w).mul (hPhaseMeas w)
    have hEq : t5Arch w = fun y : S.FSˣ =>
        reflectionAux_rf_t5_arch_factor (R.T.cS w) ((y : S.FS).2 w) *
          ArtinPrimitiveRoots.A1.omegaAng ((R.chars.L u).m w - 1) ((y : S.FS).2 w) :=
      funext fun y => hArchEq w y
    rw [hEq]
    exact hprod
  have hProdMeas : Measurable (fun y : S.FSˣ => ∏ w : InfinitePlace F, t5Arch w y) := by
    apply Finset.univ.measurable_fun_prod
    intro w hw
    exact hArchMeas w
  let t5Rhs : S.FSˣ → ℂ := fun y =>
    (if (y : S.FS).1 ∈ R.T.U then (1 : ℂ) else 0) * ∏ w : InfinitePlace F, t5Arch w y
  have hRhsMeas : Measurable t5Rhs := by
    exact hcutMeas.mul hProdMeas
  have hEq : (fun y : S.FSˣ => unrotated R u y) = t5Rhs := by
    funext y
    simpa [unrotated, t5Rhs, t5Arch] using R.T.T5 (R.chars.L u) (R.mem_family u) y
  rw [hEq]
  exact hRhsMeas

theorem reflectionAux_rf_t5_radial_measurable (u : UnitSix S) :
    Measurable (fun y : S.FSˣ => reflectionAux_rf_t5_radial R (y : S.FS)) := by
  letI : MeasurableSpace S.FSˣ := Units.instMeasurableSpace
  letI : OpensMeasurableSpace S.FSˣ := reflectionAux_rf_FS_units_opensMeasurable
  have hcont : Continuous (fun y : S.FSˣ => Lvalue R u y) := by
    simpa [Lvalue] using (R.chars.L u).cont
  have hmeasL : Measurable (fun y : S.FSˣ => (Lvalue R u y)⁻¹) :=
    measurable_inv.comp hcont.measurable
  have hEq : (fun y : S.FSˣ => reflectionAux_rf_t5_radial R (y : S.FS)) =
      fun y => (Lvalue R u y)⁻¹ * unrotated R u y := by
    funext y
    rw [reflectionAux_rf_t5_unrotated_radial_factor R u y]
    have hne : Lvalue R u y ≠ 0 := by
      change (((R.chars.L u).L y : ℂˣ) : ℂ) ≠ 0
      exact Units.ne_zero _
    calc
      reflectionAux_rf_t5_radial R (y : S.FS) = 1 * reflectionAux_rf_t5_radial R (y : S.FS) := by simp
      _ = ((Lvalue R u y)⁻¹ * Lvalue R u y) * reflectionAux_rf_t5_radial R (y : S.FS) := by
        rw [inv_mul_cancel₀ hne]
      _ = (Lvalue R u y)⁻¹ *
          (Lvalue R u y * reflectionAux_rf_t5_radial R (y : S.FS)) := by
        exact mul_assoc _ _ _
  rw [hEq]
  exact hmeasL.mul (reflectionAux_rf_t5_unrotated_measurable R u)


end Reflection

end ArtinPrimitiveRoots.A2
