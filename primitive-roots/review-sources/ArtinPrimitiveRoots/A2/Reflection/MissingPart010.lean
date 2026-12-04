import ArtinPrimitiveRoots.A2.Reflection.MissingPart009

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
def reflectionAux_rf_t5_radial
    (R : ReflectionSetup D S H Bd A ϑ bc μ v0) (y : S.FS) : ℂ :=
  (if y.1 ∈ R.T.U then (1 : ℂ) else 0) *
    ∏ w : InfinitePlace F,
      ((Complex.normSq (y.2 w) : ℝ) : ℂ) *
        (ArtinPrimitiveRoots.A1.besselK (1 / 3)
          (R.T.cS w * ‖y.2 w‖) : ℂ)

theorem reflectionAux_rf_t5_unrotated_radial_factor
    (R : ReflectionSetup D S H Bd A ϑ bc μ v0) (u : UnitSix S) (y : S.FSˣ) :
    unrotated R u y = Lvalue R u y * reflectionAux_rf_t5_radial R (y : S.FS) := by
  classical
  by_cases hyU : (y : S.FS).1 ∈ R.T.U
  · have hT5 := R.T.T5 (R.chars.L u) (R.mem_family u) y
    change unrotated R u y = _ at hT5
    have hchar := reflectionAux_rf_t5_character_on_support R u y hyU
    have hprod :
        (∏ w : InfinitePlace F,
          ((Complex.normSq ((y : S.FS).2 w) : ℝ) : ℂ) *
            ArtinPrimitiveRoots.A1.omegaAng ((R.chars.L u).m w) ((y : S.FS).2 w) *
            (ArtinPrimitiveRoots.A1.besselK (1 / 3)
              (R.T.cS w * ‖(y : S.FS).2 w‖) : ℂ)) =
          (∏ w : InfinitePlace F,
            ((Complex.normSq ((y : S.FS).2 w) : ℝ) : ℂ) *
              (ArtinPrimitiveRoots.A1.besselK (1 / 3)
                (R.T.cS w * ‖(y : S.FS).2 w‖) : ℂ)) *
            ∏ w : InfinitePlace F,
              ArtinPrimitiveRoots.A1.omegaAng ((R.chars.L u).m w) ((y : S.FS).2 w) := by
      rw [← Finset.prod_mul_distrib]
      apply Finset.prod_congr rfl
      intro w hw
      ring
    rw [hT5, if_pos hyU, hprod, ← hchar]
    simp [reflectionAux_rf_t5_radial, hyU, Lvalue]
    ring
  · have hT5 := R.T.T5 (R.chars.L u) (R.mem_family u) y
    change unrotated R u y = _ at hT5
    rw [hT5, if_neg hyU]
    simp [reflectionAux_rf_t5_radial, hyU]

theorem reflectionAux_rf_t5_radial_norm_eq
    (R : ReflectionSetup D S H Bd A ϑ bc μ v0) (u : UnitSix S) (y : S.FSˣ) :
    ‖reflectionAux_rf_t5_radial R (y : S.FS)‖ = ‖unrotated R u y‖ := by
  rw [reflectionAux_rf_t5_unrotated_radial_factor R u y, norm_mul]
  have hunit : ‖Lvalue R u y‖ = 1 := by
    simpa [Lvalue] using (R.chars.L u).unitary y
  simp [hunit]

theorem reflectionAux_rf_FS_units_range_open : IsOpen (Set.range (Units.val : S.FSˣ → S.FS)) := by
  classical
  let Uf : Set (∀ v : S.Sf, v.1.adicCompletion F) :=
    ⋂ v : S.Sf, (fun z : ∀ v : S.Sf, v.1.adicCompletion F => z v) ⁻¹' ({0}ᶜ)
  let Uc : Set (InfinitePlace F → ℂ) :=
    ⋂ w : InfinitePlace F, (fun z : InfinitePlace F → ℂ => z w) ⁻¹' ({0}ᶜ)
  have hUf : IsOpen Uf := by
    apply isOpen_iInter_of_finite
    intro v
    exact (continuous_apply v).isOpen_preimage ({0}ᶜ) isClosed_singleton.isOpen_compl
  have hUc : IsOpen Uc := by
    apply isOpen_iInter_of_finite
    intro w
    exact (continuous_apply w).isOpen_preimage ({0}ᶜ) isClosed_singleton.isOpen_compl
  have hUnit : {y : S.FS | IsUnit y} = Uf ×ˢ Uc := by
    ext y
    simp [Uf, Uc, Prod.isUnit_iff, Pi.isUnit_iff, isUnit_iff_ne_zero]
  have hRange : Set.range (Units.val : S.FSˣ → S.FS) = {y | IsUnit y} := by
    ext y
    constructor
    · rintro ⟨u, rfl⟩
      exact u.isUnit
    · intro hy
      exact ⟨hy.unit, hy.unit_spec⟩
  rw [hRange, hUnit]
  exact hUf.prod hUc

theorem reflectionAux_rf_FS_units_val_measurableEmbedding :
    MeasurableEmbedding (Units.val : S.FSˣ → S.FS) := by
  letI : OpensMeasurableSpace S.FS := inferInstance
  letI : MeasurableSpace S.FSˣ := Units.instMeasurableSpace
  refine ⟨Units.val_injective, comap_measurable Units.val, ?_⟩
  intro t ht
  rcases MeasurableSpace.measurableSet_comap.mp ht with ⟨s, hs, hpre⟩
  have himage : Units.val '' t = s ∩ Set.range Units.val := by
    rw [← hpre, Set.image_preimage_eq_inter_range]
  rw [himage]
  exact hs.inter reflectionAux_rf_FS_units_range_open.measurableSet

theorem reflectionAux_rf_FS_measurable_inv : Measurable (fun z : S.FS => z⁻¹) := by
  apply Measurable.prod
  · apply measurable_pi_iff.mpr
    intro v
    exact measurable_inv.comp ((measurable_pi_apply v).comp measurable_fst)
  · apply measurable_pi_iff.mpr
    intro w
    exact measurable_inv.comp ((measurable_pi_apply w).comp measurable_snd)

theorem reflectionAux_rf_FS_units_opensMeasurable : OpensMeasurableSpace S.FSˣ := by
  letI : MeasurableSpace S.FSˣ := Units.instMeasurableSpace
  letI : OpensMeasurableSpace S.FS := inferInstance
  letI : SecondCountableTopology S.FS := inferInstance
  letI : SecondCountableTopology S.FSᵐᵒᵖ :=
    (MulOpposite.opHomeomorph : S.FS ≃ₜ S.FSᵐᵒᵖ).symm.secondCountableTopology
  letI : OpensMeasurableSpace S.FSᵐᵒᵖ :=
    opensMeasurableSpace_iff_forall_measurableSet.mpr fun U hU => by
      have hpre : IsOpen ((MulOpposite.op : S.FS → S.FSᵐᵒᵖ) ⁻¹' U) :=
        (MulOpposite.opHomeomorph : S.FS ≃ₜ S.FSᵐᵒᵖ).isOpen_preimage.mpr hU
      change @MeasurableSet S.FSᵐᵒᵖ
        (MeasurableSpace.map (MulOpposite.op : S.FS → S.FSᵐᵒᵖ)
          (inferInstance : MeasurableSpace S.FS)) U
      exact hpre.measurableSet
  letI : OpensMeasurableSpace (S.FS × S.FSᵐᵒᵖ) := inferInstance
  have hval : Measurable (Units.val : S.FSˣ → S.FS) := comap_measurable Units.val
  have hinv : Measurable (fun y : S.FSˣ => ((y⁻¹ : S.FSˣ) : S.FS)) := by
    convert reflectionAux_rf_FS_measurable_inv.comp hval using 1
    funext y
    simp
  have hEmbed : Measurable (Units.embedProduct S.FS) :=
    hval.prodMk (measurable_mul_op.comp hinv)
  exact opensMeasurableSpace_iff_forall_measurableSet.mpr fun U hU => by
    change @IsOpen S.FSˣ (TopologicalSpace.induced (Units.embedProduct S.FS) inferInstance) U at hU
    obtain ⟨V, hV, hpre⟩ := isOpen_induced_iff.mp hU
    rw [← hpre]
    exact hEmbed hV.measurableSet

theorem reflectionAux_rf_onUnits_measurable (f : S.FSˣ → ℂ) (hf : Measurable f) :
    Measurable (onUnits f) := by
  letI : MeasurableSpace S.FSˣ := Units.instMeasurableSpace
  letI : OpensMeasurableSpace S.FSˣ := reflectionAux_rf_FS_units_opensMeasurable
  have hExt : Measurable (Function.extend Units.val f (fun _ => (0 : ℂ))) :=
    reflectionAux_rf_FS_units_val_measurableEmbedding.measurable_extend hf measurable_const
  have hEq : onUnits f = Function.extend Units.val f (fun _ => (0 : ℂ)) := by
    funext y
    by_cases hy : IsUnit y
    · have hleft : onUnits f y = f hy.unit := by simp [onUnits, hy]
      rw [hleft]
      have hval : (hy.unit : S.FS) = y := hy.unit_spec
      calc
        f hy.unit = Function.extend Units.val f (fun _ => (0 : ℂ)) (hy.unit : S.FS) :=
          (Units.val_injective.extend_apply f (fun _ => (0 : ℂ)) hy.unit).symm
        _ = Function.extend Units.val f (fun _ => (0 : ℂ)) y := by rw [hval]
    · have hnot : ¬∃ z : S.FSˣ, (z : S.FS) = y := by
        rintro ⟨z, rfl⟩
        exact hy z.isUnit
      simp [onUnits, hy, Function.extend_apply', hnot]
  rw [hEq]
  exact hExt

theorem reflectionAux_rf_FS_sixthPower_range_closed :
    IsClosed (Set.range (fun y : S.FS => y ^ 6)) := by
  classical
  let UF : Set (∀ v : S.Sf, v.1.adicCompletion F) :=
    ⋂ v : S.Sf, (fun z : ∀ v : S.Sf, v.1.adicCompletion F => z v) ⁻¹'
      Set.range (fun z : v.1.adicCompletion F => z ^ 6)
  let UC : Set (InfinitePlace F → ℂ) :=
    ⋂ w : InfinitePlace F, (fun z : InfinitePlace F → ℂ => z w) ⁻¹'
      Set.range (fun z : ℂ => z ^ 6)
  have hUF : IsClosed UF := by
    apply isClosed_iInter
    intro v
    exact IsClosed.preimage (continuous_apply v)
      (bridgeFin_sixthPower_range_closed v.1)
  have hUC : IsClosed UC := by
    apply isClosed_iInter
    intro w
    exact IsClosed.preimage (continuous_apply w) bridgeComplex_sixthPower_range_closed
  have hRange : Set.range (fun y : S.FS => y ^ 6) = UF ×ˢ UC := by
    ext y
    simp only [Set.mem_range, Set.mem_prod, UF, UC, Set.mem_iInter,
      Set.mem_preimage]
    constructor
    · rintro ⟨z, hz⟩
      constructor
      · intro v
        refine ⟨z.1 v, ?_⟩
        exact congrArg (fun p : S.FS => p.1 v) hz
      · intro w
        refine ⟨z.2 w, ?_⟩
        exact congrArg (fun p : S.FS => p.2 w) hz
    · intro hy
      have hfin : ∀ v : S.Sf, ∃ z : v.1.adicCompletion F, z ^ 6 = y.1 v :=
        fun v => hy.1 v
      have harch : ∀ w : InfinitePlace F, ∃ z : ℂ, z ^ 6 = y.2 w :=
        fun w => hy.2 w
      let z : S.FS := (fun v => Classical.choose (hfin v), fun w => Classical.choose (harch w))
      refine ⟨z, ?_⟩
      apply Prod.ext
      · funext v
        exact Classical.choose_spec (hfin v)
      · funext w
        exact Classical.choose_spec (harch w)
  rw [hRange]
  exact hUF.prod hUC


end Reflection

end ArtinPrimitiveRoots.A2
