import ArtinPrimitiveRoots.Hecke.DictionaryPart10

set_option autoImplicit false

open scoped NumberField
open NumberField IsDedekindDomain Topology Filter

noncomputable section

namespace ArtinPrimitiveRoots.Dictionary

open ArtinPrimitiveRoots.A1 ArtinPrimitiveRoots.Hecke ClassFieldTheory

variable {F : Type} [Field F] [NumberField F]

def heckeDictionaryAux_d2LocalUniformizerIdele (v : FinPlace F) : NumberField.IdeleGroup (𝓞 F) F :=
  NumberField.IdeleGroup.ofAdicCompletion (𝓞 F) F v
    (toLoc v (Units.mk0 (ArtinPrimitiveRoots.A1.unif (F := F) v)
      (ArtinPrimitiveRoots.A1.unif_ne_zero (F := F) v)))

def heckeDictionaryAux_d2IdealExponent (I : NumberFieldFractionalIdealGroup F)
    (v : FinPlace F) : ℤ :=
  FractionalIdeal.count F v
    (I : FractionalIdeal (nonZeroDivisors (𝓞 F)) F)

theorem heckeDictionaryAux_d2IdealExponent_mul
    (I J : NumberFieldFractionalIdealGroup F) (v : FinPlace F) :
    heckeDictionaryAux_d2IdealExponent (I * J) v = heckeDictionaryAux_d2IdealExponent I v + heckeDictionaryAux_d2IdealExponent J v := by
  exact FractionalIdeal.count_mul F v
    (Units.ne_zero I) (Units.ne_zero J)

theorem heckeDictionaryAux_d2IdealExponent_one (v : FinPlace F) :
    heckeDictionaryAux_d2IdealExponent (1 : NumberFieldFractionalIdealGroup F) v = 0 := by
  exact FractionalIdeal.count_one F v

theorem heckeDictionaryAux_d2IdealIdelFactor_hasFiniteMulSupport
    (I : NumberFieldFractionalIdealGroup F) :
    Function.HasFiniteMulSupport
      (fun v : FinPlace F => heckeDictionaryAux_d2LocalUniformizerIdele v ^ heckeDictionaryAux_d2IdealExponent I v) := by
  have hExp : ∀ᶠ v : FinPlace F in Filter.cofinite, heckeDictionaryAux_d2IdealExponent I v = 0 :=
    FractionalIdeal.finite_factors
      (I : FractionalIdeal (nonZeroDivisors (𝓞 F)) F)
  have hFactor : ∀ᶠ v : FinPlace F in Filter.cofinite,
      heckeDictionaryAux_d2LocalUniformizerIdele v ^ heckeDictionaryAux_d2IdealExponent I v = 1 := by
    filter_upwards [hExp] with v hv
    simp [hv]
  exact Filter.eventually_cofinite.mp hFactor

noncomputable def heckeDictionaryAux_d2IdealIdelHom :
    NumberFieldFractionalIdealGroup F →* NumberField.IdeleGroup (𝓞 F) F where
  toFun I := ∏ᶠ v : FinPlace F,
    heckeDictionaryAux_d2LocalUniformizerIdele v ^ heckeDictionaryAux_d2IdealExponent I v
  map_one' := by
    apply finprod_eq_one_of_forall_eq_one
    intro v
    rw [heckeDictionaryAux_d2IdealExponent_one]
    simp
  map_mul' I J := by
    have hExp (v : FinPlace F) := heckeDictionaryAux_d2IdealExponent_mul I J v
    simp_rw [hExp, zpow_add]
    exact finprod_mul_distrib
      (heckeDictionaryAux_d2IdealIdelFactor_hasFiniteMulSupport I)
      (heckeDictionaryAux_d2IdealIdelFactor_hasFiniteMulSupport J)

noncomputable def heckeDictionaryAux_d2IdealHeckeHom (χ : HeckeChar F) :
    NumberFieldFractionalIdealGroup F →* ℂˣ :=
  (χ : IdeleClassGroup (𝓞 F) F →* ℂˣ).comp
    ((QuotientGroup.mk' (NumberField.IdeleGroup.principalSubgroup (𝓞 F) F)).comp
      heckeDictionaryAux_d2IdealIdelHom)

noncomputable def heckeDictionaryAux_d2RayIdealHeckeHom {m : RayClassModulus F}
    (χ : HeckeChar F) : rayClassPrimeToIdeals m →* ℂˣ :=
  (heckeDictionaryAux_d2IdealHeckeHom χ).comp (rayClassPrimeToIdeals m).subtype

theorem heckeDictionaryAux_d2IdealIdelHom_finiteCoord
    (I : NumberFieldFractionalIdealGroup F) (v : FinPlace F) :
    Dictionary.ideleFiniteCoord v (heckeDictionaryAux_d2IdealIdelHom I) =
      toLoc v (Units.mk0 (ArtinPrimitiveRoots.A1.unif (F := F) v)
        (ArtinPrimitiveRoots.A1.unif_ne_zero (F := F) v)) ^ heckeDictionaryAux_d2IdealExponent I v := by
  classical
  have hfinite := heckeDictionaryAux_d2IdealIdelFactor_hasFiniteMulSupport I
  change Dictionary.ideleFiniteCoord v
    (∏ᶠ w : FinPlace F, heckeDictionaryAux_d2LocalUniformizerIdele w ^ heckeDictionaryAux_d2IdealExponent I w) = _
  rw [MonoidHom.map_finprod (Dictionary.ideleFiniteCoord v) hfinite]
  have hother (w : FinPlace F) (hw : w ≠ v) :
      Dictionary.ideleFiniteCoord v
        (heckeDictionaryAux_d2LocalUniformizerIdele w ^ heckeDictionaryAux_d2IdealExponent I w) = 1 := by
    rw [map_zpow, heckeDictionaryAux_d2LocalUniformizerIdele,
      Dictionary.ideleFiniteCoord_ofAdicCompletion_of_ne v w (Ne.symm hw)]
    simp
  rw [finprod_eq_single _ v hother]
  simp [heckeDictionaryAux_d2LocalUniformizerIdele, map_zpow,
    Dictionary.ideleFiniteCoord_ofAdicCompletion]

theorem heckeDictionaryAux_d2IdealIdelHom_infiniteCoord
    (I : NumberFieldFractionalIdealGroup F) (w : InfinitePlace F) :
    Dictionary.ideleInfiniteCoordUnit w (heckeDictionaryAux_d2IdealIdelHom I) = 1 := by
  classical
  have hfinite := heckeDictionaryAux_d2IdealIdelFactor_hasFiniteMulSupport I
  change Dictionary.ideleInfiniteCoordUnit w
    (∏ᶠ v : FinPlace F, heckeDictionaryAux_d2LocalUniformizerIdele v ^ heckeDictionaryAux_d2IdealExponent I v) = _
  rw [MonoidHom.map_finprod (Dictionary.ideleInfiniteCoordUnit w) hfinite]
  apply finprod_eq_one_of_forall_eq_one
  intro v
  simp [heckeDictionaryAux_d2LocalUniformizerIdele, map_zpow,
    Dictionary.ideleInfiniteCoordUnit_ofAdicCompletion]

theorem heckeDictionaryAux_d2_continuous_range_subsingleton
    {G : Type*} [TopologicalSpace G] [PreconnectedSpace G]
    (f : G → ℂˣ) (hf : Continuous f) {n : ℕ} [NeZero n]
    (hpow : ∀ x, f x ^ n = 1) : ∀ x y, f x = f y := by
  classical
  let root : Set.range f → rootsOfUnity n ℂ := fun z =>
    ⟨z.1, (mem_rootsOfUnity n z.1).2 (by
      rcases z.2 with ⟨x, hx⟩
      simpa [hx] using hpow x)⟩
  have hroot : Function.Injective root := by
    intro x y hxy
    apply Subtype.ext
    exact congrArg (fun z : rootsOfUnity n ℂ => (z : ℂˣ)) hxy
  letI : Finite (Set.range f) := Finite.of_injective root hroot
  have hfinite : (Set.range f).Finite := Set.toFinite _
  have hpre : IsPreconnected (Set.range f) := isPreconnected_range hf
  have hsub : (Set.range f).Subsingleton := by
    by_contra hsub
    have hnontrivial : (Set.range f).Nontrivial := by
      by_contra hnontrivial
      apply hsub
      intro x hx y hy
      by_contra hxy
      exact hnontrivial ⟨x, hx, y, hy, hxy⟩
    exact hfinite.not_infinite (hpre.infinite_of_nontrivial hnontrivial)
  intro x y
  exact hsub ⟨x, rfl⟩ ⟨y, rfl⟩

theorem heckeDictionaryAux_d2_connected_finite_order_monoidHom_trivial
    {G : Type*} [Monoid G] [TopologicalSpace G] [PreconnectedSpace G]
    (f : G →* ℂˣ) (hf : Continuous f) {n : ℕ} [NeZero n]
    (hpow : ∀ x, f x ^ n = 1) : f = 1 := by
  ext x
  have h := heckeDictionaryAux_d2_continuous_range_subsingleton f hf hpow x 1
  simpa using h

theorem heckeDictionaryAux_d2_positive_real_character_eq_one
    (f : ℝˣ →* ℂˣ) (hf : Continuous f) {n : ℕ} [NeZero n]
    (hpow : ∀ x, f x ^ n = 1) (x : ℝˣ) (hx : 0 < (x : ℝ)) : f x = 1 := by
  letI : PreconnectedSpace (Set.Ioi (0 : ℝ)) :=
    Subtype.preconnectedSpace (isConnected_Ioi (a := (0 : ℝ))).isPreconnected
  let g : Set.Ioi (0 : ℝ) → ℂˣ := fun y => f (Units.mk0 (y : ℝ) y.2.ne')
  have hunit : Continuous fun y : Set.Ioi (0 : ℝ) => Units.mk0 (y : ℝ) y.2.ne' := by
    rw [Units.continuous_iff]
    constructor
    · exact continuous_subtype_val
    · have hnonzero : Set.Ioi (0 : ℝ) ⊆ ({0}ᶜ : Set ℝ) := by
        intro y hy
        simp only [Set.mem_compl_iff, Set.mem_singleton_iff]
        exact ne_of_gt hy
      have h := (continuousOn_inv₀ (G₀ := ℝ)).mono hnonzero
      rw [continuousOn_iff_continuous_domRestrict] at h
      change Continuous ((Set.Ioi (0 : ℝ)).domRestrict Inv.inv)
      exact h
  have hg : Continuous g := hf.comp hunit
  have hpowg : ∀ y, g y ^ n = 1 := by
    intro y
    exact hpow (Units.mk0 (y : ℝ) y.2.ne')
  have hconst := heckeDictionaryAux_d2_continuous_range_subsingleton g hg hpowg
  have h := hconst ⟨x, hx⟩ ⟨1, by norm_num⟩
  simpa [g] using h

noncomputable def heckeDictionaryAux_d2_completionComplexContinuousMulEquiv
    (w : InfinitePlace F) (hw : w.IsComplex) : w.Completion ≃ₜ* ℂ where
  __ := (InfinitePlace.Completion.ringEquivComplexOfIsComplex hw).toMulEquiv
  continuous_toFun :=
    (InfinitePlace.Completion.isometryEquivComplexOfIsComplex hw).isometry_toFun.continuous
  continuous_invFun :=
    (InfinitePlace.Completion.isometryEquivComplexOfIsComplex hw).symm.isometry_toFun.continuous


end ArtinPrimitiveRoots.Dictionary
