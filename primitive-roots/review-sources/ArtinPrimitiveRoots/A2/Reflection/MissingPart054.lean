import ArtinPrimitiveRoots.A2.Reflection.MissingPart051
import ArtinPrimitiveRoots.A2.Reflection.MissingPart053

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
variable {R}
variable (R)
theorem reflectionAux_rf_pairing_spherical_support_finite
    (R : ReflectionSetup D S H Bd A ϑ bc μ v0) (ν : Fˣ) :
    (fun v : FinPlace F =>
      if v ∉ S.Sf then R.T.Wv v (R.C.a v (toLoc v ν)) else 1).HasFiniteMulSupport := by
  classical
  let a := IsDedekindDomain.FiniteAdeleRing.unitEmbedding (𝓞 F) F ν
  have hfinite := IsDedekindDomain.FiniteAdeleRing.hasFiniteMulSupport_valued a
  have hval (v : FinPlace F) :
      Valued.v (a.1 v) = HeightOneSpectrum.valuation F v (ν : F) := by
    change Valued.v (algebraMap F (v.adicCompletion F) (ν : F)) = _
    simp only [HeightOneSpectrum.algebraMap_adicCompletion, Function.comp_apply,
      Algebra.algebraMap_self, RingHom.id_apply, v.valuedAdicCompletion_eq_valuation']
  apply Set.Finite.subset hfinite
  intro v hv
  simp only [Function.mem_mulSupport] at hv ⊢
  intro hv1
  by_cases hvS : v ∉ S.Sf
  · have hν : HeightOneSpectrum.valuation F v (ν : F) = 1 := by
      rw [← hval v]
      exact hv1
    have hW := reflectionAux_rf_Wv_one_of_valuation_one R v hvS ν hν
    exact hv (by simp only [if_pos hvS, hW])
  · exact hv (by simp only [if_neg hvS])

theorem reflectionAux_rf_pairing_spherical_tail_split
    (R : ReflectionSetup D S H Bd A ϑ bc μ v0)
    (r : ReflectionRow S) (ν : Fˣ) (s : Finset (FinPlace F))
    (hs : s ⊆ R.exterior.support r.h) :
    (∏ v ∈ R.exterior.support r.h \ s, R.T.Wv v (R.C.a v (toLoc v ν))) *
      (∏ᶠ v : FinPlace F, if v ∉ S.Sf ∧ v ∉ R.exterior.support r.ideal then
        R.T.Wv v (R.C.a v (toLoc v ν)) else 1) =
    ∏ᶠ v : FinPlace F, if v ∉ S.Sf ∧ v ∉ R.exterior.support r.d ∧ v ∉ s then
      R.T.Wv v (R.C.a v (toLoc v ν)) else 1 := by
  classical
  let inactive (v : FinPlace F) : ℂ :=
    if v ∈ R.exterior.support r.h \ s then R.T.Wv v (R.C.a v (toLoc v ν)) else 1
  let tail (v : FinPlace F) : ℂ :=
    if v ∉ S.Sf ∧ v ∉ R.exterior.support r.ideal then
      R.T.Wv v (R.C.a v (toLoc v ν)) else 1
  have hInactiveSubset : Function.mulSupport inactive ⊆
      (R.exterior.support r.h \ s : Finset (FinPlace F)) := by
    intro v hv
    simp only [Function.mem_mulSupport] at hv
    by_contra hvnot
    change v ∉ R.exterior.support r.h \ s at hvnot
    exact hv (by simp only [inactive, if_neg hvnot])
  have hInactive : inactive.HasFiniteMulSupport :=
    (R.exterior.support r.h \ s).finite_toSet.subset hInactiveSubset
  have hTail : tail.HasFiniteMulSupport := by
    apply (reflectionAux_rf_pairing_spherical_support_finite R ν).subset
    intro v hv
    simp only [Function.mem_mulSupport] at hv ⊢
    by_cases ht : v ∉ S.Sf ∧ v ∉ R.exterior.support r.ideal
    · simpa only [tail, if_pos ht, if_pos ht.1] using hv
    · exact (hv (by simp only [tail, if_neg ht])).elim
  obtain ⟨hrow, hdis, _, _⟩ := reflectionAux_rf_pairing_row_support R r
  have hFactor (v : FinPlace F) : inactive v * tail v =
      if v ∉ S.Sf ∧ v ∉ R.exterior.support r.d ∧ v ∉ s then
        R.T.Wv v (R.C.a v (toLoc v ν)) else 1 := by
    by_cases hi : v ∈ R.exterior.support r.h \ s
    · have hvh := (Finset.mem_sdiff.mp hi).1
      have hvs := (Finset.mem_sdiff.mp hi).2
      have hvD : v ∉ R.exterior.support r.d := by
        intro hvd
        exact Finset.disjoint_left.mp hdis hvd hvh
      have hvS := R.exterior.support_exterior r.h v hvh
      have hvI : v ∈ R.exterior.support r.ideal := by
        rw [hrow]
        exact Finset.mem_union.mpr (Or.inr hvh)
      have hsmall : v ∉ S.Sf ∧ v ∉ R.exterior.support r.d ∧ v ∉ s :=
        ⟨hvS, hvD, hvs⟩
      simp only [inactive, if_pos hi, tail, not_not.mpr hvI,
        and_false, if_false, mul_one, if_pos hsmall]
    · by_cases ht : v ∉ S.Sf ∧ v ∉ R.exterior.support r.ideal
      · have hvD : v ∉ R.exterior.support r.d := by
          intro hvd
          apply ht.2
          rw [hrow]
          exact Finset.mem_union.mpr (Or.inl hvd)
        have hvs : v ∉ s := by
          intro hvs
          apply ht.2
          rw [hrow]
          exact Finset.mem_union.mpr (Or.inr (hs hvs))
        have hsmall : v ∉ S.Sf ∧ v ∉ R.exterior.support r.d ∧ v ∉ s :=
          ⟨ht.1, hvD, hvs⟩
        simp only [inactive, if_neg hi, tail, if_pos ht, one_mul, if_pos hsmall]
      · have hsmall : ¬(v ∉ S.Sf ∧ v ∉ R.exterior.support r.d ∧ v ∉ s) := by
          intro h
          apply ht
          refine ⟨h.1, ?_⟩
          intro hvI
          rw [hrow] at hvI
          rcases Finset.mem_union.mp hvI with hvd | hvh
          · exact h.2.1 hvd
          · exact hi (Finset.mem_sdiff.mpr ⟨hvh, h.2.2⟩)
        simp only [inactive, if_neg hi, tail, if_neg ht, one_mul, if_neg hsmall]
  have hInactiveProd : (∏ᶠ v, inactive v) =
      ∏ v ∈ R.exterior.support r.h \ s, R.T.Wv v (R.C.a v (toLoc v ν)) := by
    rw [finprod_eq_prod_of_mulSupport_subset inactive hInactiveSubset]
    apply Finset.prod_congr rfl
    intro v hv
    simp only [inactive, if_pos hv]
  change _ * (∏ᶠ v, tail v) = _
  rw [← hInactiveProd, ← finprod_mul_distrib hInactive hTail]
  exact finprod_congr hFactor

theorem reflectionAux_rf_pairing_active_product_partition
    (R : ReflectionSetup D S H Bd A ϑ bc μ v0)
    (r : ReflectionRow S) (ν : Fˣ) :
    (∏ v ∈ R.exterior.support r.h,
      (localR R v (digitExponent r v) (ordv v (toLoc v ν) + 2)
        (toLoc v ν * toLoc v (primeGen R v) ^ (-ordv v (toLoc v ν))) +
      (if digitExponent r v = 0 then (1 - (qI v.asIdeal : ℂ)⁻¹) *
        R.T.Wv v (R.C.a v (toLoc v ν)) else 0))) *
      (∏ᶠ v : FinPlace F, if v ∉ S.Sf ∧ v ∉ R.exterior.support r.ideal then
        R.T.Wv v (R.C.a v (toLoc v ν)) else 1) =
    ∑ᶠ f : {f : S.ExtIdeal // activeFactor R r.h f},
      inactiveScalar R r.h f.1 *
        (∏ v ∈ R.exterior.support f.1,
          localR R v (digitExponent r v) (ordv v (toLoc v ν) + 2)
            (toLoc v ν * toLoc v (primeGen R v) ^ (-ordv v (toLoc v ν)))) *
        ∏ᶠ v : FinPlace F,
          if v ∉ S.Sf ∧ v ∉ R.exterior.support r.d ∧ v ∉ R.exterior.support f.1 then
            R.T.Wv v (R.C.a v (toLoc v ν)) else 1 := by
  classical
  let H0 := R.exterior.support r.h
  let A0 (v : FinPlace F) : ℂ :=
    localR R v (digitExponent r v) (ordv v (toLoc v ν) + 2)
      (toLoc v ν * toLoc v (primeGen R v) ^ (-ordv v (toLoc v ν)))
  let G0 (v : FinPlace F) : ℂ :=
    if digitExponent r v = 0 then (1 - (qI v.asIdeal : ℂ)⁻¹) *
      R.T.Wv v (R.C.a v (toLoc v ν)) else 0
  let tail : ℂ := ∏ᶠ v : FinPlace F,
    if v ∉ S.Sf ∧ v ∉ R.exterior.support r.ideal then
      R.T.Wv v (R.C.a v (toLoc v ν)) else 1
  let mandatory (s : Finset (FinPlace F)) : Prop :=
    ∀ v ∈ H0, idealExp v r.h.1 % 6 ≠ 0 → v ∈ s
  let subs := H0.powerset.filter mandatory
  let SS := {s : Finset (FinPlace F) // s ⊆ H0 ∧ mandatory s}
  let AF := {f : S.ExtIdeal // activeFactor R r.h f}
  have hmem (s : Finset (FinPlace F)) :
      s ∈ subs ↔ s ⊆ H0 ∧ mandatory s := by
    simp only [subs, Finset.mem_filter, Finset.mem_powerset]
  letI : Fintype SS := Fintype.ofFinset subs hmem
  letI : Fintype AF := (reflectionAux_rf_pairing_activeFactor_finite R r.h).fintype
  obtain ⟨e, he⟩ := reflectionAux_rf_pairing_active_support_equiv R r.h
  have hdigit := (reflectionAux_rf_pairing_row_support R r).2.2.2
  let poly (s : Finset (FinPlace F)) : ℂ :=
    (∏ v ∈ s, A0 v) * ∏ v ∈ H0 \ s, G0 v
  let activeTerm (f : AF) : ℂ :=
    inactiveScalar R r.h f.1 * (∏ v ∈ R.exterior.support f.1, A0 v) *
      ∏ᶠ v : FinPlace F,
        if v ∉ S.Sf ∧ v ∉ R.exterior.support r.d ∧ v ∉ R.exterior.support f.1 then
          R.T.Wv v (R.C.a v (toLoc v ν)) else 1
  have hrestrict : (∑ s ∈ subs, poly s) = ∑ s ∈ H0.powerset, poly s := by
    apply Finset.sum_subset (Finset.filter_subset _ _)
    intro s hs hn
    have hsH : s ⊆ H0 := Finset.mem_powerset.mp hs
    have hmiss : ¬mandatory s := by
      intro hc
      exact hn ((hmem s).mpr ⟨hsH, hc⟩)
    simp only [mandatory, not_forall, not_imp] at hmiss
    obtain ⟨v, hv, hnonzero, hvs⟩ := hmiss
    have hj : digitExponent r v ≠ 0 := by
      intro hj0
      apply hnonzero
      exact (hdigit v hv).symm.trans (congrArg (fun j : Fin 6 => j.val) hj0)
    have hG : (∏ w ∈ H0 \ s, G0 w) = 0 :=
      Finset.prod_eq_zero (Finset.mem_sdiff.mpr ⟨hv, hvs⟩)
        (by simp only [G0, if_neg hj])
    simp only [poly, hG, mul_zero]
  have hterm (s : SS) : poly s.1 * tail = activeTerm (e s) := by
    have hj0 (v : FinPlace F) (hv : v ∈ H0 \ s.1) : digitExponent r v = 0 := by
      apply Fin.ext
      change (digitExponent r v).val = 0
      rw [hdigit v (Finset.mem_sdiff.mp hv).1]
      by_contra hnonzero
      exact (Finset.mem_sdiff.mp hv).2
        (s.2.2 v (Finset.mem_sdiff.mp hv).1 hnonzero)
    have hG : (∏ v ∈ H0 \ s.1, G0 v) =
        (∏ v ∈ H0 \ s.1, (1 - (qI v.asIdeal : ℂ)⁻¹)) *
          ∏ v ∈ H0 \ s.1, R.T.Wv v (R.C.a v (toLoc v ν)) := by
      rw [← Finset.prod_mul_distrib]
      apply Finset.prod_congr rfl
      intro v hv
      simp only [G0, if_pos (hj0 v hv)]
    have hfilter : H0.filter (fun v => v ∉ s.1) = H0 \ s.1 := by
      ext v
      simp only [Finset.mem_filter, Finset.mem_sdiff]
    have hscalar : (∏ v ∈ H0 \ s.1, (1 - (qI v.asIdeal : ℂ)⁻¹)) =
        inactiveScalar R r.h (e s).1 := by
      simp only [inactiveScalar, he s]
      exact congrArg (fun t : Finset (FinPlace F) =>
        ∏ v ∈ t, (1 - (qI v.asIdeal : ℂ)⁻¹)) hfilter.symm
    have htail := reflectionAux_rf_pairing_spherical_tail_split R r ν s.1 s.2.1
    change (∏ v ∈ H0 \ s.1, R.T.Wv v (R.C.a v (toLoc v ν))) * tail = _ at htail
    dsimp only [poly, activeTerm]
    rw [hG, hscalar, he s, ← htail]
    ring
  change (∏ v ∈ H0, (A0 v + G0 v)) * tail = ∑ᶠ f : AF, activeTerm f
  calc
    _ = (∑ s ∈ H0.powerset, poly s) * tail := by
      rw [Finset.prod_add]
    _ = (∑ s ∈ subs, poly s) * tail := by rw [hrestrict]
    _ = ∑ s ∈ subs, poly s * tail := Finset.sum_mul _ _ _
    _ = ∑ s : SS, poly s.1 * tail :=
      Finset.sum_subtype subs hmem (fun s => poly s * tail)
    _ = ∑ᶠ s : SS, poly s.1 * tail := (finsum_eq_sum_of_fintype _).symm
    _ = ∑ᶠ f : AF, activeTerm f := finsum_eq_of_bijective e e.bijective hterm


end Reflection

end ArtinPrimitiveRoots.A2
