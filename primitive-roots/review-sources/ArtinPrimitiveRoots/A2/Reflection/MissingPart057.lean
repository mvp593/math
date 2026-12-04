import ArtinPrimitiveRoots.A2.Reflection.MissingPart056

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
theorem reflectionAux_rf_pairing_frequency_reindex
    (R : ReflectionSetup D S H Bd A ϑ bc μ v0)
    (r : ReflectionRow S) (f : S.ExtIdeal) (hf : activeFactor R r.h f)
    (g : Fˣ → ℂ)
    (hs : Summable (fun ν => reflectionAux_rf_pairing_active_coefficient R r f ν * g ν)) :
    let term : {t : FrozenIndex R r.h // t.f = f} × S.SqfExtIdeal × Gamma S → ℂ :=
      fun p => if IsCoprime (p.2.1.1 * p.1.1.n.1) (r.d.1 * f.1) then
        groupedExterior R p.1.1 r.d (frozenFrequency R p.1.1 r.d p.2.1) *
          g ((p.2.2.1 : Fˣ) * frozenFrequency R p.1.1 r.d p.2.1) else 0
    Summable term ∧
      (∑' ν, reflectionAux_rf_pairing_active_coefficient R r f ν * g ν) = ∑' p, term p := by
  classical
  let P := {t : FrozenIndex R r.h // t.f = f} × S.SqfExtIdeal × Gamma S
  let freq (p : P) : Fˣ := (p.2.2.1 : Fˣ) * frozenFrequency R p.1.1 r.d p.2.1
  let src (ν : Fˣ) : ℂ := reflectionAux_rf_pairing_active_coefficient R r f ν * g ν
  let cp (p : P) : Prop := IsCoprime (p.2.1.1 * p.1.1.n.1) (r.d.1 * f.1)
  let term (p : P) : ℂ := if cp p then
    groupedExterior R p.1.1 r.d (frozenFrequency R p.1.1 r.d p.2.1) * g (freq p) else 0
  change Summable term ∧ (∑' ν, src ν) = ∑' p, term p
  have coeffEq (p : P) (hp : cp p) :
      reflectionAux_rf_pairing_active_coefficient R r f (freq p) =
        groupedExterior R p.1.1 r.d (frozenFrequency R p.1.1 r.d p.2.1) := by
    have hcf : IsCoprime p.2.1.1 p.1.1.f.1 := by
      rw [p.1.property]
      exact hp.of_mul_left_left.of_mul_right_right
    dsimp only [freq]
    rw [reflectionAux_rf_pairing_active_coefficient_gamma R r f]
    exact (congrArg (fun I : S.ExtIdeal => reflectionAux_rf_pairing_active_coefficient R r I
      (frozenFrequency R p.1.1 r.d p.2.1)) p.1.property.symm).trans
        (reflectionAux_rf_pairing_active_coefficient_frozen R r p.1.1 p.2.1 hcf)
  have valueEq (p : P) (hp : cp p) : src (freq p) = term p := by
    dsimp only [src, term]
    rw [if_pos hp, coeffEq p hp]
  have cpOfNonzero (p : P) (hp : term p ≠ 0) : cp p := by
    by_contra hcp
    exact hp (by simp only [term, if_neg hcp])
  have coeffOfNonzero (p : P) (hp : term p ≠ 0) :
      reflectionAux_rf_pairing_active_coefficient R r f (freq p) ≠ 0 := by
    have hn : src (freq p) ≠ 0 := by
      rw [valueEq p (cpOfNonzero p hp)]
      exact hp
    exact (mul_ne_zero_iff.mp hn).1
  let i : Function.support term → Fˣ := fun p => freq p.1
  have hi : Function.Injective i := by
    intro x y hxy
    have hxcp := cpOfNonzero x.1 x.property
    have hycp := cpOfNonzero y.1 y.property
    obtain ⟨p, hp, hpUnique⟩ :=
      reflectionAux_rf_pairing_frequency_indices R r f hf (freq x.1) (coeffOfNonzero x.1 x.property)
    have hx : x.1 = p := hpUnique x.1 ⟨hxcp, rfl⟩
    have hy : y.1 = p := hpUnique y.1 ⟨hycp, hxy⟩
    exact Subtype.ext (hx.trans hy.symm)
  have hcover : Function.support src ⊆ Set.range i := by
    intro ν hν
    have hcoeff : reflectionAux_rf_pairing_active_coefficient R r f ν ≠ 0 :=
      (mul_ne_zero_iff.mp hν).1
    obtain ⟨p, hp, _⟩ := reflectionAux_rf_pairing_frequency_indices R r f hf ν hcoeff
    have heq : src ν = term p := by
      rw [hp.2]
      exact valueEq p hp.1
    have hpnz : term p ≠ 0 := by
      rw [← heq]
      exact hν
    exact ⟨⟨p, hpnz⟩, hp.2.symm⟩
  have hvalue (p : Function.support term) : src (i p) = term p.1 :=
    valueEq p.1 (cpOfNonzero p.1 p.property)
  have hterm : HasSum term (∑' ν, src ν) :=
    (hasSum_iff_hasSum_of_ne_zero_bij i hi hcover hvalue).mp hs.hasSum
  exact ⟨hterm.summable, hterm.tsum_eq.symm⟩

theorem reflectionAux_rf_pairing_active_coefficient_unique
    (R : ReflectionSetup D S H Bd A ϑ bc μ v0)
    (r : ReflectionRow S) (ν : Fˣ) (f₁ f₂ : S.ExtIdeal)
    (hf₁ : activeFactor R r.h f₁) (hf₂ : activeFactor R r.h f₂)
    (hn₁ : reflectionAux_rf_pairing_active_coefficient R r f₁ ν ≠ 0)
    (hn₂ : reflectionAux_rf_pairing_active_coefficient R r f₂ ν ≠ 0) :
    f₁ = f₂ := by
  classical
  have hrow := reflectionAux_rf_pairing_row_support R r
  have hOrdInv (v : FinPlace F) (x : (v.adicCompletion F)ˣ) :
      ordv v x⁻¹ = -ordv v x := by
    have hm := reflectionAux_rf_ordv_mul v x x⁻¹
    have hone : ordv v (1 : (v.adicCompletion F)ˣ) = 0 := by
      simp [ordv]
      rfl
    rw [mul_inv_cancel, hone] at hm
    linarith
  have hOrdDiv (v : FinPlace F) (x y : (v.adicCompletion F)ˣ) :
      ordv v (x / y) = ordv v x - ordv v y := by
    rw [div_eq_mul_inv, reflectionAux_rf_ordv_mul, hOrdInv]
    ring
  have hOrdPow (v : FinPlace F) (x : (v.adicCompletion F)ˣ) (n : ℕ) :
      ordv v (x ^ n) = (n : ℤ) * ordv v x := by
    simpa only [zpow_natCast] using reflectionAux_rf_ordv_zpow v x (n : ℤ)
  have hsub (fa fb : S.ExtIdeal)
      (hfa : activeFactor R r.h fa) (hfb : activeFactor R r.h fb)
      (hna : reflectionAux_rf_pairing_active_coefficient R r fa ν ≠ 0)
      (hnb : reflectionAux_rf_pairing_active_coefficient R r fb ν ≠ 0) :
      R.exterior.support fb ⊆ R.exterior.support fa := by
    intro v hvb
    by_contra hva
    have hvS := R.exterior.support_exterior fb v hvb
    have hvh := hfb.2.1 v hvb
    have hvd : v ∉ R.exterior.support r.d := by
      intro h
      exact Finset.disjoint_left.mp hrow.2.1 h hvh
    have hjh : idealExp v r.h.1 % 6 = 0 := by
      by_contra h
      exact hva (hfa.2.2 v hvh h)
    have hj : digitExponent r v = 0 := by
      apply Fin.ext
      exact (hrow.2.2.2 v hvh).trans hjh
    obtain ⟨acn, hacn, _⟩ := rf_active_support_frequencies R r fa hfa ν hna
    obtain ⟨ε, hν⟩ := hacn.2.2
    have hvaa : v ∉ R.exterior.support acn.1 := by
      intro h
      exact hva (hacn.1.1 v h)
    have hgen (I : S.ExtIdeal) :
        ordv v (toLoc v (bc.gen I)) = (idealExp v I.1 : ℤ) :=
      reflectionAux_rf_ordv_toLoc_ofGen v hvS I (bc.gen I) (bc.gen_spec I).1
    have hgenZero (I : S.ExtIdeal) (hI : v ∉ R.exterior.support I) :
        ordv v (toLoc v (bc.gen I)) = 0 := by
      rw [hgen, reflectionAux_rf_idealExp_zero_of_not_support R v I hI]
      norm_num
    have heps : ordv v (toLoc v (ε : Fˣ)) = 0 := by
      have hglobal : HeightOneSpectrum.valuation F v ((ε : Fˣ) : F) = 1 :=
        Set.unit_valuation_eq_one (S := (S.Sf : Set (FinPlace F))) (K := F) ε hvS
      have hloc : Valued.v (toLoc v (ε : Fˣ) : v.adicCompletion F) = 1 := by
        change Valued.v (algebraMap F (v.adicCompletion F) ((ε : Fˣ) : F)) = 1
        simpa only [HeightOneSpectrum.algebraMap_adicCompletion, Function.comp_apply,
          Algebra.algebraMap_self, RingHom.id_apply, v.valuedAdicCompletion_eq_valuation'] using hglobal
      rw [reflectionAux_rf_ordv_local_log, hloc]
      simp
    have hνord : ordv v (toLoc v ν) =
        (idealExp v (R.exterior.ofSqf acn.2.1).1 : ℤ) + 3 * (idealExp v acn.2.2.1 : ℤ) := by
      rw [hν, map_div, map_mul, map_mul, map_mul, map_pow, map_pow, map_mul,
        hOrdDiv, reflectionAux_rf_ordv_mul, reflectionAux_rf_ordv_mul, reflectionAux_rf_ordv_mul, hOrdPow, hOrdPow,
        reflectionAux_rf_ordv_mul, heps, hgenZero acn.1 hvaa, hgenZero r.d hvd, hgenZero fa hva,
        hgen (R.exterior.ofSqf acn.2.1), hgen acn.2.2]
      ring
    have hnonneg : 0 ≤ ordv v (toLoc v ν) := by
      rw [hνord]
      positivity
    let x : (v.adicCompletion F)ˣ :=
      toLoc v ν * toLoc v (primeGen R v) ^ (-ordv v (toLoc v ν))
    have hxord : ordv v x = 0 := by
      dsimp only [x]
      rw [reflectionAux_rf_ordv_mul, reflectionAux_rf_ordv_zpow, reflectionAux_rf_local_primeGen_ord R v hvS]
      ring
    have hxval := reflectionAux_rf_localVal_one_of_ordv_zero v x hxord
    have hxunit : ArtinPrimitiveRoots.A1.Theta.IsLocUnit v x := by
      constructor
      · rw [HeightOneSpectrum.mem_adicCompletionIntegers, hxval]
      · rw [HeightOneSpectrum.mem_adicCompletionIntegers]
        simp only [Units.val_inv_eq_inv_val, map_inv₀, hxval, inv_one, le_refl]
    obtain ⟨_, _, _, _, _, _, _, hscale, hzero, _⟩ :=
      lem_reflection_local_Weyl R v hvS 0 (ordv v (toLoc v ν) + 2) x hxunit.1 hxunit.2
    have hpos : 0 < ordv v (toLoc v ν) + 2 := by omega
    have hfactorZero : localR R v 0 (ordv v (toLoc v ν) + 2) x = 0 := by
      rw [hscale hpos.le, hzero hpos (by norm_num : (0 : Fin 6) ≠ 4), zero_mul]
    have hbProd :
        (∏ w ∈ R.exterior.support fb,
          localR R w (digitExponent r w) (ordv w (toLoc w ν) + 2)
            (toLoc w ν * toLoc w (primeGen R w) ^ (-ordv w (toLoc w ν)))) ≠ 0 :=
      (mul_ne_zero_iff.mp ((mul_ne_zero_iff.mp hnb).1)).2
    have hvNonzero := (Finset.prod_ne_zero_iff.mp hbProd) v hvb
    apply hvNonzero
    rw [hj]
    exact hfactorZero
  have hs : R.exterior.support f₁ = R.exterior.support f₂ :=
    Finset.Subset.antisymm (hsub f₂ f₁ hf₂ hf₁ hn₂ hn₁) (hsub f₁ f₂ hf₁ hf₂ hn₁ hn₂)
  have hfactor (f : S.ExtIdeal) (hf : activeFactor R r.h f) :
      f.1 = ∏ v ∈ R.exterior.support f, v.asIdeal := by
    let c : S.SqfExtIdeal := ⟨f.1, f.property, hf.1⟩
    have hof : R.exterior.ofSqf c = f := Subtype.ext (R.exterior.ofSqf_val c)
    simpa only [hof] using reflectionAux_rf_sqfIdeal_factorization R c
  apply Subtype.ext
  rw [hfactor f₁ hf₁, hfactor f₂ hf₂, hs]


end Reflection

end ArtinPrimitiveRoots.A2
