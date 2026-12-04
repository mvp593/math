import ArtinPrimitiveRoots.Theta.ResPart004

set_option autoImplicit false

open NumberField IsDedekindDomain
open scoped Classical

noncomputable section

namespace ArtinPrimitiveRoots.A1.Theta

open ArtinPrimitiveRoots.A1

variable {F : Type} [Field F] [NumberField F]

/-! ## P-RES -/

section Res

open MeasureTheory Filter Topology

variable {D : FieldData F} {CE : ℕ} {condη : Ideal (𝓞 F)} {S : SData F CE condη}
  {H : HilbertData F} {A : AddCharData F}

/-- Two section families admit the same bounded measurable adapted domain at every point. -/
theorem family_pair_common_adapted_domain {P : CoverPackage D S H A} {G : GlobalDatum P}
    {μ : ∀ v : FinPlace F, LocHaar v} (Fam Fam' : AnalyticFamily P G μ)
    (g : P.tc.G) :
    ∃ (𝔞 : FractionalIdeal (nonZeroDivisors (𝓞 F)) F)
      (Pd : Set (InfinitePlace F → ℂ)),
      FourierAdaptedDomain Fam.sec g 𝔞 Pd 1 ∧
      FourierAdaptedDomain Fam'.sec g 𝔞 Pd 1 ∧ MeasurableSet Pd := by
  obtain ⟨𝔞₁, _, hdom₁, _⟩ := theta_adapted_domain_exists Fam.fourierHyp g
  obtain ⟨𝔞₂, _, hdom₂, _⟩ := theta_adapted_domain_exists Fam'.fourierHyp g
  have hnum₁ : 𝔞₁.num ≠ ⊥ := fun h =>
    hdom₁.1 (FractionalIdeal.zero_of_num_eq_bot (by simp) h)
  have hnum₂ : 𝔞₂.num ≠ ⊥ := fun h =>
    hdom₂.1 (FractionalIdeal.zero_of_num_eq_bot (by simp) h)
  let J : Ideal (𝓞 F) := 𝔞₁.num * 𝔞₂.num
  have hJ : J ≠ ⊥ := by
    intro h
    exact (Ideal.mul_eq_bot.mp h).elim hnum₁ hnum₂
  let 𝔞 : FractionalIdeal (nonZeroDivisors (𝓞 F)) F := J
  have h𝔞 : 𝔞 ≠ 0 :=
    (FractionalIdeal.coeIdeal_ne_zero' (le_refl (nonZeroDivisors (𝓞 F)))).mpr hJ
  have hle₁ : 𝔞 ≤ 𝔞₁ := by
    exact ((FractionalIdeal.coeIdeal_le_coeIdeal F).mpr
      (show J ≤ 𝔞₁.num from Ideal.mul_le_left)).trans (FractionalIdeal.num_le 𝔞₁)
  have hle₂ : 𝔞 ≤ 𝔞₂ := by
    exact ((FractionalIdeal.coeIdeal_le_coeIdeal F).mpr
      (show J ≤ 𝔞₂.num from Ideal.mul_le_right)).trans (FractionalIdeal.num_le 𝔞₂)
  let I := Units.mk0 𝔞 h𝔞
  obtain ⟨Pd, hPd, hb, hm⟩ := bounded_measurable_ideal_domain D I
  have hfix : FourierIdealFix Fam.sec g 𝔞 := by
    intro s ξ hξ h
    exact hdom₁.2.1 s ξ (hle₁ hξ) h
  have hfix' : FourierIdealFix Fam'.sec g 𝔞 := by
    intro s ξ hξ h
    exact hdom₂.2.1 s ξ (hle₂ hξ) h
  have hdual : ∀ ξ ∈ (𝔞 : Submodule (𝓞 F) F), psiInf 1 (infEmbA ξ) = 1 := by
    intro ξ hξ
    exact hdom₁.2.2.2.2 ξ (hle₁ hξ)
  exact ⟨𝔞, Pd, ⟨h𝔞, hfix, hPd, hb, hdual⟩,
    ⟨h𝔞, hfix', hPd, hb, hdual⟩, hm⟩

/-- Equal intertwiner data gives zero constant coefficients over every bounded
ideal period domain of the residue difference. -/
theorem residue_difference_constantCoeff_eq_zero
    {P : CoverPackage D S H A} {G : GlobalDatum P} {μ : ∀ v : FinPlace F, LocHaar v}
    (Fam Fam' : AnalyticFamily P G μ) (C : ContinuedEis Fam) (C' : ContinuedEis Fam')
    (hT : Fam.T0 = Fam'.T0)
    (hM : ∀ v ∈ Fam.T0, intertwine (P.loc v) (μ v) ((Fam.sec (1 / 6)).f v) =
      intertwine (P.loc v) (μ v) ((Fam'.sec (1 / 6)).f v))
    (g : P.tc.G) (𝔞 : FractionalIdeal (nonZeroDivisors (𝓞 F)) F)
    (Pd : Set (InfinitePlace F → ℂ)) (_h𝔞 : 𝔞 ≠ 0)
    (hfix : ∀ ξ ∈ (𝔞 : Submodule (𝓞 F) F), ∀ h,
      C.theta (h * (g⁻¹ * nFin P ξ * g)) - C'.theta (h * (g⁻¹ * nFin P ξ * g)) =
        C.theta h - C'.theta h)
    (hPd : IsAddFundamentalDomain
      ((𝔞 : Submodule (𝓞 F) F).toAddSubgroup.map infEmbA.toAddMonoidHom) Pd volume)
    (hb : Bornology.IsBounded Pd) :
    torusCoeff P (fun h => C.theta h - C'.theta h) g Pd 0 = 0 := by
  let : Countable F := Finsupp.Countable.of_moduleFinite (R := ℚ)
  let Ψ : P.tc.G → ℂ := fun h => C.theta h - C'.theta h
  let f : (InfinitePlace F → ℂ) → ℂ := fun x => Ψ (nInf P x * g)
  have hnzero : nInf P 0 = 1 := by
    change P.tc.nS 1 = 1
    exact P.tc.nS.map_one
  have hcont {Fr : AnalyticFamily P G μ} (CR : ContinuedEis Fr) :
      Continuous (fun x : InfinitePlace F → ℂ => CR.theta (nInf P x * g)) := by
    have h := (CR.jointRoots g).continuous.comp
      (continuous_id.prodMk (continuous_const (y := (0 : InfinitePlace F → ℂ))))
    simpa only [Function.comp_def, id_eq, hnzero, mul_one] using h
  have hf : Continuous f := (hcont C).sub (hcont C')
  have hAut : ∀ γ h, Ψ (P.tc.rat γ * h) = Ψ h := by
    intro γ h
    dsimp [Ψ]
    rw [residue_automorphic Fam C γ h, residue_automorphic Fam' C' γ h]
  have hperP : ∀ ξ ∈ (𝔞 : Submodule (𝓞 F) F), ∀ x, f (x + infEmbA ξ) = f x :=
    automorphic_ideal_period P Ψ g 𝔞 hAut hfix
  obtain ⟨𝔟, Rd, hdom, hdom', _⟩ := family_pair_common_adapted_domain Fam Fam' g
  have hperR : ∀ ξ ∈ (𝔟 : Submodule (𝓞 F) F), ∀ x, f (x + infEmbA ξ) = f x := by
    intro ξ hξ x
    dsimp [f, Ψ]
    rw [residue_ideal_period Fam C g 𝔟 hdom.2.1 ξ hξ x,
      residue_ideal_period Fam' C' g 𝔟 hdom'.2.1 ξ hξ x]
  have hint : IntegrableOn (fun x => C.theta (nInf P x * g)) Rd volume :=
    ((hcont C).continuousOn.integrableOn_compact
      hdom.2.2.2.1.isCompact_closure).mono_set subset_closure
  have hint' : IntegrableOn (fun x => C'.theta (nInf P x * g)) Rd volume :=
    ((hcont C').continuousOn.integrableOn_compact
      hdom.2.2.2.1.isCompact_closure).mono_set subset_closure
  have hcmp : ((volume Rd).toReal : ℂ)⁻¹ * (∫ x in Rd, C.theta (nInf P x * g)) =
      ((volume Rd).toReal : ℂ)⁻¹ * (∫ x in Rd, C'.theta (nInf P x * g)) := by
    simpa [torusCoeff, psiInf, psiC] using
      theta_constantCoeff_eq_of_M Fam Fam' C C' hT hM g 𝔟 hdom.1
        hdom.2.1 hdom'.2.1 Rd hdom.2.2.1 hdom.2.2.2.1
  have hzero : ((volume Rd).toReal : ℂ)⁻¹ * (∫ x in Rd, f x) = 0 := by
    change ((volume Rd).toReal : ℂ)⁻¹ *
      (∫ x in Rd, C.theta (nInf P x * g) - C'.theta (nInf P x * g)) = 0
    rw [integral_sub hint hint', mul_sub]
    exact sub_eq_zero.mpr hcmp
  have hvol (𝔠 : FractionalIdeal (nonZeroDivisors (𝓞 F)) F)
      (Qd : Set (InfinitePlace F → ℂ))
      (hQd : IsAddFundamentalDomain
        ((𝔠 : Submodule (𝓞 F) F).toAddSubgroup.map infEmbA.toAddMonoidHom) Qd volume)
      (hbQ : Bornology.IsBounded Qd) : (volume Qd).toReal ≠ 0 := by
    let L := (𝔠 : Submodule (𝓞 F) F).toAddSubgroup.map infEmbA.toAddMonoidHom
    have hcount : (L : Set (InfinitePlace F → ℂ)).Countable := by
      change (↑((𝔠 : Submodule (𝓞 F) F).toAddSubgroup.map
        infEmbA.toAddMonoidHom) : Set (InfinitePlace F → ℂ)).Countable
      rw [AddSubgroup.coe_map]
      exact (Set.to_countable _).image _
    let : Countable L := hcount.to_subtype
    have hv : volume Qd ≠ 0 :=
      hQd.measure_ne_zero (NeZero.ne (volume : Measure (InfinitePlace F → ℂ)))
    exact ENNReal.toReal_ne_zero.mpr ⟨hv, (hbQ.measure_lt_top (μ := volume)).ne⟩
  have havg := ideal_periodic_normalized_integrals_eq f hf 𝔞 𝔟 Pd Rd hPd hdom.2.2.1
    hb hdom.2.2.2.1 (hvol 𝔞 Pd hPd hb) (hvol 𝔟 Rd hdom.2.2.1 hdom.2.2.2.1)
    hperP hperR
  rw [hzero] at havg
  simpa [torusCoeff, psiInf, psiC, f, Ψ] using havg

/-- **res:depends-on-M** (via P-REDUCTION and P-SPEC `res_lincomb_eq_zero` only): `θ` depends only on
the `M(1/6)`-data. -/
theorem theta_depends_on_M {P : CoverPackage D S H A} {G : GlobalDatum P}
    {μ : ∀ v : FinPlace F, LocHaar v} (Fam Fam' : AnalyticFamily P G μ) (C : ContinuedEis Fam)
    (C' : ContinuedEis Fam') (hT : Fam.T0 = Fam'.T0)
    (hM : ∀ v ∈ Fam.T0, intertwine (P.loc v) (μ v) ((Fam.sec (1 / 6)).f v) =
      intertwine (P.loc v) (μ v) ((Fam'.sec (1 / 6)).f v)) :
    C.theta = C'.theta := by
  letI : IsTotallyComplex F := D.isTotallyComplex
  have hInf : ∀ g, ∀ k ∈ infCompact P,
      C.theta (g * k) - C'.theta (g * k) = C.theta g - C'.theta g := by
    intro g k hk
    rw [residue_right_infCompact Fam C g k hk,
      residue_right_infCompact Fam' C' g k hk]
  have hsub : S.Sf ⊆ Fam.T0 := by
    simpa only [Fam.T0_eq (1 / 6)] using (Fam.sec (1 / 6)).sub
  obtain ⟨m, hm, hL, hL'⟩ := family_pair_common_level_set Fam Fam' hT hsub
  let Ψ : P.tc.G → ℂ := fun g => C.theta g - C'.theta g
  have hAut : ∀ γ g, Ψ (P.tc.rat γ * g) = Ψ g := by
    intro γ g
    dsimp [Ψ]
    rw [residue_automorphic Fam C γ g, residue_automorphic Fam' C' γ g]
  have hLevel : ∀ g, ∀ k ∈ levelSet P Fam.T0 hsub m, Ψ (g * k) = Ψ g := by
    intro g k hk
    dsimp [Ψ]
    rw [residue_right_of_scalar_invariant Fam C k (fun s h => hL s h k hk) g,
      residue_right_of_scalar_invariant Fam' C' k (fun s h => hL' s h k hk) g]
  have hperiod : ∀ g : P.tc.G, ∃ 𝔞 : FractionalIdeal (nonZeroDivisors (𝓞 F)) F,
      𝔞 ≠ 0 ∧ ∀ ξ ∈ (𝔞 : Submodule (𝓞 F) F), ∀ h,
        Ψ (h * (g⁻¹ * nFin P ξ * g)) = Ψ h := by
    intro g
    obtain ⟨𝔞, Pd, hdom, hdom', _⟩ := family_pair_common_adapted_domain Fam Fam' g
    refine ⟨𝔞, hdom.1, ?_⟩
    intro ξ hξ h
    dsimp [Ψ]
    rw [residue_right_of_scalar_invariant Fam C (g⁻¹ * nFin P ξ * g)
        (fun s y => hdom.2.1 s ξ hξ y) h,
      residue_right_of_scalar_invariant Fam' C' (g⁻¹ * nFin P ξ * g)
        (fun s y => hdom'.2.1 s ξ hξ y) h]
  obtain ⟨J, hJ, hdetect⟩ := exists_classical_components P Fam.T0 hsub m hm
  have hzero : ∀ gj ∈ J, ∀ z, classicalOf P Ψ gj z = 0 := by
    intro gj hgj
    obtain ⟨Γ, n, σ, d, hfinite, hfree, c, c', hθ, hθ'⟩ :=
      family_pair_common_classical_residues Fam Fam' C C' hT hsub m hm hL hL'
        gj (hJ gj hgj)
    letI := hfinite
    have hclass : ∀ z, classicalOf P Ψ gj z = ∑ i, (c i - c' i) * (d i).res z := by
      intro z
      change classicalOf P C.theta gj z - classicalOf P C'.theta gj z = _
      rw [hθ z, hθ' z, ← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro i hi
      ring
    have hΓ : ∀ γ ∈ Γ, ∀ z, classicalOf P Ψ gj (γ • z) = classicalOf P Ψ gj z := by
      intro γ hγ z
      rw [hclass, hclass]
      apply Finset.sum_congr rfl
      intro i hi
      rw [(d i).res_invariant γ hγ z]
    have hct := classical_constTerm_eq_zero P Ψ gj (hJ gj hgj) hAut hInf Γ hfinite
      hperiod hΓ (fun g 𝔞 Pd h𝔞 hfix hPd hb =>
        residue_difference_constantCoeff_eq_zero Fam Fam' C C' hT hM
          g 𝔞 Pd h𝔞 hfix hPd hb)
    have hz := Spec.res_lincomb_eq_zero F Γ hfree (1 / 6) (by norm_num) (by norm_num)
      σ d (fun i => c i - c' i) (by
        intro τ y hy
        obtain ⟨Pd, hPd, hi⟩ := hct τ y hy
        refine ⟨Pd, hPd, ?_⟩
        simpa only [hclass] using hi)
    intro z
    exact (hclass z).trans (hz z)
  funext g
  exact sub_eq_zero.mp (hdetect Ψ hAut hLevel hInf hzero g)


end Res

end ArtinPrimitiveRoots.A1.Theta
