import ArtinPrimitiveRoots.A2.ZeroFree.MissingPart027

/-! A2 statement interfaces derived from the design lane. -/
set_option autoImplicit false
set_option maxHeartbeats 10000000
open NumberField IsDedekindDomain MeasureTheory ClassFieldTheory Filter Asymptotics
open scoped ComplexOrder Topology
open Set
open scoped Classical
noncomputable section
namespace ArtinPrimitiveRoots.A2
open ArtinPrimitiveRoots A1 A2
variable {F : Type} [Field F] [NumberField F]
variable {CE : ℕ} {condη : Ideal (𝓞 F)}

section ZeroFree
variable {D : FieldData F} {S : SData F CE condη} {H : HilbertData F}
  {Bd : BData S H} {A : AddCharData F} {ϑ : HeckeChar F}
  {bc : BalancedChoices D S H Bd} {μ : ∀ v : FinPlace F, Theta.LocHaar v}
  {v0 : InfinitePlace F}
variable (R : ReflectionSetup D S H Bd A ϑ bc μ v0) (sd : S.SelfDualMeasure A)
  (W : PoissonWeights (S := S)) (η : HeckeChar F) (U : FrequencyData S D η)
  (HA : HeckeAnalysis F) (HC : EulerCorrection R η U)

variable (ZD : ZeroDensityData η U HA)
theorem zeroFreeAux_primitive_heckeLSeries_eq_ray (χ : HeckeChar F) (hχ : IsOfFinOrder χ)
    (f : Ideal (𝓞 F)) (hf : IsPrimitiveConductor χ f) :
    ∃ (m : ClassFieldTheory.RayClassModulus F)
      (ψ : ClassFieldTheory.RayClassGroup m →* ℂˣ),
      ArtinPrimitiveRoots.Dictionary.modulusIdeal m = f ∧
      ∀ s : ℂ, 1 < s.re → heckeLSeries χ s = Hecke.LSeriesRay ψ s := by
  obtain ⟨m, ψ, hmod, _hInf, hψ⟩ :=
    ArtinPrimitiveRoots.Dictionary.exists_rayClass_of_heckeChar χ hχ f hf.1 hf.2.1
  have hψ' : ∀ v : FinPlace F, v ∉ m.finitePart.support →
      χ.UnramifiedAt v ∧ χ.primeValue v = Hecke.charValue ψ v.asIdeal := by
    intro v hv
    have hexp : ArtinPrimitiveRoots.A1.idealExp v f = 0 := by
      rw [← hmod, ArtinPrimitiveRoots.Dictionary.idealExp_modulusIdeal]
      exact Finsupp.notMem_support_iff.mp hv
    exact ⟨qsa_unramifiedAt_of_conductorDvd χ f hf.2.1 v hexp, (hψ v hv).symm⟩
  have hideal : ∀ I : Ideal (𝓞 F), I ≠ ⊥ → χ.idealValue I = Hecke.charValue ψ I := by
    intro I hI
    by_cases hcop : Hecke.IsCoprimeTo m I
    · exact ArtinPrimitiveRoots.Dictionary.idealValue_eq_charValue ψ χ hψ' I hcop
    · have hnotmem :
          Hecke.idealUnit I hI ∉ ClassFieldTheory.rayClassPrimeToIdeals m := by
        intro hmem
        exact hcop ⟨hI, hmem⟩
      change ¬ (∀ v : FinPlace F, v ∈ m.finitePart.support →
        FractionalIdeal.count F v
          (Hecke.idealUnit I hI : FractionalIdeal (nonZeroDivisors (𝓞 F)) F) = 0) at hnotmem
      push_neg at hnotmem
      obtain ⟨v, hv, hcountNe⟩ := hnotmem
      have hcount : FractionalIdeal.count F v
          (I : FractionalIdeal (nonZeroDivisors (𝓞 F)) F) ≠ 0 := by
        simpa [Hecke.idealUnit] using hcountNe
      rw [FractionalIdeal.count_coe F v hI,
        Ideal.count_associates_factors_eq hI v.isPrime v.ne_bot] at hcount
      have hcountPos : 0 < Multiset.count v.asIdeal
          (UniqueFactorizationMonoid.normalizedFactors I) := by
        have hne : Multiset.count v.asIdeal
            (UniqueFactorizationMonoid.normalizedFactors I) ≠ 0 := by exact_mod_cast hcount
        exact Nat.pos_of_ne_zero hne
      have hdivI : v.asIdeal ∣ I := by
        have hmem := (Ideal.mem_normalizedFactors_iff hI).mp
          (Multiset.count_pos.mp hcountPos)
        exact Ideal.dvd_iff_le.mpr hmem.2
      have hexp : ArtinPrimitiveRoots.A1.idealExp v f ≠ 0 := by
        rw [← hmod, ArtinPrimitiveRoots.Dictionary.idealExp_modulusIdeal]
        exact Finsupp.mem_support_iff.mp hv
      have hdivf : v.asIdeal ∣ f := by
        unfold ArtinPrimitiveRoots.A1.idealExp at hexp
        exact (Associates.count_ne_zero_iff_dvd hf.1 v.irreducible).mp hexp
      have hzero := qs_idealValue_eq_zero_of_conductor_M0
        χ f hf v.asIdeal I v.isPrime v.ne_bot hdivf hI hdivI
      simp [Hecke.charValue, hcop, hzero]
  refine ⟨m, ψ, hmod, ?_⟩
  intro s hs
  exact qsa_heckeLSeries_eq_LSeriesRay χ ψ hideal hs

theorem zeroFreeAux_rowTwist_right_inverse_bound (u : U.U) :
    ∀ s : ℂ, s.re = 1 + δ1 →
      ‖(HA.LS S (rowTwist η U u) s)⁻¹‖ ≤
        (NumberField.dedekindZeta F (1 + δ1)).re *
          zeroFreeAux_omittedEulerFactorsInverseConstant (S := S) + 1 := by
  obtain ⟨f, hf⟩ := U.omega_primitive u
  obtain ⟨m, ψ, hmod, hseries⟩ :=
    zeroFreeAux_primitive_heckeLSeries_eq_ray (U.omega u) (U.omega_finiteOrder u) f hf
  have hF := zeroFreeAux_omittedEulerFactors_inv_bound (S := S) (U.omega u) (U.omega_finiteOrder u)
  let Cζ : ℝ := (NumberField.dedekindZeta F (1 + δ1)).re
  let s₀ : ℂ := (1 + δ1 : ℝ)
  have hζpos : 0 ≤ Cζ := by
    have hs₀ : 1 < s₀.re := by norm_num [s₀, δ1]
    have hray := Hecke.norm_LSeriesRay_le (K := F) (s := s₀) ψ hs₀
    dsimp [Cζ]
    have hnonneg : 0 ≤ (NumberField.dedekindZeta F s₀.re).re :=
      le_trans (norm_nonneg ((Hecke.LSeriesRay ψ s₀)⁻¹)) hray.2.2
    simpa [s₀] using hnonneg
  intro s hsEq
  have hs : 1 < s.re := by rw [hsEq]; norm_num [δ1]
  have hRay := Hecke.norm_LSeriesRay_le (K := F) ψ hs
  have hcompleteRay : HA.L (U.omega u) s = Hecke.LSeriesRay ψ s := by
    calc
      HA.L (U.omega u) s = heckeLSeries (U.omega u) s := HA.2.1 (U.omega u) s hs
      _ = Hecke.LSeriesRay ψ s := hseries s hs
  have hfactorBound := hF.2 s (by rw [hsEq])
  have hLSfactor : HA.LS S (U.omega u) s = Hecke.LSeriesRay ψ s *
      ∏ v ∈ S.Sf, (1 - (U.omega u).primeValue v *
        (Ideal.absNorm v.asIdeal : ℂ) ^ (-s)) := by
    unfold HeckeAnalysis.LS
    rw [hcompleteRay]
  have hInvEq : ‖(HA.LS S (U.omega u) s)⁻¹‖ =
      ‖(Hecke.LSeriesRay ψ s)⁻¹‖ *
        ‖(∏ v ∈ S.Sf, (1 - (U.omega u).primeValue v *
          (Ideal.absNorm v.asIdeal : ℂ) ^ (-s)))⁻¹‖ := by
    rw [hLSfactor, mul_inv_rev, norm_mul]
    ring
  have hζ : (NumberField.dedekindZeta F s.re).re = Cζ := by
    simp [Cζ, hsEq]
  have hRayInv := hRay.2.2
  rw [hζ] at hRayInv
  calc
    ‖(HA.LS S (rowTwist η U u) s)⁻¹‖ = ‖(HA.LS S (U.omega u) s)⁻¹‖ := by
      congr 1
      rw [rowTwist, ← U.omega_induces_twist u]
    _ = ‖(Hecke.LSeriesRay ψ s)⁻¹‖ *
        ‖(∏ v ∈ S.Sf, (1 - (U.omega u).primeValue v *
          (Ideal.absNorm v.asIdeal : ℂ) ^ (-s)))⁻¹‖ := hInvEq
    _ ≤ Cζ * zeroFreeAux_omittedEulerFactorsInverseConstant (S := S) :=
      mul_le_mul hRayInv hfactorBound.2 (norm_nonneg _) hζpos
    _ ≤ (NumberField.dedekindZeta F (1 + δ1)).re *
        zeroFreeAux_omittedEulerFactorsInverseConstant (S := S) + 1 := by
      dsimp [Cζ]
      linarith

theorem zeroFreeAux_one_finiteOrder : IsOfFinOrder (1 : HeckeChar F) := by
  apply isOfFinOrder_iff_pow_eq_one.mpr
  exact ⟨1, by norm_num, by simp⟩

theorem zeroFreeAux_one_primitiveConductor : IsPrimitiveConductor (1 : HeckeChar F) ⊤ := by
  refine ⟨by simp, ?_, ?_⟩
  · intro v x hx hxinv hval
    change (1 : HeckeChar F).loc v x = 1
    simp [HeckeChar.loc]
  · intro g hg hgc
    have hnorm : Ideal.absNorm g ≠ 0 := by
      intro h
      exact hg (Ideal.absNorm_eq_zero_iff.mp h)
    simpa using (Nat.one_le_iff_ne_zero.mpr hnorm)

theorem zeroFreeAux_principal_incomplete_LS_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ s : ℂ, s.re = 12 / 5 → ‖HA.LS S 1 s‖ ≤ C := by
  obtain ⟨m, ψ, hmod, hseries⟩ :=
    zeroFreeAux_primitive_heckeLSeries_eq_ray (1 : HeckeChar F) zeroFreeAux_one_finiteOrder ⊤ zeroFreeAux_one_primitiveConductor
  let CS : ℝ := 2 ^ S.Sf.card
  let s₀ : ℂ := (12 / 5 : ℝ)
  let Cζ : ℝ := (NumberField.dedekindZeta F s₀.re).re
  let C : ℝ := Cζ * CS + 1
  have hs₀ : 1 < s₀.re := by norm_num [s₀]
  have hray0 := Hecke.norm_LSeriesRay_le (K := F) (s := s₀) ψ hs₀
  have hζpos : 0 ≤ Cζ := by
    dsimp [Cζ]
    exact le_trans (norm_nonneg (Hecke.LSeriesRay ψ s₀)) hray0.1
  refine ⟨C, by dsimp [C]; positivity, ?_⟩
  intro s hs
  have hsone : 1 < s.re := by rw [hs]; norm_num
  have hray := Hecke.norm_LSeriesRay_le (K := F) (s := s) ψ hsone
  have hcomplete : HA.L 1 s = Hecke.LSeriesRay ψ s := by
    calc
      HA.L 1 s = heckeLSeries (1 : HeckeChar F) s := HA.2.1 1 s hsone
      _ = Hecke.LSeriesRay ψ s := hseries s hsone
  have hfactor := zeroFreeAux_omittedEulerFactors_norm_le (S := S)
    (χ := (1 : HeckeChar F)) zeroFreeAux_one_finiteOrder s (by rw [hs]; norm_num)
  have hLS : HA.LS S 1 s = Hecke.LSeriesRay ψ s *
      ∏ v ∈ S.Sf, (1 - (1 : HeckeChar F).primeValue v *
        (Ideal.absNorm v.asIdeal : ℂ) ^ (-s)) := by
    unfold HeckeAnalysis.LS
    rw [hcomplete]
  have hζ : (NumberField.dedekindZeta F s.re).re = Cζ := by
    simp [Cζ, s₀, hs]
  have hCS : (2 ^ S.Sf.card : ℝ) = CS := rfl
  have hRayUpper : ‖Hecke.LSeriesRay ψ s‖ ≤ Cζ := by
    have h := hray.1
    rw [hζ] at h
    exact h
  have hFactorUpper :
      ‖∏ v ∈ S.Sf, (1 - (1 : HeckeChar F).primeValue v *
        (Ideal.absNorm v.asIdeal : ℂ) ^ (-s))‖ ≤ CS := by
    rw [← hCS]
    exact hfactor
  calc
    ‖HA.LS S 1 s‖ = ‖Hecke.LSeriesRay ψ s‖ *
        ‖∏ v ∈ S.Sf, (1 - (1 : HeckeChar F).primeValue v *
          (Ideal.absNorm v.asIdeal : ℂ) ^ (-s))‖ := by
      rw [hLS, norm_mul]
    _ ≤ Cζ * CS := mul_le_mul hRayUpper hFactorUpper (norm_nonneg _) hζpos
    _ ≤ C := by dsimp [C]; linarith

theorem zeroFreeAux_rowKernel_height_majorant (u : U.U) (Z : ℝ) (ξ w z : ℂ)
    (hZ : 0 < Z) {CD CP CK CH B eK eH AF Adec : ℝ}
    (hCD : 0 ≤ CD) (hCP : 0 ≤ CP) (hCK : 0 ≤ CK) (hCH : 0 ≤ CH)
    (hDecay : ‖Complex.exp ((ξ + z - 1) ^ 2) * weightM R sd W z * weightW1hat W w‖ ≤
      CD * Real.exp (-((ξ.im + z.im) ^ 2)) * (1 + |z.im|) ^ (-Adec) *
        (1 + |w.im|) ^ (-Adec))
    (hPrincipal : ‖HA.LS S 1 (6 * z)‖ ≤ CP)
    (hKummer : ‖HA.LS S (U.kummer u) w‖ ≤
      CK * (U.q u) ^ (1 / 2 + eK) * (2 + |w.im|) ^ AF)
    (hH : ‖HC.H u ![ξ, w, z]‖ ≤ CH * (U.q u) ^ eH)
    (hInv : ‖(HA.LS S (rowTwist η U u) ξ)⁻¹‖ ≤ B) :
    ‖rowKernel R sd W η U HA HC u Z ξ w z‖ ≤
      Z ^ Estar ξ.re w.re z.re * (CD * Real.exp (-((ξ.im + z.im) ^ 2)) *
        (1 + |z.im|) ^ (-Adec) * (1 + |w.im|) ^ (-Adec)) *
        (U.q u) ^ (-z.re) * CP *
        (CK * (U.q u) ^ (1 / 2 + eK) * (2 + |w.im|) ^ AF) *
        (CH * (U.q u) ^ eH) * B := by
  have hZfac : 0 ≤ Z ^ Estar ξ.re w.re z.re := Real.rpow_nonneg hZ.le _
  have hqfac : 0 ≤ (U.q u) ^ (-z.re) := Real.rpow_nonneg (U.q_pos u).le _
  have hExp : 0 ≤ Real.exp (-((ξ.im + z.im) ^ 2)) := (Real.exp_pos _).le
  have hzpoly : 0 ≤ (1 + |z.im|) ^ (-Adec) := Real.rpow_nonneg (by positivity) _
  have hwpoly : 0 ≤ (1 + |w.im|) ^ (-Adec) := Real.rpow_nonneg (by positivity) _
  have hkpoly : 0 ≤ (2 + |w.im|) ^ AF := Real.rpow_nonneg (by positivity) _
  have hkq : 0 ≤ (U.q u) ^ (1 / 2 + eK) := Real.rpow_nonneg (U.q_pos u).le _
  have hhq : 0 ≤ (U.q u) ^ eH := Real.rpow_nonneg (U.q_pos u).le _
  rw [zeroFreeAux_rowKernel_norm_exact, zeroFreeAux_mellinWeight_norm_exact]
  gcongr
  exact hZ


end ZeroFree

end ArtinPrimitiveRoots.A2
